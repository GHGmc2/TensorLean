import Reconstruct.Summary
import Reconstruct.SummaryTactic
import Reconstruct.TermEquiv

/-!
# Loop-, Cut-, and Atomic-Aware Release-Clean Structural Certificates (`Reconstruct.StructuralCert`)

Pure, zero-`Check`, zero-SMT, zero-symbolic-execution-engine extensions to `Reconstruct.Summary`
for proving structural obligations of multi-CTA GPU kernels with loops, CUDA/Lean assert cuts,
atomic accumulations, and variable-length / paged index tables (FlashAttention-2, FlashAttention-3):

1. **Pure Static Summary Records**:
   - `LoopSummary`: loop depth, trip count `trips`, trip-count validity guard `tripsHold`, and entry guard;
   - `ReadLiftSummary`, `ViewCellSummary`, `ReadEventSummary`: global reads lifted to input views
     (`ReadEventsLand`) or index-table memory cells (`ReadCells`);
   - `WriteEventSummary`: global writes (straight-line or looped, store or atomic accumulation)
     with derived `(writerCta, writerThread, writerInst)` witnesses;
   - `CutLineSummary`: static assert-cut obligations on concrete PTX raw instruction terms (`CutsHold`)
     and abstract cut valuations (`CutVal`, `CutValSatisfies`);
   - `StructuralSummary`: full structural summary of a compiled PTX kernel entry.
2. **Pure Declarative Proof Obligations & General Composition Lemmas**:
   - `ViewForms` (`MemSpec.HasViewForms`), `OutputPlaces`, `CutsHold`, `WritesLand`,
     `ReadEventsLand`, `OneWriter` (with loop-aware `oneWriter_of_elems`,
     `oneWriter_of_elems_noPadding`, and `oneWriterElems_of_aligned_runs`), and `ElementsWritten`.
   - Safe-domain conditional packaging and concrete counterexample disproof helpers for kernels with
     documented upstream integer-overflow / OOB bugs.

Lives strictly inside `ProofCore` with zero dependency on `Check.*`, `Smt`/`Cvc5`, or private
`PtxSem.Symbolic.*` analysis modules.
-/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv

/-! ## 1. Pure Static Structural Summary Data Types -/

/-- Static summary of an enclosing loop around a global read or write event. -/
structure LoopSummary where
  depth     : Nat
  trips     : SymTerm
  tripsHold : SymTerm
  site      : Nat := 0
  entry     : SymTerm := .const 1
  outers    : List (Nat × SymTerm × SymTerm) := []
  deriving BEq, Repr, Inhabited

/-- Static summary of a spec view element whose address reads a global index-table cell. -/
structure ViewCellSummary where
  view    : Nat
  output  : Bool
  indices : List SymTerm
  cond    : SymTerm
  deriving Repr, Inhabited

/-- How a global read event relates to the spec's input views. -/
inductive ReadLiftSummary where
  | memory
  | elems (elem : ViewElem) (span : Nat)
  | unlifted (why : String)
  deriving Repr, Inhabited

/-- Static summary of one global read event in a kernel. -/
structure ReadEventSummary where
  site     : Nat
  guard    : SymTerm
  addr     : SymTerm
  bytes    : Nat
  loop     : Option LoopSummary := none
  boxElems : Option Nat := none
  lift     : ReadLiftSummary := .memory
  cells    : List ViewCellSummary := []
  deriving Repr, Inhabited

/-- Static summary of one global write event in a kernel (straight-line, looped, or TMA box;
store or atomic accumulation). -/
structure WriteEventSummary where
  site         : Nat
  guard        : SymTerm
  addr         : SymTerm
  bytes        : Nat
  span         : Nat
  elem         : ViewElem
  loop         : Option LoopSummary := none
  boxElems     : Option Nat := none
  atomic       : Bool := false
  writerCta    : List (Var × SymTerm) := []
  writerThread : SymTerm := .unknown
  writerInst   : List (Var × SymTerm) := []
  writerDomain : List SymTerm := []
  deriving Repr, Inhabited

/-- Static summary of a proved CUDA/Lean assert cut at instruction `site`: whenever `runs` holds on a
thread in the grid, every raw PTX value `raw ∈ rawVals` computed at `site` evaluates to a `width`-bit
integer satisfying `rawHolds` (when `some`). -/
structure CutLineSummary where
  site     : Nat
  width    : Width := .w32
  call     : SymTerm
  runs     : SymTerm
  rawVals  : List SymTerm
  rawHolds : List SymTerm := []
  deriving Repr, Inhabited

/-- Static structural summary of a compiled PTX kernel entry. -/
structure StructuralSummary where
  ntid     : Nat
  params   : List (Nat × Width)
  writes   : List WriteEventSummary
  reads    : List ReadEventSummary
  cutLines : List CutLineSummary := []
  cutFacts : List SymTerm := []
  deriving Repr, Inhabited

/-! ## 2. Cut Valuations, Loop Iteration Environments, and Launch Well-Formedness -/

/-- Valuation of `.cutValue site width ctaKey threadKey` calls (`Var.cutAt site ctaKey threadKey`). -/
abbrev CutVal := Nat → ℤ → ℤ → ℤ

/-- Zero cut valuation (default when a kernel has no assert cuts). -/
def zeroCutVal : CutVal := fun _ _ _ => 0

/-- Extend a variable environment `env` with a `CutVal` on `Var.cutAt`. -/
def withCutVal {𝕜 : Type} (cuts : CutVal) (env : Var → Option (Val 𝕜)) : Var → Option (Val 𝕜)
  | .cutAt s a th => some (.int (cuts s a th))
  | v => env v

/-- Whether `f : Fn2` is `.cutValue`. -/
def isCutValueFn2 : Fn2 → Bool
  | .cutValue .. => true
  | _ => false

/-- Whether `SymTerm` `x` contains any `.cutValue` operator or `Var.cutAt` variable. -/
def hasCutValue : SymTerm → Bool
  | .var (.cutAt ..) => true
  | .app1 _ a => hasCutValue a
  | .app2 f a b => isCutValueFn2 f || hasCutValue a || hasCutValue b
  | .app3 _ a b c => hasCutValue a || hasCutValue b || hasCutValue c
  | _ => false

section EnvLemmas
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem tensorRef_cell_withCutVal (cuts : CutVal) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (t : TensorRef) (w : Width) (i j : ℤ) :
    t.cell (withCutVal cuts env) M₀ w i j = t.cell env M₀ w i j := by
  cases t <;> rfl

private theorem eval_withCutVal (cuts : CutVal) (env : Var → Option (Val 𝕜)) :
    ∀ x : SymTerm, hasCutValue x = false →
      x.eval (fun v => match withCutVal cuts env v with | some (.int z) => some z | _ => none) =
        x.eval (fun v => match env v with | some (.int z) => some z | _ => none)
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, h => by cases v <;> simp_all [hasCutValue, SymTerm.eval, withCutVal]
  | .app1 f a, h => by
    simp only [hasCutValue] at h
    simp only [SymTerm.eval, eval_withCutVal cuts env a h]
    cases f <;> rfl
  | .app2 f a b, h => by
    simp only [hasCutValue, Bool.or_eq_false_iff] at h
    simp only [SymTerm.eval, eval_withCutVal cuts env a h.1.2, eval_withCutVal cuts env b h.2]
  | .app3 f a b c, h => by
    simp only [hasCutValue, Bool.or_eq_false_iff] at h
    cases f <;> simp only [SymTerm.eval, eval_withCutVal cuts env a h.1.1,
      eval_withCutVal cuts env b h.1.2, eval_withCutVal cuts env c h.2]

private theorem indexInts_withCutVal (cuts : CutVal) (env : Var → Option (Val 𝕜)) :
    ∀ c : SymTerm, hasCutValue c = false → c.indexInts (withCutVal cuts env) = c.indexInts env
  | .app2 f x rest, h => by
    simp only [hasCutValue, Bool.or_eq_false_iff] at h
    cases f <;> simp only [SymTerm.indexInts, indexInts_withCutVal cuts env rest h.2]
    congr 1
    exact eval_withCutVal cuts env x h.1.2
  | .const z, _ => by by_cases hz : z = 0 <;> simp [SymTerm.indexInts, hz]
  | .var _, _ | .unknown, _ | .app1 _ _, _ | .app3 _ _ _ _, _ => by simp [SymTerm.indexInts]

private theorem withCutVal_update (cuts : CutVal) (env : Var → Option (Val 𝕜)) (k : ℕ) (X : Option (Val 𝕜)) :
    (fun v => if v == Var.bound k then X else withCutVal cuts env v) =
      withCutVal cuts (fun v => if v == Var.bound k then X else env v) := by
  funext v
  cases v <;> simp [withCutVal]

private theorem fn2_evalVal_withCutVal (cuts : CutVal) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    {f : Fn2} (hf : isCutValueFn2 f = false) (u v : Val 𝕜) :
    f.evalVal (withCutVal cuts env) M₀ u v = f.evalVal env M₀ u v := by
  unfold Fn2.evalVal
  split
  · exact tensorRef_cell_withCutVal cuts env M₀ _ _ _ _
  · rfl
  · simp [isCutValueFn2] at hf
  all_goals rfl

private theorem mmaSum_evalVal_withCutVal (cuts : CutVal) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (u v : Val 𝕜) : Fn2.mmaSum.evalVal (withCutVal cuts env) M₀ u v = Fn2.mmaSum.evalVal env M₀ u v :=
  fn2_evalVal_withCutVal cuts env M₀ (f := .mmaSum) rfl u v

theorem evalVal_withCutVal_eq (cuts : CutVal) (M₀ : Mem 𝕜) :
    ∀ (x : SymTerm) (env : Var → Option (Val 𝕜)), hasCutValue x = false →
      x.evalVal (withCutVal cuts env) M₀ = x.evalVal env M₀
  | .const _, _, _ => rfl
  | .unknown, _, _ => rfl
  | .var v, env, h => by cases v <;> simp_all [hasCutValue, SymTerm.evalVal, withCutVal]
  | .app1 f a, env, h => by
    simp only [hasCutValue] at h
    simp only [SymTerm.evalVal, evalVal_withCutVal_eq cuts M₀ a env h]
  | .app2 f a b, env, h => by
    simp only [hasCutValue, Bool.or_eq_false_iff] at h
    simp only [SymTerm.evalVal, evalVal_withCutVal_eq cuts M₀ a env h.1.2,
      evalVal_withCutVal_eq cuts M₀ b env h.2, fn2_evalVal_withCutVal cuts env M₀ h.1.1]
  | .app3 f a b c, env, h => by
    simp only [hasCutValue, Bool.or_eq_false_iff] at h
    have ha := evalVal_withCutVal_eq cuts M₀ a env h.1.1
    have hb := evalVal_withCutVal_eq cuts M₀ b env h.1.2
    have hc := evalVal_withCutVal_eq cuts M₀ c env h.2
    have hbody : ∀ env' : Var → Option (Val 𝕜), c.evalVal (withCutVal cuts env') M₀ = c.evalVal env' M₀ :=
      fun env' => evalVal_withCutVal_eq cuts M₀ c env' h.2
    cases f with
    | reduce op k =>
      cases op <;> simp only [SymTerm.evalVal, ha, hb, hc, withCutVal_update, hbody, mmaSum_evalVal_withCutVal]
    | familyReadOf g site fn =>
      simp only [SymTerm.evalVal, ha, hb, indexInts_withCutVal cuts env c h.2, withCutVal]
    | _ =>
      simp only [SymTerm.evalVal, ha, hb, hc, withCutVal]

theorem evalInt_withCutVal_eq (cuts : CutVal) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    {x : SymTerm} (h : hasCutValue x = false) :
    evalInt (withCutVal cuts env) M₀ x = evalInt env M₀ x := by
  simp [evalInt, evalVal_withCutVal_eq cuts M₀ x env h]

theorem holdsIn_withCutVal_iff (cuts : CutVal) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    {c : SymTerm} (h : hasCutValue c = false) :
    HoldsIn (withCutVal cuts env) M₀ c ↔ HoldsIn env M₀ c := by
  simp [HoldsIn, evalVal_withCutVal_eq cuts M₀ c env h]

omit [IsStrictOrderedRing 𝕜] in
theorem evalInt_cutValue {cuts : CutVal} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {s : Nat} {w : Width} {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt (withCutVal cuts env) M₀ a = some va)
    (hb : evalInt (withCutVal cuts env) M₀ b = some vb) :
    evalInt (withCutVal cuts env) M₀ (.app2 (.cutValue s w) a b) = some (cuts s va vb) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Fn2.evalVal, withCutVal]

/-- Environment `env` extended with iteration `k` of `l?` (`Var.iter l.depth`). -/
def LoopSummary.envAt (l? : Option LoopSummary) (env : Var → Option (Val 𝕜)) (k : ℕ) : Var → Option (Val 𝕜) :=
  match l? with
  | some l => fun v => if v = .iter l.depth then some (.int k) else env v
  | none => env

/-- Iteration `k` is below `l?`'s trip count in `(env, M₀)` (`k = 0` when `l? = none`). -/
def LoopSummary.InIteration (l? : Option LoopSummary) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (k : ℕ) : Prop :=
  match l? with
  | some l => ∃ n, evalInt env M₀ l.trips = some n ∧ (k : ℤ) < n
  | none => k = 0

/-- The condition under which `l?`'s trip count was derived holds in `(env, M₀)`. -/
def LoopSummary.TripsCounted (l? : Option LoopSummary) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : Prop :=
  match l? with
  | some l => HoldsIn env M₀ l.entry → HoldsIn env M₀ l.tripsHold
  | none => True

end EnvLemmas

/-- Whether parameter `(off, w)` is used as an integer in any structural term of `E`. -/
def StructuralSummary.isIntParam (E : StructuralSummary) (off : Nat) (w : Width) : Bool :=
  E.reads.any (fun r =>
    usesParamAsInt off w true r.guard || usesParamAsInt off w true r.addr ||
    (match r.lift with
     | .elems elem _ => elem.indices.any (usesParamAsInt off w true)
     | _ => false) ||
    match r.loop with
    | some l =>
      usesParamAsInt off w true l.trips || usesParamAsInt off w true l.tripsHold ||
      usesParamAsInt off w true l.entry ||
      l.outers.any (fun (_, tr, th) => usesParamAsInt off w true tr || usesParamAsInt off w true th)
    | none => false) ||
  E.writes.any (fun wr =>
    usesParamAsInt off w true wr.guard || usesParamAsInt off w true wr.addr ||
    wr.elem.indices.any (usesParamAsInt off w true) ||
    (match wr.loop with
     | some l =>
       usesParamAsInt off w true l.trips || usesParamAsInt off w true l.tripsHold ||
       usesParamAsInt off w true l.entry ||
       l.outers.any (fun (_, tr, th) => usesParamAsInt off w true tr || usesParamAsInt off w true th)
     | none => false)) ||
  E.cutLines.any (fun cl =>
    usesParamAsInt off w true cl.runs || cl.rawVals.any (usesParamAsInt off w true) ||
    cl.rawHolds.any (usesParamAsInt off w true)) ||
  E.cutFacts.any (usesParamAsInt off w true)

/-- Every `w`-bit integer cell loaded from `M₀` holds an unsigned `w`-bit word in `[0, 2^w)`,
matching `Val.IntFits` (`StepSoundVal` / `GridSoundVal` / `PureCert`). -/
def MemIntFits {𝕜 : Type} (M₀ : Mem 𝕜) : Prop :=
  ∀ (a : Addr) (w : Width) (z : ℤ), MemRead.load M₀ a w = some (.int z) → 0 ≤ z ∧ z < 2 ^ w.bits

theorem MemIntFits.of_valIntFits {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {M₀ : Mem 𝕜}
    (h : ∀ (a : Addr) (w : Width) (v : Val 𝕜), M₀.load a w = some v → v.IntFits w) :
    MemIntFits M₀ :=
  fun a w z hz => h a w (.int z) hz

theorem load_of_intAt? {μ 𝕜 : Type} [MemRead μ 𝕜] {m : μ} {a : Addr} {w : Width} {z : ℤ}
    (h : MemRead.intAt? m a w = some z) :
    MemRead.load m a w = some (.int z) := by
  simp only [MemRead.intAt?] at h
  cases hl : MemRead.load m a w with
  | none => simp [hl] at h
  | some v =>
    cases v with
    | int k => simp only [hl, Option.some.injEq] at h; subst h; rfl
    | num _ _ => simp [hl] at h
    | pair _ _ => simp [hl] at h

theorem load_of_intAt?_fits {𝕜 : Type} {M₀ : Mem 𝕜} {a : Addr} {w : Width} {z : ℤ}
    (hfit : MemIntFits M₀) (h : MemRead.intAt? M₀ a w = some z) :
    MemRead.load M₀ a w = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ w.bits :=
  let hl := load_of_intAt? h
  ⟨hl, hfit a w z hl⟩

theorem signedBits_nonneg_iff_of_fits {w : Width} {z : ℤ}
    (h0 : 0 ≤ z) (h1 : z < 2 ^ w.bits) :
    0 ≤ signedBits w z ↔ z < 2 ^ (w.bits - 1) ∧ signedBits w z = z := by
  unfold signedBits
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs <;> omega

theorem withCutVal_tid {𝕜 : Type} (cuts : CutVal) (env : Var → Option (Val 𝕜)) :
    withCutVal cuts env .tid = env .tid := rfl
theorem withCutVal_sreg {𝕜 : Type} (cuts : CutVal) (env : Var → Option (Val 𝕜)) (r : SReg) :
    withCutVal cuts env (.sreg r) = env (.sreg r) := rfl
theorem withCutVal_param {𝕜 : Type} (cuts : CutVal) (env : Var → Option (Val 𝕜)) (o : Nat) (w : Width) :
    withCutVal cuts env (.param o w) = env (.param o w) := rfl
theorem withCutVal_iter {𝕜 : Type} (cuts : CutVal) (env : Var → Option (Val 𝕜)) (d : Nat) :
    withCutVal cuts env (.iter d) = env (.iter d) := rfl
theorem withCutVal_outIndex {𝕜 : Type} (cuts : CutVal) (env : Var → Option (Val 𝕜)) (k : Nat) :
    withCutVal cuts env (.outIndex k) = env (.outIndex k) := rfl

/-- Summary-level launch well-formedness for `StructuralSummary`. -/
def StructuralSummary.LaunchFits {𝕜 : Type} (E : StructuralSummary) (block : Dim3) (L : Launch 𝕜) : Prop :=
  L.ntid = some block ∧ block.size = E.ntid ∧ L.nctaid.x < 2 ^ 31 ∧ L.nctaid.y < 2 ^ 16 ∧ L.nctaid.z < 2 ^ 16 ∧
  ∀ p ∈ E.params,
    (ParamFits L p.1 p.2 ∧ 0 ≤ paramInt L p.1 p.2 ∧ paramInt L p.1 p.2 < 2 ^ p.2.bits) ∨
    (E.isIntParam p.1 p.2 = false ∧ ∃ fmt x, MemRead.load L.param p.1 p.2 = some (.num fmt x))

theorem StructuralSummary.LaunchFits.param_int_of_true {𝕜 : Type} {E : StructuralSummary} {L : Launch 𝕜}
    {off : Nat} {w : Width}
    (h : (ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits) ∨
      (E.isIntParam off w = false ∧ ∃ fmt x, MemRead.load L.param off w = some (.num fmt x)))
    (ht : E.isIntParam off w = true) :
    ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits :=
  h.resolve_right fun h' => by rw [ht] at h'; exact Bool.noConfusion h'.1

theorem StructuralSummary.LaunchFits.param_drop_isInt {𝕜 : Type} {E : StructuralSummary} {L : Launch 𝕜}
    {off : Nat} {w : Width}
    (h : (ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits) ∨
      (E.isIntParam off w = false ∧ ∃ fmt x, MemRead.load L.param off w = some (.num fmt x))) :
    (ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits) ∨
      ∃ fmt x, MemRead.load L.param off w = some (.num fmt x) :=
  h.imp_right (·.2)

/-- Pure concrete launch contract for CUDA kernels (where C++ parameter structs such as
`Flash_fwd_params` / `Flash_bwd_params` sit inside `.param` buffers at field offsets bound in
`S.binding`, stated with zero reference to `SymTerm` or `StructuralSummary`). -/
def CudaLaunchFits {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (S : MemSpec 𝕜) (L : Launch 𝕜) : Prop :=
  L.ntid = some S.block ∧ L.nctaid.x < 2 ^ 31 ∧ L.nctaid.y < 2 ^ 16 ∧ L.nctaid.z < 2 ^ 16 ∧
  ∀ (srcName ptxName : String) (fieldOff : Nat) (ty : SrcType),
    S.binding srcName = some (.param ptxName fieldOff ty) →
    ∀ fp ∈ S.params, fp.name = ptxName →
      match ty with
      | .float fmt =>
        ∀ w : Width, fmt.regWidth? = some w →
          ∃ x, MemRead.load L.param (fp.offset + fieldOff) w = some (.num fmt x)
      | _ =>
        ∀ w : Width, ty.ptxWidth = some w →
          ∃ z, MemRead.cellAt? L.param (fp.offset + fieldOff) w = some (.int z) ∧
            0 ≤ z ∧ z < 2 ^ w.bits

private theorem paramFits_of_cellAt? {𝕜 : Type} {L : Launch 𝕜} {off : Nat} {w : Width} {z : ℤ}
    (hc : MemRead.cellAt? L.param off w = some (.int z)) (h0 : 0 ≤ z) (h1 : z < 2 ^ w.bits) :
    ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have hload : MemRead.load L.param off w = some (.int z) := by
    unfold MemRead.load; rw [hc]; rfl
  have hint : MemRead.intAt? L.param off w = some z := by
    simp [MemRead.intAt?, hload]
  have hp : paramInt L off w = z := by
    simp [paramInt, Mem.intAt?, hint]
  exact ⟨by simp [ParamFits, hint], by rw [hp]; exact h0, by rw [hp]; exact h1⟩

private theorem paramFits_subword_of_cellAt? {𝕜 : Type} {L : Launch 𝕜} {off : Nat} {w c : Width}
    {d : Nat} {z : ℤ}
    (hd : (d, c) ∈ w.wider) (hc : MemRead.cellAt? L.param off c = some (.int z))
    (ha : off % c.bytes = 0) :
    ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have hload := MemRead.load_int_slice_zero hd hc ha
  have hint : MemRead.intAt? L.param off w = some (z % (2 ^ w.bits : ℤ)) := by
    simp [MemRead.intAt?, hload]
  have hp : paramInt L off w = z % (2 ^ w.bits : ℤ) := by
    simp [paramInt, Mem.intAt?, hint]
  have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
  exact ⟨by simp [ParamFits, hint], by rw [hp]; exact Int.emod_nonneg z (ne_of_gt hpos),
    by rw [hp]; exact Int.emod_lt_of_pos z hpos⟩

theorem StructuralSummary.launchFits_of_cuda {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {S : MemSpec 𝕜} {E : StructuralSummary} {L : Launch 𝕜}
    (hntid : S.block.size = E.ntid)
    (hparams : ∀ p ∈ E.params,
      ∃ (srcName ptxName : String) (fieldOff : Nat) (ty : SrcType) (fp : Param),
        S.binding srcName = some (.param ptxName fieldOff ty) ∧
        fp ∈ S.params ∧ fp.name = ptxName ∧ fp.offset + fieldOff = p.1 ∧
        ty.ptxWidth = some p.2 ∧
        (∀ fmt, ty = .float fmt → E.isIntParam p.1 p.2 = false))
    (hL : CudaLaunchFits S L) :
    E.LaunchFits S.block L := by
  obtain ⟨hnt, hcx, hcy, hcz, hps⟩ := hL
  refine ⟨hnt, hntid, hcx, hcy, hcz, ?_⟩
  intro p hp
  obtain ⟨srcName, ptxName, fieldOff, ty, fp, hbind, hfp_mem, hfp_nm, hoff, hpw, hno_int⟩ := hparams p hp
  have hfield := hps srcName ptxName fieldOff ty hbind fp hfp_mem hfp_nm
  cases ty with
  | float fmt =>
    dsimp only [SrcType.ptxWidth] at hpw
    obtain ⟨x, hload⟩ := hfield p.2 hpw
    rw [hoff] at hload
    exact Or.inr ⟨hno_int fmt rfl, fmt, x, hload⟩
  | int _ _ | bool | pointer _ =>
    obtain ⟨z, hc, h0, h1⟩ := hfield p.2 hpw
    rw [hoff] at hc
    exact Or.inl (paramFits_of_cellAt? hc h0 h1)

theorem StructuralSummary.launchFits_of_cuda_subword {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {S : MemSpec 𝕜} {E : StructuralSummary} {L : Launch 𝕜}
    (hntid : S.block.size = E.ntid)
    (hparams : ∀ p ∈ E.params,
      ∃ (srcName ptxName : String) (fieldOff : Nat) (ty : SrcType) (fp : Param),
        S.binding srcName = some (.param ptxName fieldOff ty) ∧
        fp ∈ S.params ∧ fp.name = ptxName ∧ fp.offset + fieldOff = p.1 ∧
        (ty.ptxWidth = some p.2 ∨
          ∃ d c, (d, c) ∈ p.2.wider ∧ ty.ptxWidth = some c ∧ p.1 % c.bytes = 0 ∧
            ∀ fmt, ty ≠ .float fmt) ∧
        (∀ fmt, ty = .float fmt → E.isIntParam p.1 p.2 = false))
    (hL : CudaLaunchFits S L) :
    E.LaunchFits S.block L := by
  obtain ⟨hnt, hcx, hcy, hcz, hps⟩ := hL
  refine ⟨hnt, hntid, hcx, hcy, hcz, ?_⟩
  intro p hp
  obtain ⟨srcName, ptxName, fieldOff, ty, fp, hbind, hfp_mem, hfp_nm, hoff, hpw, hno_int⟩ := hparams p hp
  have hfield := hps srcName ptxName fieldOff ty hbind fp hfp_mem hfp_nm
  rcases hpw with hpw | ⟨d, c, hd, hpw, hal, hnf⟩
  · cases ty with
    | float fmt =>
      dsimp only [SrcType.ptxWidth] at hpw
      obtain ⟨x, hload⟩ := hfield p.2 hpw
      rw [hoff] at hload
      exact Or.inr ⟨hno_int fmt rfl, fmt, x, hload⟩
    | int _ _ | bool | pointer _ =>
      obtain ⟨z, hc, h0, h1⟩ := hfield p.2 hpw
      rw [hoff] at hc
      exact Or.inl (paramFits_of_cellAt? hc h0 h1)
  · cases ty with
    | float fmt => exact absurd rfl (hnf fmt)
    | int _ _ | bool | pointer _ =>
      obtain ⟨z, hc, _, _⟩ := hfield c hpw
      rw [hoff] at hc
      exact Or.inl (paramFits_subword_of_cellAt? hd hc hal)

theorem StructuralSummary.LaunchFits.intParam_facts {𝕜 : Type} {E : StructuralSummary} {block : Dim3} {L : Launch 𝕜}
    {off : Nat} {w : Width}
    (hL : E.LaunchFits block L) (hmem : (off, w) ∈ E.params) (hint : E.isIntParam off w = true) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
      MemRead.intAt? L.param off w = some (paramInt L off w) ∧
      0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  obtain ⟨hpf, h0, hlt⟩ := StructuralSummary.LaunchFits.param_int_of_true (hL.2.2.2.2.2 (off, w) hmem) hint
  exact ⟨load_param_of_fits hpf, intAt?_param hpf, h0, hlt⟩

/-- Bridge from pure concrete `ConcreteLaunchFits S L` (zero `SymTerm`) to `E.LaunchFits S.block L`. -/
theorem StructuralSummary.launchFits_of_concrete {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {S : MemSpec 𝕜} {E : StructuralSummary} {L : Launch 𝕜}
    (hntid : S.block.size = E.ntid)
    (hparams : ∀ p ∈ E.params,
      ∃ fp ∈ S.params, fp.offset = p.1 ∧ p.2.bytes = fp.size ∧
        (E.isIntParam p.1 p.2 = true →
          ∀ srcName fmt, S.binding srcName ≠ some (.param fp.name 0 (.float fmt))))
    (hL : ConcreteLaunchFits S L) :
    E.LaunchFits S.block L := by
  obtain ⟨hnt, hcx, hcy, hcz, hps⟩ := hL
  refine ⟨hnt, hntid, hcx, hcy, hcz, ?_⟩
  intro p hp
  obtain ⟨fp, hfp_mem, hfp_off, hfp_bytes, hno_flt⟩ := hparams p hp
  rcases hps fp hfp_mem p.2 hfp_bytes with hint | ⟨srcName, fmt, hbind, x, hload⟩
  · rw [hfp_off] at hint; exact Or.inl hint
  · by_cases hi : E.isIntParam p.1 p.2 = true
    · exact absurd hbind (hno_flt hi srcName fmt)
    · have hfalse : E.isIntParam p.1 p.2 = false := Bool.eq_false_iff.mpr hi
      rw [hfp_off] at hload
      exact Or.inr ⟨hfalse, fmt, x, hload⟩

/-! ## 3. Declarative Structural & Assert-Cut Proof Obligations -/

section StructuralGoals
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Derived `(CTA, thread, iter)` writer witness of `w` for output element `idx` under `cuts`. -/
def WriteEventSummary.writerAt (w : WriteEventSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (cuts : CutVal) (idx : List ℤ) : Option (Dim3 × Nat × Nat) := do
  let env := withCutVal cuts (atIndices (launchEnv L) idx)
  let c (v : Var) : Option ℕ := match w.writerCta.lookup v with
    | some x => (evalInt env M₀ x).map Int.toNat
    | none => some 0
  let iter ← match w.loop with
    | none => some 0
    | some l =>
      match w.writerInst.lookup (.iter l.depth) with
      | some x => (evalInt env M₀ x).map Int.toNat
      | none => some 0
  pure (⟨← c (.sreg .ctaidX), ← c (.sreg .ctaidY), ← c (.sreg .ctaidZ)⟩,
    (← evalInt env M₀ w.writerThread).toNat, iter)

/-- Thread variable environment extended with `cuts`. -/
abbrev cutThreadEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat) : Var → Option (Val 𝕜) :=
  withCutVal cuts (threadEnv L cid t)

/-- Thread + loop-iteration variable environment extended with `cuts`. -/
abbrev cutIterEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (iter : Nat) : Var → Option (Val 𝕜) :=
  LoopSummary.envAt l? (cutThreadEnv cuts L cid t) iter

theorem cutThreadEnv_tid (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat) :
    cutThreadEnv cuts L cid t .tid = some (.int t) := rfl

theorem cutIterEnv_tid (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (iter : Nat) :
    cutIterEnv cuts L cid t l? iter .tid = some (.int t) := by
  cases l? <;> rfl

/-- One-line reflective evaluator for any `tid`-only `SymTerm` over `t ∈ [0, ntid)` (`by decide`, zero `native_decide`). -/
theorem evalVal_tid_of_check {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {ntid t : Nat} {x : SymTerm} {f : Nat → ℤ}
    (htid : env .tid = some (.int t)) (ht : t < ntid)
    (honly : isTidOnlyIntTerm x = true)
    (hcheck : (List.range ntid).all (fun tid => evalTidOnly tid x == some (f tid)) = true) :
    x.evalVal env M₀ = some (.int (f t)) := by
  rw [evalVal_of_isTidOnly htid honly]
  have hmem : t ∈ List.range ntid := List.mem_range.mpr ht
  have hall := List.all_eq_true.mp hcheck t hmem
  rw [beq_iff_eq] at hall
  simp [hall]

theorem evalInt_tid_of_check {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {ntid t : Nat} {x : SymTerm} {f : Nat → ℤ}
    (htid : env .tid = some (.int t)) (ht : t < ntid)
    (honly : isTidOnlyIntTerm x = true)
    (hcheck : (List.range ntid).all (fun tid => evalTidOnly tid x == some (f tid)) = true) :
    evalInt env M₀ x = some (f t) := by
  rw [evalInt, evalVal_tid_of_check htid ht honly hcheck]

omit [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
private theorem read_eq_of_load {μ₁ μ₂ : Type} [MemRead μ₁ 𝕜] [MemRead μ₂ 𝕜]
    (M₁ : μ₁) (M₀ : μ₂) (p : ℤ) (target : SrcType)
    (h : ∀ w, target.ptxWidth = some w → 0 ≤ p → MemRead.load M₁ p.toNat w = MemRead.load M₀ p.toNat w) :
    Spec.Lowering.read (𝕜 := 𝕜) M₁ p target = Spec.Lowering.read (𝕜 := 𝕜) M₀ p target := by
  unfold Spec.Lowering.read
  split_ifs with hp
  · rfl
  · cases hw : target.ptxWidth with
    | none => rfl
    | some w =>
      change (MemRead.load M₁ p.toNat w).bind target.decode = (MemRead.load M₀ p.toNat w).bind target.decode
      rw [h w hw (by omega)]

omit [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
private theorem deref_eq_of_load {μ₁ μ₂ : Type} [MemRead μ₁ 𝕜] [MemRead μ₂ 𝕜]
    (M₁ : μ₁) (M₀ : μ₂) (at_ : Option (SrcValue 𝕜))
    (h : ∀ (c : ℤ × Width),
      c ∈ (match at_ with | some (.pointer p target) => (target.ptxWidth.map (p, ·)).toList | _ => ([] : List (ℤ × Width))) →
      0 ≤ c.1 → MemRead.load M₁ c.1.toNat c.2 = MemRead.load M₀ c.1.toNat c.2) :
    Spec.Lowering.deref M₁ at_ = Spec.Lowering.deref M₀ at_ := by
  cases at_ with
  | none => rfl
  | some v =>
    cases v with
    | pointer p target =>
      exact read_eq_of_load M₁ M₀ p target fun w hw hp => h (p, w) (by simp [hw]) hp
    | _ => rfl

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
private theorem ite_cellsRead_aux {α : Type} (P : α → Prop)
    (vc? : Option (SrcValue 𝕜)) (ea₁ ea₀ eb₁ eb₀ : Option (SrcValue 𝕜)) (ca cb : List α)
    (iha : (∀ x ∈ ca, P x) → ea₁ = ea₀)
    (ihb : (∀ x ∈ cb, P x) → eb₁ = eb₀) :
    (∀ x ∈ (match vc? with
        | none => cb
        | some (.str name) => if name.isEmpty then cb else ca
        | some vc => match vc.toInt with | some z => if z ≠ 0 then ca else cb | none => []), P x) →
    (match vc? with
      | none => eb₁
      | some (.str name) => if name.isEmpty then eb₁ else ea₁
      | some c => do if (← c.toInt) ≠ 0 then ea₁ else eb₁) =
    (match vc? with
      | none => eb₀
      | some (.str name) => if name.isEmpty then eb₀ else ea₀
      | some c => do if (← c.toInt) ≠ 0 then ea₀ else eb₀) := by
  cases vc? with
  | none => exact ihb
  | some vc =>
    cases vc with
    | str name =>
      cases hn : name.isEmpty
      · simp [hn]; exact iha
      · simp [hn]; exact ihb
    | real _ => intro _; rfl
    | int z | pointer z _ =>
      by_cases hz : z = 0
      · subst hz; simp [SrcValue.toInt]; exact ihb
      · simp [SrcValue.toInt, hz]; exact iha

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
private theorem and_cellsRead_aux {α : Type} (P : α → Prop)
    (va? eb₁ eb₀ : Option (SrcValue 𝕜)) (cb : List α)
    (ihb : (∀ x ∈ cb, P x) → eb₁ = eb₀) :
    (∀ x ∈ (match va?.bind (·.toInt) with | some z => if z = 0 then [] else cb | none => []), P x) →
    (do if (← (← va?).toInt) = 0 then return SrcValue.int (𝕜 := 𝕜) 0
        return .int (if (← (← eb₁).toInt) ≠ 0 then 1 else 0)) =
    (do if (← (← va?).toInt) = 0 then return SrcValue.int (𝕜 := 𝕜) 0
        return .int (if (← (← eb₀).toInt) ≠ 0 then 1 else 0)) := by
  cases va? with
  | none => intro _; rfl
  | some va =>
    cases va with
    | real _ | str _ => intro _; rfl
    | int z | pointer z _ =>
      by_cases hz : z = 0
      · subst hz; intro _; rfl
      · simp [SrcValue.toInt, hz]
        intro hr; rw [ihb hr]

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
private theorem or_cellsRead_aux {α : Type} (P : α → Prop)
    (va? eb₁ eb₀ : Option (SrcValue 𝕜)) (cb : List α)
    (ihb : (∀ x ∈ cb, P x) → eb₁ = eb₀) :
    (∀ x ∈ (match va?.bind (·.toInt) with | some z => if z ≠ 0 then [] else cb | none => []), P x) →
    (do if (← (← va?).toInt) ≠ 0 then return SrcValue.int (𝕜 := 𝕜) 1
        return .int (if (← (← eb₁).toInt) ≠ 0 then 1 else 0)) =
    (do if (← (← va?).toInt) ≠ 0 then return SrcValue.int (𝕜 := 𝕜) 1
        return .int (if (← (← eb₀).toInt) ≠ 0 then 1 else 0)) := by
  cases va? with
  | none => intro _; rfl
  | some va =>
    cases va with
    | real _ | str _ => intro _; rfl
    | int z | pointer z _ =>
      by_cases hz : z = 0
      · subst hz; simp [SrcValue.toInt]
        intro hr; rw [ihb hr]
      · simp [SrcValue.toInt, hz]

omit [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- Source expression evaluation `eval` depends on memory only at `cellsRead`. -/
theorem eval_eq_of_cellsRead {μ₁ μ₂ : Type} [MemRead μ₁ 𝕜] [MemRead μ₂ 𝕜]
    (binding : Binding) (params : List Param) (L : Launch 𝕜) (M₁ : μ₁) (M₀ : μ₂) (e : Layout.Expr) :
    (∀ (c : ℤ × Width), c ∈ cellsRead binding params L M₀ e →
      0 ≤ c.1 → MemRead.load M₁ c.1.toNat c.2 = MemRead.load M₀ c.1.toNat c.2) →
    eval binding params L M₁ e = eval binding params L M₀ e := by
  induction e with
  | var _ => intro _; rfl
  | lit _ => intro _; rfl
  | get a i iha ihi =>
    intro h; rw [cellsRead] at h; rw [eval, eval]
    split_ifs at h ⊢ with hb
    · rfl
    · rw [iha (fun c hc => h c (List.mem_append_left _ (List.mem_append_left _ hc))),
          ihi (fun c hc => h c (List.mem_append_left _ (List.mem_append_right _ hc)))]
      exact deref_eq_of_load M₁ M₀ _ (fun c hc => h c (List.mem_append_right _ hc))
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
  | lt a b iha ihb | le a b iha ihb | eq a b iha ihb | ne a b iha ihb | pow a b iha ihb =>
    intro h; rw [cellsRead] at h
    rw [eval, eval, iha (fun c hc => h c (List.mem_append_left _ hc)), ihb (fun c hc => h c (List.mem_append_right _ hc))]
  | as _ p ihp =>
    intro h; rw [cellsRead] at h; rw [eval, eval, ihp h]
  | not a iha =>
    intro h; rw [cellsRead] at h; rw [eval, eval, iha h]
  | ite c a b ihc iha ihb =>
    intro h; rw [cellsRead] at h
    rw [eval, eval, ihc (fun x hx => h x (List.mem_append_left _ hx))]
    exact ite_cellsRead_aux (fun x => 0 ≤ x.1 → MemRead.load M₁ x.1.toNat x.2 = MemRead.load M₀ x.1.toNat x.2)
      (eval binding params L M₀ c) _ _ _ _ _ _ iha ihb (fun x hx => h x (List.mem_append_right _ hx))
  | and a b iha ihb =>
    intro h; rw [cellsRead] at h
    rw [eval, eval, iha (fun x hx => h x (List.mem_append_left _ hx))]
    exact and_cellsRead_aux (fun x => 0 ≤ x.1 → MemRead.load M₁ x.1.toNat x.2 = MemRead.load M₀ x.1.toNat x.2)
      (eval binding params L M₀ a) _ _ _ ihb (fun x hx => h x (List.mem_append_right _ hx))
  | or a b iha ihb =>
    intro h; rw [cellsRead] at h
    rw [eval, eval, iha (fun x hx => h x (List.mem_append_left _ hx))]
    exact or_cellsRead_aux (fun x => 0 ≤ x.1 → MemRead.load M₁ x.1.toNat x.2 = MemRead.load M₀ x.1.toNat x.2)
      (eval binding params L M₀ a) _ _ _ ihb (fun x hx => h x (List.mem_append_right _ hx))

/-- Write `w` runs at `(cid, t, iter)` under `cuts` and overlaps byte range `[a, a + n)`. -/
def WriteEventSummary.Overlaps (w : WriteEventSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (ntid : Nat) (cuts : CutVal) (cid : Dim3) (t iter : Nat) (a n : Nat) : Prop :=
  InGrid L ntid cid t ∧
  LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
  HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
  ∃ start : ℤ, evalInt (cutIterEnv cuts L cid t w.loop iter) M₀ w.addr = some start ∧
    start.toNat < a + n ∧ a < start.toNat + w.bytes

/-- Whether `call` is an opaque value-cut call (`Fn2.cutValue`). -/
def isValueCutCall : SymTerm → Bool
  | .app2 (.cutValue ..) _ _ => true
  | _ => false

namespace StructuralSummary
variable (S : MemSpec 𝕜) (E : StructuralSummary)

/-- Cut valuation `cuts` satisfies all asserted cut facts in `E.cutFacts` across the launch's grid. -/
def CutValSatisfies (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) : Prop :=
  ∀ f ∈ E.cutFacts, ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
    HoldsIn (cutThreadEnv cuts L cid t) M₀ f

theorem cutValSatisfies_of_nil {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} (h : E.cutFacts = []) :
    E.CutValSatisfies L M₀ cuts := by
  intro f hf; rw [h] at hf; cases hf

/-- Memory `M₁` preserves every cell `(a, wc)` of `M₀` that no running write in `E.writes` overlaps. -/
def PreservesUnwritten (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (cuts : CutVal) : Prop :=
  ∀ (a : Nat) (wc : Width),
    (∀ w ∈ E.writes, ∀ cid t iter, ¬ w.Overlaps L M₀ E.ntid cuts cid t iter a wc.bytes) →
    MemRead.load M₁ a wc = MemRead.load M₀ a wc

/-- Concrete assert-cut obligation on a single `CutLineSummary`: whenever `cl.runs` holds in
`(cid, t)`, every raw PTX value `raw ∈ cl.rawVals` of a value-cut call evaluates to a `cl.width`-bit
unsigned integer and every claim `h ∈ cl.rawHolds` holds. -/
def CutLineHoldsAt (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) (cl : CutLineSummary) : Prop :=
  ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
    HoldsIn (cutThreadEnv cuts L cid t) M₀ cl.runs →
    (isValueCutCall cl.call = true →
      ∀ raw ∈ cl.rawVals, ∃ z, evalInt (cutThreadEnv cuts L cid t) M₀ raw = some z ∧ 0 ≤ z ∧ z < 2 ^ cl.width.bits) ∧
    (∀ h ∈ cl.rawHolds, HoldsIn (cutThreadEnv cuts L cid t) M₀ h)

/-- All CUDA/Lean assert cuts in `E.cutLines` hold under `LaunchFits`, `MemIntFits`, `Specialized`, and `pre`. -/
def CutsHold : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ cl ∈ E.cutLines, E.CutLineHoldsAt L M₀ cuts cl

/-- Write `w` lands on its run of output elements (or disjoint padding buffer cells) at every
grid thread and loop iteration where it executes. -/
def WriteEventLands (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz)
    (cuts : CutVal) (w : WriteEventSummary) : Prop :=
  ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
    LoopSummary.TripsCounted w.loop (cutThreadEnv cuts L cid t) M₀ ∧
    ∀ iter, LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
      ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.outputs[w.elem.view]? = some view ∧
        ∃ f_layout, view.f_layout = some f_layout ∧
        ∃ idx, w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx ∧
        ∃ start, evalInt (cutIterEnv cuts L cid t w.loop iter) M₀ w.addr = some start ∧ 0 < w.span ∧
          (widthOfBytes w.bytes).isSome ∧
          ((∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
            ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
              target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
              (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) ∨
          (view.hasBuffer S.binding S.params L ∧ ∀ k < w.span, ¬ view.shape.InShape (bumpLast idx k) ∧
            ∃ p w_t, view.BufferCell S.params S.binding L p w_t ∧ w.span * w_t.bytes = w.bytes ∧
              start = (p - k * w_t.bytes) % 2 ^ 64 ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
              ∀ (k' : ℕ) (o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))), layout.outputs[k']? = some o →
                ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt S.params S.binding L M₀ e q wo →
                  p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p))

def WritesLandAt (w : WriteEventSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.WriteEventLands S L M₀ sz s i cuts w

def WritesLand : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ w ∈ E.writes, E.WriteEventLands S L M₀ sz s i cuts w

theorem writesLand_of_at (h : ∀ w ∈ E.writes, E.WritesLandAt S w) : E.WritesLand S :=
  fun L M₀ sz s i cuts hL hM hS hpre hcuts w hw => h w hw L M₀ sz s i cuts hL hM hS hpre hcuts

/-- Global read `r` lands on its lifted run of input view elements (or buffer padding cells) at every
grid thread and loop iteration where it executes. Matches `PropGoals.ReadEventLands`. -/
def ReadEventLands (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz)
    (cuts : CutVal) (r : ReadEventSummary) : Prop :=
  match r.lift with
  | .memory => True
  | .unlifted _ => False
  | .elems elem span =>
    ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
      LoopSummary.TripsCounted r.loop (cutThreadEnv cuts L cid t) M₀ ∧
      ∀ iter, LoopSummary.InIteration r.loop (cutThreadEnv cuts L cid t) M₀ iter →
        HoldsIn (cutIterEnv cuts L cid t r.loop iter) M₀ r.guard →
        ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.inputs[elem.view]? = some view ∧
          ∃ f_layout, view.f_layout = some f_layout ∧
          ∃ idx, elem.indicesAt (cutIterEnv cuts L cid t r.loop iter) M₀ = some idx ∧
          ∃ start, evalInt (cutIterEnv cuts L cid t r.loop iter) M₀ r.addr = some start ∧ 0 < span ∧
            ∀ j < span, ((view.hasBuffer S.binding S.params L ∧
                ∃ p w_t, view.BufferCell S.params S.binding L p w_t ∧ span * w_t.bytes = r.bytes ∧
                  start = (p - j * w_t.bytes) % 2 ^ 64) ∨
              view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
              ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
                target.ptxWidth = some w_t ∧ span * w_t.bytes = r.bytes ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
                (span = 1 ∨ (p - j * w_t.bytes) % r.bytes = 0 ∧ (∃ f, target = .float f) ∧
                  ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x))

def ReadEventsLandAt (r : ReadEventSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.ReadEventLands S L M₀ sz s i cuts r

def ReadEventsLand : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ r ∈ E.reads, E.ReadEventLands S L M₀ sz s i cuts r

theorem readEventsLand_of_at (h : ∀ r ∈ E.reads, E.ReadEventsLandAt S r) : E.ReadEventsLand S :=
  fun L M₀ sz s i cuts hL hM hS hpre hcuts r hr => h r hr L M₀ sz s i cuts hL hM hS hpre hcuts

def WritesPlaced (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal) : Prop :=
  ViewsInMemory (S.spec sz) S.params S.binding L M₀ ∧
    OutputsApart (S.spec sz) S.params S.binding S.stateViews L M₀ ∧
    OutputBuffersPlaced (S.spec sz) S.params S.binding S.stateViews L M₀ ∧
    ∀ w ∈ E.writes, E.WriteEventLands S L M₀ sz s i cuts w

/-- Output places depend only on launch parameters and preserved index-table memory (`cellsRead`
untouched by `E.writes`), never on cells written by the kernel. -/
def OutputPlaces : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.WritesPlaced S L M₀ sz s i cuts →
    CellsReadInMemory (S.spec sz) S.params S.binding L M₀ →
    E.PreservesUnwritten L M₀ M₁ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
          eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx])

/-- Every element of output view `k` (when written by non-atomic stores) has a grid writer witness
`(cid, t, iter)` landing on it. -/
def ElementsWrittenOn (k : Nat) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
      ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter,
        w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L E.ntid cid t ∧
        LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
        HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
        runPos idx.toInts w.span < w.span ∧
        (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
          (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

/-- Whether output view `k` is a pure atomic-add accumulation view (whose unwritten elements retain
their initial memory value, verified under `FinalValues`, matching `StmtQueries.elementsWrittenQuery`). -/
def isAtomicAccumView (k : Nat) : Bool :=
  let ws := E.writes.filter (·.elem.view == k)
  !ws.isEmpty && ws.all (·.atomic)

def ElementsWritten : Prop :=
  ∀ k : Nat, E.isAtomicAccumView k = false → E.ElementsWrittenOn S k

/-! ## 4. Loop-Aware `OneWriter`, `OutputPlaces`, & General Aligned-Run Reduction -/

def RunsOverPadding (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (cuts : CutVal)
    (w : WriteEventSummary) (cid : Dim3) (t iter : Nat) : Prop :=
  ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
    ∀ idx, w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx →
      ∀ k < w.span, ¬ o.shape.InShape (bumpLast idx k)

def OneWriterWith (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz)
    (cuts : CutVal) (w₁ : WriteEventSummary) : Prop :=
  ∀ w₂ ∈ E.writes, ∀ (cid cid' : Dim3) (t t' iter₁ iter₂ : Nat) (a₁ a₂ : ℤ),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    LoopSummary.InIteration w₁.loop (cutThreadEnv cuts L cid t) M₀ iter₁ →
    LoopSummary.InIteration w₂.loop (cutThreadEnv cuts L cid' t') M₀ iter₂ →
    HoldsIn (cutIterEnv cuts L cid t w₁.loop iter₁) M₀ w₁.guard →
    HoldsIn (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ w₂.guard →
    evalInt (cutIterEnv cuts L cid t w₁.loop iter₁) M₀ w₁.addr = some a₁ →
    evalInt (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ w₂.addr = some a₂ →
    a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes) →
    a₂.toNat = a₁.toNat ∧ w₂.bytes = w₁.bytes ∧
      ((w₂.span = w₁.span ∧ w₂.elem.view = w₁.elem.view ∧
        w₂.elem.indicesAt (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ =
          w₁.elem.indicesAt (cutIterEnv cuts L cid t w₁.loop iter₁) M₀) ∨
       (RunsOverPadding S L M₀ sz cuts w₁ cid t iter₁ ∧ RunsOverPadding S L M₀ sz cuts w₂ cid' t' iter₂))

def OneWriter : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.WritesPlaced S L M₀ sz s i cuts → ∀ w₁ ∈ E.writes, E.OneWriterWith S L M₀ sz s i cuts w₁

def OneWriterElems (w₁ w₂ : WriteEventSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w₁.elem.view]? = some o →
    w₂.elem.view = w₁.elem.view →
    ∀ (cid cid' : Dim3) (t t' iter₁ iter₂ : Nat),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    LoopSummary.InIteration w₁.loop (cutThreadEnv cuts L cid t) M₀ iter₁ →
    LoopSummary.InIteration w₂.loop (cutThreadEnv cuts L cid' t') M₀ iter₂ →
    HoldsIn (cutIterEnv cuts L cid t w₁.loop iter₁) M₀ w₁.guard →
    HoldsIn (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ w₂.guard →
    ∀ idx₁, w₁.elem.indicesAt (cutIterEnv cuts L cid t w₁.loop iter₁) M₀ = some idx₁ →
      (∀ k < w₁.span, o.shape.InShape (bumpLast idx₁ k)) →
    ∀ idx₂, w₂.elem.indicesAt (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ = some idx₂ →
      (∀ k < w₂.span, o.shape.InShape (bumpLast idx₂ k)) →
    ∀ k₁ < w₁.span, ∀ k₂ < w₂.span, bumpLast idx₁ k₁ = bumpLast idx₂ k₂ →
    idx₂ = idx₁ ∧ w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes

def OneWriterPadding (w₁ w₂ : WriteEventSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.WritesPlaced S L M₀ sz s i cuts → ∀ layout, (S.spec sz).Layout = some layout →
    ∀ o₁, layout.outputs[w₁.elem.view]? = some o₁ → ∀ o₂, layout.outputs[w₂.elem.view]? = some o₂ →
    ∀ (cid cid' : Dim3) (t t' iter₁ iter₂ : Nat) (a₁ a₂ : ℤ),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    LoopSummary.InIteration w₁.loop (cutThreadEnv cuts L cid t) M₀ iter₁ →
    LoopSummary.InIteration w₂.loop (cutThreadEnv cuts L cid' t') M₀ iter₂ →
    HoldsIn (cutIterEnv cuts L cid t w₁.loop iter₁) M₀ w₁.guard →
    HoldsIn (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ w₂.guard →
    evalInt (cutIterEnv cuts L cid t w₁.loop iter₁) M₀ w₁.addr = some a₁ →
    evalInt (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ w₂.addr = some a₂ →
    ∀ idx₁, w₁.elem.indicesAt (cutIterEnv cuts L cid t w₁.loop iter₁) M₀ = some idx₁ →
      (∀ k < w₁.span, ¬ o₁.shape.InShape (bumpLast idx₁ k)) →
    ∀ idx₂, w₂.elem.indicesAt (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ = some idx₂ →
      (∀ k < w₂.span, ¬ o₂.shape.InShape (bumpLast idx₂ k)) →
    a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes) →
    a₂.toNat = a₁.toNat ∧ w₂.bytes = w₁.bytes

private theorem run_addr_rangeL {span bytes : ℕ} {a : ℤ} {cell : ℕ → ℤ → Width → Prop}
    (hrun : ∀ j < span, ∃ p wt, cell j p wt ∧ span * wt.bytes = bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧
      0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64) (hspan : 0 < span) : 0 ≤ a ∧ a < 2 ^ 64 ∧ 0 < bytes := by
  obtain ⟨p, wt, -, hw, ha, -, -⟩ := hrun 0 hspan
  simp only [Nat.cast_zero, zero_mul, sub_zero] at ha
  exact ⟨by omega, by omega, hw ▸ Nat.mul_pos hspan (Width.bytes_pos wt)⟩

private theorem elem_of_byteL {span bytes : ℕ} {a m : ℤ} {cell : ℕ → ℤ → Width → Prop}
    (hrun : ∀ j < span, ∃ p wt, cell j p wt ∧ span * wt.bytes = bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧
      0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64) (hspan : 0 < span) (ham : a ≤ m) (hm : m < a + bytes)
    (hm64 : m < 2 ^ 64) : ∃ j < span, ∃ p wt, cell j p wt ∧ p ≤ m ∧ m < p + wt.bytes := by
  obtain ⟨-, W, -, hW, -, -, -⟩ := hrun 0 hspan
  have hWpos := Width.bytes_pos W
  obtain ⟨j, hj, hjlo, hjhi⟩ : ∃ j < span, (j : ℤ) * W.bytes ≤ m - a ∧ m - a < (j : ℤ) * W.bytes + W.bytes := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = m - a := ⟨(m - a).toNat, by omega⟩
    have h₃ : d / W.bytes < span := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hW]; omega)
    have h₄ := Nat.div_mul_le_self d W.bytes
    have h₅ := Nat.lt_div_mul_add (a := d) hWpos
    generalize d / W.bytes = j at h₃ h₄ h₅
    exact ⟨j, h₃, by omega, by omega⟩
  obtain ⟨p, wt, hcell, hwt, ha, hp0, hp1⟩ := hrun j hj
  have hwW : wt.bytes = W.bytes := Nat.eq_of_mul_eq_mul_left hspan (hwt.trans hW.symm)
  refine ⟨j, hj, p, wt, hcell, ?_⟩
  rw [hwW] at ha hp1 ⊢
  generalize (j : ℤ) * W.bytes = Q at ha hjlo hjhi
  omega

private theorem run_cellsL {L : Launch 𝕜} {M₀ : Mem 𝕜} {T : Type} {v : TensorLayout T}
    {fv : v.shape.Tensor Layout.Expr} (hfv : v.f_layout = some fv) (hin : v.InMemory S.params S.binding L M₀)
    {idx : List ℤ} {span bytes : ℕ} {a : ℤ} {R : v.shape.Index → ℕ → ℤ → SrcType → Width → Prop}
    (hrun : ∀ j < span, v.shape.InShape (bumpLast idx j) ∧ ∀ e : v.shape.Index, e.toInts = bumpLast idx j →
      ∃ p target w_t, eval S.binding S.params L M₀ (v.var[e] + fv[e]) = some (.pointer p target) ∧
        target.ptxWidth = some w_t ∧ span * w_t.bytes = bytes ∧ a = (p - j * w_t.bytes) % 2 ^ 64 ∧
        R e j p target w_t) :
    ∀ j < span, ∃ p wt, (∃ e : v.shape.Index, e.toInts = bumpLast idx j ∧ v.CellAt S.params S.binding L M₀ e p wt) ∧
      span * wt.bytes = bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
  intro j hj
  obtain ⟨e, he⟩ := (hrun j hj).1.exists_toInts
  obtain ⟨p, target, wt, hev, ht, hw, ha, -⟩ := (hrun j hj).2 e he
  obtain ⟨h0, h1⟩ := hin fv hfv e p target wt hev ht
  exact ⟨p, wt, ⟨e, he, fv, hfv, target, hev, ht⟩, hw, ha, h0, h1⟩

private theorem pad_cellsL {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {layout} (hl : (S.spec sz).Layout = some layout)
    (hobuf : OutputBuffersPlaced (S.spec sz) S.params S.binding S.stateViews L M₀) {k₀ : ℕ}
    {o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))} (ho : layout.outputs[k₀]? = some o)
    {idx : List ℤ} {span bytes : ℕ} {a : ℤ}
    (hpad : ∀ k < span, ¬ o.shape.InShape (bumpLast idx k) ∧ ∃ p w_t, o.BufferCell S.params S.binding L p w_t ∧
      span * w_t.bytes = bytes ∧ a = (p - k * w_t.bytes) % 2 ^ 64 ∧ (span = 1 ∨ (p - k * w_t.bytes) % bytes = 0) ∧
      ∀ (k' : ℕ) (o' : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))), layout.outputs[k']? = some o' →
        ∀ (e : o'.shape.Index) (q : ℤ) (wo : Width), o'.CellAt S.params S.binding L M₀ e q wo →
          p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p) :
    ∀ j < span, ∃ p wt, (o.BufferCell S.params S.binding L p wt ∧
      ∀ (k' : ℕ) (o' : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))), layout.outputs[k']? = some o' →
        ∀ (e : o'.shape.Index) (q : ℤ) (wo : Width), o'.CellAt S.params S.binding L M₀ e q wo →
          p + wt.bytes ≤ q ∨ q + wo.bytes ≤ p) ∧
      span * wt.bytes = bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
  intro j hj
  obtain ⟨-, p, wt, hcell, hw, ha, -, hfar⟩ := hpad j hj
  obtain ⟨h0, h1⟩ := ((hobuf layout hl k₀ o ho).1 p wt hcell).1
  exact ⟨p, wt, ⟨hcell, hfar⟩, hw, ha, h0, h1⟩

private theorem writes_share_elementL {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {s : S.State sz} {i : S.In sz}
    {cuts : CutVal} {w₁ w₂ : WriteEventSummary}
    (hw₁ : E.WriteEventLands S L M₀ sz s i cuts w₁) (hw₂ : E.WriteEventLands S L M₀ sz s i cuts w₂)
    (hmem : ViewsInMemory (S.spec sz) S.params S.binding L M₀)
    (hapart : OutputsApart (S.spec sz) S.params S.binding S.stateViews L M₀)
    (hobuf : OutputBuffersPlaced (S.spec sz) S.params S.binding S.stateViews L M₀)
    {cid cid' : Dim3} {t t' iter₁ iter₂ : ℕ} {a₁ a₂ : ℤ}
    (hg : InGrid L E.ntid cid t) (hg' : InGrid L E.ntid cid' t')
    (hit₁ : LoopSummary.InIteration w₁.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter₁)
    (hit₂ : LoopSummary.InIteration w₂.loop (withCutVal cuts (threadEnv L cid' t')) M₀ iter₂)
    (hg₁ : HoldsIn (LoopSummary.envAt w₁.loop (withCutVal cuts (threadEnv L cid t)) iter₁) M₀ w₁.guard)
    (hg₂ : HoldsIn (LoopSummary.envAt w₂.loop (withCutVal cuts (threadEnv L cid' t')) iter₂) M₀ w₂.guard)
    (ha₁ : evalInt (LoopSummary.envAt w₁.loop (withCutVal cuts (threadEnv L cid t)) iter₁) M₀ w₁.addr = some a₁)
    (ha₂ : evalInt (LoopSummary.envAt w₂.loop (withCutVal cuts (threadEnv L cid' t')) iter₂) M₀ w₂.addr = some a₂)
    (hmeet : a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes))
    {layout} (hl : (S.spec sz).Layout = some layout) :
    let env₁ := LoopSummary.envAt w₁.loop (withCutVal cuts (threadEnv L cid t)) iter₁
    let env₂ := LoopSummary.envAt w₂.loop (withCutVal cuts (threadEnv L cid' t')) iter₂
    (∃ o, layout.outputs[w₁.elem.view]? = some o ∧ w₂.elem.view = w₁.elem.view ∧
      ∃ idx₁, w₁.elem.indicesAt env₁ M₀ = some idx₁ ∧ (∀ k < w₁.span, o.shape.InShape (bumpLast idx₁ k)) ∧
      ∃ idx₂, w₂.elem.indicesAt env₂ M₀ = some idx₂ ∧ (∀ k < w₂.span, o.shape.InShape (bumpLast idx₂ k)) ∧
      ∃ k₁ < w₁.span, ∃ k₂ < w₂.span, bumpLast idx₁ k₁ = bumpLast idx₂ k₂) ∨
    (∃ o₁, layout.outputs[w₁.elem.view]? = some o₁ ∧ ∃ o₂, layout.outputs[w₂.elem.view]? = some o₂ ∧
      ∃ idx₁, w₁.elem.indicesAt env₁ M₀ = some idx₁ ∧ (∀ k < w₁.span, ¬ o₁.shape.InShape (bumpLast idx₁ k)) ∧
      ∃ idx₂, w₂.elem.indicesAt env₂ M₀ = some idx₂ ∧ (∀ k < w₂.span, ¬ o₂.shape.InShape (bumpLast idx₂ k))) := by
  obtain ⟨-, hland₁⟩ := hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hw₂ cid' t' hg'
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hidx₁, s₁, hs₁, hspan₁, -, hrun₁⟩ := hland₁ iter₁ hit₁ hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hidx₂, s₂, hs₂, hspan₂, -, hrun₂⟩ := hland₂ iter₂ hit₂ hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁
  rw [ha₂, Option.some.injEq] at hs₂
  subst hs₁ hs₂
  obtain ⟨m, hma, hmb, hm⟩ : ∃ m, a₁ ≤ m ∧ a₂ ≤ m ∧ (m = a₁ ∨ m = a₂) :=
    ⟨max a₁ a₂, le_max_left _ _, le_max_right _ _, max_choice a₁ a₂⟩
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩ <;> rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  · left
    have hc₁ := run_cellsL S hf₁ ((hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)) hrun₁
    have hc₂ := run_cellsL S hf₂ ((hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂)) hrun₂
    obtain ⟨h0₁, h64₁, hpos₁⟩ := run_addr_rangeL hc₁ hspan₁
    obtain ⟨h0₂, h64₂, hpos₂⟩ := run_addr_rangeL hc₂ hspan₂
    obtain ⟨k₁, hk₁, p, wv, ⟨e₁, he₁, hcv⟩, hp⟩ := elem_of_byteL hc₁ hspan₁ hma (by omega) (by omega)
    obtain ⟨k₂, hk₂, q, wo, ⟨e₂, he₂, hco⟩, hq⟩ := elem_of_byteL hc₂ hspan₂ hmb (by omega) (by omega)
    have hone : w₁.elem.view = w₂.elem.view ∧ HEq e₁ e₂ := by
      by_contra hne
      have := (hapart layout hl w₁.elem.view o₁ ho₁ e₁ p wv hcv).2.1 w₂.elem.view o₂ ho₂ e₂ q wo hco
        (fun hk hh => hne ⟨hk, hh⟩)
      omega
    obtain ⟨hview, hheq⟩ := hone
    rw [← hview, ho₁, Option.some.injEq] at ho₂
    subst ho₂
    refine ⟨o₁, ho₁, hview.symm, idx₁, hidx₁, fun k hk => (hrun₁ k hk).1, idx₂, hidx₂, fun k hk => (hrun₂ k hk).1,
      k₁, hk₁, k₂, hk₂, ?_⟩
    rw [← he₁, ← he₂, eq_of_heq hheq]
  · exfalso
    have hc₁ := run_cellsL S hf₁ ((hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)) hrun₁
    have hc₂ := pad_cellsL S hl hobuf ho₂ hpad₂
    obtain ⟨h0₁, h64₁, hpos₁⟩ := run_addr_rangeL hc₁ hspan₁
    obtain ⟨h0₂, h64₂, hpos₂⟩ := run_addr_rangeL hc₂ hspan₂
    obtain ⟨k₁, hk₁, p, wv, ⟨e₁, he₁, hcv⟩, hp⟩ := elem_of_byteL hc₁ hspan₁ hma (by omega) (by omega)
    obtain ⟨k₂, hk₂, q, wo, ⟨-, hfar⟩, hq⟩ := elem_of_byteL hc₂ hspan₂ hmb (by omega) (by omega)
    have := hfar w₁.elem.view o₁ ho₁ e₁ p wv hcv
    omega
  · exfalso
    have hc₁ := pad_cellsL S hl hobuf ho₁ hpad₁
    have hc₂ := run_cellsL S hf₂ ((hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂)) hrun₂
    obtain ⟨h0₁, h64₁, hpos₁⟩ := run_addr_rangeL hc₁ hspan₁
    obtain ⟨h0₂, h64₂, hpos₂⟩ := run_addr_rangeL hc₂ hspan₂
    obtain ⟨k₁, hk₁, p, wv, ⟨-, hfar⟩, hp⟩ := elem_of_byteL hc₁ hspan₁ hma (by omega) (by omega)
    obtain ⟨k₂, hk₂, q, wo, ⟨e₂, he₂, hco⟩, hq⟩ := elem_of_byteL hc₂ hspan₂ hmb (by omega) (by omega)
    have := hfar w₂.elem.view o₂ ho₂ e₂ q wo hco
    omega
  · exact .inr ⟨o₁, ho₁, o₂, ho₂, idx₁, hidx₁, fun k hk => (hpad₁ k hk).1, idx₂, hidx₂, fun k hk => (hpad₂ k hk).1⟩

private theorem oneWriterElems_symmL {w₁ w₂ : WriteEventSummary} (h : E.OneWriterElems S w₂ w₁) :
    E.OneWriterElems S w₁ w₂ := by
  intro L M₀ sz s i cuts hL hM hs hp hcuts layout hl o ho hv cid cid' t t' iter₁ iter₂ hg hg' hit₁ hit₂ hg₁ hg₂
    idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
  obtain ⟨hi, hsp, hb⟩ := h L M₀ sz s i cuts hL hM hs hp hcuts layout hl o (by rw [hv]; exact ho) hv.symm
    cid' cid t' t iter₂ iter₁ hg' hg hit₂ hit₁ hg₂ hg₁ idx₂ hi₂ hsh₂ idx₁ hi₁ hsh₁ k₂ hk₂ k₁ hk₁ he.symm
  exact ⟨hi.symm, hsp.symm, hb.symm⟩

private theorem writes_same_firstL {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {s : S.State sz} {i : S.In sz}
    {cuts : CutVal} {w₁ w₂ : WriteEventSummary}
    (hw₁ : E.WriteEventLands S L M₀ sz s i cuts w₁) (hw₂ : E.WriteEventLands S L M₀ sz s i cuts w₂)
    {cid cid' : Dim3} {t t' iter₁ iter₂ : ℕ} {a₁ a₂ : ℤ}
    (hg : InGrid L E.ntid cid t) (hg' : InGrid L E.ntid cid' t')
    (hit₁ : LoopSummary.InIteration w₁.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter₁)
    (hit₂ : LoopSummary.InIteration w₂.loop (withCutVal cuts (threadEnv L cid' t')) M₀ iter₂)
    (hg₁ : HoldsIn (LoopSummary.envAt w₁.loop (withCutVal cuts (threadEnv L cid t)) iter₁) M₀ w₁.guard)
    (hg₂ : HoldsIn (LoopSummary.envAt w₂.loop (withCutVal cuts (threadEnv L cid' t')) iter₂) M₀ w₂.guard)
    (ha₁ : evalInt (LoopSummary.envAt w₁.loop (withCutVal cuts (threadEnv L cid t)) iter₁) M₀ w₁.addr = some a₁)
    (ha₂ : evalInt (LoopSummary.envAt w₂.loop (withCutVal cuts (threadEnv L cid' t')) iter₂) M₀ w₂.addr = some a₂)
    (hview : w₂.elem.view = w₁.elem.view)
    (hidx : w₂.elem.indicesAt (LoopSummary.envAt w₂.loop (withCutVal cuts (threadEnv L cid' t')) iter₂) M₀ =
      w₁.elem.indicesAt (LoopSummary.envAt w₁.loop (withCutVal cuts (threadEnv L cid t)) iter₁) M₀)
    {layout} (hl : (S.spec sz).Layout = some layout)
    (hsh : ∀ o, layout.outputs[w₁.elem.view]? = some o →
      ∀ idx, w₁.elem.indicesAt (LoopSummary.envAt w₁.loop (withCutVal cuts (threadEnv L cid t)) iter₁) M₀ = some idx →
        o.shape.InShape (bumpLast idx 0)) : a₂ = a₁ := by
  obtain ⟨-, hland₁⟩ := hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hw₂ cid' t' hg'
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hidx₁, s₁, hs₁, hspan₁, -, hrun₁⟩ := hland₁ iter₁ hit₁ hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hidx₂, s₂, hs₂, hspan₂, -, hrun₂⟩ := hland₂ iter₂ hit₂ hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁
  rw [ha₂, Option.some.injEq] at hs₂
  subst hs₁ hs₂
  rw [hview, ho₁, Option.some.injEq] at ho₂
  subst ho₂
  rw [hf₁, Option.some.injEq] at hf₂
  subst hf₂
  rw [hidx, hidx₁, Option.some.injEq] at hidx₂
  subst hidx₂
  have hin := hsh o₁ ho₁ idx₁ hidx₁
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩
  swap; · exact absurd hin (hpad₁ 0 hspan₁).1
  rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  swap; · exact absurd hin (hpad₂ 0 hspan₂).1
  obtain ⟨e, he⟩ := (hrun₁ 0 hspan₁).1.exists_toInts
  obtain ⟨p, target, wt, hev, -, -, hs, -⟩ := (hrun₁ 0 hspan₁).2 e he
  obtain ⟨p', target', wt', hev', -, -, hs', -⟩ := (hrun₂ 0 hspan₂).2 e he
  rw [hev, Option.some.injEq] at hev'
  cases hev'
  rw [hs, hs']
  simp

private theorem runsOverPadding_ofL {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {cuts : CutVal} {layout}
    (hl : (S.spec sz).Layout = some layout)
    {w : WriteEventSummary} {cid : Dim3} {t iter : ℕ}
    {o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))} {idx : List ℤ}
    (ho : layout.outputs[w.elem.view]? = some o)
    (hi : w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx)
    (hp : ∀ k < w.span, ¬ o.shape.InShape (bumpLast idx k)) :
    RunsOverPadding S L M₀ sz cuts w cid t iter := by
  intro layout' hl' o' ho' idx' hi'
  rw [hl, Option.some.injEq] at hl'; subst hl'
  rw [ho, Option.some.injEq] at ho'; subst ho'
  rw [hi, Option.some.injEq] at hi'; subst hi'
  exact hp

theorem oneWriter_of_elems (hlayout : ∀ sz, ∃ layout, (S.spec sz).Layout = some layout)
    (hpair : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.OneWriterElems S E.writes[n₁] E.writes[n₂])
    (hpad : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.OneWriterPadding S E.writes[n₁] E.writes[n₂]) : E.OneWriter S := by
  intro L M₀ sz s i cuts hL hM hs hp hcuts hplaced w₁ hw₁ w₂ hw₂ cid cid' t t' iter₁ iter₂ a₁ a₂
    hg hg' hit₁ hit₂ hg₁ hg₂ ha₁ ha₂ hmeet
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  obtain ⟨layout, hl⟩ := hlayout sz
  rcases writes_share_elementL S E (hwl w₁ hw₁) (hwl w₂ hw₂) hmem hapart hobuf
      hg hg' hit₁ hit₂ hg₁ hg₂ ha₁ ha₂ hmeet hl with
    ⟨o, ho, hview, idx₁, hi₁, hsh₁, idx₂, hi₂, hsh₂, k₁, hk₁, k₂, hk₂, he⟩ |
    ⟨o₁, ho₁, o₂, ho₂, idx₁, hi₁, hpad₁, idx₂, hi₂, hpad₂⟩
  · have hrun : idx₂ = idx₁ ∧ w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes := by
      obtain ⟨n₁, h₁, rfl⟩ := List.getElem_of_mem hw₁
      obtain ⟨n₂, h₂, rfl⟩ := List.getElem_of_mem hw₂
      rcases Nat.le_total n₁ n₂ with hle | hle
      · exact hpair n₁ n₂ h₁ h₂ hle L M₀ sz s i cuts hL hM hs hp hcuts layout hl o ho hview
          cid cid' t t' iter₁ iter₂ hg hg' hit₁ hit₂ hg₁ hg₂ idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
      · exact oneWriterElems_symmL S E (hpair n₂ n₁ h₂ h₁ hle) L M₀ sz s i cuts hL hM hs hp hcuts layout hl o ho hview
          cid cid' t t' iter₁ iter₂ hg hg' hit₁ hit₂ hg₁ hg₂ idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
    obtain ⟨hidx, hsp, hb⟩ := hrun
    have hind : w₂.elem.indicesAt (LoopSummary.envAt w₂.loop (withCutVal cuts (threadEnv L cid' t')) iter₂) M₀ =
        w₁.elem.indicesAt (LoopSummary.envAt w₁.loop (withCutVal cuts (threadEnv L cid t)) iter₁) M₀ := by
      rw [hi₁, hi₂, hidx]
    refine ⟨?_, hb, .inl ⟨hsp, hview, hind⟩⟩
    have hsh : ∀ o', layout.outputs[w₁.elem.view]? = some o' →
        ∀ idx, w₁.elem.indicesAt (LoopSummary.envAt w₁.loop (withCutVal cuts (threadEnv L cid t)) iter₁) M₀ = some idx →
          o'.shape.InShape (bumpLast idx 0) := by
      intro o' ho' idx hidx'
      rw [ho, Option.some.injEq] at ho'; subst ho'
      rw [hi₁, Option.some.injEq] at hidx'; subst hidx'
      exact hsh₁ 0 (by omega)
    rw [writes_same_firstL S E (hwl w₁ hw₁) (hwl w₂ hw₂) hg hg' hit₁ hit₂ hg₁ hg₂ ha₁ ha₂ hview hind hl hsh]
  · have hplaced' : E.WritesPlaced S L M₀ sz s i cuts := ⟨hmem, hapart, hobuf, hwl⟩
    have hrp₁ := runsOverPadding_ofL S hl ho₁ hi₁ hpad₁
    have hrp₂ := runsOverPadding_ofL S hl ho₂ hi₂ hpad₂
    obtain ⟨n₁, h₁, rfl⟩ := List.getElem_of_mem hw₁
    obtain ⟨n₂, h₂, rfl⟩ := List.getElem_of_mem hw₂
    rcases Nat.le_total n₁ n₂ with hle | hle
    · obtain ⟨ha, hb⟩ := hpad n₁ n₂ h₁ h₂ hle L M₀ sz s i cuts hL hM hs hp hcuts hplaced' layout hl o₁ ho₁ o₂ ho₂
        cid cid' t t' iter₁ iter₂ a₁ a₂ hg hg' hit₁ hit₂ hg₁ hg₂ ha₁ ha₂ idx₁ hi₁ hpad₁ idx₂ hi₂ hpad₂ hmeet
      exact ⟨ha, hb, .inr ⟨hrp₁, hrp₂⟩⟩
    · obtain ⟨ha, hb⟩ := hpad n₂ n₁ h₂ h₁ hle L M₀ sz s i cuts hL hM hs hp hcuts hplaced' layout hl o₂ ho₂ o₁ ho₁
        cid' cid t' t iter₂ iter₁ a₂ a₁ hg' hg hit₂ hit₁ hg₂ hg₁ ha₂ ha₁ idx₂ hi₂ hpad₂ idx₁ hi₁ hpad₁
        (hmeet.elim (fun h => .inl h.symm) fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩)
      exact ⟨ha.symm, hb.symm, .inr ⟨hrp₁, hrp₂⟩⟩

/-- General zero-`LoweredSpec` `OneWriterElems` for any pair of loop-aware writes whose starting
element indices are aligned to their common `span = s` and share `bytes = b`. -/
theorem oneWriterElems_of_aligned_runs {w₁ w₂ : WriteEventSummary} {s b : Nat}
    (hsp₁ : w₁.span = s) (hsp₂ : w₂.span = s) (hb₁ : w₁.bytes = b) (hb₂ : w₂.bytes = b)
    (h₁ : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) (cid : Dim3) (t iter : Nat) (idx : List ℤ),
      InGrid L E.ntid cid t → E.CutValSatisfies L M₀ cuts →
      LoopSummary.InIteration w₁.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter →
      HoldsIn (LoopSummary.envAt w₁.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ w₁.guard →
      w₁.elem.indicesAt (LoopSummary.envAt w₁.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ = some idx →
      idx ≠ [] ∧ (s : ℤ) ∣ idx.getLastD 0)
    (h₂ : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) (cid : Dim3) (t iter : Nat) (idx : List ℤ),
      InGrid L E.ntid cid t → E.CutValSatisfies L M₀ cuts →
      LoopSummary.InIteration w₂.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter →
      HoldsIn (LoopSummary.envAt w₂.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ w₂.guard →
      w₂.elem.indicesAt (LoopSummary.envAt w₂.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ = some idx →
      idx ≠ [] ∧ (s : ℤ) ∣ idx.getLastD 0) :
    E.OneWriterElems S w₁ w₂ := by
  intro L M₀ sz s_st i cuts hL hM hS hpre hcuts layout hlay o ho hview cid cid' t t' iter₁ iter₂
    hg hg' hit₁ hit₂ hg₁ hg₂ idx₁ hi₁ _ idx₂ hi₂ _ k₁ hk₁ k₂ hk₂ he
  obtain ⟨hne₁, hd₁⟩ := h₁ L M₀ cuts cid t iter₁ idx₁ hg hcuts hit₁ hg₁ hi₁
  obtain ⟨hne₂, hd₂⟩ := h₂ L M₀ cuts cid' t' iter₂ idx₂ hg' hcuts hit₂ hg₂ hi₂
  refine ⟨KernelSummary.eq_of_bumpLast_aligned hne₁ hne₂ hd₁ hd₂ (hsp₁ ▸ hk₁) (hsp₂ ▸ hk₂) he,
    by omega, by omega⟩

/-- General `OneWriter` composition when every guarded write lands on at least one in-shape element. -/
theorem oneWriter_of_elems_noPadding (hlayout : ∀ sz, ∃ layout, (S.spec sz).Layout = some layout)
    (hpair : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.OneWriterElems S E.writes[n₁] E.writes[n₂])
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
      E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L E.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k)) :
    E.OneWriter S := by
  refine E.oneWriter_of_elems S hlayout hpair ?_
  intro n₁ n₂ h₁ h₂ _ L M₀ sz s i cuts hL hM hS hpre hcuts _ layout hlay o₁ ho₁ _ _
    cid _ t _ iter₁ _ _ _ hg _ hit₁ _ hg₁ _ _ _ idx₁ hi₁ hpad₁ _ _ _ _
  obtain ⟨k, hk, hsh⟩ :=
    hnopad E.writes[n₁] (List.getElem_mem h₁) L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay o₁ ho₁ cid t iter₁ hg hit₁ hg₁ idx₁ hi₁
  exact absurd hsh (hpad₁ k hk)

/-- General `OutputPlaces` theorem for any kernel (including varlen `cu_seqlens` / `page_table`
kernels): in-shape writes are disjoint from `cellsRead` by `OutputsApart`, and padding buffer writes
are disjoint when `hpadApart` holds. -/
theorem outputPlaces_of_paddingApart
    (hpadApart : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
      E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout →
      ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ view ∈ layout.outputs, ∀ idx_v : view.shape.Index,
      ∀ c ∈ cellsRead S.binding S.params L M₀ (view.expr idx_v),
      ∀ (cid : Dim3) (t iter : Nat) (widx : List ℤ) (p : ℤ) (wt : Width),
        InGrid L E.ntid cid t →
        LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
        HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
        w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some widx →
        (∀ j < w.span, ¬ o.shape.InShape (bumpLast widx j)) →
        o.BufferCell S.params S.binding L p wt →
        p + wt.bytes ≤ c.1 ∨ c.1 + c.2.bytes ≤ p) :
    E.OutputPlaces S := by
  intro L M₀ M₁ sz s i cuts hL hM hS hpre hcuts hplaced hcells hpres layout hlay view hview f_layout hf_layout idx
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  obtain ⟨k', hk'_lt, rfl⟩ := List.getElem_of_mem hview
  have hk' : layout.outputs[k']? = some layout.outputs[k'] := List.getElem?_eq_some_iff.mpr ⟨hk'_lt, rfl⟩
  apply eval_eq_of_cellsRead S.binding S.params L M₁ M₀
  intro c hc hc0
  have hc_expr : c ∈ cellsRead S.binding S.params L M₀ ((layout.outputs[k']).expr idx) := by
    simpa [TensorLayout.expr, hf_layout] using hc
  have hc_pos := Width.bytes_pos c.2
  obtain ⟨_, hc64⟩ := (hcells layout hlay).2 layout.outputs[k'] hview idx c hc_expr
  apply hpres c.1.toNat c.2
  intro w hw cid t iter ⟨hg, hit, hgd, start, hstart, hlt1, hlt2⟩
  obtain ⟨-, hland⟩ := hwl w hw cid t hg
  obtain ⟨o, ho, fo, hfo, widx, hwidx, s', hs', hspan, -, hrun⟩ := hland iter hit hgd layout hlay
  rw [hstart, Option.some.injEq] at hs'; subst hs'
  obtain ⟨m, hms, hmc, hm_eq⟩ : ∃ m, start ≤ m ∧ c.1 ≤ m ∧ (m = start ∨ m = c.1) :=
    ⟨max start c.1, le_max_left _ _, le_max_right _ _, max_choice start c.1⟩
  rcases hrun with hrun | ⟨-, hpad⟩
  · have hrc := run_cellsL S hfo ((hmem layout hlay).2 o (List.mem_of_getElem? ho)) hrun
    obtain ⟨ha0, ha64, hpos⟩ := run_addr_rangeL hrc hspan
    obtain ⟨j, hj, p, wt, ⟨e, -, hcell⟩, hp0, hp1⟩ := elem_of_byteL hrc hspan hms (by omega) (by omega)
    have hdisj := (hapart layout hlay w.elem.view o ho e p wt hcell).2.2.2 k' layout.outputs[k'] hk' idx c hc_expr
    omega
  · have hpc := pad_cellsL S hlay hobuf ho hpad
    obtain ⟨ha0, ha64, hpos⟩ := run_addr_rangeL hpc hspan
    obtain ⟨j, hj, p, wt, ⟨hbcell, -⟩, hp0, hp1⟩ := elem_of_byteL hpc hspan hms (by omega) (by omega)
    have hdisj := hpadApart w hw L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay o ho
      layout.outputs[k'] hview idx c hc_expr cid t iter widx p wt hg hit hgd hwidx (fun k hk => (hpad k hk).1) hbcell
    omega

/-- General `OutputPlaces` corollary when every guarded write lands on at least one in-shape element. -/
theorem outputPlaces_of_noPadding
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
      E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L E.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k)) :
    E.OutputPlaces S := by
  apply E.outputPlaces_of_paddingApart S
  intro w hw L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay o ho _ _ _ _ _ cid t iter widx _ _ hg hit hgd hwidx hpad _
  obtain ⟨k, hk, hsh⟩ := hnopad w hw L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay o ho cid t iter hg hit hgd widx hwidx
  exact absurd hsh (hpad k hk)

/-- Full Structural Correctness Bundle for `E` against `S` under optional extra domain condition `Safe`. -/
structure AllStructuralUnder (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop) : Prop where
  view_forms : S.HasViewForms
  output_places : ∀ L M₀ M₁ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → E.WritesPlaced S L M₀ sz s i cuts →
    CellsReadInMemory (S.spec sz) S.params S.binding L M₀ → E.PreservesUnwritten L M₀ M₁ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
          eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx])
  cuts_hold : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ cl ∈ E.cutLines, E.CutLineHoldsAt L M₀ cuts cl
  writes_land : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ w ∈ E.writes, E.WriteEventLands S L M₀ sz s i cuts w
  read_events_land : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ r ∈ E.reads, E.ReadEventLands S L M₀ sz s i cuts r
  one_writer : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → E.WritesPlaced S L M₀ sz s i cuts →
    ∀ w₁ ∈ E.writes, E.OneWriterWith S L M₀ sz s i cuts w₁
  elements_written : ∀ k : Nat, E.isAtomicAccumView k = false →
    ∀ L M₀ sz s i cuts, Safe L M₀ sz →
      E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter,
          w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L E.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

/-- Unconditional full Structural Correctness Bundle (`Safe := True`). -/
abbrev AllStructural : Prop := E.AllStructuralUnder S (fun _ _ _ => True)

theorem AllStructural.of_goals
    (hvf : S.HasViewForms)
    (hop : E.OutputPlaces S)
    (hch : E.CutsHold S)
    (hwl : E.WritesLand S)
    (hrl : E.ReadEventsLand S)
    (how : E.OneWriter S)
    (hew : E.ElementsWritten S) : E.AllStructural S where
  view_forms := hvf
  output_places := fun L M₀ M₁ sz s i cuts _ => hop L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => hch L M₀ sz s i cuts
  writes_land := fun L M₀ sz s i cuts _ => hwl L M₀ sz s i cuts
  read_events_land := fun L M₀ sz s i cuts _ => hrl L M₀ sz s i cuts
  one_writer := fun L M₀ sz s i cuts _ => how L M₀ sz s i cuts
  elements_written := fun k hk L M₀ sz s i cuts _ => hew k hk L M₀ sz s i cuts

end StructuralSummary
end StructuralGoals

/-! ## 5. Kernel-Independent `rfl`-Accelerated `Binding` Simprocs & `LaunchFits` Resolver -/

section FastBinding

private theorem list_eq_of_append_eq {α : Type} : ∀ {l₁ k₁ l₂ k₂ : List α},
    l₁ ++ l₂ = k₁ ++ k₂ → l₁.length = k₁.length → l₁ = k₁
  | [], [], _, _, _, _ => rfl
  | a :: l₁, b :: k₁, l₂, k₂, heq, hlen => by
    simp only [List.cons_append, List.cons.injEq] at heq
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    exact congrArg₂ List.cons heq.1 (list_eq_of_append_eq heq.2 hlen)
  | [], _ :: _, _, _, _, hlen => nomatch hlen
  | _ :: _, [], _, _, _, hlen => nomatch hlen

private theorem byteArray_eq_of_append_eq {a b c d : ByteArray}
    (heq : a ++ b = c ++ d) (hlen : a.size = c.size) : a = c := by
  have h1 : (a ++ b).data.toList = (c ++ d).data.toList :=
    congrArg Array.toList (congrArg ByteArray.data heq)
  rw [ByteArray.data_append, ByteArray.data_append, Array.toList_append, Array.toList_append] at h1
  have hlen' : a.data.toList.length = c.data.toList.length := by
    rw [Array.length_toList, Array.length_toList]; exact hlen
  have h2 : a.data.toList = c.data.toList := list_eq_of_append_eq h1 hlen'
  cases a; cases c
  simp only [ByteArray.mk.injEq]
  exact Array.ext' h2

theorem not_beq_append_short {pfx r k : String}
    (h : decide (k.utf8ByteSize < pfx.utf8ByteSize) = true) : (pfx ++ r == k) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  have hsz := congrArg String.utf8ByteSize heq
  rw [String.utf8ByteSize_append] at hsz
  have hlt : k.utf8ByteSize < pfx.utf8ByteSize := of_decide_eq_true h
  omega

theorem not_beq_append_split {pfx r k k₁ k₂ : String}
    (hk : k = k₁ ++ k₂)
    (hlen : pfx.utf8ByteSize = k₁.utf8ByteSize)
    (hne : (pfx == k₁) = false) : (pfx ++ r == k) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  rw [hk] at heq
  have hba : pfx.toByteArray ++ r.toByteArray = k₁.toByteArray ++ k₂.toByteArray := by
    have := congrArg String.toByteArray heq
    rwa [String.toByteArray_append, String.toByteArray_append] at this
  have hpfx_ba : pfx.toByteArray = k₁.toByteArray :=
    byteArray_eq_of_append_eq hba hlen
  have hpfx : pfx = k₁ := by
    cases pfx; cases k₁; simp only [String.ofByteArray.injEq] at *; exact hpfx_ba
  rw [hpfx, beq_self_eq_true] at hne
  exact Bool.noConfusion hne

theorem lookup_cons_hit {β : Type} {s k : String} {v : β} {rest : List (String × β)}
    (h : (s == k) = true) : List.lookup s ((k, v) :: rest) = some v := by
  simp [List.lookup, h]

theorem lookup_cons_miss {β : Type} {s k : String} {v : β} {rest : List (String × β)}
    (h : (s == k) = false) : List.lookup s ((k, v) :: rest) = List.lookup s rest := by
  simp [List.lookup, h]

theorem lookup_nil_str {β : Type} (s : String) : List.lookup s ([] : List (String × β)) = none := rfl

theorem lookup_append_cons_short {β : Type} {pfx r k : String} {v : β} {rest : List (String × β)}
    {res : Option β}
    (h : decide (k.utf8ByteSize < pfx.utf8ByteSize) = true)
    (hrest : List.lookup (pfx ++ r) rest = res) :
    List.lookup (pfx ++ r) ((k, v) :: rest) = res := by
  rw [List.lookup, not_beq_append_short h, hrest]

theorem lookup_append_cons_split {β : Type} {pfx r k k₁ k₂ : String} {v : β} {rest : List (String × β)}
    {res : Option β}
    (hk : k = k₁ ++ k₂)
    (hlen : pfx.utf8ByteSize = k₁.utf8ByteSize)
    (hne : (pfx == k₁) = false)
    (hrest : List.lookup (pfx ++ r) rest = res) :
    List.lookup (pfx ++ r) ((k, v) :: rest) = res := by
  rw [List.lookup, not_beq_append_split hk hlen hne, hrest]

theorem expr_get_var_toString (name : String) (i : Layout.Expr) :
    (Layout.Expr.get (.var name) i).toString = (name ++ "[") ++ (i.toString ++ "]") := by
  conv_lhs => unfold Layout.Expr.toString
  have hv : Layout.Expr.toString (.var name) = name := rfl
  have hi : Layout.Expr.toString i = i.toString := rfl
  rw [hv, hi]
  dsimp only [toString]
  simp only [String.append_assoc]

def srcVarFromOpt {𝕜 : Type} [Field 𝕜]
    (params : List Frontend.Param) (L : Launch 𝕜) : Option PtxVar → Option (SrcValue 𝕜)
  | some (.compileTime value) => some (.int value)
  | some (.compileTimeReal value) => some (.real ((value : 𝕜) : ExtReal 𝕜))
  | some (.compileTimeString s) => some (.str s)
  | some (.param ptxName offset type) => do
    let param ← params.find? (·.name == ptxName)
    Spec.Lowering.read L.param (param.offset + offset) type
  | some (.tensorMap ptxName offset field type) => do
    let param ← params.find? (·.name == ptxName)
    let map ← L.tmaps (param.offset + offset)
    match field, type with
    | .base, .pointer target => some (.pointer map.base target)
    | .stride k elementBytes, _ => do
      let bytes ← map.strides[k]?
      if elementBytes = 0 then none else some (.int ((bytes / elementBytes : ℕ) : ℤ))
    | .dim k, _ => do pure (.int ((← map.dims[k]?) : ℤ))
    | _, _ => none
  | some (.sreg reg) => (L.sreg 0 reg).map (.int ·)
  | none => none

theorem srcVar_eq_fromOpt {𝕜 : Type} [Field 𝕜]
    (b : Binding) (params : List Frontend.Param) (L : Launch 𝕜) (name : String) :
    Spec.Lowering.srcVar b params L name = srcVarFromOpt params L (b name) := by
  unfold Spec.Lowering.srcVar srcVarFromOpt
  rfl

theorem srcVar_of_binding_eq {𝕜 : Type} [Field 𝕜]
    {b : Binding} {params : List Frontend.Param} {L : Launch 𝕜} {name : String} {res : Option PtxVar}
    (h : b name = res) :
    Spec.Lowering.srcVar b params L name = srcVarFromOpt params L res := by
  rw [srcVar_eq_fromOpt, h]

theorem isSome_eq_false_of_eq_none {α : Type} {x : Option α} (h : x = none) :
    x.isSome = false := by rw [h]; rfl

theorem isSome_eq_true_of_eq_some {α : Type} {x : Option α} {v : α} (h : x = some v) :
    x.isSome = true := by rw [h]; rfl

open Lean Meta in
private partial def unwrapLets (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isLet then
    unwrapLets (e.letBody!.instantiate1 e.letValue!)
  else
    let ew ← withConfig (fun c => { c with zetaHave := true }) (whnf e)
    if ew.isLet then unwrapLets (ew.letBody!.instantiate1 ew.letValue!)
    else return ew

open Lean Meta in
private partial def buildLookupLitProof (valTy keyExpr : Expr) (key : String) (listExpr : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let e ← unwrapLets listExpr
  match_expr e with
  | List.nil _ =>
    let rhs ← mkAppOptM ``Option.none #[some valTy]
    let prf := mkApp2 (mkConst ``lookup_nil_str) valTy keyExpr
    return some (rhs, prf)
  | List.cons _ hd tl =>
    let hd ← unwrapLets hd
    let_expr Prod.mk _ _ kExpr vExpr := hd | return none
    let kExprW ← unwrapLets kExpr
    let .lit (.strVal kStr) := kExprW | return none
    if key == kStr then
      let rhs ← mkAppOptM ``Option.some #[some valTy, some vExpr]
      let htrue ← mkEqRefl (mkConst ``Bool.true)
      let prf := mkAppN (mkConst ``lookup_cons_hit) #[valTy, keyExpr, kExpr, vExpr, tl, htrue]
      return some (rhs, prf)
    else
      let some (rhs, restPrf) ← buildLookupLitProof valTy keyExpr key tl | return none
      let hfalse ← mkEqRefl (mkConst ``Bool.false)
      let prf := mkAppN (mkConst ``lookup_cons_miss) #[valTy, keyExpr, kExpr, vExpr, tl, hfalse]
      let fullPrf ← mkEqTrans prf restPrf
      return some (rhs, fullPrf)
  | _ => return none

open Lean Meta in
private partial def buildLookupPrefixNoneProof (valTy pfxExpr rExpr : Expr) (pfx : String) (listExpr : Expr) :
    MetaM (Option Expr) := do
  let e ← unwrapLets listExpr
  let noneRhs ← mkAppOptM ``Option.none #[some valTy]
  match_expr e with
  | List.nil _ =>
    let appStr ← mkAppM ``HAppend.hAppend #[pfxExpr, rExpr]
    return some (mkApp2 (mkConst ``lookup_nil_str) valTy appStr)
  | List.cons _ hd tl =>
    let hd ← unwrapLets hd
    let_expr Prod.mk _ _ kExpr vExpr := hd | return none
    let kExprW ← unwrapLets kExpr
    let .lit (.strVal kStr) := kExprW | return none
    let some restPrf ← buildLookupPrefixNoneProof valTy pfxExpr rExpr pfx tl | return none
    let pfxSz := pfx.utf8ByteSize
    if kStr.utf8ByteSize < pfxSz then
      let htrue ← mkEqRefl (mkConst ``Bool.true)
      return some (mkAppN (mkConst ``lookup_append_cons_short)
        #[valTy, pfxExpr, rExpr, kExpr, vExpr, tl, noneRhs, htrue, restPrf])
    else
      let ba := kStr.toByteArray
      let b1 := ba.extract 0 pfxSz
      let b2 := ba.extract pfxSz ba.size
      let some k1 := String.fromUTF8? b1 | return none
      let some k2 := String.fromUTF8? b2 | return none
      if pfx == k1 then return none
      let k1E := mkStrLit k1
      let k2E := mkStrLit k2
      let hk ← mkEqRefl kExprW
      let hlen ← mkEqRefl (mkNatLit pfxSz)
      let hne ← mkEqRefl (mkConst ``Bool.false)
      return some (mkAppN (mkConst ``lookup_append_cons_split)
        #[valTy, pfxExpr, rExpr, kExprW, k1E, k2E, vExpr, tl, noneRhs, hk, hlen, hne, restPrf])
  | _ => return none

open Lean Meta in
private def extractBindingList (fn arg : Expr) : MetaM (Option Expr) := do
  let fnW ← unwrapLets fn
  if fnW.isLambda then
    let body := fnW.bindingBody!.instantiate1 arg
    let args := body.getAppArgs
    if body.isAppOf ``List.lookup && args.size >= 5 then
      return some args[4]!
  let app := mkApp fn arg
  if let some unfolded ← unfoldDefinition? app then
    let body := unfolded.headBeta
    let args := body.getAppArgs
    if body.isAppOf ``List.lookup && args.size >= 5 then
      return some args[4]!
  return none

open Lean Meta in
/-- Build an O(n) kernel proof of `bExpr arg = rhsOpt` for a concrete string literal `arg`
against a `List.lookup`-based `Binding`, avoiding slow kernel reduction / recursion limits. -/
def buildBindingEqProof (bExpr arg : Expr) : MetaM (Option (Expr × Expr)) :=
  withDefault <| withConfig (fun c => { c with zetaHave := true }) do
    let argW ← unwrapLets arg
    let .lit (.strVal key) := argW | return none
    let some listExpr ← extractBindingList bExpr argW | return none
    let ptxVarTy := mkConst ``Spec.Lowering.PtxVar
    buildLookupLitProof ptxVarTy argW key listExpr

open Lean Meta Simp in
simproc_decl reduceSrcVarFast (Spec.Lowering.srcVar _ _ _ _) := fun e =>
  withDefault <| withConfig (fun c => { c with zetaHave := true }) do
    let args := e.getAppArgs
    if args.size < 6 then return .continue
    let bExpr := args[2]!
    let nameExpr ← unwrapLets args[5]!
    let .lit (.strVal key) := nameExpr | return .continue
    let some listExpr ← extractBindingList bExpr nameExpr | return .continue
    let ptxVarTy := mkConst ``Spec.Lowering.PtxVar
    let some (rhsOpt, lookupPrf) ← buildLookupLitProof ptxVarTy nameExpr key listExpr | return .continue
    let prf ← mkAppOptM ``srcVar_of_binding_eq
      #[some args[0]!, some args[1]!, some bExpr, some args[3]!, some args[4]!, some nameExpr, some rhsOpt, some lookupPrf]
    let rhs := (← inferType prf).appArg!
    return .visit { expr := rhs, proof? := some prf }

open Lean Meta Simp in
simproc_decl reduceBindingIsSome (Option.isSome _) := fun e =>
  withDefault <| withConfig (fun c => { c with zetaHave := true }) do
    let_expr Option.isSome _ optExpr := e | return .continue
    let .app bExpr arg := optExpr | return .continue
    let ptxVarTy := mkConst ``Spec.Lowering.PtxVar
    if let .lit (.strVal key) := arg then
      let some listExpr ← extractBindingList bExpr arg | return .continue
      let some (rhsOpt, lookupPrf) ← buildLookupLitProof ptxVarTy arg key listExpr | return .continue
      match_expr rhsOpt with
      | Option.none _ =>
        let prf ← mkAppM ``isSome_eq_false_of_eq_none #[lookupPrf]
        return .done { expr := mkConst ``Bool.false, proof? := some prf }
      | Option.some _ _ =>
        let prf ← mkAppM ``isSome_eq_true_of_eq_some #[lookupPrf]
        return .done { expr := mkConst ``Bool.true, proof? := some prf }
      | _ => return .continue
    else
      let toStrArgs := arg.getAppArgs
      let getExpr? : Option Expr :=
        if arg.isAppOf ``ToString.toString && toStrArgs.size >= 3 then some toStrArgs[toStrArgs.size - 1]!
        else if arg.isAppOf ``Spec.Layout.Expr.toString && toStrArgs.size >= 1 then some toStrArgs[toStrArgs.size - 1]!
        else none
      let some getExpr := getExpr? | return .continue
      let_expr Spec.Layout.Expr.get varExpr idxExpr := getExpr | return .continue
      let_expr Spec.Layout.Expr.var nameExpr := varExpr | return .continue
      let .lit (.strVal name) := nameExpr | return .continue
      let some listExpr ← extractBindingList bExpr arg | return .continue
      let pfx := name ++ "["
      let pfxExpr := mkStrLit pfx
      let idxStr ← mkAppM ``Spec.Layout.Expr.toString #[idxExpr]
      let rExpr ← mkAppM ``HAppend.hAppend #[idxStr, mkStrLit "]"]
      let some lookupPrf ← buildLookupPrefixNoneProof ptxVarTy pfxExpr rExpr pfx listExpr | return .continue
      let eqStr := mkApp2 (mkConst ``expr_get_var_toString) nameExpr idxExpr
      let congrFn ← mkCongrArg bExpr eqStr
      let fullNonePrf ← mkEqTrans congrFn lookupPrf
      let prf ← mkAppM ``isSome_eq_false_of_eq_none #[fullNonePrf]
      return .done { expr := mkConst ``Bool.false, proof? := some prf }

open Lean Elab Tactic Meta in
private partial def extractParamListS' (e : Expr) : MetaM (Option (Array Expr)) := do
  let ew ← unwrapLets e
  match_expr ew with
  | List.nil _ => return some #[]
  | List.cons _ hd tl =>
    let some rest ← extractParamListS' tl | return none
    return some (#[hd] ++ rest)
  | _ => return none

open Lean Elab Tactic Meta in
elab "structural_resolve_launch_fits" : tactic => withMainContext do
  let mut targets : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``StructuralSummary.LaunchFits then
      targets := targets.push d.fvarId
  let hLF := mkIdent `hL_launchFits
  let hLP := mkIdent `hL_params
  let hLp := mkIdent `hL_p
  let hLpInt := mkIdent `hL_pint
  let hLpOr := mkIdent `hL_por
  for fid in targets do
    let g ← getMainGoal
    let g ← g.rename fid `hL_launchFits
    replaceMainGoal [g]
    evalTactic (← `(tactic| dsimp only [StructuralSummary.LaunchFits] at $hLF:ident))
    evalTactic (← `(tactic| obtain ⟨_, _, _, _, _, $hLP:ident⟩ := $hLF:ident))
    let elems? ← withMainContext do
      let some dParams := (← getLCtx).findFromUserName? `hL_params | return none
      let tyP ← instantiateMVars dParams.type
      let .forallE _ _ (.forallE _ memTy _ _) _ := tyP | return none
      let memArgs := memTy.getAppArgs
      if memArgs.size < 4 then return none
      extractParamListS' memArgs[3]!
    let some elems := elems? | continue
    for elem in elems do
      let elemStx ← withMainContext (Term.exprToSyntax elem)
      evalTactic (← `(tactic| have $hLp:ident := $hLP:ident $elemStx (by decide)))
      let saved ← saveState
      try
        Term.withoutErrToSorry <| evalTactic (← `(tactic|
          have $hLpInt:ident := StructuralSummary.LaunchFits.param_int_of_true $hLp:ident (by decide)))
        evalTactic (← `(tactic| clear $hLp:ident))
        evalTactic (← `(tactic| obtain ⟨_, _, _⟩ := $hLpInt:ident))
      catch _ =>
        saved.restore
        evalTactic (← `(tactic| have $hLpOr:ident := StructuralSummary.LaunchFits.param_drop_isInt $hLp:ident))
        evalTactic (← `(tactic| clear $hLp:ident))
    evalTactic (← `(tactic| clear $hLP:ident))

end FastBinding

/-! ## 6. TMA / Box-Element Structural Obligations (`boxElems`) -/

section BoxStructural
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Environment `env` extended with TMA box element `box` (`Var.boxElem`) when `boxElems = some _`. -/
def boxEnvAt (boxElems : Option Nat) (env : Var → Option (Val 𝕜)) (box : ℕ) : Var → Option (Val 𝕜) :=
  match boxElems with
  | some _ => fun v => if v = .boxElem then some (.int box) else env v
  | none => env

/-- Box element `box` is below `boxElems` (`box = 0` when `boxElems = none`). -/
def InBox (boxElems : Option Nat) (box : ℕ) : Prop :=
  match boxElems with
  | some n => box < n
  | none => box = 0

/-- Thread + loop-iteration + TMA-box-element variable environment extended with `cuts`. -/
abbrev cutIterBoxEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (iter : Nat) (boxElems : Option Nat) (box : Nat) : Var → Option (Val 𝕜) :=
  boxEnvAt boxElems (cutIterEnv cuts L cid t l? iter) box

theorem cutIterBoxEnv_tid (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (iter : Nat) (boxElems : Option Nat) (box : Nat) :
    cutIterBoxEnv cuts L cid t l? iter boxElems box .tid = some (.int t) := by
  cases boxElems <;> cases l? <;> rfl

theorem cutIterBoxEnv_boxElem {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {l? : Option LoopSummary} {iter n box : Nat} :
    cutIterBoxEnv cuts L cid t l? iter (some n) box .boxElem = some (.int box) := rfl

/-- Hardware/CUDA-driver TMA descriptor bounds (`cuTensorMapEncodeTiled`): every encoded tensor map
in `L.tmaps` is well-formed (`TensorMap.wellFormed`), has a 64-bit base pointer, and extents in
`[1, 2^31]` (CUDA Driver API: "`globalDim` array must be non-zero and `≤ 2^31`"). -/
def TmaMapsFit (L : Launch 𝕜) : Prop :=
  ∀ a m, L.tmaps a = some m → m.wellFormed = true ∧ m.base < 2 ^ 64 ∧ ∀ d ∈ m.dims, 1 ≤ d ∧ d ≤ 2 ^ 31

theorem tma_wellFormed_stride_facts {m : TensorMap} (hwf : m.wellFormed = true) :
    m.strides.length + 1 = m.dims.length ∧
    ∀ s ∈ m.strides, s % 16 = 0 ∧ s < 2 ^ 40 := by
  unfold TensorMap.wellFormed at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hwf
  exact ⟨hwf.1.1.1.1.1.2, fun s hs => hwf.1.2 s hs⟩

/-- Derived `(CTA, thread, iter, box)` writer witness of `w` for output element `idx` under `cuts`. -/
def WriteEventSummary.boxWriterAt (w : WriteEventSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (cuts : CutVal) (idx : List ℤ) : Option (Dim3 × Nat × Nat × Nat) := do
  let env := withCutVal cuts (atIndices (launchEnv L) idx)
  let c (v : Var) : Option ℕ := match w.writerCta.lookup v with
    | some x => (evalInt env M₀ x).map Int.toNat
    | none => some 0
  let iter ← match w.loop with
    | none => some 0
    | some l =>
      match w.writerInst.lookup (.iter l.depth) with
      | some x => (evalInt env M₀ x).map Int.toNat
      | none => some 0
  let box ← match w.boxElems with
    | none => some 0
    | some _ =>
      match w.writerInst.lookup .boxElem with
      | some x => (evalInt env M₀ x).map Int.toNat
      | none => some 0
  pure (⟨← c (.sreg .ctaidX), ← c (.sreg .ctaidY), ← c (.sreg .ctaidZ)⟩,
    (← evalInt env M₀ w.writerThread).toNat, iter, box)

/-- Write `w` runs at `(cid, t, iter, box)` under `cuts` and overlaps byte range `[a, a + n)`. -/
def WriteEventSummary.BoxOverlaps (w : WriteEventSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (ntid : Nat) (cuts : CutVal) (cid : Dim3) (t iter box : Nat) (a n : Nat) : Prop :=
  InGrid L ntid cid t ∧
  LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
  InBox w.boxElems box ∧
  HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
  ∃ start : ℤ, evalInt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.addr = some start ∧
    start.toNat < a + n ∧ a < start.toNat + w.bytes

namespace StructuralSummary
variable (S : MemSpec 𝕜) (E : StructuralSummary)

/-- Memory `M₁` preserves every cell `(a, wc)` of `M₀` that no running write (including TMA box
elements) in `E.writes` overlaps. -/
def BoxPreservesUnwritten (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (cuts : CutVal) : Prop :=
  ∀ (a : Nat) (wc : Width),
    (∀ w ∈ E.writes, ∀ cid t iter box, ¬ w.BoxOverlaps L M₀ E.ntid cuts cid t iter box a wc.bytes) →
    MemRead.load M₁ a wc = MemRead.load M₀ a wc

/-- Write `w` lands on its run of output elements (or disjoint padding buffer cells) at every
grid thread, loop iteration, and TMA box element (`Var.boxElem < n`) where it executes. -/
def BoxWriteEventLands (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz)
    (cuts : CutVal) (w : WriteEventSummary) : Prop :=
  ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
    LoopSummary.TripsCounted w.loop (cutThreadEnv cuts L cid t) M₀ ∧
    ∀ iter, LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      ∀ box, InBox w.boxElems box →
        HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
        ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.outputs[w.elem.view]? = some view ∧
          ∃ f_layout, view.f_layout = some f_layout ∧
          ∃ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx ∧
          ∃ start, evalInt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.addr = some start ∧
            0 < w.span ∧ (widthOfBytes w.bytes).isSome ∧
            ((∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
              ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
                target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
                (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) ∨
            (view.hasBuffer S.binding S.params L ∧ ∀ k < w.span, ¬ view.shape.InShape (bumpLast idx k) ∧
              ∃ p w_t, view.BufferCell S.params S.binding L p w_t ∧ w.span * w_t.bytes = w.bytes ∧
                start = (p - k * w_t.bytes) % 2 ^ 64 ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
                ∀ (k' : ℕ) (o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))), layout.outputs[k']? = some o →
                  ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt S.params S.binding L M₀ e q wo →
                    p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p))

def BoxWritesLandAt (w : WriteEventSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.BoxWriteEventLands S L M₀ sz s i cuts w

def BoxWritesLand : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ w ∈ E.writes, E.BoxWriteEventLands S L M₀ sz s i cuts w

theorem boxWritesLand_of_at (h : ∀ w ∈ E.writes, E.BoxWritesLandAt S w) : E.BoxWritesLand S :=
  fun L M₀ sz s i cuts hL hT hM hSp hpre hcuts w hw => h w hw L M₀ sz s i cuts hL hT hM hSp hpre hcuts

/-- Global read `r` lands on its lifted run of input view elements (or buffer padding cells) at every
grid thread, loop iteration, and TMA box element where it executes. -/
def BoxReadEventLands (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz)
    (cuts : CutVal) (r : ReadEventSummary) : Prop :=
  match r.lift with
  | .memory => True
  | .unlifted _ => False
  | .elems elem span =>
    ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
      LoopSummary.TripsCounted r.loop (cutThreadEnv cuts L cid t) M₀ ∧
      ∀ iter, LoopSummary.InIteration r.loop (cutThreadEnv cuts L cid t) M₀ iter →
        ∀ box, InBox r.boxElems box →
          HoldsIn (cutIterBoxEnv cuts L cid t r.loop iter r.boxElems box) M₀ r.guard →
          ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.inputs[elem.view]? = some view ∧
            ∃ f_layout, view.f_layout = some f_layout ∧
            ∃ idx, elem.indicesAt (cutIterBoxEnv cuts L cid t r.loop iter r.boxElems box) M₀ = some idx ∧
            ∃ start, evalInt (cutIterBoxEnv cuts L cid t r.loop iter r.boxElems box) M₀ r.addr = some start ∧
              0 < span ∧
              ∀ j < span, ((view.hasBuffer S.binding S.params L ∧
                  ∃ p w_t, view.BufferCell S.params S.binding L p w_t ∧ span * w_t.bytes = r.bytes ∧
                    start = (p - j * w_t.bytes) % 2 ^ 64) ∨
                view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
                ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
                  target.ptxWidth = some w_t ∧ span * w_t.bytes = r.bytes ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
                  (span = 1 ∨ (p - j * w_t.bytes) % r.bytes = 0 ∧ (∃ f, target = .float f) ∧
                    ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x))

def BoxReadEventsLandAt (r : ReadEventSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.BoxReadEventLands S L M₀ sz s i cuts r

def BoxReadEventsLand : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ r ∈ E.reads, E.BoxReadEventLands S L M₀ sz s i cuts r

theorem boxReadEventsLand_of_at (h : ∀ r ∈ E.reads, E.BoxReadEventsLandAt S r) : E.BoxReadEventsLand S :=
  fun L M₀ sz s i cuts hL hT hM hSp hpre hcuts r hr => h r hr L M₀ sz s i cuts hL hT hM hSp hpre hcuts

def BoxWritesPlaced (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal) : Prop :=
  ViewsInMemory (S.spec sz) S.params S.binding L M₀ ∧
    OutputsApart (S.spec sz) S.params S.binding S.stateViews L M₀ ∧
    OutputBuffersPlaced (S.spec sz) S.params S.binding S.stateViews L M₀ ∧
    ∀ w ∈ E.writes, E.BoxWriteEventLands S L M₀ sz s i cuts w

def BoxOutputPlaces : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.BoxWritesPlaced S L M₀ sz s i cuts →
    CellsReadInMemory (S.spec sz) S.params S.binding L M₀ →
    E.BoxPreservesUnwritten L M₀ M₁ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
          eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx])

def BoxElementsWrittenOn (k : Nat) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
      ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter box,
        w.boxWriterAt L M₀ cuts idx.toInts = some (cid, t, iter, box) ∧ InGrid L E.ntid cid t ∧
        LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
        InBox w.boxElems box ∧
        HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
        runPos idx.toInts w.span < w.span ∧
        (w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀).map
          (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

def BoxElementsWritten : Prop :=
  ∀ k : Nat, E.isAtomicAccumView k = false → E.BoxElementsWrittenOn S k

def BoxRunsOverPadding (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (cuts : CutVal)
    (w : WriteEventSummary) (cid : Dim3) (t iter box : Nat) : Prop :=
  ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
    ∀ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx →
      ∀ k < w.span, ¬ o.shape.InShape (bumpLast idx k)

def BoxOneWriterWith (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz)
    (cuts : CutVal) (w₁ : WriteEventSummary) : Prop :=
  ∀ w₂ ∈ E.writes, ∀ (cid cid' : Dim3) (t t' iter₁ iter₂ box₁ box₂ : Nat) (a₁ a₂ : ℤ),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    LoopSummary.InIteration w₁.loop (cutThreadEnv cuts L cid t) M₀ iter₁ →
    LoopSummary.InIteration w₂.loop (cutThreadEnv cuts L cid' t') M₀ iter₂ →
    InBox w₁.boxElems box₁ → InBox w₂.boxElems box₂ →
    HoldsIn (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.guard →
    HoldsIn (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.guard →
    evalInt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.addr = some a₁ →
    evalInt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.addr = some a₂ →
    a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes) →
    a₂.toNat = a₁.toNat ∧ w₂.bytes = w₁.bytes ∧
      ((w₂.span = w₁.span ∧ w₂.elem.view = w₁.elem.view ∧
        w₂.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ =
          w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀) ∨
       (BoxRunsOverPadding S L M₀ sz cuts w₁ cid t iter₁ box₁ ∧
        BoxRunsOverPadding S L M₀ sz cuts w₂ cid' t' iter₂ box₂))

def BoxOneWriter : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.BoxWritesPlaced S L M₀ sz s i cuts → ∀ w₁ ∈ E.writes, E.BoxOneWriterWith S L M₀ sz s i cuts w₁

def BoxOneWriterElems (w₁ w₂ : WriteEventSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w₁.elem.view]? = some o →
    w₂.elem.view = w₁.elem.view →
    ∀ (cid cid' : Dim3) (t t' iter₁ iter₂ box₁ box₂ : Nat),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    LoopSummary.InIteration w₁.loop (cutThreadEnv cuts L cid t) M₀ iter₁ →
    LoopSummary.InIteration w₂.loop (cutThreadEnv cuts L cid' t') M₀ iter₂ →
    InBox w₁.boxElems box₁ → InBox w₂.boxElems box₂ →
    HoldsIn (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.guard →
    HoldsIn (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.guard →
    ∀ idx₁, w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ = some idx₁ →
      (∀ k < w₁.span, o.shape.InShape (bumpLast idx₁ k)) →
    ∀ idx₂, w₂.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ = some idx₂ →
      (∀ k < w₂.span, o.shape.InShape (bumpLast idx₂ k)) →
    ∀ k₁ < w₁.span, ∀ k₂ < w₂.span, bumpLast idx₁ k₁ = bumpLast idx₂ k₂ →
    idx₂ = idx₁ ∧ w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes

def BoxOneWriterPadding (w₁ w₂ : WriteEventSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.BoxWritesPlaced S L M₀ sz s i cuts → ∀ layout, (S.spec sz).Layout = some layout →
    ∀ o₁, layout.outputs[w₁.elem.view]? = some o₁ → ∀ o₂, layout.outputs[w₂.elem.view]? = some o₂ →
    ∀ (cid cid' : Dim3) (t t' iter₁ iter₂ box₁ box₂ : Nat) (a₁ a₂ : ℤ),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    LoopSummary.InIteration w₁.loop (cutThreadEnv cuts L cid t) M₀ iter₁ →
    LoopSummary.InIteration w₂.loop (cutThreadEnv cuts L cid' t') M₀ iter₂ →
    InBox w₁.boxElems box₁ → InBox w₂.boxElems box₂ →
    HoldsIn (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.guard →
    HoldsIn (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.guard →
    evalInt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.addr = some a₁ →
    evalInt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.addr = some a₂ →
    ∀ idx₁, w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ = some idx₁ →
      (∀ k < w₁.span, ¬ o₁.shape.InShape (bumpLast idx₁ k)) →
    ∀ idx₂, w₂.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ = some idx₂ →
      (∀ k < w₂.span, ¬ o₂.shape.InShape (bumpLast idx₂ k)) →
    a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes) →
    a₂.toNat = a₁.toNat ∧ w₂.bytes = w₁.bytes

private theorem bumpLast_zero_eq : ∀ (xs : List ℤ), bumpLast xs 0 = xs
  | [] => rfl
  | [x] => by simp [bumpLast]
  | x :: y :: rest => by simp [bumpLast, bumpLast_zero_eq (y :: rest)]

/-- Any two scalar / single-element (`span = 1`) writes of equal byte width trivially satisfy
`BoxOneWriterElems` whenever they hit the same output element. -/
theorem boxOneWriterElems_of_span_one {w₁ w₂ : WriteEventSummary}
    (hsp₁ : w₁.span = 1) (hsp₂ : w₂.span = 1) (hb : w₂.bytes = w₁.bytes) :
    E.BoxOneWriterElems S w₁ w₂ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k₁ hk₁ k₂ hk₂ he
  have hk1 : k₁ = 0 := by omega
  have hk2 : k₂ = 0 := by omega
  subst hk1 hk2
  rw [bumpLast_zero_eq, bumpLast_zero_eq] at he
  exact ⟨he.symm, by omega, hb⟩

/-- Two writes targeting distinct output views trivially satisfy `BoxOneWriterElems`. -/
theorem boxOneWriterElems_of_view_ne {w₁ w₂ : WriteEventSummary}
    (hne : w₂.elem.view ≠ w₁.elem.view) :
    E.BoxOneWriterElems S w₁ w₂ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv
  exact absurd hv hne

private theorem box_writes_share_elementL {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {s : S.State sz} {i : S.In sz}
    {cuts : CutVal} {w₁ w₂ : WriteEventSummary}
    (hw₁ : E.BoxWriteEventLands S L M₀ sz s i cuts w₁) (hw₂ : E.BoxWriteEventLands S L M₀ sz s i cuts w₂)
    (hmem : ViewsInMemory (S.spec sz) S.params S.binding L M₀)
    (hapart : OutputsApart (S.spec sz) S.params S.binding S.stateViews L M₀)
    (hobuf : OutputBuffersPlaced (S.spec sz) S.params S.binding S.stateViews L M₀)
    {cid cid' : Dim3} {t t' iter₁ iter₂ box₁ box₂ : ℕ} {a₁ a₂ : ℤ}
    (hg : InGrid L E.ntid cid t) (hg' : InGrid L E.ntid cid' t')
    (hit₁ : LoopSummary.InIteration w₁.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter₁)
    (hit₂ : LoopSummary.InIteration w₂.loop (withCutVal cuts (threadEnv L cid' t')) M₀ iter₂)
    (hbox₁ : InBox w₁.boxElems box₁) (hbox₂ : InBox w₂.boxElems box₂)
    (hg₁ : HoldsIn (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.guard)
    (hg₂ : HoldsIn (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.guard)
    (ha₁ : evalInt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.addr = some a₁)
    (ha₂ : evalInt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.addr = some a₂)
    (hmeet : a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes))
    {layout} (hl : (S.spec sz).Layout = some layout) :
    let env₁ := cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁
    let env₂ := cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂
    (∃ o, layout.outputs[w₁.elem.view]? = some o ∧ w₂.elem.view = w₁.elem.view ∧
      ∃ idx₁, w₁.elem.indicesAt env₁ M₀ = some idx₁ ∧ (∀ k < w₁.span, o.shape.InShape (bumpLast idx₁ k)) ∧
      ∃ idx₂, w₂.elem.indicesAt env₂ M₀ = some idx₂ ∧ (∀ k < w₂.span, o.shape.InShape (bumpLast idx₂ k)) ∧
      ∃ k₁ < w₁.span, ∃ k₂ < w₂.span, bumpLast idx₁ k₁ = bumpLast idx₂ k₂) ∨
    (∃ o₁, layout.outputs[w₁.elem.view]? = some o₁ ∧ ∃ o₂, layout.outputs[w₂.elem.view]? = some o₂ ∧
      ∃ idx₁, w₁.elem.indicesAt env₁ M₀ = some idx₁ ∧ (∀ k < w₁.span, ¬ o₁.shape.InShape (bumpLast idx₁ k)) ∧
      ∃ idx₂, w₂.elem.indicesAt env₂ M₀ = some idx₂ ∧ (∀ k < w₂.span, ¬ o₂.shape.InShape (bumpLast idx₂ k))) := by
  obtain ⟨-, hland₁⟩ := hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hw₂ cid' t' hg'
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hidx₁, s₁, hs₁, hspan₁, -, hrun₁⟩ := hland₁ iter₁ hit₁ box₁ hbox₁ hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hidx₂, s₂, hs₂, hspan₂, -, hrun₂⟩ := hland₂ iter₂ hit₂ box₂ hbox₂ hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁
  rw [ha₂, Option.some.injEq] at hs₂
  subst hs₁ hs₂
  obtain ⟨m, hma, hmb, hm⟩ : ∃ m, a₁ ≤ m ∧ a₂ ≤ m ∧ (m = a₁ ∨ m = a₂) :=
    ⟨max a₁ a₂, le_max_left _ _, le_max_right _ _, max_choice a₁ a₂⟩
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩ <;> rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  · left
    have hc₁ := run_cellsL S hf₁ ((hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)) hrun₁
    have hc₂ := run_cellsL S hf₂ ((hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂)) hrun₂
    obtain ⟨h0₁, h64₁, hpos₁⟩ := run_addr_rangeL hc₁ hspan₁
    obtain ⟨h0₂, h64₂, hpos₂⟩ := run_addr_rangeL hc₂ hspan₂
    obtain ⟨k₁, hk₁, p, wv, ⟨e₁, he₁, hcv⟩, hp⟩ := elem_of_byteL hc₁ hspan₁ hma (by omega) (by omega)
    obtain ⟨k₂, hk₂, q, wo, ⟨e₂, he₂, hco⟩, hq⟩ := elem_of_byteL hc₂ hspan₂ hmb (by omega) (by omega)
    have hone : w₁.elem.view = w₂.elem.view ∧ HEq e₁ e₂ := by
      by_contra hne
      have := (hapart layout hl w₁.elem.view o₁ ho₁ e₁ p wv hcv).2.1 w₂.elem.view o₂ ho₂ e₂ q wo hco
        (fun hk hh => hne ⟨hk, hh⟩)
      omega
    obtain ⟨hview, hheq⟩ := hone
    rw [← hview, ho₁, Option.some.injEq] at ho₂
    subst ho₂
    refine ⟨o₁, ho₁, hview.symm, idx₁, hidx₁, fun k hk => (hrun₁ k hk).1, idx₂, hidx₂, fun k hk => (hrun₂ k hk).1,
      k₁, hk₁, k₂, hk₂, ?_⟩
    rw [← he₁, ← he₂, eq_of_heq hheq]
  · exfalso
    have hc₁ := run_cellsL S hf₁ ((hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)) hrun₁
    have hc₂ := pad_cellsL S hl hobuf ho₂ hpad₂
    obtain ⟨h0₁, h64₁, hpos₁⟩ := run_addr_rangeL hc₁ hspan₁
    obtain ⟨h0₂, h64₂, hpos₂⟩ := run_addr_rangeL hc₂ hspan₂
    obtain ⟨k₁, hk₁, p, wv, ⟨e₁, he₁, hcv⟩, hp⟩ := elem_of_byteL hc₁ hspan₁ hma (by omega) (by omega)
    obtain ⟨k₂, hk₂, q, wo, ⟨-, hfar⟩, hq⟩ := elem_of_byteL hc₂ hspan₂ hmb (by omega) (by omega)
    have := hfar w₁.elem.view o₁ ho₁ e₁ p wv hcv
    omega
  · exfalso
    have hc₁ := pad_cellsL S hl hobuf ho₁ hpad₁
    have hc₂ := run_cellsL S hf₂ ((hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂)) hrun₂
    obtain ⟨h0₁, h64₁, hpos₁⟩ := run_addr_rangeL hc₁ hspan₁
    obtain ⟨h0₂, h64₂, hpos₂⟩ := run_addr_rangeL hc₂ hspan₂
    obtain ⟨k₁, hk₁, p, wv, ⟨-, hfar⟩, hp⟩ := elem_of_byteL hc₁ hspan₁ hma (by omega) (by omega)
    obtain ⟨k₂, hk₂, q, wo, ⟨e₂, he₂, hco⟩, hq⟩ := elem_of_byteL hc₂ hspan₂ hmb (by omega) (by omega)
    have := hfar w₂.elem.view o₂ ho₂ e₂ q wo hco
    omega
  · exact .inr ⟨o₁, ho₁, o₂, ho₂, idx₁, hidx₁, fun k hk => (hpad₁ k hk).1, idx₂, hidx₂, fun k hk => (hpad₂ k hk).1⟩

private theorem boxOneWriterElems_symmL {w₁ w₂ : WriteEventSummary} (h : E.BoxOneWriterElems S w₂ w₁) :
    E.BoxOneWriterElems S w₁ w₂ := by
  intro L M₀ sz s i cuts hL hT hM hSp hp hcuts layout hl o ho hv cid cid' t t' iter₁ iter₂ box₁ box₂
    hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
  obtain ⟨hi, hsp, hb⟩ := h L M₀ sz s i cuts hL hT hM hSp hp hcuts layout hl o (by rw [hv]; exact ho) hv.symm
    cid' cid t' t iter₂ iter₁ box₂ box₁ hg' hg hit₂ hit₁ hb₂ hb₁ hg₂ hg₁ idx₂ hi₂ hsh₂ idx₁ hi₁ hsh₁ k₂ hk₂ k₁ hk₁ he.symm
  exact ⟨hi.symm, hsp.symm, hb.symm⟩

private theorem box_writes_same_firstL {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {s : S.State sz} {i : S.In sz}
    {cuts : CutVal} {w₁ w₂ : WriteEventSummary}
    (hw₁ : E.BoxWriteEventLands S L M₀ sz s i cuts w₁) (hw₂ : E.BoxWriteEventLands S L M₀ sz s i cuts w₂)
    {cid cid' : Dim3} {t t' iter₁ iter₂ box₁ box₂ : ℕ} {a₁ a₂ : ℤ}
    (hg : InGrid L E.ntid cid t) (hg' : InGrid L E.ntid cid' t')
    (hit₁ : LoopSummary.InIteration w₁.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter₁)
    (hit₂ : LoopSummary.InIteration w₂.loop (withCutVal cuts (threadEnv L cid' t')) M₀ iter₂)
    (hb₁ : InBox w₁.boxElems box₁) (hb₂ : InBox w₂.boxElems box₂)
    (hg₁ : HoldsIn (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.guard)
    (hg₂ : HoldsIn (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.guard)
    (ha₁ : evalInt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.addr = some a₁)
    (ha₂ : evalInt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.addr = some a₂)
    (hview : w₂.elem.view = w₁.elem.view)
    (hidx : w₂.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ =
      w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀)
    {layout} (hl : (S.spec sz).Layout = some layout)
    (hsh : ∀ o, layout.outputs[w₁.elem.view]? = some o →
      ∀ idx, w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ = some idx →
        o.shape.InShape (bumpLast idx 0)) : a₂ = a₁ := by
  obtain ⟨-, hland₁⟩ := hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hw₂ cid' t' hg'
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hidx₁, s₁, hs₁, hspan₁, -, hrun₁⟩ := hland₁ iter₁ hit₁ box₁ hb₁ hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hidx₂, s₂, hs₂, hspan₂, -, hrun₂⟩ := hland₂ iter₂ hit₂ box₂ hb₂ hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁
  rw [ha₂, Option.some.injEq] at hs₂
  subst hs₁ hs₂
  rw [hview, ho₁, Option.some.injEq] at ho₂
  subst ho₂
  rw [hf₁, Option.some.injEq] at hf₂
  subst hf₂
  rw [hidx, hidx₁, Option.some.injEq] at hidx₂
  subst hidx₂
  have hin := hsh o₁ ho₁ idx₁ hidx₁
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩
  swap; · exact absurd hin (hpad₁ 0 hspan₁).1
  rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  swap; · exact absurd hin (hpad₂ 0 hspan₂).1
  obtain ⟨e, he⟩ := (hrun₁ 0 hspan₁).1.exists_toInts
  obtain ⟨p, target, wt, hev, -, -, hs, -⟩ := (hrun₁ 0 hspan₁).2 e he
  obtain ⟨p', target', wt', hev', -, -, hs', -⟩ := (hrun₂ 0 hspan₂).2 e he
  rw [hev, Option.some.injEq] at hev'
  cases hev'
  rw [hs, hs']
  simp

private theorem boxRunsOverPadding_ofL {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {cuts : CutVal} {layout}
    (hl : (S.spec sz).Layout = some layout)
    {w : WriteEventSummary} {cid : Dim3} {t iter box : ℕ}
    {o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))} {idx : List ℤ}
    (ho : layout.outputs[w.elem.view]? = some o)
    (hi : w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx)
    (hp : ∀ k < w.span, ¬ o.shape.InShape (bumpLast idx k)) :
    BoxRunsOverPadding S L M₀ sz cuts w cid t iter box := by
  intro layout' hl' o' ho' idx' hi'
  rw [hl, Option.some.injEq] at hl'; subst hl'
  rw [ho, Option.some.injEq] at ho'; subst ho'
  rw [hi, Option.some.injEq] at hi'; subst hi'
  exact hp

theorem boxOneWriter_of_elems (hlayout : ∀ sz, ∃ layout, (S.spec sz).Layout = some layout)
    (hpair : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.BoxOneWriterElems S E.writes[n₁] E.writes[n₂])
    (hpad : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.BoxOneWriterPadding S E.writes[n₁] E.writes[n₂]) : E.BoxOneWriter S := by
  intro L M₀ sz s i cuts hL hT hM hSp hp hcuts hplaced w₁ hw₁ w₂ hw₂ cid cid' t t' iter₁ iter₂ box₁ box₂ a₁ a₂
    hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ hmeet
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  obtain ⟨layout, hl⟩ := hlayout sz
  rcases box_writes_share_elementL S E (hwl w₁ hw₁) (hwl w₂ hw₂) hmem hapart hobuf
      hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ hmeet hl with
    ⟨o, ho, hview, idx₁, hi₁, hsh₁, idx₂, hi₂, hsh₂, k₁, hk₁, k₂, hk₂, he⟩ |
    ⟨o₁, ho₁, o₂, ho₂, idx₁, hi₁, hpad₁, idx₂, hi₂, hpad₂⟩
  · have hrun : idx₂ = idx₁ ∧ w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes := by
      obtain ⟨n₁, h₁, rfl⟩ := List.getElem_of_mem hw₁
      obtain ⟨n₂, h₂, rfl⟩ := List.getElem_of_mem hw₂
      rcases Nat.le_total n₁ n₂ with hle | hle
      · exact hpair n₁ n₂ h₁ h₂ hle L M₀ sz s i cuts hL hT hM hSp hp hcuts layout hl o ho hview
          cid cid' t t' iter₁ iter₂ box₁ box₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
      · exact boxOneWriterElems_symmL S E (hpair n₂ n₁ h₂ h₁ hle) L M₀ sz s i cuts hL hT hM hSp hp hcuts layout hl o ho hview
          cid cid' t t' iter₁ iter₂ box₁ box₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
    obtain ⟨hidx, hsp, hb⟩ := hrun
    have hind : w₂.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ =
        w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ := by
      rw [hi₁, hi₂, hidx]
    refine ⟨?_, hb, .inl ⟨hsp, hview, hind⟩⟩
    have hsh : ∀ o', layout.outputs[w₁.elem.view]? = some o' →
        ∀ idx, w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ = some idx →
          o'.shape.InShape (bumpLast idx 0) := by
      intro o' ho' idx hidx'
      rw [ho, Option.some.injEq] at ho'; subst ho'
      rw [hi₁, Option.some.injEq] at hidx'; subst hidx'
      exact hsh₁ 0 (by omega)
    rw [box_writes_same_firstL S E (hwl w₁ hw₁) (hwl w₂ hw₂) hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ hview hind hl hsh]
  · have hplaced' : E.BoxWritesPlaced S L M₀ sz s i cuts := ⟨hmem, hapart, hobuf, hwl⟩
    have hrp₁ := boxRunsOverPadding_ofL S hl ho₁ hi₁ hpad₁
    have hrp₂ := boxRunsOverPadding_ofL S hl ho₂ hi₂ hpad₂
    obtain ⟨n₁, h₁, rfl⟩ := List.getElem_of_mem hw₁
    obtain ⟨n₂, h₂, rfl⟩ := List.getElem_of_mem hw₂
    rcases Nat.le_total n₁ n₂ with hle | hle
    · obtain ⟨ha, hb⟩ := hpad n₁ n₂ h₁ h₂ hle L M₀ sz s i cuts hL hT hM hSp hp hcuts hplaced' layout hl o₁ ho₁ o₂ ho₂
        cid cid' t t' iter₁ iter₂ box₁ box₂ a₁ a₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ idx₁ hi₁ hpad₁ idx₂ hi₂ hpad₂ hmeet
      exact ⟨ha, hb, .inr ⟨hrp₁, hrp₂⟩⟩
    · obtain ⟨ha, hb⟩ := hpad n₂ n₁ h₂ h₁ hle L M₀ sz s i cuts hL hT hM hSp hp hcuts hplaced' layout hl o₂ ho₂ o₁ ho₁
        cid' cid t' t iter₂ iter₁ box₂ box₁ a₂ a₁ hg' hg hit₂ hit₁ hb₂ hb₁ hg₂ hg₁ ha₂ ha₁ idx₂ hi₂ hpad₂ idx₁ hi₁ hpad₁
        (hmeet.elim (fun h => .inl h.symm) fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩)
      exact ⟨ha.symm, hb.symm, .inr ⟨hrp₁, hrp₂⟩⟩

/-- General `BoxOneWriter` composition deriving the layout directly from `LoweredSpec.pre`
(so it applies to multi-mode specs whose `Layout` is `none` on unsupported modes). -/
theorem boxOneWriter_of_elems_pre
    (hpair : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.BoxOneWriterElems S E.writes[n₁] E.writes[n₂])
    (hpad : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.BoxOneWriterPadding S E.writes[n₁] E.writes[n₂]) : E.BoxOneWriter S := by
  intro L M₀ sz s i cuts hL hT hM hSp hp hcuts hplaced w₁ hw₁ w₂ hw₂ cid cid' t t' iter₁ iter₂ box₁ box₂ a₁ a₂
    hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ hmeet
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  have hlay : ∃ layout, (S.spec sz).Layout = some layout := by
    cases h : (S.spec sz).Layout with
    | none => simp [LoweredSpec.of, h] at hp
    | some layout => exact ⟨layout, rfl⟩
  obtain ⟨layout, hl⟩ := hlay
  rcases box_writes_share_elementL S E (hwl w₁ hw₁) (hwl w₂ hw₂) hmem hapart hobuf
      hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ hmeet hl with
    ⟨o, ho, hview, idx₁, hi₁, hsh₁, idx₂, hi₂, hsh₂, k₁, hk₁, k₂, hk₂, he⟩ |
    ⟨o₁, ho₁, o₂, ho₂, idx₁, hi₁, hpad₁, idx₂, hi₂, hpad₂⟩
  · have hrun : idx₂ = idx₁ ∧ w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes := by
      obtain ⟨n₁, h₁, rfl⟩ := List.getElem_of_mem hw₁
      obtain ⟨n₂, h₂, rfl⟩ := List.getElem_of_mem hw₂
      rcases Nat.le_total n₁ n₂ with hle | hle
      · exact hpair n₁ n₂ h₁ h₂ hle L M₀ sz s i cuts hL hT hM hSp hp hcuts layout hl o ho hview
          cid cid' t t' iter₁ iter₂ box₁ box₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
      · exact boxOneWriterElems_symmL S E (hpair n₂ n₁ h₂ h₁ hle) L M₀ sz s i cuts hL hT hM hSp hp hcuts layout hl o ho hview
          cid cid' t t' iter₁ iter₂ box₁ box₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
    obtain ⟨hidx, hsp, hb⟩ := hrun
    have hind : w₂.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ =
        w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ := by
      rw [hi₁, hi₂, hidx]
    refine ⟨?_, hb, .inl ⟨hsp, hview, hind⟩⟩
    have hsh : ∀ o', layout.outputs[w₁.elem.view]? = some o' →
        ∀ idx, w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ = some idx →
          o'.shape.InShape (bumpLast idx 0) := by
      intro o' ho' idx hidx'
      rw [ho, Option.some.injEq] at ho'; subst ho'
      rw [hi₁, Option.some.injEq] at hidx'; subst hidx'
      exact hsh₁ 0 (by omega)
    rw [box_writes_same_firstL S E (hwl w₁ hw₁) (hwl w₂ hw₂) hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ hview hind hl hsh]
  · have hplaced' : E.BoxWritesPlaced S L M₀ sz s i cuts := ⟨hmem, hapart, hobuf, hwl⟩
    have hrp₁ := boxRunsOverPadding_ofL S hl ho₁ hi₁ hpad₁
    have hrp₂ := boxRunsOverPadding_ofL S hl ho₂ hi₂ hpad₂
    obtain ⟨n₁, h₁, rfl⟩ := List.getElem_of_mem hw₁
    obtain ⟨n₂, h₂, rfl⟩ := List.getElem_of_mem hw₂
    rcases Nat.le_total n₁ n₂ with hle | hle
    · obtain ⟨ha, hb⟩ := hpad n₁ n₂ h₁ h₂ hle L M₀ sz s i cuts hL hT hM hSp hp hcuts hplaced' layout hl o₁ ho₁ o₂ ho₂
        cid cid' t t' iter₁ iter₂ box₁ box₂ a₁ a₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ idx₁ hi₁ hpad₁ idx₂ hi₂ hpad₂ hmeet
      exact ⟨ha, hb, .inr ⟨hrp₁, hrp₂⟩⟩
    · obtain ⟨ha, hb⟩ := hpad n₂ n₁ h₂ h₁ hle L M₀ sz s i cuts hL hT hM hSp hp hcuts hplaced' layout hl o₂ ho₂ o₁ ho₁
        cid' cid t' t iter₂ iter₁ box₂ box₁ a₂ a₁ hg' hg hit₂ hit₁ hb₂ hb₁ hg₂ hg₁ ha₂ ha₁ idx₂ hi₂ hpad₂ idx₁ hi₁ hpad₁
        (hmeet.elim (fun h => .inl h.symm) fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩)
      exact ⟨ha.symm, hb.symm, .inr ⟨hrp₁, hrp₂⟩⟩

/-- General `BoxOneWriter` composition when every guarded write lands on at least one in-shape
element, deriving the layout from `LoweredSpec.pre`. -/
theorem boxOneWriter_of_elems_noPadding_pre
    (hpair : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.BoxOneWriterElems S E.writes[n₁] E.writes[n₂])
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
      E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter box : Nat), InGrid L E.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k)) :
    E.BoxOneWriter S := by
  refine E.boxOneWriter_of_elems_pre S hpair ?_
  intro n₁ n₂ h₁ h₂ _ L M₀ sz s i cuts hL hT hM hSp hpre hcuts _ layout hlay o₁ ho₁ _ _
    cid _ t _ iter₁ _ box₁ _ _ _ hg _ hit₁ _ hb₁ _ hg₁ _ _ _ idx₁ hi₁ hpad₁ _ _ _ _
  obtain ⟨k, hk, hsh⟩ :=
    hnopad E.writes[n₁] (List.getElem_mem h₁) L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o₁ ho₁ cid t iter₁ box₁ hg hit₁ hb₁ hg₁ idx₁ hi₁
  exact absurd hsh (hpad₁ k hk)

/-- General `BoxOneWriter` composition when every guarded write lands on at least one in-shape element. -/
theorem boxOneWriter_of_elems_noPadding (hlayout : ∀ sz, ∃ layout, (S.spec sz).Layout = some layout)
    (hpair : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.BoxOneWriterElems S E.writes[n₁] E.writes[n₂])
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
      E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter box : Nat), InGrid L E.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k)) :
    E.BoxOneWriter S := by
  refine E.boxOneWriter_of_elems S hlayout hpair ?_
  intro n₁ n₂ h₁ h₂ _ L M₀ sz s i cuts hL hT hM hSp hpre hcuts _ layout hlay o₁ ho₁ _ _
    cid _ t _ iter₁ _ box₁ _ _ _ hg _ hit₁ _ hb₁ _ hg₁ _ _ _ idx₁ hi₁ hpad₁ _ _ _ _
  obtain ⟨k, hk, hsh⟩ :=
    hnopad E.writes[n₁] (List.getElem_mem h₁) L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o₁ ho₁ cid t iter₁ box₁ hg hit₁ hb₁ hg₁ idx₁ hi₁
  exact absurd hsh (hpad₁ k hk)

/-- General `BoxOutputPlaces` theorem when every guarded write lands on at least one in-shape element. -/
theorem boxOutputPlaces_of_noPadding
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
      E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter box : Nat), InGrid L E.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k)) :
    E.BoxOutputPlaces S := by
  intro L M₀ M₁ sz s i cuts hL hT hM hSp hpre hcuts hplaced hcells hpres layout hlay view hview f_layout hf_layout idx
  obtain ⟨hmem, hapart, _, hwl⟩ := hplaced
  obtain ⟨k', hk'_lt, rfl⟩ := List.getElem_of_mem hview
  have hk' : layout.outputs[k']? = some layout.outputs[k'] := List.getElem?_eq_some_iff.mpr ⟨hk'_lt, rfl⟩
  apply eval_eq_of_cellsRead S.binding S.params L M₁ M₀
  intro c hc hc0
  have hc_expr : c ∈ cellsRead S.binding S.params L M₀ ((layout.outputs[k']).expr idx) := by
    simpa [TensorLayout.expr, hf_layout] using hc
  have hc_pos := Width.bytes_pos c.2
  obtain ⟨_, hc64⟩ := (hcells layout hlay).2 layout.outputs[k'] hview idx c hc_expr
  apply hpres c.1.toNat c.2
  intro w hw cid t iter box ⟨hg, hit, hbox, hgd, start, hstart, hlt1, hlt2⟩
  obtain ⟨-, hland⟩ := hwl w hw cid t hg
  obtain ⟨o, ho, fo, hfo, widx, hwidx, s', hs', hspan, -, hrun⟩ := hland iter hit box hbox hgd layout hlay
  rw [hstart, Option.some.injEq] at hs'; subst hs'
  obtain ⟨m, hms, hmc, hm_eq⟩ : ∃ m, start ≤ m ∧ c.1 ≤ m ∧ (m = start ∨ m = c.1) :=
    ⟨max start c.1, le_max_left _ _, le_max_right _ _, max_choice start c.1⟩
  rcases hrun with hrun | ⟨-, hpad⟩
  · have hrc := run_cellsL S hfo ((hmem layout hlay).2 o (List.mem_of_getElem? ho)) hrun
    obtain ⟨ha0, ha64, hpos⟩ := run_addr_rangeL hrc hspan
    obtain ⟨j, hj, p, wt, ⟨e, -, hcell⟩, hp0, hp1⟩ := elem_of_byteL hrc hspan hms (by omega) (by omega)
    have hdisj := (hapart layout hlay w.elem.view o ho e p wt hcell).2.2.2 k' layout.outputs[k'] hk' idx c hc_expr
    omega
  · obtain ⟨k, hk, hsh⟩ := hnopad w hw L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o ho cid t iter box hg hit hbox hgd widx hwidx
    exact absurd hsh (hpad k hk).1

/-- Full TMA/box-aware Structural Correctness Bundle for `E` against `S` under optional `Safe`. -/
structure BoxAllStructuralUnder (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop) : Prop where
  view_forms : S.HasViewForms
  output_places : ∀ L M₀ M₁ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → E.BoxWritesPlaced S L M₀ sz s i cuts →
    CellsReadInMemory (S.spec sz) S.params S.binding L M₀ → E.BoxPreservesUnwritten L M₀ M₁ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
          eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx])
  cuts_hold : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ cl ∈ E.cutLines, E.CutLineHoldsAt L M₀ cuts cl
  writes_land : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ w ∈ E.writes, E.BoxWriteEventLands S L M₀ sz s i cuts w
  read_events_land : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ r ∈ E.reads, E.BoxReadEventLands S L M₀ sz s i cuts r
  one_writer : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → E.BoxWritesPlaced S L M₀ sz s i cuts →
    ∀ w₁ ∈ E.writes, E.BoxOneWriterWith S L M₀ sz s i cuts w₁
  elements_written : ∀ k : Nat, E.isAtomicAccumView k = false →
    ∀ L M₀ sz s i cuts, Safe L M₀ sz →
      E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter box,
          w.boxWriterAt L M₀ cuts idx.toInts = some (cid, t, iter, box) ∧ InGrid L E.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          InBox w.boxElems box ∧
          HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

/-- Unconditional full TMA/box-aware Structural Correctness Bundle (`Safe := True`). -/
abbrev BoxAllStructural : Prop := E.BoxAllStructuralUnder S (fun _ _ _ => True)

theorem BoxAllStructural.of_goals
    (hvf : S.HasViewForms)
    (hop : E.BoxOutputPlaces S)
    (hch : ∀ L M₀ sz s i cuts, E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts → ∀ cl ∈ E.cutLines, E.CutLineHoldsAt L M₀ cuts cl)
    (hwl : E.BoxWritesLand S)
    (hrl : E.BoxReadEventsLand S)
    (how : E.BoxOneWriter S)
    (hew : E.BoxElementsWritten S) : E.BoxAllStructural S where
  view_forms := hvf
  output_places := fun L M₀ M₁ sz s i cuts _ => hop L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => hch L M₀ sz s i cuts
  writes_land := fun L M₀ sz s i cuts _ => hwl L M₀ sz s i cuts
  read_events_land := fun L M₀ sz s i cuts _ => hrl L M₀ sz s i cuts
  one_writer := fun L M₀ sz s i cuts _ => how L M₀ sz s i cuts
  elements_written := fun k hk L M₀ sz s i cuts _ => hew k hk L M₀ sz s i cuts

end StructuralSummary
end BoxStructural

/-! ## 6. Nested-Loop + TMA Box Structural Certificates (`LoopSummary.outers`) -/

section NestedBoxStructural
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Bind outer loop iterations `ks` to `Var.iter d, Var.iter (d + 1), ...`, outermost first. -/
def LoopSummary.bindOuters (env : Var → Option (Val 𝕜)) : List ℕ → Nat → Var → Option (Val 𝕜)
  | [], _ => env
  | k :: ks, d => LoopSummary.bindOuters (fun v => if v = .iter d then some (.int k) else env v) ks (d + 1)

/-- Outer loop iteration bounds: `ks` matches `outers` in length and each `k < trips` in the
enclosing outer iterations. -/
def LoopSummary.InOuters (M₀ : Mem 𝕜) :
    List (Nat × SymTerm × SymTerm) → (Var → Option (Val 𝕜)) → List ℕ → Nat → Prop
  | [], _, ks, _ => ks = []
  | (_, trips, _) :: rest, env, k :: ks, d =>
    (∃ n, evalInt env M₀ trips = some n ∧ (k : ℤ) < n) ∧
    LoopSummary.InOuters M₀ rest (fun v => if v = .iter d then some (.int k) else env v) ks (d + 1)
  | _ :: _, _, [], _ => False

/-- Outer loop trip-count validity obligations under the enclosing outer iterations. -/
def LoopSummary.OutersCounted (M₀ : Mem 𝕜) :
    List (Nat × SymTerm × SymTerm) → (Var → Option (Val 𝕜)) → Nat → Prop
  | [], _, _ => True
  | (_, trips, tripsHold) :: rest, env, d =>
    HoldsIn env M₀ tripsHold ∧
    ∀ k : ℕ, (∃ n, evalInt env M₀ trips = some n ∧ (k : ℤ) < n) →
      LoopSummary.OutersCounted M₀ rest (fun v => if v = .iter d then some (.int k) else env v) (d + 1)

/-- Environment for a thread `(cid, t)` at outer loop iterations `outers`, innermost loop iteration
`iter`, and TMA box element `box`. When `outers = []`, definitionally equal to `cutIterBoxEnv`. -/
def cutNestedIterBoxEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (outers : List ℕ) (iter : Nat) (boxElems : Option Nat) (box : Nat) :
    Var → Option (Val 𝕜) :=
  boxEnvAt boxElems (LoopSummary.envAt l? (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers 0) iter) box

/-- Nested-loop outer iterations of `l?` (`outers = []` when `l? = none`). -/
def LoopSummary.InOuterLoops (l? : Option LoopSummary) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (outers : List ℕ) : Prop :=
  match l? with
  | none => outers = []
  | some l => LoopSummary.InOuters M₀ l.outers env outers 0

/-- Nested-loop trip-count validity for all outer loops and the innermost loop of `l?`. -/
def LoopSummary.NestedTripsCounted (l? : Option LoopSummary) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : Prop :=
  match l? with
  | none => True
  | some l =>
    LoopSummary.OutersCounted M₀ l.outers env 0 ∧
    ∀ outers, LoopSummary.InOuters M₀ l.outers env outers 0 →
      LoopSummary.TripsCounted (some l) (LoopSummary.bindOuters env outers 0) M₀

/-- Global read `r` lands on its lifted run of input view elements (or buffer padding cells) at
every grid thread, outer loop iterations, inner loop iteration, and TMA box element where it runs. -/
def StructuralSummary.NestedBoxReadEventLands (S : MemSpec 𝕜) (E : StructuralSummary)
    (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz)
    (cuts : CutVal) (r : ReadEventSummary) : Prop :=
  match r.lift with
  | .memory => True
  | .unlifted _ => False
  | .elems elem span =>
    ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
      LoopSummary.NestedTripsCounted r.loop (cutThreadEnv cuts L cid t) M₀ ∧
      ∀ outers, LoopSummary.InOuterLoops r.loop (cutThreadEnv cuts L cid t) M₀ outers →
        ∀ iter, LoopSummary.InIteration r.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers 0) M₀ iter →
          ∀ box, InBox r.boxElems box →
            HoldsIn (cutNestedIterBoxEnv cuts L cid t r.loop outers iter r.boxElems box) M₀ r.guard →
            ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.inputs[elem.view]? = some view ∧
              ∃ f_layout, view.f_layout = some f_layout ∧
              ∃ idx, elem.indicesAt (cutNestedIterBoxEnv cuts L cid t r.loop outers iter r.boxElems box) M₀ = some idx ∧
              ∃ start, evalInt (cutNestedIterBoxEnv cuts L cid t r.loop outers iter r.boxElems box) M₀ r.addr = some start ∧
                0 < span ∧
                ∀ j < span, ((view.hasBuffer S.binding S.params L ∧
                    ∃ p w_t, view.BufferCell S.params S.binding L p w_t ∧ span * w_t.bytes = r.bytes ∧
                      start = (p - j * w_t.bytes) % 2 ^ 64) ∨
                  view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
                  ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
                    target.ptxWidth = some w_t ∧ span * w_t.bytes = r.bytes ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
                    (span = 1 ∨ (p - j * w_t.bytes) % r.bytes = 0 ∧ (∃ f, target = .float f) ∧
                      ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x))

def StructuralSummary.NestedBoxReadEventsLand (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ r ∈ E.reads, E.NestedBoxReadEventLands S L M₀ sz s i cuts r

/-- Spec views are well-formed whenever a layout is present: inputs exact, outputs have `f_layout`
and reflexive tolerance. Generalizes `ViewForms` to multi-mode specs whose `Layout` is `none` on
unsupported modes (where `LoweredSpec.pre` is `False`). -/
def HasViewFormsOfLayout (S : MemSpec 𝕜) : Prop :=
  ∀ (sz : S.Sizes) layout, (S.spec sz).Layout = some layout →
    (∀ view ∈ layout.inputs, view.tolerance = none) ∧
    ∀ view ∈ layout.outputs, view.f_layout.isSome ∧ view.tolerance.all Tolerance.MetByEqual = true

/-- Every element of non-atomic output view `k` is written by some guarded write event at some
valid grid thread, loop iteration, and TMA box element. -/
def StructuralSummary.NestedBoxElementsWrittenOn (S : MemSpec 𝕜) (E : StructuralSummary) (k : Nat) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
      ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter box,
        InGrid L E.ntid cid t ∧
        LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
        InBox w.boxElems box ∧
        HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
        runPos idx.toInts w.span < w.span ∧
        (w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀).map
          (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

def StructuralSummary.NestedBoxElementsWritten (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ k : Nat, E.isAtomicAccumView k = false → E.NestedBoxElementsWrittenOn S k

/-- Full Structural Correctness Bundle for persistent / nested-loop TMA kernels (writes at outer
or single loop depth, reads at arbitrary loop nesting depth via `LoopSummary.outers`). -/
structure StructuralSummary.NestedBoxAllStructural (S : MemSpec 𝕜) (E : StructuralSummary) : Prop where
  view_forms : HasViewFormsOfLayout S
  output_places : E.BoxOutputPlaces S
  cuts_hold : ∀ L M₀ sz s i cuts,
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ cl ∈ E.cutLines, E.CutLineHoldsAt L M₀ cuts cl
  writes_land : E.BoxWritesLand S
  read_events_land : E.NestedBoxReadEventsLand S
  one_writer : E.BoxOneWriter S
  elements_written : E.NestedBoxElementsWritten S

/-- View-form well-formedness when some output views are pure value views (e.g. unchanged state
views without `f_layout`): inputs have no tolerance, all outputs have `MetByEqual` tolerance, and
every output view actually written by `E.writes` has a concrete `f_layout`. -/
def HasWrittenViewFormsOfLayout (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ (sz : S.Sizes) layout, (S.spec sz).Layout = some layout →
    (∀ view ∈ layout.inputs, view.tolerance = none) ∧
    (∀ view ∈ layout.outputs, view.tolerance.all Tolerance.MetByEqual = true) ∧
    (∀ w ∈ E.writes, ∀ view, layout.outputs[w.elem.view]? = some view → view.f_layout.isSome)

/-- Every non-workspace, non-atomic output element of view `k` is either written by a valid guarded
write event in `E.writes`, or belongs to an unwritten state view whose memory expression and spec
value are unchanged from a matching input view. -/
def StructuralSummary.NestedBoxPresentElementsWrittenOn (S : MemSpec 𝕜) (E : StructuralSummary)
    (k : Nat) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
      view.workspace = false →
      ∀ idx : view.shape.Index,
        Spec.Lowering.absent (𝕜 := 𝕜)
          (view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[idx] = false →
        (∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter box,
          InGrid L E.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          InBox w.boxElems box ∧
          HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts) ∨
        ((∀ w ∈ E.writes, w.elem.view ≠ k) ∧
          ∃ inView ∈ layout.inputs, ∃ hsh : inView.shape = view.shape,
            (∀ M : Mem 𝕜, eval S.binding S.params L M (view.var[idx]) =
              eval S.binding S.params L M (inView.var[hsh ▸ idx])) ∧
            (∀ f_out f_in, view.f_layout = some f_out → inView.f_layout = some f_in →
              ∀ M : Mem 𝕜, eval S.binding S.params L M (view.var[idx] + f_out[idx]) =
                eval S.binding S.params L M (inView.var[hsh ▸ idx] + f_in[hsh ▸ idx])) ∧
            HEq (view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[idx]
                (inView.tensor (s, i))[hsh ▸ idx])

def StructuralSummary.NestedBoxPresentElementsWritten (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ k : Nat, E.isAtomicAccumView k = false → E.NestedBoxPresentElementsWrittenOn S k

/-- Full Structural Correctness Bundle for persistent / nested-loop TMA kernels with workspace
and/or unchanged state output views. -/
structure StructuralSummary.NestedBoxPresentAllStructural (S : MemSpec 𝕜) (E : StructuralSummary) : Prop where
  view_forms : HasWrittenViewFormsOfLayout S E
  output_places : E.BoxOutputPlaces S
  cuts_hold : ∀ L M₀ sz s i cuts,
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ cl ∈ E.cutLines, E.CutLineHoldsAt L M₀ cuts cl
  writes_land : E.BoxWritesLand S
  read_events_land : E.NestedBoxReadEventsLand S
  one_writer : E.BoxOneWriter S
  elements_written : E.NestedBoxPresentElementsWritten S

/-- Loop-0 iteration environment extended with `cuts` (binds `Var.iter 0 ↦ iter` for persistent-loop cuts). -/
abbrev cutIter0Env (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t iter : Nat) : Var → Option (Val 𝕜) :=
  fun v => match v with
  | .iter 0 => some (.int iter)
  | _ => cutThreadEnv cuts L cid t v

/-- Cut valuation `cuts` satisfies all asserted cut facts in `E.cutFacts` across every grid thread
and every 64-bit loop-0 iteration `iter < 2 ^ 64` (non-vacuous for persistent-loop cuts referencing `Var.iter 0`). -/
def StructuralSummary.IterCutValSatisfies (E : StructuralSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (cuts : CutVal) : Prop :=
  ∀ f ∈ E.cutFacts, ∀ (cid : Dim3) (t iter : Nat), InGrid L E.ntid cid t → iter < 2 ^ 64 →
    HoldsIn (cutIter0Env cuts L cid t iter) M₀ f

/-- Loop-0 cut obligation on a single `CutLineSummary` for every 64-bit iteration `iter < 2 ^ 64`. -/
def StructuralSummary.IterCutLineHoldsAt (E : StructuralSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (cuts : CutVal) (cl : CutLineSummary) : Prop :=
  ∀ (cid : Dim3) (t iter : Nat), InGrid L E.ntid cid t → iter < 2 ^ 64 →
    HoldsIn (cutIter0Env cuts L cid t iter) M₀ cl.runs →
    (isValueCutCall cl.call = true →
      ∀ raw ∈ cl.rawVals, ∃ z, evalInt (cutIter0Env cuts L cid t iter) M₀ raw = some z ∧ 0 ≤ z ∧ z < 2 ^ cl.width.bits) ∧
    (∀ h ∈ cl.rawHolds, HoldsIn (cutIter0Env cuts L cid t iter) M₀ h)

def StructuralSummary.IterBoxOutputPlaces (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.IterCutValSatisfies L M₀ cuts →
    E.BoxWritesPlaced S L M₀ sz s i cuts →
    CellsReadInMemory (S.spec sz) S.params S.binding L M₀ →
    E.BoxPreservesUnwritten L M₀ M₁ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
          eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx])

def StructuralSummary.IterBoxWritesLand (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.IterCutValSatisfies L M₀ cuts →
    ∀ w ∈ E.writes, E.BoxWriteEventLands S L M₀ sz s i cuts w

def StructuralSummary.IterNestedBoxReadEventsLand (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.IterCutValSatisfies L M₀ cuts →
    ∀ r ∈ E.reads, E.NestedBoxReadEventLands S L M₀ sz s i cuts r

def StructuralSummary.IterBoxOneWriter (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.IterCutValSatisfies L M₀ cuts →
    E.BoxWritesPlaced S L M₀ sz s i cuts → ∀ w₁ ∈ E.writes, E.BoxOneWriterWith S L M₀ sz s i cuts w₁

def StructuralSummary.IterBoxOneWriterElems (S : MemSpec 𝕜) (E : StructuralSummary)
    (w₁ w₂ : WriteEventSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.IterCutValSatisfies L M₀ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w₁.elem.view]? = some o →
    w₂.elem.view = w₁.elem.view →
    ∀ (cid cid' : Dim3) (t t' iter₁ iter₂ box₁ box₂ : Nat),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    LoopSummary.InIteration w₁.loop (cutThreadEnv cuts L cid t) M₀ iter₁ →
    LoopSummary.InIteration w₂.loop (cutThreadEnv cuts L cid' t') M₀ iter₂ →
    InBox w₁.boxElems box₁ → InBox w₂.boxElems box₂ →
    HoldsIn (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.guard →
    HoldsIn (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.guard →
    ∀ idx₁, w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ = some idx₁ →
      (∀ k < w₁.span, o.shape.InShape (bumpLast idx₁ k)) →
    ∀ idx₂, w₂.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ = some idx₂ →
      (∀ k < w₂.span, o.shape.InShape (bumpLast idx₂ k)) →
    ∀ k₁ < w₁.span, ∀ k₂ < w₂.span, bumpLast idx₁ k₁ = bumpLast idx₂ k₂ →
    idx₂ = idx₁ ∧ w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes

def StructuralSummary.IterBoxOneWriterPadding (S : MemSpec 𝕜) (E : StructuralSummary)
    (w₁ w₂ : WriteEventSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.IterCutValSatisfies L M₀ cuts →
    E.BoxWritesPlaced S L M₀ sz s i cuts → ∀ layout, (S.spec sz).Layout = some layout →
    ∀ o₁, layout.outputs[w₁.elem.view]? = some o₁ → ∀ o₂, layout.outputs[w₂.elem.view]? = some o₂ →
    ∀ (cid cid' : Dim3) (t t' iter₁ iter₂ box₁ box₂ : Nat) (a₁ a₂ : ℤ),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    LoopSummary.InIteration w₁.loop (cutThreadEnv cuts L cid t) M₀ iter₁ →
    LoopSummary.InIteration w₂.loop (cutThreadEnv cuts L cid' t') M₀ iter₂ →
    InBox w₁.boxElems box₁ → InBox w₂.boxElems box₂ →
    HoldsIn (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.guard →
    HoldsIn (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.guard →
    evalInt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ w₁.addr = some a₁ →
    evalInt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ w₂.addr = some a₂ →
    ∀ idx₁, w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ = some idx₁ →
      (∀ k < w₁.span, ¬ o₁.shape.InShape (bumpLast idx₁ k)) →
    ∀ idx₂, w₂.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ = some idx₂ →
      (∀ k < w₂.span, ¬ o₂.shape.InShape (bumpLast idx₂ k)) →
    a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes) →
    a₂.toNat = a₁.toNat ∧ w₂.bytes = w₁.bytes

theorem StructuralSummary.iterBoxOneWriterElems_of_span_one (S : MemSpec 𝕜) (E : StructuralSummary)
    {w₁ w₂ : WriteEventSummary}
    (hsp₁ : w₁.span = 1) (hsp₂ : w₂.span = 1) (hb : w₂.bytes = w₁.bytes) :
    E.IterBoxOneWriterElems S w₁ w₂ := by
  intro L M₀ sz s i cuts _ _ _ _ _ _ layout _ o _ _ cid cid' t t' iter₁ iter₂ box₁ box₂
    _ _ _ _ _ _ _ _ idx₁ _ _ idx₂ _ _ k₁ hk₁ k₂ hk₂ he
  have hk10 : k₁ = 0 := by omega
  have hk20 : k₂ = 0 := by omega
  subst hk10; subst hk20
  rw [bumpLast_zero_eq, bumpLast_zero_eq] at he
  exact ⟨he.symm, hsp₂.trans hsp₁.symm, hb⟩

theorem StructuralSummary.iterBoxOneWriter_of_elems_pre (S : MemSpec 𝕜) (E : StructuralSummary)
    (hpair : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.IterBoxOneWriterElems S E.writes[n₁] E.writes[n₂])
    (hpad : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.IterBoxOneWriterPadding S E.writes[n₁] E.writes[n₂]) : E.IterBoxOneWriter S := by
  intro L M₀ sz s i cuts hL hT hM hSp hp hcuts hplaced w₁ hw₁ w₂ hw₂ cid cid' t t' iter₁ iter₂ box₁ box₂ a₁ a₂
    hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ hmeet
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  have hlay : ∃ layout, (S.spec sz).Layout = some layout := by
    cases h : (S.spec sz).Layout with
    | none => simp [LoweredSpec.of, h] at hp
    | some layout => exact ⟨layout, rfl⟩
  obtain ⟨layout, hl⟩ := hlay
  rcases box_writes_share_elementL S E (hwl w₁ hw₁) (hwl w₂ hw₂) hmem hapart hobuf
      hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ hmeet hl with
    ⟨o, ho, hview, idx₁, hi₁, hsh₁, idx₂, hi₂, hsh₂, k₁, hk₁, k₂, hk₂, he⟩ |
    ⟨o₁, ho₁, o₂, ho₂, idx₁, hi₁, hpad₁, idx₂, hi₂, hpad₂⟩
  · have hrun : idx₂ = idx₁ ∧ w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes := by
      obtain ⟨n₁, h₁, rfl⟩ := List.getElem_of_mem hw₁
      obtain ⟨n₂, h₂, rfl⟩ := List.getElem_of_mem hw₂
      rcases Nat.le_total n₁ n₂ with hle | hle
      · exact hpair n₁ n₂ h₁ h₂ hle L M₀ sz s i cuts hL hT hM hSp hp hcuts layout hl o ho hview
          cid cid' t t' iter₁ iter₂ box₁ box₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
      · have hsym := hpair n₂ n₁ h₂ h₁ hle L M₀ sz s i cuts hL hT hM hSp hp hcuts layout hl o (hview ▸ ho) hview.symm
          cid' cid t' t iter₂ iter₁ box₂ box₁ hg' hg hit₂ hit₁ hb₂ hb₁ hg₂ hg₁ idx₂ hi₂ hsh₂ idx₁ hi₁ hsh₁ k₂ hk₂ k₁ hk₁ he.symm
        exact ⟨hsym.1.symm, hsym.2.1.symm, hsym.2.2.symm⟩
    obtain ⟨hidx, hsp, hb⟩ := hrun
    have hind : w₂.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w₂.loop iter₂ w₂.boxElems box₂) M₀ =
        w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ := by
      rw [hi₁, hi₂, hidx]
    refine ⟨?_, hb, .inl ⟨hsp, hview, hind⟩⟩
    have hsh : ∀ o', layout.outputs[w₁.elem.view]? = some o' →
        ∀ idx, w₁.elem.indicesAt (cutIterBoxEnv cuts L cid t w₁.loop iter₁ w₁.boxElems box₁) M₀ = some idx →
          o'.shape.InShape (bumpLast idx 0) := by
      intro o' ho' idx hidx'
      rw [ho, Option.some.injEq] at ho'; subst ho'
      rw [hi₁, Option.some.injEq] at hidx'; subst hidx'
      exact hsh₁ 0 (by omega)
    rw [box_writes_same_firstL S E (hwl w₁ hw₁) (hwl w₂ hw₂) hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ hview hind hl hsh]
  · have hplaced' : E.BoxWritesPlaced S L M₀ sz s i cuts := ⟨hmem, hapart, hobuf, hwl⟩
    have hrp₁ := boxRunsOverPadding_ofL S hl ho₁ hi₁ hpad₁
    have hrp₂ := boxRunsOverPadding_ofL S hl ho₂ hi₂ hpad₂
    obtain ⟨n₁, h₁, rfl⟩ := List.getElem_of_mem hw₁
    obtain ⟨n₂, h₂, rfl⟩ := List.getElem_of_mem hw₂
    rcases Nat.le_total n₁ n₂ with hle | hle
    · obtain ⟨ha, hb⟩ := hpad n₁ n₂ h₁ h₂ hle L M₀ sz s i cuts hL hT hM hSp hp hcuts hplaced' layout hl o₁ ho₁ o₂ ho₂
        cid cid' t t' iter₁ iter₂ box₁ box₂ a₁ a₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ idx₁ hi₁ hpad₁ idx₂ hi₂ hpad₂ hmeet
      exact ⟨ha, hb, .inr ⟨hrp₁, hrp₂⟩⟩
    · obtain ⟨ha, hb⟩ := hpad n₂ n₁ h₂ h₁ hle L M₀ sz s i cuts hL hT hM hSp hp hcuts hplaced' layout hl o₂ ho₂ o₁ ho₁
        cid' cid t' t iter₂ iter₁ box₂ box₁ a₂ a₁ hg' hg hit₂ hit₁ hb₂ hb₁ hg₂ hg₁ ha₂ ha₁ idx₂ hi₂ hpad₂ idx₁ hi₁ hpad₁
        (hmeet.elim (fun h => .inl h.symm) fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩)
      exact ⟨ha.symm, hb.symm, .inr ⟨hrp₁, hrp₂⟩⟩

theorem StructuralSummary.iterBoxOneWriter_of_elems_noPadding_pre (S : MemSpec 𝕜) (E : StructuralSummary)
    (hpair : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      E.IterBoxOneWriterElems S E.writes[n₁] E.writes[n₂])
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
      E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.IterCutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter box : Nat), InGrid L E.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k)) :
    E.IterBoxOneWriter S := by
  refine E.iterBoxOneWriter_of_elems_pre S hpair ?_
  intro n₁ n₂ h₁ h₂ _ L M₀ sz s i cuts hL hT hM hSp hpre hcuts _ layout hlay o₁ ho₁ _ _
    cid _ t _ iter₁ _ box₁ _ _ _ hg _ hit₁ _ hb₁ _ hg₁ _ _ _ idx₁ hi₁ hpad₁ _ _ _ _
  obtain ⟨k, hk, hsh⟩ :=
    hnopad E.writes[n₁] (List.getElem_mem h₁) L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o₁ ho₁ cid t iter₁ box₁ hg hit₁ hb₁ hg₁ idx₁ hi₁
  exact absurd hsh (hpad₁ k hk)

def StructuralSummary.IterNestedBoxPresentElementsWrittenOn (S : MemSpec 𝕜) (E : StructuralSummary)
    (k : Nat) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.IterCutValSatisfies L M₀ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
      view.workspace = false →
      ∀ idx : view.shape.Index,
        Spec.Lowering.absent (𝕜 := 𝕜)
          (view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[idx] = false →
        (∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter box,
          InGrid L E.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          InBox w.boxElems box ∧
          HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts) ∨
        ((∀ w ∈ E.writes, w.elem.view ≠ k) ∧
          ∃ inView ∈ layout.inputs, ∃ hsh : inView.shape = view.shape,
            (∀ M : Mem 𝕜, eval S.binding S.params L M (view.var[idx]) =
              eval S.binding S.params L M (inView.var[hsh ▸ idx])) ∧
            (∀ f_out f_in, view.f_layout = some f_out → inView.f_layout = some f_in →
              ∀ M : Mem 𝕜, eval S.binding S.params L M (view.var[idx] + f_out[idx]) =
                eval S.binding S.params L M (inView.var[hsh ▸ idx] + f_in[hsh ▸ idx])) ∧
            HEq (view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[idx]
                (inView.tensor (s, i))[hsh ▸ idx])

def StructuralSummary.IterNestedBoxPresentElementsWritten (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ k : Nat, E.isAtomicAccumView k = false → E.IterNestedBoxPresentElementsWrittenOn S k

/-- Full Structural Correctness Bundle for persistent-loop TMA kernels with loop-0 assert cuts,
workspace, and/or unchanged state output views. -/
structure StructuralSummary.IterNestedBoxPresentAllStructural (S : MemSpec 𝕜) (E : StructuralSummary) : Prop where
  view_forms : HasWrittenViewFormsOfLayout S E
  output_places : E.IterBoxOutputPlaces S
  cuts_hold : ∀ L M₀ sz s i cuts,
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.IterCutValSatisfies L M₀ cuts → ∀ cl ∈ E.cutLines, E.IterCutLineHoldsAt L M₀ cuts cl
  writes_land : E.IterBoxWritesLand S
  read_events_land : E.IterNestedBoxReadEventsLand S
  one_writer : E.IterBoxOneWriter S
  elements_written : E.IterNestedBoxPresentElementsWritten S

/-- Nested-loop write `w` runs at `(cid, t, outers, iter, box)` under `cuts` and overlaps `[a, a + n)`. -/
def WriteEventSummary.NestedBoxOverlaps (w : WriteEventSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (ntid : Nat) (cuts : CutVal) (cid : Dim3) (t : Nat) (outers : List ℕ) (iter box : Nat)
    (a n : Nat) : Prop :=
  InGrid L ntid cid t ∧
  LoopSummary.InOuterLoops w.loop (cutThreadEnv cuts L cid t) M₀ outers ∧
  LoopSummary.InIteration w.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers 0) M₀ iter ∧
  InBox w.boxElems box ∧
  HoldsIn (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.guard ∧
  ∃ start : ℤ, evalInt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.addr = some start ∧
    start.toNat < a + n ∧ a < start.toNat + w.bytes

/-- Memory `M₁` preserves every cell `(a, wc)` of `M₀` that no running nested-loop write in `E.writes` overlaps. -/
def StructuralSummary.NestedBoxPreservesUnwritten (E : StructuralSummary)
    (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (cuts : CutVal) : Prop :=
  ∀ (a : Nat) (wc : Width),
    (∀ w ∈ E.writes, ∀ cid t outers iter box, ¬ w.NestedBoxOverlaps L M₀ E.ntid cuts cid t outers iter box a wc.bytes) →
    MemRead.load M₁ a wc = MemRead.load M₀ a wc

/-- Global write `w` lands on its run of output elements (or disjoint padding buffer cells) at every
grid thread, outer loop iterations, inner loop iteration, and TMA box element where it executes. -/
def StructuralSummary.NestedBoxWriteEventLands (S : MemSpec 𝕜) (E : StructuralSummary)
    (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz)
    (cuts : CutVal) (w : WriteEventSummary) : Prop :=
  ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
    LoopSummary.NestedTripsCounted w.loop (cutThreadEnv cuts L cid t) M₀ ∧
    ∀ outers, LoopSummary.InOuterLoops w.loop (cutThreadEnv cuts L cid t) M₀ outers →
      ∀ iter, LoopSummary.InIteration w.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers 0) M₀ iter →
        ∀ box, InBox w.boxElems box →
          HoldsIn (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.guard →
          ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.outputs[w.elem.view]? = some view ∧
            ∃ f_layout, view.f_layout = some f_layout ∧
            ∃ idx, w.elem.indicesAt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ = some idx ∧
            ∃ start, evalInt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.addr = some start ∧
              0 < w.span ∧ (widthOfBytes w.bytes).isSome ∧
              ((∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
                ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
                  target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
                  (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) ∨
              (view.hasBuffer S.binding S.params L ∧ ∀ k < w.span, ¬ view.shape.InShape (bumpLast idx k) ∧
                ∃ p w_t, view.BufferCell S.params S.binding L p w_t ∧ w.span * w_t.bytes = w.bytes ∧
                  start = (p - k * w_t.bytes) % 2 ^ 64 ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
                  ∀ (k' : ℕ) (o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))), layout.outputs[k']? = some o →
                    ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt S.params S.binding L M₀ e q wo →
                      p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p))

def StructuralSummary.NestedBoxWritesLand (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ w ∈ E.writes, E.NestedBoxWriteEventLands S L M₀ sz s i cuts w

def StructuralSummary.NestedBoxWritesPlaced (S : MemSpec 𝕜) (E : StructuralSummary)
    (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal) : Prop :=
  ViewsInMemory (S.spec sz) S.params S.binding L M₀ ∧
    OutputsApart (S.spec sz) S.params S.binding S.stateViews L M₀ ∧
    OutputBuffersPlaced (S.spec sz) S.params S.binding S.stateViews L M₀ ∧
    ∀ w ∈ E.writes, E.NestedBoxWriteEventLands S L M₀ sz s i cuts w

def StructuralSummary.NestedBoxOutputPlaces (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.NestedBoxWritesPlaced S L M₀ sz s i cuts →
    CellsReadInMemory (S.spec sz) S.params S.binding L M₀ →
    E.NestedBoxPreservesUnwritten L M₀ M₁ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
          eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx])

def StructuralSummary.NestedBoxRunsOverPadding (S : MemSpec 𝕜) (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes)
    (cuts : CutVal) (w : WriteEventSummary) (cid : Dim3) (t : Nat) (outers : List ℕ) (iter box : Nat) : Prop :=
  ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
    ∀ idx, w.elem.indicesAt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ = some idx →
      ∀ k < w.span, ¬ o.shape.InShape (bumpLast idx k)

def StructuralSummary.NestedBoxOneWriterWith (S : MemSpec 𝕜) (E : StructuralSummary)
    (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz)
    (cuts : CutVal) (w₁ : WriteEventSummary) : Prop :=
  ∀ w₂ ∈ E.writes, ∀ (cid cid' : Dim3) (t t' : Nat) (outers₁ outers₂ : List ℕ)
    (iter₁ iter₂ box₁ box₂ : Nat) (a₁ a₂ : ℤ),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    LoopSummary.InOuterLoops w₁.loop (cutThreadEnv cuts L cid t) M₀ outers₁ →
    LoopSummary.InOuterLoops w₂.loop (cutThreadEnv cuts L cid' t') M₀ outers₂ →
    LoopSummary.InIteration w₁.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers₁ 0) M₀ iter₁ →
    LoopSummary.InIteration w₂.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid' t') outers₂ 0) M₀ iter₂ →
    InBox w₁.boxElems box₁ → InBox w₂.boxElems box₂ →
    HoldsIn (cutNestedIterBoxEnv cuts L cid t w₁.loop outers₁ iter₁ w₁.boxElems box₁) M₀ w₁.guard →
    HoldsIn (cutNestedIterBoxEnv cuts L cid' t' w₂.loop outers₂ iter₂ w₂.boxElems box₂) M₀ w₂.guard →
    evalInt (cutNestedIterBoxEnv cuts L cid t w₁.loop outers₁ iter₁ w₁.boxElems box₁) M₀ w₁.addr = some a₁ →
    evalInt (cutNestedIterBoxEnv cuts L cid' t' w₂.loop outers₂ iter₂ w₂.boxElems box₂) M₀ w₂.addr = some a₂ →
    a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes) →
    a₂.toNat = a₁.toNat ∧ w₂.bytes = w₁.bytes ∧
      ((w₂.span = w₁.span ∧ w₂.elem.view = w₁.elem.view ∧
        w₂.elem.indicesAt (cutNestedIterBoxEnv cuts L cid' t' w₂.loop outers₂ iter₂ w₂.boxElems box₂) M₀ =
          w₁.elem.indicesAt (cutNestedIterBoxEnv cuts L cid t w₁.loop outers₁ iter₁ w₁.boxElems box₁) M₀) ∨
       (StructuralSummary.NestedBoxRunsOverPadding S L M₀ sz cuts w₁ cid t outers₁ iter₁ box₁ ∧
        StructuralSummary.NestedBoxRunsOverPadding S L M₀ sz cuts w₂ cid' t' outers₂ iter₂ box₂))

def StructuralSummary.NestedBoxOneWriter (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    E.NestedBoxWritesPlaced S L M₀ sz s i cuts → ∀ w₁ ∈ E.writes, E.NestedBoxOneWriterWith S L M₀ sz s i cuts w₁

/-- General `NestedBoxOutputPlaces` theorem when every guarded nested write lands on an in-shape element. -/
theorem StructuralSummary.nestedBoxOutputPlaces_of_noPadding (S : MemSpec 𝕜) (E : StructuralSummary)
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
      E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t : Nat) (outers : List ℕ) (iter box : Nat), InGrid L E.ntid cid t →
      LoopSummary.InOuterLoops w.loop (cutThreadEnv cuts L cid t) M₀ outers →
      LoopSummary.InIteration w.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers 0) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k)) :
    E.NestedBoxOutputPlaces S := by
  intro L M₀ M₁ sz s i cuts hL hT hM hSp hpre hcuts hplaced hcells hpres layout hlay view hview f_layout hf_layout idx
  obtain ⟨hmem, hapart, _, hwl⟩ := hplaced
  obtain ⟨k', hk'_lt, rfl⟩ := List.getElem_of_mem hview
  have hk' : layout.outputs[k']? = some layout.outputs[k'] := List.getElem?_eq_some_iff.mpr ⟨hk'_lt, rfl⟩
  apply eval_eq_of_cellsRead S.binding S.params L M₁ M₀
  intro c hc hc0
  have hc_expr : c ∈ cellsRead S.binding S.params L M₀ ((layout.outputs[k']).expr idx) := by
    simpa [TensorLayout.expr, hf_layout] using hc
  have hc_pos := Width.bytes_pos c.2
  obtain ⟨_, hc64⟩ := (hcells layout hlay).2 layout.outputs[k'] hview idx c hc_expr
  apply hpres c.1.toNat c.2
  intro w hw cid t outers iter box ⟨hg, hout, hit, hbox, hgd, start, hstart, hlt1, hlt2⟩
  obtain ⟨-, hland⟩ := hwl w hw cid t hg
  obtain ⟨o, ho, fo, hfo, widx, hwidx, s', hs', hspan, -, hrun⟩ := hland outers hout iter hit box hbox hgd layout hlay
  rw [hstart, Option.some.injEq] at hs'; subst hs'
  obtain ⟨m, hms, hmc, hm_eq⟩ : ∃ m, start ≤ m ∧ c.1 ≤ m ∧ (m = start ∨ m = c.1) :=
    ⟨max start c.1, le_max_left _ _, le_max_right _ _, max_choice start c.1⟩
  rcases hrun with hrun | ⟨-, hpad⟩
  · have hrc := StructuralSummary.run_cellsL S hfo ((hmem layout hlay).2 o (List.mem_of_getElem? ho)) hrun
    obtain ⟨ha0, ha64, hpos⟩ := StructuralSummary.run_addr_rangeL hrc hspan
    obtain ⟨j, hj, p, wt, ⟨e, -, hcell⟩, hp0, hp1⟩ := StructuralSummary.elem_of_byteL hrc hspan hms (by omega) (by omega)
    have hdisj := (hapart layout hlay w.elem.view o ho e p wt hcell).2.2.2 k' layout.outputs[k'] hk' idx c hc_expr
    omega
  · obtain ⟨k, hk, hsh⟩ := hnopad w hw L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o ho cid t outers iter box hg hout hit hbox hgd widx hwidx
    exact absurd hsh (hpad k hk).1

/-- General `NestedBoxOneWriter` theorem when every guarded nested write has `span = 1`, uniform
`bytes`, and lands on an in-shape element. -/
theorem StructuralSummary.nestedBoxOneWriter_of_span_one_noPadding (S : MemSpec 𝕜) (E : StructuralSummary)
    (hspan_eq : ∀ w ∈ E.writes, w.span = 1)
    (hbytes_eq : ∀ w₁ ∈ E.writes, ∀ w₂ ∈ E.writes, w₂.elem.view = w₁.elem.view → w₂.bytes = w₁.bytes)
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
      E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t : Nat) (outers : List ℕ) (iter box : Nat), InGrid L E.ntid cid t →
      LoopSummary.InOuterLoops w.loop (cutThreadEnv cuts L cid t) M₀ outers →
      LoopSummary.InIteration w.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers 0) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ = some idx →
      o.shape.InShape idx) :
    E.NestedBoxOneWriter S := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre hcuts hplaced w₁ hw₁ w₂ hw₂ cid cid' t t' outers₁ outers₂
    iter₁ iter₂ box₁ box₂ a₁ a₂ hg hg' hout₁ hout₂ hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ hmeet
  obtain ⟨hmem, hapart, _, hwl⟩ := hplaced
  have hlay : ∃ layout, (S.spec sz).Layout = some layout := by
    cases h : (S.spec sz).Layout with
    | none => simp [LoweredSpec.of, h] at hpre
    | some layout => exact ⟨layout, rfl⟩
  obtain ⟨layout, hl⟩ := hlay
  obtain ⟨-, hland₁⟩ := hwl w₁ hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hwl w₂ hw₂ cid' t' hg'
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hidx₁, s₁, hs₁, hspan₁, -, hrun₁⟩ := hland₁ outers₁ hout₁ iter₁ hit₁ box₁ hb₁ hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hidx₂, s₂, hs₂, hspan₂, -, hrun₂⟩ := hland₂ outers₂ hout₂ iter₂ hit₂ box₂ hb₂ hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁; subst hs₁
  rw [ha₂, Option.some.injEq] at hs₂; subst hs₂
  have hsp1 : w₁.span = 1 := hspan_eq w₁ hw₁
  have hsp2 : w₂.span = 1 := hspan_eq w₂ hw₂
  have hin1 := hnopad w₁ hw₁ L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hl o₁ ho₁ cid t outers₁ iter₁ box₁ hg hout₁ hit₁ hb₁ hg₁ idx₁ hidx₁
  have hin2 := hnopad w₂ hw₂ L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hl o₂ ho₂ cid' t' outers₂ iter₂ box₂ hg' hout₂ hit₂ hb₂ hg₂ idx₂ hidx₂
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩
  swap; · exact absurd (by rwa [bumpLast_zero_eq]) (hpad₁ 0 hspan₁).1
  rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  swap; · exact absurd (by rwa [bumpLast_zero_eq]) (hpad₂ 0 hspan₂).1
  obtain ⟨m, hma, hmb, hm⟩ : ∃ m, a₁ ≤ m ∧ a₂ ≤ m ∧ (m = a₁ ∨ m = a₂) :=
    ⟨max a₁ a₂, le_max_left _ _, le_max_right _ _, max_choice a₁ a₂⟩
  have hc₁ := StructuralSummary.run_cellsL S hf₁ ((hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)) hrun₁
  have hc₂ := StructuralSummary.run_cellsL S hf₂ ((hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂)) hrun₂
  obtain ⟨h0₁, h64₁, hpos₁⟩ := StructuralSummary.run_addr_rangeL hc₁ hspan₁
  obtain ⟨h0₂, h64₂, hpos₂⟩ := StructuralSummary.run_addr_rangeL hc₂ hspan₂
  obtain ⟨k₁, hk₁, p, wv, ⟨e₁, he₁, hcv⟩, hp⟩ := StructuralSummary.elem_of_byteL hc₁ hspan₁ hma (by omega) (by omega)
  obtain ⟨k₂, hk₂, q, wo, ⟨e₂, he₂, hco⟩, hq⟩ := StructuralSummary.elem_of_byteL hc₂ hspan₂ hmb (by omega) (by omega)
  have hone : w₁.elem.view = w₂.elem.view ∧ HEq e₁ e₂ := by
    by_contra hne
    have := (hapart layout hl w₁.elem.view o₁ ho₁ e₁ p wv hcv).2.1 w₂.elem.view o₂ ho₂ e₂ q wo hco
      (fun hk hh => hne ⟨hk, hh⟩)
    omega
  obtain ⟨hview, hheq⟩ := hone
  have hk10 : k₁ = 0 := by omega
  have hk20 : k₂ = 0 := by omega
  subst hk10 hk20
  rw [bumpLast_zero_eq] at he₁ he₂
  rw [← hview, ho₁, Option.some.injEq] at ho₂; subst ho₂
  have hidx_eq : idx₂ = idx₁ := by rw [← he₁, ← he₂, eq_of_heq hheq]
  subst hidx_eq
  rw [hf₁, Option.some.injEq] at hf₂; subst hf₂
  obtain ⟨e, he⟩ := (hrun₁ 0 hspan₁).1.exists_toInts
  obtain ⟨p1, t1, wt1, hev1, -, -, ha1_eq, -⟩ := (hrun₁ 0 hspan₁).2 e he
  obtain ⟨p2, t2, wt2, hev2, -, -, ha2_eq, -⟩ := (hrun₂ 0 hspan₂).2 e he
  rw [hev1, Option.some.injEq] at hev2; cases hev2
  have ha_eq : a₂ = a₁ := by rw [ha1_eq, ha2_eq]; simp
  refine ⟨by rw [ha_eq], hbytes_eq w₁ hw₁ w₂ hw₂ hview.symm, .inl ⟨by omega, hview.symm, ?_⟩⟩
  rw [hidx₁, hidx₂]

/-- Every element of non-atomic output view `k` is written by some guarded nested-loop write event. -/
def StructuralSummary.NestedWriteBoxElementsWrittenOn (S : MemSpec 𝕜) (E : StructuralSummary) (k : Nat) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
      ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t outers iter box,
        InGrid L E.ntid cid t ∧
        LoopSummary.InOuterLoops w.loop (cutThreadEnv cuts L cid t) M₀ outers ∧
        LoopSummary.InIteration w.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers 0) M₀ iter ∧
        InBox w.boxElems box ∧
        HoldsIn (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.guard ∧
        runPos idx.toInts w.span < w.span ∧
        (w.elem.indicesAt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀).map
          (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

def StructuralSummary.NestedWriteBoxElementsWritten (S : MemSpec 𝕜) (E : StructuralSummary) : Prop :=
  ∀ k : Nat, E.isAtomicAccumView k = false → E.NestedWriteBoxElementsWrittenOn S k

/-- Full Structural Correctness Bundle for persistent / nested-loop TMA kernels whose writes AND
reads both live inside nested loops (`LoopSummary.outers`). -/
structure StructuralSummary.NestedWriteBoxAllStructural (S : MemSpec 𝕜) (E : StructuralSummary) : Prop where
  view_forms : HasViewFormsOfLayout S
  output_places : E.NestedBoxOutputPlaces S
  cuts_hold : ∀ L M₀ sz s i cuts,
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ cl ∈ E.cutLines, E.CutLineHoldsAt L M₀ cuts cl
  writes_land : E.NestedBoxWritesLand S
  read_events_land : E.NestedBoxReadEventsLand S
  one_writer : E.NestedBoxOneWriter S
  elements_written : E.NestedWriteBoxElementsWritten S

end NestedBoxStructural

/-! ## 7. Present-Element Coverage for Specs with Optional Outputs (`Option.entries`) & Generic `evalInt` Helpers -/

section PresentStructural
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

namespace StructuralSummary
variable (S : MemSpec 𝕜) (E : StructuralSummary)

/-- Every non-absent element of output view `k` (matching `Spec.Lowering.lower`, where an unpassed
optional output has `absent = true` on all indices) has a grid writer witness `(cid, t, iter)`. -/
def PresentElementsWrittenOn (k : Nat) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
      ∀ idx : view.shape.Index,
        Spec.Lowering.absent (𝕜 := 𝕜)
          (view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[idx] = false →
        (∃ p w_t, view.CellAt S.params S.binding L M₀ idx p w_t) →
        ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter,
          w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L E.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

theorem ElementsWrittenOn.toPresent {S : MemSpec 𝕜} {E : StructuralSummary} {k : Nat}
    (h : E.ElementsWrittenOn S k) : E.PresentElementsWrittenOn S k :=
  fun L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx _ _ =>
    h L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx

def PresentElementsWritten : Prop :=
  ∀ k : Nat, E.isAtomicAccumView k = false → E.PresentElementsWrittenOn S k

/-- Full Structural Correctness Bundle for specs with optional outputs (`Option.entries`). -/
structure PresentAllStructuralUnder (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop) : Prop where
  view_forms : S.HasViewForms
  output_places : ∀ L M₀ M₁ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → E.WritesPlaced S L M₀ sz s i cuts →
    CellsReadInMemory (S.spec sz) S.params S.binding L M₀ → E.PreservesUnwritten L M₀ M₁ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
          eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx])
  cuts_hold : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ cl ∈ E.cutLines, E.CutLineHoldsAt L M₀ cuts cl
  writes_land : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ w ∈ E.writes, E.WriteEventLands S L M₀ sz s i cuts w
  read_events_land : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ r ∈ E.reads, E.ReadEventLands S L M₀ sz s i cuts r
  one_writer : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → E.WritesPlaced S L M₀ sz s i cuts →
    ∀ w₁ ∈ E.writes, E.OneWriterWith S L M₀ sz s i cuts w₁
  elements_written : ∀ k : Nat, E.isAtomicAccumView k = false →
    ∀ L M₀ sz s i cuts, Safe L M₀ sz →
      E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
        ∀ idx : view.shape.Index,
          Spec.Lowering.absent (𝕜 := 𝕜)
            (view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[idx] = false →
          (∃ p w_t, view.CellAt S.params S.binding L M₀ idx p w_t) →
          ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter,
            w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L E.ntid cid t ∧
            LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
            HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
            runPos idx.toInts w.span < w.span ∧
            (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
              (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

abbrev PresentAllStructural : Prop := E.PresentAllStructuralUnder S (fun _ _ _ => True)

theorem PresentAllStructural.of_goals
    (hvf : S.HasViewForms)
    (hop : E.OutputPlaces S)
    (hch : E.CutsHold S)
    (hwl : E.WritesLand S)
    (hrl : E.ReadEventsLand S)
    (how : E.OneWriter S)
    (hew : E.PresentElementsWritten S) : E.PresentAllStructural S where
  view_forms := hvf
  output_places := fun L M₀ M₁ sz s i cuts _ => hop L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => hch L M₀ sz s i cuts
  writes_land := fun L M₀ sz s i cuts _ => hwl L M₀ sz s i cuts
  read_events_land := fun L M₀ sz s i cuts _ => hrl L M₀ sz s i cuts
  one_writer := fun L M₀ sz s i cuts _ => how L M₀ sz s i cuts
  elements_written := fun k hk L M₀ sz s i cuts _ => hew k hk L M₀ sz s i cuts

/-- TMA/box-aware non-absent, non-workspace output element coverage on view `k`. -/
def BoxPresentElementsWrittenOn (k : Nat) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (cuts : CutVal),
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
      view.workspace = false →
      ∀ idx : view.shape.Index,
        Spec.Lowering.absent (𝕜 := 𝕜)
          (view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[idx] = false →
        (∃ p w_t, view.CellAt S.params S.binding L M₀ idx p w_t) →
        ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter box,
          w.boxWriterAt L M₀ cuts idx.toInts = some (cid, t, iter, box) ∧ InGrid L E.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          InBox w.boxElems box ∧
          HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

theorem BoxElementsWrittenOn.toPresent {S : MemSpec 𝕜} {E : StructuralSummary} {k : Nat}
    (h : E.BoxElementsWrittenOn S k) : E.BoxPresentElementsWrittenOn S k :=
  fun L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview _ idx _ _ =>
    h L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview idx

def BoxPresentElementsWritten : Prop :=
  ∀ k : Nat, E.isAtomicAccumView k = false → E.BoxPresentElementsWrittenOn S k

/-- Full TMA/box-aware Structural Correctness Bundle for specs with optional outputs. -/
structure BoxPresentAllStructuralUnder (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop) : Prop where
  view_forms : S.HasViewForms
  output_places : ∀ L M₀ M₁ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → E.BoxWritesPlaced S L M₀ sz s i cuts →
    CellsReadInMemory (S.spec sz) S.params S.binding L M₀ → E.BoxPreservesUnwritten L M₀ M₁ cuts →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
          eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx])
  cuts_hold : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ cl ∈ E.cutLines, E.CutLineHoldsAt L M₀ cuts cl
  writes_land : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ w ∈ E.writes, E.BoxWriteEventLands S L M₀ sz s i cuts w
  read_events_land : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → ∀ r ∈ E.reads, E.BoxReadEventLands S L M₀ sz s i cuts r
  one_writer : ∀ L M₀ sz s i cuts, Safe L M₀ sz →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts → E.BoxWritesPlaced S L M₀ sz s i cuts →
    ∀ w₁ ∈ E.writes, E.BoxOneWriterWith S L M₀ sz s i cuts w₁
  elements_written : ∀ k : Nat, E.isAtomicAccumView k = false →
    ∀ L M₀ sz s i cuts, Safe L M₀ sz →
      E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
        view.workspace = false →
        ∀ idx : view.shape.Index,
          Spec.Lowering.absent (𝕜 := 𝕜)
            (view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[idx] = false →
          (∃ p w_t, view.CellAt S.params S.binding L M₀ idx p w_t) →
          ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter box,
            w.boxWriterAt L M₀ cuts idx.toInts = some (cid, t, iter, box) ∧ InGrid L E.ntid cid t ∧
            LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
            InBox w.boxElems box ∧
            HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
            runPos idx.toInts w.span < w.span ∧
            (w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀).map
              (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

abbrev BoxPresentAllStructural : Prop := E.BoxPresentAllStructuralUnder S (fun _ _ _ => True)

theorem BoxPresentAllStructural.of_goals
    (hvf : S.HasViewForms)
    (hop : E.BoxOutputPlaces S)
    (hch : ∀ L M₀ sz s i cuts, E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfies L M₀ cuts → ∀ cl ∈ E.cutLines, E.CutLineHoldsAt L M₀ cuts cl)
    (hwl : E.BoxWritesLand S)
    (hrl : E.BoxReadEventsLand S)
    (how : E.BoxOneWriter S)
    (hew : E.BoxPresentElementsWritten S) : E.BoxPresentAllStructural S where
  view_forms := hvf
  output_places := fun L M₀ M₁ sz s i cuts _ => hop L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => hch L M₀ sz s i cuts
  writes_land := fun L M₀ sz s i cuts _ => hwl L M₀ sz s i cuts
  read_events_land := fun L M₀ sz s i cuts _ => hrl L M₀ sz s i cuts
  one_writer := fun L M₀ sz s i cuts _ => how L M₀ sz s i cuts
  elements_written := fun k hk L M₀ sz s i cuts _ => hew k hk L M₀ sz s i cuts

end StructuralSummary

/-! ### Generic `evalInt` / `HoldsIn` Lemmas -/

omit [IsStrictOrderedRing 𝕜] in
theorem evalInt_ctaidZ (L : Launch 𝕜) (M : Mem 𝕜) (cid : Dim3) (t : Nat) :
    evalInt (threadEnv L cid t) M (.var (.sreg .ctaidZ)) = some cid.z := rfl

theorem evalInt_mulWide_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.mulWide ⟨.s, .w32⟩) a b) =
      some ((toSigned .w32 x * toSigned .w32 y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, reduceCtorEq, ↓reduceIte, ITy.read, Width.bits, Option.map_some]

theorem evalInt_madLo32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z) :
    evalInt env M (.app3 (.madLo ⟨bas, .w32⟩) a b c) = some ((x * y + z) % 2 ^ 32) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madLo, Fn3.eval, Width.bits, Option.map_some]

theorem evalInt_madLo64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z) :
    evalInt env M (.app3 (.madLo ⟨bas, .w64⟩) a b c) = some ((x * y + z) % 2 ^ 64) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madLo, Fn3.eval, Width.bits, Option.map_some]

theorem evalInt_selp {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {vc va vb : ℤ}
    (hc : evalInt env M c = some vc) (ha : evalInt env M a = some va) (hb : evalInt env M b = some vb) :
    evalInt env M (.app3 .selp c a b) = some (if vc = 1 then va else vb) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hc, Option.bind_some]
  by_cases h1 : vc = 1
  · subst h1; simp only [↓reduceIte, evalVal_of_evalInt ha]
  · have hne : (Val.int vc : Val 𝕜) ≠ Val.int 1 := fun h => h1 (Val.int.inj h)
    simp only [h1, hne, ↓reduceIte, evalVal_of_evalInt hb]

theorem holdsIn_pbin_or_iff {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    HoldsIn env M (.app2 (.pbin .or) a b) ↔ x = 1 ∨ y = 1 := by
  rw [holdsIn_iff_evalInt (evalInt_pbin_or ha hb)]
  split_ifs with hab
  · simp only [Bool.or_eq_true, beq_iff_eq] at hab
    exact ⟨fun _ => hab, fun _ => rfl⟩
  · simp only [Bool.or_eq_true, beq_iff_eq] at hab
    exact ⟨fun h => by omega, fun h => absurd h hab⟩

theorem evalInt_setp_b {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {w : Width} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp c ⟨.b, w⟩) a b) = some (if c.eval x y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, reduceCtorEq, ↓reduceIte, Option.map_some]

theorem evalInt_cvt_s32_s64_signed {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 true .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, ne_eq, not_true_eq_false, and_false,
    ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 (by omega), toSigned_eq_self hx0 (by simp [Width.bits]; omega),
      Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

theorem evalInt_zcmp {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zcmp c) a b) = some (if c.eval x y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_zcmp]

theorem evalInt_zbin_ediv {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zbin .ediv .int) a b) = some (x / y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some]

theorem evalInt_zbin_emod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zbin .emod .int) a b) = some (x % y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some]

theorem evalInt_and64_u_const {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x m : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) (hm0 : 0 ≤ m) (hml : m < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .and ⟨.u, .w64⟩) a (.const m)) = some ((x.toNat &&& m.toNat : ℕ) : ℤ) :=
  evalInt_and64_u ha (evalInt_const env M m) hx0 hxl hm0 hml

end PresentStructural

/-! ## 8. Runtime-Oracle Structural Certificates (`RunVal`, `evalRunVal`, `RunValAllStructuralUnder`)

Clean `ProofCore`-only extension of structural evaluation for kernels whose static summaries contain
spec-size/element lookups (`Fn1.specElem`), non-affine loop trip counts (`Fn2.tripsOf`), loop-carried
registers (`Fn2.carried`), or initial shared-memory reads (`Fn1.initShared`), without altering
`SymTerm.evalVal` (so `Reconstruct.Numerics.*` and all existing proofs stay untouched). -/

section RunValStructural

/-- Runtime execution oracle extending `CutVal` with spec-size/element lookups (`Fn1.specElem`),
non-affine loop trip counts (`Fn2.tripsOf`), loop-carried register values (`Fn2.carried`), and
initial shared-memory words (`Fn1.initShared`). -/
structure RunVal (𝕜 : Type) where
  cuts       : CutVal := zeroCutVal
  spec       : String → List ℤ → Option (Val 𝕜) := fun _ _ => none
  trips      : Nat → ℤ → ℤ → Option ℤ := fun _ _ _ => none
  ctaTrips   : Nat → ℤ → Option ℤ := fun _ _ => none
  carried    : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜) := fun _ _ _ _ _ => none
  carriedCta : Nat → Nat → Nat → ℤ → ℤ → ℤ → Option (Val 𝕜) := fun _ _ _ _ _ _ => none
  initShared : ℤ → Width → Option (Val 𝕜) := fun _ _ => none
  sharedLoad : Nat → Nat → Width → ℤ → ℤ → ℤ → Option (Val 𝕜) := fun _ _ _ _ _ _ => none
  cover      : List Nat → List ℤ → Option ℤ := fun _ _ => none
  readAt     : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜) := fun _ _ _ _ _ => none

/-- Extend a variable environment `env` with `rv.cuts` on `Var.cutAt`, `rv.carried`/`rv.carriedCta`
on `Var.carriedAt`, `rv.readAt` on `Var.readAt`, `rv.ctaTrips` on `Var.ctaTrips`, and
`rv.sharedLoad` on `Var.sharedLoad`. -/
def withRunVal {𝕜 : Type} (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) : Var → Option (Val 𝕜)
  | .cutAt s a th => some (.int (rv.cuts s a th))
  | .carriedAt s c i th k =>
    match rv.carried s c i th k with
    | some v => some v
    | none =>
      match env (.sreg .ctaidX) with
      | some (.int cx) => rv.carriedCta s c i cx th k
      | _ => none
  | .readAt g s p th k => rv.readAt g s p th k
  | .ctaTrips s =>
    match env (.sreg .ctaidX) with
    | some (.int cx) => (rv.ctaTrips s cx).map .int
    | _ => none
  | .sharedLoad s p w =>
    match env (.sreg .ctaidX), env (.sreg .ctaidY), env (.sreg .ctaidZ) with
    | some (.int cx), some (.int cy), some (.int cz) => rv.sharedLoad s p w cx cy cz
    | _, _, _ => none
  | v => env v

/-- Whether `SymTerm` `x` contains any `RunVal`-only operator (`specElem`, `initShared`, `cover`, `tripsOf`,
or Kleene short-circuiting `pbin .and`/`.or`). -/
def hasRunExt : SymTerm → Bool
  | .app1 (.specElem ..) _ => true
  | .app1 (.initShared _) _ => true
  | .app1 (.cover _) _ => true
  | .app1 _ a => hasRunExt a
  | .app2 (.tripsOf _) _ _ => true
  | .app2 (.pbin .and) _ _ => true
  | .app2 (.pbin .or) _ _ => true
  | .app2 _ a b => hasRunExt a || hasRunExt b
  | .app3 _ a b c => hasRunExt a || hasRunExt b || hasRunExt c
  | _ => false

theorem withRunVal_update {𝕜 : Type} (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (k : ℕ) (X : Option (Val 𝕜)) :
    (fun v => if v == Var.bound k then X else withRunVal rv env v) =
      withRunVal rv (fun v => if v == Var.bound k then X else env v) := by
  funext v
  cases v <;> simp [withRunVal]

theorem withRunVal_tid {𝕜 : Type} (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) :
    withRunVal rv env .tid = env .tid := rfl
theorem withRunVal_sreg {𝕜 : Type} (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (r : SReg) :
    withRunVal rv env (.sreg r) = env (.sreg r) := rfl
theorem withRunVal_param {𝕜 : Type} (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (o : Nat) (w : Width) :
    withRunVal rv env (.param o w) = env (.param o w) := rfl
theorem withRunVal_iter {𝕜 : Type} (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (d : Nat) :
    withRunVal rv env (.iter d) = env (.iter d) := rfl
theorem withRunVal_outIndex {𝕜 : Type} (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (k : Nat) :
    withRunVal rv env (.outIndex k) = env (.outIndex k) := rfl

section RunValEval
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

mutual
/-- Value of a `SymTerm` under runtime oracle `rv`, variable environment `env`, and initial memory `M₀`.
Agrees identically with `SymTerm.evalVal (withRunVal rv env) M₀` on every term without `specElem`,
`initShared`, `cover`, or `tripsOf`. -/
def evalRunVal (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : SymTerm → Option (Val 𝕜)
  | .const z => some (.int z)
  | .var v => withRunVal rv env v
  | .app1 (.specElem name _) idx => do
    let is ← idx.indexInts (withRunVal rv env) <|> evalIndexIntsRV rv env M₀ idx
    rv.spec name is
  | .app1 (.initShared w) a => do
    match ← evalRunVal rv env M₀ a with
    | .int addr => rv.initShared addr w
    | _ => none
  | .app1 (.cover sites) idx => do
    let is ← evalIndexIntsRV rv env M₀ idx
    (rv.cover sites is).map .int
  | .app1 f a => do
    f.evalVal M₀ (← evalRunVal rv env M₀ a)
  | .app2 (.tripsOf s) a b => do
    match ← evalRunVal rv env M₀ a, ← evalRunVal rv env M₀ b with
    | .int cta, .int tid => (rv.trips s cta tid).map .int
    | _, _ => none
  | .app2 (.pbin .or) a b =>
    match evalRunVal rv env M₀ a with
    | some (.int 1) => some (.int 1)
    | some va =>
      match evalRunVal rv env M₀ b with
      | some vb => Fn2.evalVal (withRunVal rv env) M₀ (.pbin .or) va vb
      | none => none
    | none =>
      match evalRunVal rv env M₀ b with
      | some (.int 1) => some (.int 1)
      | _ => none
  | .app2 (.pbin .and) a b =>
    match evalRunVal rv env M₀ a with
    | some (.int 0) => some (.int 0)
    | some va =>
      match evalRunVal rv env M₀ b with
      | some vb => Fn2.evalVal (withRunVal rv env) M₀ (.pbin .and) va vb
      | none => none
    | none =>
      match evalRunVal rv env M₀ b with
      | some (.int 0) => some (.int 0)
      | _ => none
  | .app2 f a b => do
    f.evalVal (withRunVal rv env) M₀ (← evalRunVal rv env M₀ a) (← evalRunVal rv env M₀ b)
  | .app3 .selp c a b => do
    if (← evalRunVal rv env M₀ c) = .int 1 then evalRunVal rv env M₀ a else evalRunVal rv env M₀ b
  | .app3 (.wgElemOf g s w) a b c => do
    match ← evalRunVal rv env M₀ a, ← evalRunVal rv env M₀ b, ← evalRunVal rv env M₀ c with
    | .int t, .int k, .int n => withRunVal rv env (.wgElemAt g s w t k n)
    | _, _, _ => none
  | .app3 (.familyReadOf g s f) a b c => do
    match ← evalRunVal rv env M₀ a, ← evalRunVal rv env M₀ b, c.indexInts (withRunVal rv env) with
    | .int t, .int k, some is => withRunVal rv env (.familyAt g s f t k is)
    | _, _, _ => none
  | .app3 (.reduce .msum k) lo hi body | .app3 (.reduce .radd k) lo hi body => do
    let .int l ← evalRunVal rv env M₀ lo | none
    let .int h ← evalRunVal rv env M₀ hi | none
    msumOf (fun a b => Fn2.mmaSum.evalVal (withRunVal rv env) M₀ a b)
      ((List.range (h - l).toNat).map fun i =>
        evalRunVal rv (fun v => if v == .bound k then some (.int (l + i)) else env v) M₀ body)
  | .app3 f a b c => do
    f.evalVal (← evalRunVal rv env M₀ a) (← evalRunVal rv env M₀ b) (← evalRunVal rv env M₀ c)
  | .unknown => none

def evalIndexIntsRV (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : SymTerm → Option (List ℤ)
  | .const 0 => some []
  | .app2 .idxCons x rest => do
    let .int z ← evalRunVal rv env M₀ x | none
    pure (z :: (← evalIndexIntsRV rv env M₀ rest))
  | _ => none
end

/-- Integer evaluation under `evalRunVal`. -/
def evalIntRV (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : SymTerm) : Option ℤ :=
  match evalRunVal rv env M₀ x with
  | some (.int z) => some z
  | _ => none

/-- Predicate truth under `evalRunVal`. -/
def HoldsInRV (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (c : SymTerm) : Prop :=
  evalRunVal rv env M₀ c = some (.int 1)

theorem evalRunVal_eq_evalVal (rv : RunVal 𝕜) (M₀ : Mem 𝕜) :
    ∀ (x : SymTerm) (env : Var → Option (Val 𝕜)), hasRunExt x = false →
      evalRunVal rv env M₀ x = x.evalVal (withRunVal rv env) M₀
  | .const _, _, _ => rfl
  | .unknown, _, _ => rfl
  | .var _, _, _ => rfl
  | .app1 f a, env, h => by
    cases f with
    | specElem _ _ | initShared _ | cover _ => simp [hasRunExt] at h
    | _ =>
      simp only [hasRunExt] at h
      simp only [evalRunVal, SymTerm.evalVal, evalRunVal_eq_evalVal rv M₀ a env h]
  | .app2 f a b, env, h => by
    cases f with
    | tripsOf _ => simp [hasRunExt] at h
    | pbin op =>
      cases op with
      | and | or => simp [hasRunExt] at h
      | xor =>
        simp only [hasRunExt, Bool.or_eq_false_iff] at h
        simp only [evalRunVal, SymTerm.evalVal, evalRunVal_eq_evalVal rv M₀ a env h.1,
          evalRunVal_eq_evalVal rv M₀ b env h.2]
    | _ =>
      simp only [hasRunExt, Bool.or_eq_false_iff] at h
      simp only [evalRunVal, SymTerm.evalVal, evalRunVal_eq_evalVal rv M₀ a env h.1,
        evalRunVal_eq_evalVal rv M₀ b env h.2]
  | .app3 f a b c, env, h => by
    simp only [hasRunExt, Bool.or_eq_false_iff] at h
    have ha := evalRunVal_eq_evalVal rv M₀ a env h.1.1
    have hb := evalRunVal_eq_evalVal rv M₀ b env h.1.2
    have hc := evalRunVal_eq_evalVal rv M₀ c env h.2
    have hbody : ∀ env' : Var → Option (Val 𝕜),
        evalRunVal rv env' M₀ c = c.evalVal (withRunVal rv env') M₀ :=
      fun env' => evalRunVal_eq_evalVal rv M₀ c env' h.2
    cases f with
    | reduce op k =>
      cases op <;> simp only [evalRunVal, SymTerm.evalVal, ha, hb, hc, hbody, ← withRunVal_update] <;> try rfl
    | _ =>
      simp only [evalRunVal, SymTerm.evalVal, ha, hb, hc]
      try rfl

theorem evalIntRV_eq_evalInt (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    {x : SymTerm} (h : hasRunExt x = false) :
    evalIntRV rv env M₀ x = evalInt (withRunVal rv env) M₀ x := by
  unfold evalIntRV evalInt
  rw [evalRunVal_eq_evalVal rv M₀ x env h]
  rfl

theorem holdsInRV_iff_holdsIn (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    {c : SymTerm} (h : hasRunExt c = false) :
    HoldsInRV rv env M₀ c ↔ HoldsIn (withRunVal rv env) M₀ c := by
  simp [HoldsInRV, HoldsIn, evalRunVal_eq_evalVal rv M₀ c env h]

theorem evalRunVal_of_evalIntRV {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {z : ℤ} (h : evalIntRV rv env M₀ x = some z) :
    evalRunVal rv env M₀ x = some (.int z) := by
  unfold evalIntRV at h
  cases hx : evalRunVal rv env M₀ x with
  | none => simp [hx] at h
  | some v =>
    cases v with
    | int k => simp [hx] at h; subst h; rfl
    | num _ _ => simp [hx] at h
    | pair _ _ => simp [hx] at h

theorem holdsInRV_iff_evalIntRV {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : SymTerm} {z : ℤ} (h : evalIntRV rv env M₀ c = some z) :
    HoldsInRV rv env M₀ c ↔ z = 1 := by
  rw [HoldsInRV, evalRunVal_of_evalIntRV h]
  simp

theorem evalIntRV_const (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (z : ℤ) :
    evalIntRV rv env M₀ (.const z) = some z := rfl

theorem evalIntRV_specElem {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {name : String} {ty : SpecElemTy} {idx : SymTerm} {is : List ℤ} {z : ℤ}
    (hi : idx.indexInts (withRunVal rv env) = some is)
    (hs : rv.spec name is = some (.int z)) :
    evalIntRV rv env M₀ (.app1 (.specElem name ty) idx) = some z := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, hi, hs]

theorem evalIntRV_specElem_rv {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {name : String} {ty : SpecElemTy} {idx : SymTerm} {is : List ℤ} {z : ℤ}
    (hnone : idx.indexInts (withRunVal rv env) = none)
    (hi : evalIndexIntsRV rv env M₀ idx = some is)
    (hs : rv.spec name is = some (.int z)) :
    evalIntRV rv env M₀ (.app1 (.specElem name ty) idx) = some z := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, hnone, hi, hs]

theorem evalIntRV_cover {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {sites : List Nat} {idx : SymTerm} {is : List ℤ} {z : ℤ}
    (hi : evalIndexIntsRV rv env M₀ idx = some is)
    (hc : rv.cover sites is = some z) :
    evalIntRV rv env M₀ (.app1 (.cover sites) idx) = some z := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, hi, hc]

theorem evalIntRV_tripsOf {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {s : Nat} {a b : SymTerm} {cta tid k : ℤ}
    (ha : evalIntRV rv env M₀ a = some cta) (hb : evalIntRV rv env M₀ b = some tid)
    (ht : rv.trips s cta tid = some k) :
    evalIntRV rv env M₀ (.app2 (.tripsOf s) a b) = some k := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, ht]

theorem evalIntRV_carried {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {s c i : Nat} {a b : SymTerm} {th k z : ℤ}
    (ha : evalIntRV rv env M₀ a = some th) (hb : evalIntRV rv env M₀ b = some k)
    (hc : rv.carried s c i th k = some (.int z)) :
    evalIntRV rv env M₀ (.app2 (.carried s c i) a b) = some z := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, withRunVal, hc]

theorem evalIntRV_cutValue {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {s : Nat} {w : Width} {a b : SymTerm} {cta tid : ℤ}
    (ha : evalIntRV rv env M₀ a = some cta) (hb : evalIntRV rv env M₀ b = some tid) :
    evalIntRV rv env M₀ (.app2 (.cutValue s w) a b) = some (rv.cuts s cta tid) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, withRunVal]

theorem evalRunVal_initShared {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {w : Width} {a : SymTerm} {addr : ℤ}
    (ha : evalIntRV rv env M₀ a = some addr) :
    evalRunVal rv env M₀ (.app1 (.initShared w) a) = rv.initShared addr w := by
  simp [evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha]

theorem evalRunVal_initCell {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {w : Width} {a : SymTerm} {addr : ℤ}
    (ha : evalIntRV rv env M₀ a = some addr) (h0 : 0 ≤ addr) :
    evalRunVal rv env M₀ (.app1 (.initCell w) a) = M₀.load addr.toNat w := by
  simp [evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha, Fn1.evalVal, h0]

theorem evalIntRV_initCell {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {w : Width} {a : SymTerm} {addr z : ℤ}
    (ha : evalIntRV rv env M₀ a = some addr) (h0 : 0 ≤ addr)
    (hl : M₀.load addr.toNat w = some (.int z)) :
    evalIntRV rv env M₀ (.app1 (.initCell w) a) = some z := by
  simp [evalIntRV, evalRunVal_initCell ha h0, hl]

theorem evalIntRV_pnot {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalIntRV rv env M₀ a = some x) :
    evalIntRV rv env M₀ (.app1 .pnot a) = some (1 - x) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    Fn1.evalVal, Fn1.isData, Fn1.eval]

theorem evalIntRV_pbin_and {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.pbin .and) a b) = some (if (x == 1) && (y == 1) then 1 else 0) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [evalIntRV, evalRunVal, evalRunVal_of_evalIntRV ha]
  · simp [evalIntRV, evalRunVal, evalRunVal_of_evalIntRV ha, evalRunVal_of_evalIntRV hb,
      hx0, Fn2.evalVal, Fn2.isData, Fn2.eval]

theorem evalIntRV_pbin_or {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.pbin .or) a b) = some (if (x == 1) || (y == 1) then 1 else 0) := by
  by_cases hx1 : x = 1
  · subst hx1
    simp [evalIntRV, evalRunVal, evalRunVal_of_evalIntRV ha]
  · simp [evalIntRV, evalRunVal, evalRunVal_of_evalIntRV ha, evalRunVal_of_evalIntRV hb,
      hx1, Fn2.evalVal, Fn2.isData, Fn2.eval]

theorem evalIntRV_pbin_or_left {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} (ha : evalIntRV rv env M₀ a = some 1) :
    evalIntRV rv env M₀ (.app2 (.pbin .or) a b) = some 1 := by
  simp [evalIntRV, evalRunVal, evalRunVal_of_evalIntRV ha]

theorem evalIntRV_pbin_or_right {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} (hb : evalIntRV rv env M₀ b = some 1) :
    evalIntRV rv env M₀ (.app2 (.pbin .or) a b) = some 1 := by
  unfold evalIntRV evalRunVal
  cases ha : evalRunVal rv env M₀ a with
  | none => simp [evalRunVal_of_evalIntRV hb]
  | some va =>
    cases va with
    | int x =>
      by_cases hx1 : x = 1
      · subst hx1; rfl
      · simp [evalRunVal_of_evalIntRV hb, hx1, Fn2.evalVal, Fn2.isData, Fn2.eval]
    | num _ _ | pair _ _ =>
      simp [evalRunVal_of_evalIntRV hb, Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval,
        Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd]

theorem evalIntRV_pbin_and_left0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} (ha : evalIntRV rv env M₀ a = some 0) :
    evalIntRV rv env M₀ (.app2 (.pbin .and) a b) = some 0 := by
  simp [evalIntRV, evalRunVal, evalRunVal_of_evalIntRV ha]

theorem evalIntRV_pbin_and_right0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} (hb : evalIntRV rv env M₀ b = some 0) :
    evalIntRV rv env M₀ (.app2 (.pbin .and) a b) = some 0 := by
  unfold evalIntRV evalRunVal
  cases ha : evalRunVal rv env M₀ a with
  | none => simp [evalRunVal_of_evalIntRV hb]
  | some va =>
    cases va with
    | int x =>
      by_cases hx0 : x = 0
      · subst hx0; rfl
      · simp [evalRunVal_of_evalIntRV hb, hx0, Fn2.evalVal, Fn2.isData, Fn2.eval]
    | num _ _ | pair _ _ =>
      simp [evalRunVal_of_evalIntRV hb, Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval,
        Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd]

theorem holdsInRV_pnot_iff {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalIntRV rv env M₀ a = some x) :
    HoldsInRV rv env M₀ (.app1 .pnot a) ↔ x = 0 := by
  rw [holdsInRV_iff_evalIntRV (evalIntRV_pnot ha)]
  omega

theorem holdsInRV_pbin_and_iff {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    HoldsInRV rv env M₀ (.app2 (.pbin .and) a b) ↔ x = 1 ∧ y = 1 := by
  rw [holdsInRV_iff_evalIntRV (evalIntRV_pbin_and ha hb)]
  by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [hx, hy]

theorem holdsInRV_pbin_or_iff {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    HoldsInRV rv env M₀ (.app2 (.pbin .or) a b) ↔ x = 1 ∨ y = 1 := by
  rw [holdsInRV_iff_evalIntRV (evalIntRV_pbin_or ha hb)]
  by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [hx, hy]

theorem holdsInRV_pbin_and_elim {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} (h : HoldsInRV rv env M₀ (.app2 (.pbin .and) a b)) :
    HoldsInRV rv env M₀ a ∧ HoldsInRV rv env M₀ b := by
  unfold HoldsInRV evalRunVal at h
  cases ha : evalRunVal rv env M₀ a with
  | none =>
    simp only [ha] at h
    cases hb : evalRunVal rv env M₀ b with
    | none => simp [hb] at h
    | some vb =>
      cases vb with
      | int y => by_cases hy0 : y = 0 <;> simp [hb, hy0] at h
      | num _ _ | pair _ _ => simp [hb] at h
  | some va =>
    cases va with
    | int x =>
      by_cases hx0 : x = 0
      · subst hx0; simp [ha] at h
      · cases hb : evalRunVal rv env M₀ b with
        | none => simp [ha, hx0, hb] at h
        | some vb =>
          cases vb with
          | int y =>
            simp only [ha, hx0, hb, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
              Fn2.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at h
            by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp_all [HoldsInRV]
          | num _ _ | pair _ _ =>
            simp [ha, hx0, hb, Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
              Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd] at h
    | num _ _ | pair _ _ =>
      cases hb : evalRunVal rv env M₀ b with
      | none => simp [ha, hb] at h
      | some vb =>
        simp [ha, hb, Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
          Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd] at h

theorem evalIntRV_zcmp {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.zcmp c) a b) = some (if c.eval x y then 1 else 0) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal]

theorem evalIntRV_zbin_add {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.zbin .add .int) a b) = some (x + y) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds]

theorem evalIntRV_zbin_sub {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.zbin .sub .int) a b) = some (x - y) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds]

theorem evalIntRV_zbin_mul {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.zbin .mul .int) a b) = some (x * y) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds]

theorem evalIntRV_zbin_ediv {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.zbin .ediv .int) a b) = some (x / y) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds]

theorem evalIntRV_zbin_emod {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.zbin .emod .int) a b) = some (x % y) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds]

theorem evalRunVal_selp_true {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c a b : SymTerm} (hc : evalIntRV rv env M₀ c = some 1) :
    evalRunVal rv env M₀ (.app3 .selp c a b) = evalRunVal rv env M₀ a := by
  simp [evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV hc]

theorem evalRunVal_selp_false {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c a b : SymTerm} {vc : ℤ} (hc : evalIntRV rv env M₀ c = some vc) (hne : vc ≠ 1) :
    evalRunVal rv env M₀ (.app3 .selp c a b) = evalRunVal rv env M₀ b := by
  have hne' : (Val.int vc : Val 𝕜) ≠ Val.int 1 := fun h => hne (Val.int.inj h)
  simp [evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV hc, hne']

theorem evalIntRV_selp {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c a b : SymTerm} {vc va vb : ℤ}
    (hc : evalIntRV rv env M₀ c = some vc)
    (ha : vc = 1 → evalIntRV rv env M₀ a = some va)
    (hb : vc ≠ 1 → evalIntRV rv env M₀ b = some vb) :
    evalIntRV rv env M₀ (.app3 .selp c a b) = some (if vc = 1 then va else vb) := by
  by_cases h1 : vc = 1
  · subst h1; simp [evalIntRV, evalRunVal_selp_true hc, evalRunVal_of_evalIntRV (ha rfl)]
  · simp [evalIntRV, evalRunVal_selp_false hc h1, evalRunVal_of_evalIntRV (hb h1), h1]

theorem evalIntRV_ibin {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : IBin} {t : ITy} {a b : SymTerm} {x y r : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y)
    (hr : op.eval t (t.read x) (t.read y) = some r) :
    evalIntRV rv env M₀ (.app2 (.ibin op t) a b) = some (r % 2 ^ t.width.bits) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, Fn2.isData, Fn2.eval, hr]

theorem evalIntRV_setp {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : Cmp} {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.setp c t) a b) =
      some (if c.eval (if t.basic = .s then toSigned t.width x else x)
                      (if t.basic = .s then toSigned t.width y else y) then 1 else 0) := by
  simp only [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
    ↓reduceIte, Fn2.eval, Option.map_some]
  by_cases hs : t.basic = .s <;> simp [hs]

theorem evalIntRV_shl {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : ITy} {a b : SymTerm} {x n : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some n) :
    evalIntRV rv env M₀ (.app2 (.shl t) a b) =
      some (x * 2 ^ (min n.toNat t.width.bits) % 2 ^ t.width.bits) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, Fn2.isData, Fn2.eval]

theorem evalIntRV_shr {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : ITy} {a b : SymTerm} {x n : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some n) :
    evalIntRV rv env M₀ (.app2 (.shr t) a b) =
      some (t.read x / 2 ^ (min n.toNat t.width.bits) % 2 ^ t.width.bits) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, Fn2.isData, Fn2.eval]

theorem evalIntRV_mulWide {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : ITy} {a b : SymTerm} {x y : ℤ}
    (hw : t.width ≠ .w64)
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.mulWide t) a b) =
      some (t.read x * t.read y % 2 ^ t.width.dbl.bits) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, Fn2.isData, Fn2.eval, hw]

theorem evalIntRV_madLo {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : ITy} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y)
    (hc : evalIntRV rv env M₀ c = some z) :
    evalIntRV rv env M₀ (.app3 (.madLo t) a b c) = some ((x * y + z) % 2 ^ t.width.bits) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, evalRunVal_of_evalIntRV hc, Fn3.evalVal, Fn3.isData, Fn3.eval]

theorem evalIntRV_cvt {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {ss ds : Bool} {sw dw rw : Width} {a : SymTerm} {x : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) :
    evalIntRV rv env M₀ (.app1 (.cvt ss sw ds dw rw) a) =
      let v := x % 2 ^ sw.bits
      let v := if ss then toSigned sw v else v
      let v := v % 2 ^ dw.bits
      let v := if ds && rw != dw then toSigned dw v else v
      some (v % 2 ^ rw.bits) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    Fn1.evalVal, Fn1.isData, Fn1.eval]

theorem evalIntRV_fsetp_f32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : Cmp} {u : Bool} {a b : SymTerm} {va vb : Val 𝕜} {res : Bool}
    (ha : evalRunVal rv env M₀ a = some va) (hb : evalRunVal rv env M₀ b = some vb)
    (hc : FP.setp c u .f32 false va vb = some res) :
    evalIntRV rv env M₀ (.app2 (.fsetp c u .f32 false) a b) = some (if res then 1 else 0) := by
  have hf : Fn2.evalVal (withRunVal rv env) M₀ (.fsetp c u .f32 false) va vb =
      Scratch.run (Fn2.instr (.fsetp c u .f32 false)).1 (Fn2.instr (.fsetp c u .f32 false)).2.1
        (Fn2.instr (.fsetp c u .f32 false)).2.2 [va, vb] := by
    cases va <;> cases vb <;> rfl
  simp only [evalIntRV, evalRunVal, Option.bind_eq_bind, ha, hb, Option.bind_some, hf]
  dsimp only [Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread, Scratch.regs, Scratch.r,
    RegFile.get, withSome, FTy.packed]
  simp only [Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte, hc, Bool.false_eq_true, Thread.set,
    RegFile.set, Thread.setOpt, Thread.next, upd, show (0 : ℕ) ≠ 9 from by decide]

/-- View element indices evaluated under `evalRunVal`. -/
def _root_.PtxSem.Symbolic.Reconstruct.Summary.ViewElem.indicesAtRV
    (e : ViewElem) (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) :
    Option (List ℤ) :=
  e.indices.mapM (evalIntRV rv env M₀)

/-- Iteration `k` is below `l?`'s trip count under `evalRunVal` (`k = 0` when `l? = none`). -/
def LoopSummary.InIterationRV (rv : RunVal 𝕜) (l? : Option LoopSummary)
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (k : ℕ) : Prop :=
  match l? with
  | some l => ∃ n, evalIntRV rv env M₀ l.trips = some n ∧ (k : ℤ) < n
  | none => k = 0

/-- Trip-count side condition under `evalRunVal`. -/
def LoopSummary.TripsCountedRV (rv : RunVal 𝕜) (l? : Option LoopSummary)
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : Prop :=
  match l? with
  | some l => HoldsInRV rv env M₀ l.entry → HoldsInRV rv env M₀ l.tripsHold
  | none => True

/-- Derived `(CTA, thread, iter)` writer witness of `w` for output element `idx` under `rv`. -/
def WriteEventSummary.writerAtRV (w : WriteEventSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (rv : RunVal 𝕜) (idx : List ℤ) : Option (Dim3 × Nat × Nat) := do
  let env := atIndices (launchEnv L) idx
  let c (v : Var) : Option ℕ := match w.writerCta.lookup v with
    | some x => (evalIntRV rv env M₀ x).map Int.toNat
    | none => some 0
  let iter ← match w.loop with
    | none => some 0
    | some l =>
      match w.writerInst.lookup (.iter l.depth) with
      | some x => (evalIntRV rv env M₀ x).map Int.toNat
      | none => some 0
  pure (⟨← c (.sreg .ctaidX), ← c (.sreg .ctaidY), ← c (.sreg .ctaidZ)⟩,
    (← evalIntRV rv env M₀ w.writerThread).toNat, iter)

/-- Write `w` runs at `(cid, t, iter)` under `rv` and overlaps byte range `[a, a + n)`. -/
def WriteEventSummary.OverlapsRV (w : WriteEventSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (ntid : Nat) (rv : RunVal 𝕜) (cid : Dim3) (t iter : Nat) (a n : Nat) : Prop :=
  InGrid L ntid cid t ∧
  LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
  HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
  ∃ start : ℤ, evalIntRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.addr = some start ∧
    start.toNat < a + n ∧ a < start.toNat + w.bytes

namespace StructuralSummary
variable (S : MemSpec 𝕜) (E : StructuralSummary)

/-- Enclosing loop summary headed at `site`, if any write or read event in `E` runs in a loop at `site`. -/
def loopAt (site : Nat) : Option LoopSummary :=
  (E.writes.findSome? fun w =>
    match w.loop with | some l => if l.site == site then some l else none | none => none) <|>
  (E.reads.findSome? fun r =>
    match r.loop with | some l => if l.site == site then some l else none | none => none)

/-- Runtime oracle `rv` satisfies all asserted cut facts in `E.cutFacts` across the grid. -/
def CutValSatisfiesRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) : Prop :=
  ∀ f ∈ E.cutFacts, ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
    HoldsInRV rv (threadEnv L cid t) M₀ f

/-- Memory `M₁` preserves every cell `(a, wc)` of `M₀` that no running write in `E.writes` overlaps under `rv`. -/
def PreservesUnwrittenRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (rv : RunVal 𝕜) : Prop :=
  ∀ (a : Nat) (wc : Width),
    (∀ w ∈ E.writes, ∀ cid t iter, ¬ w.OverlapsRV L M₀ E.ntid rv cid t iter a wc.bytes) →
    MemRead.load M₁ a wc = MemRead.load M₀ a wc

/-- Body of the assert-cut obligation for `cl` under `rv`, evaluated at each iteration when `cl.site`
is a loop header (`E.loopAt cl.site = some l`) and at thread entry otherwise. -/
def CutLineBodyHoldsRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) (cl : CutLineSummary) : Prop :=
  let l? := E.loopAt cl.site
  ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
    HoldsInRV rv (threadEnv L cid t) M₀ cl.runs →
    ∀ iter, LoopSummary.InIterationRV rv l? (threadEnv L cid t) M₀ iter →
      let env := LoopSummary.envAt l? (threadEnv L cid t) iter
      (isValueCutCall cl.call = true →
        ∀ raw ∈ cl.rawVals, ∃ z, evalIntRV rv env M₀ raw = some z ∧ 0 ≤ z ∧ z < 2 ^ cl.width.bits) ∧
      (∀ h ∈ cl.rawHolds, HoldsInRV rv env M₀ h)

/-- Execution-consistency of `rv.cuts` on value-cut `cl`: whenever `cl` executes at `(cid, t, iter)`,
`rv.cuts` agrees with one of `cl.rawVals` at `cl.call`'s CTA and thread arguments. -/
def CutValMatchesCutRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) (cl : CutLineSummary) : Prop :=
  match cl.call with
  | .app2 (.cutValue s _) ctaE tidE =>
    let l? := E.loopAt cl.site
    ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
      HoldsInRV rv (threadEnv L cid t) M₀ cl.runs →
      ∀ iter, LoopSummary.InIterationRV rv l? (threadEnv L cid t) M₀ iter →
        let env := LoopSummary.envAt l? (threadEnv L cid t) iter
        ∀ cta tid, evalIntRV rv env M₀ ctaE = some cta → evalIntRV rv env M₀ tidE = some tid →
          ∃ raw ∈ cl.rawVals, evalIntRV rv env M₀ raw = some (rv.cuts s cta tid)
  | _ => True

/-- Program-order (DAG) assert-cut obligation on `cl`: assuming all strictly earlier cuts `cl'`
(`cl'.site < cl.site`) have executed and hold under `rv`, `cl` holds under `rv`. -/
def CutLineHoldsAtRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) (cl : CutLineSummary) : Prop :=
  (∀ cl' ∈ E.cutLines, cl'.site < cl.site →
    E.CutLineBodyHoldsRV L M₀ rv cl' ∧ E.CutValMatchesCutRV L M₀ rv cl') →
  E.CutLineBodyHoldsRV L M₀ rv cl

/-- Strong-induction soundness of DAG cut verification: if `rv.cuts` matches executed raw PTX values
and every cut holds given strictly earlier cuts, then every cut body holds unconditionally. -/
theorem cuts_all_body_hold_of_dag (L : Launch 𝕜) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (hmatch : ∀ cl ∈ E.cutLines, E.CutValMatchesCutRV L M₀ rv cl)
    (hstep : ∀ cl ∈ E.cutLines, E.CutLineHoldsAtRV L M₀ rv cl) :
    ∀ cl ∈ E.cutLines, E.CutLineBodyHoldsRV L M₀ rv cl := by
  intro cl hcl
  suffices h : ∀ (n : ℕ) (cl : CutLineSummary), cl.site < n → cl ∈ E.cutLines →
      E.CutLineBodyHoldsRV L M₀ rv cl from h (cl.site + 1) cl (Nat.lt_succ_self _) hcl
  intro n
  induction n with
  | zero => intro _ hlt _; omega
  | succ n ih =>
    intro cl hlt hcl
    exact hstep cl hcl fun cl' hcl' hlt' => ⟨ih cl' (by omega) hcl', hmatch cl' hcl'⟩

/-- Write `w` lands on its run of output elements (or disjoint padding cells) under `rv`. -/
def WriteEventLandsRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz)
    (rv : RunVal 𝕜) (w : WriteEventSummary) : Prop :=
  ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
    LoopSummary.TripsCountedRV rv w.loop (threadEnv L cid t) M₀ ∧
    ∀ iter, LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter →
      let env := LoopSummary.envAt w.loop (threadEnv L cid t) iter
      HoldsInRV rv env M₀ w.guard →
      ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.outputs[w.elem.view]? = some view ∧
        ∃ f_layout, view.f_layout = some f_layout ∧
        ∃ idx, w.elem.indicesAtRV rv env M₀ = some idx ∧
        ∃ start, evalIntRV rv env M₀ w.addr = some start ∧ 0 < w.span ∧
          (widthOfBytes w.bytes).isSome ∧
          ((∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
            ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
              target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
              (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) ∨
          (view.hasBuffer S.binding S.params L ∧ ∀ k < w.span, ¬ view.shape.InShape (bumpLast idx k) ∧
            ∃ p w_t, view.BufferCell S.params S.binding L p w_t ∧ w.span * w_t.bytes = w.bytes ∧
              start = (p - k * w_t.bytes) % 2 ^ 64 ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
              ∀ (k' : ℕ) (o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))), layout.outputs[k']? = some o →
                ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt S.params S.binding L M₀ e q wo →
                  p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p))

/-- Global read `r` lands on its lifted run of input view elements under `rv`. -/
def ReadEventLandsRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz)
    (rv : RunVal 𝕜) (r : ReadEventSummary) : Prop :=
  match r.lift with
  | .memory => True
  | .unlifted _ => False
  | .elems elem span =>
    ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
      LoopSummary.TripsCountedRV rv r.loop (threadEnv L cid t) M₀ ∧
      ∀ iter, LoopSummary.InIterationRV rv r.loop (threadEnv L cid t) M₀ iter →
        let env := LoopSummary.envAt r.loop (threadEnv L cid t) iter
        HoldsInRV rv env M₀ r.guard →
        ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.inputs[elem.view]? = some view ∧
          ∃ f_layout, view.f_layout = some f_layout ∧
          ∃ idx, elem.indicesAtRV rv env M₀ = some idx ∧
          ∃ start, evalIntRV rv env M₀ r.addr = some start ∧ 0 < span ∧
            ∀ j < span, ((view.hasBuffer S.binding S.params L ∧
                ∃ p w_t, view.BufferCell S.params S.binding L p w_t ∧ span * w_t.bytes = r.bytes ∧
                  start = (p - j * w_t.bytes) % 2 ^ 64) ∨
              view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
              ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
                target.ptxWidth = some w_t ∧ span * w_t.bytes = r.bytes ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
                (span = 1 ∨ (p - j * w_t.bytes) % r.bytes = 0 ∧ (∃ f, target = .float f) ∧
                  ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x))

def WritesPlacedRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz)
    (rv : RunVal 𝕜) : Prop :=
  ViewsInMemory (S.spec sz) S.params S.binding L M₀ ∧
    OutputsApart (S.spec sz) S.params S.binding S.stateViews L M₀ ∧
    OutputBuffersPlaced (S.spec sz) S.params S.binding S.stateViews L M₀ ∧
    ∀ w ∈ E.writes, E.WriteEventLandsRV S L M₀ sz s i rv w

def RunsOverPaddingRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (rv : RunVal 𝕜)
    (w : WriteEventSummary) (cid : Dim3) (t iter : Nat) : Prop :=
  ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
    ∀ idx, w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx →
      ∀ k < w.span, ¬ o.shape.InShape (bumpLast idx k)

def OneWriterWithRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz)
    (rv : RunVal 𝕜) (w₁ : WriteEventSummary) : Prop :=
  ∀ w₂ ∈ E.writes, ∀ (cid cid' : Dim3) (t t' iter₁ iter₂ : Nat) (a₁ a₂ : ℤ),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    LoopSummary.InIterationRV rv w₁.loop (threadEnv L cid t) M₀ iter₁ →
    LoopSummary.InIterationRV rv w₂.loop (threadEnv L cid' t') M₀ iter₂ →
    HoldsInRV rv (LoopSummary.envAt w₁.loop (threadEnv L cid t) iter₁) M₀ w₁.guard →
    HoldsInRV rv (LoopSummary.envAt w₂.loop (threadEnv L cid' t') iter₂) M₀ w₂.guard →
    evalIntRV rv (LoopSummary.envAt w₁.loop (threadEnv L cid t) iter₁) M₀ w₁.addr = some a₁ →
    evalIntRV rv (LoopSummary.envAt w₂.loop (threadEnv L cid' t') iter₂) M₀ w₂.addr = some a₂ →
    a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes) →
    a₂.toNat = a₁.toNat ∧ w₂.bytes = w₁.bytes ∧
      ((w₂.span = w₁.span ∧ w₂.elem.view = w₁.elem.view ∧
        w₂.elem.indicesAtRV rv (LoopSummary.envAt w₂.loop (threadEnv L cid' t') iter₂) M₀ =
          w₁.elem.indicesAtRV rv (LoopSummary.envAt w₁.loop (threadEnv L cid t) iter₁) M₀) ∨
       (RunsOverPaddingRV S L M₀ sz rv w₁ cid t iter₁ ∧ RunsOverPaddingRV S L M₀ sz rv w₂ cid' t' iter₂))

/-- General `OutputPlaces` under `RunVal` when every guarded write lands on at least one in-shape element. -/
theorem outputPlacesRV_of_noPadding {Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → RunVal 𝕜 → Prop}
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (rv : RunVal 𝕜),
      Safe L M₀ sz rv → E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfiesRV L M₀ rv →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L E.ntid cid t →
      LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter →
      HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k)) :
    ∀ L M₀ M₁ sz s i rv, Safe L M₀ sz rv →
      E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfiesRV L M₀ rv → E.WritesPlacedRV S L M₀ sz s i rv →
      CellsReadInMemory (S.spec sz) S.params S.binding L M₀ → E.PreservesUnwrittenRV L M₀ M₁ rv →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
        ∀ idx : view.shape.Index,
          eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
            eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx]) := by
  intro L M₀ M₁ sz s i rv hSafe hL hM hS hpre hcuts hplaced hcells hpres layout hlay view hview f_layout hf_layout idx
  obtain ⟨hmem, hapart, _, hwl⟩ := hplaced
  obtain ⟨k', hk'_lt, rfl⟩ := List.getElem_of_mem hview
  have hk' : layout.outputs[k']? = some layout.outputs[k'] := List.getElem?_eq_some_iff.mpr ⟨hk'_lt, rfl⟩
  apply eval_eq_of_cellsRead S.binding S.params L M₁ M₀
  intro c hc hc0
  have hc_expr : c ∈ cellsRead S.binding S.params L M₀ ((layout.outputs[k']).expr idx) := by
    simpa [TensorLayout.expr, hf_layout] using hc
  have hc_pos := Width.bytes_pos c.2
  obtain ⟨_, hc64⟩ := (hcells layout hlay).2 layout.outputs[k'] hview idx c hc_expr
  apply hpres c.1.toNat c.2
  intro w hw cid t iter ⟨hg, hit, hgd, start, hstart, hlt1, hlt2⟩
  obtain ⟨-, hland⟩ := hwl w hw cid t hg
  obtain ⟨o, ho, fo, hfo, widx, hwidx, s', hs', hspan, -, hrun⟩ := hland iter hit hgd layout hlay
  rw [hstart, Option.some.injEq] at hs'; subst hs'
  obtain ⟨m, hms, hmc, hm_eq⟩ : ∃ m, start ≤ m ∧ c.1 ≤ m ∧ (m = start ∨ m = c.1) :=
    ⟨max start c.1, le_max_left _ _, le_max_right _ _, max_choice start c.1⟩
  rcases hrun with hrun | ⟨-, hpad⟩
  · have hrc := run_cellsL S hfo ((hmem layout hlay).2 o (List.mem_of_getElem? ho)) hrun
    obtain ⟨ha0, ha64, hpos⟩ := run_addr_rangeL hrc hspan
    obtain ⟨j, hj, p, wt, ⟨e, -, hcell⟩, hp0, hp1⟩ := elem_of_byteL hrc hspan hms (by omega) (by omega)
    have hdisj := (hapart layout hlay w.elem.view o ho e p wt hcell).2.2.2 k' layout.outputs[k'] hk' idx c hc_expr
    omega
  · obtain ⟨k, hk, hsh⟩ := hnopad w hw L M₀ sz s i rv hSafe hL hM hS hpre hcuts layout hlay o ho cid t iter hg hit hgd widx hwidx
    exact absurd hsh (hpad k hk).1

/-- General `OneWriter` under `RunVal` when every guarded write lands on in-shape elements and
any two overlapping writes to the same view/element agree on starting indices, `span`, and `bytes`. -/
theorem oneWriterRV_of_aligned_noPadding {Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → RunVal 𝕜 → Prop}
    (hlayout : ∀ sz, ∃ layout, (S.spec sz).Layout = some layout)
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (rv : RunVal 𝕜),
      Safe L M₀ sz rv → E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfiesRV L M₀ rv →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L E.ntid cid t →
      LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter →
      HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k))
    (halign : ∀ w₁ ∈ E.writes, ∀ w₂ ∈ E.writes, w₂.elem.view = w₁.elem.view →
      w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes ∧
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (rv : RunVal 𝕜),
        Safe L M₀ sz rv → E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
        (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
        E.CutValSatisfiesRV L M₀ rv →
        ∀ (cid : Dim3) (t iter : Nat) (idx : List ℤ),
          InGrid L E.ntid cid t →
          LoopSummary.InIterationRV rv w₁.loop (threadEnv L cid t) M₀ iter →
          HoldsInRV rv (LoopSummary.envAt w₁.loop (threadEnv L cid t) iter) M₀ w₁.guard →
          w₁.elem.indicesAtRV rv (LoopSummary.envAt w₁.loop (threadEnv L cid t) iter) M₀ = some idx →
          idx ≠ [] ∧ (w₁.span : ℤ) ∣ idx.getLastD 0) :
    ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
      E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfiesRV L M₀ rv → E.WritesPlacedRV S L M₀ sz s i rv →
      ∀ w₁ ∈ E.writes, E.OneWriterWithRV S L M₀ sz s i rv w₁ := by
  intro L M₀ sz s i rv hSafe hL hM hS hpre hcuts hplaced w₁ hw₁ w₂ hw₂
    cid cid' t t' iter₁ iter₂ a₁ a₂ hg hg' hit₁ hit₂ hg₁ hg₂ ha₁ ha₂ hmeet
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  obtain ⟨layout, hl⟩ := hlayout sz
  obtain ⟨-, hland₁⟩ := hwl w₁ hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hwl w₂ hw₂ cid' t' hg'
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hi₁, s₁, hs₁, hspan₁, -, hrun₁⟩ := hland₁ iter₁ hit₁ hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hi₂, s₂, hs₂, hspan₂, -, hrun₂⟩ := hland₂ iter₂ hit₂ hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁; subst hs₁
  rw [ha₂, Option.some.injEq] at hs₂; subst hs₂
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩
  swap
  · obtain ⟨k, hk, hsh⟩ := hnopad w₁ hw₁ L M₀ sz s i rv hSafe hL hM hS hpre hcuts layout hl o₁ ho₁ cid t iter₁ hg hit₁ hg₁ idx₁ hi₁
    exact absurd hsh (hpad₁ k hk).1
  rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  swap
  · obtain ⟨k, hk, hsh⟩ := hnopad w₂ hw₂ L M₀ sz s i rv hSafe hL hM hS hpre hcuts layout hl o₂ ho₂ cid' t' iter₂ hg' hit₂ hg₂ idx₂ hi₂
    exact absurd hsh (hpad₂ k hk).1
  obtain ⟨m, hma, hmb, hm⟩ : ∃ m, a₁ ≤ m ∧ a₂ ≤ m ∧ (m = a₁ ∨ m = a₂) :=
    ⟨max a₁ a₂, le_max_left _ _, le_max_right _ _, max_choice a₁ a₂⟩
  have hc₁ := run_cellsL S hf₁ ((hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)) hrun₁
  have hc₂ := run_cellsL S hf₂ ((hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂)) hrun₂
  obtain ⟨h0₁, h64₁, hpos₁⟩ := run_addr_rangeL hc₁ hspan₁
  obtain ⟨h0₂, h64₂, hpos₂⟩ := run_addr_rangeL hc₂ hspan₂
  obtain ⟨k₁, hk₁, p, wv, ⟨e₁, he₁, hcv⟩, hp⟩ := elem_of_byteL hc₁ hspan₁ hma (by omega) (by omega)
  obtain ⟨k₂, hk₂, q, wo, ⟨e₂, he₂, hco⟩, hq⟩ := elem_of_byteL hc₂ hspan₂ hmb (by omega) (by omega)
  have hone : w₁.elem.view = w₂.elem.view ∧ HEq e₁ e₂ := by
    by_contra hne
    have := (hapart layout hl w₁.elem.view o₁ ho₁ e₁ p wv hcv).2.1 w₂.elem.view o₂ ho₂ e₂ q wo hco
      (fun hk hh => hne ⟨hk, hh⟩)
    omega
  obtain ⟨hview, hheq⟩ := hone
  rw [← hview, ho₁, Option.some.injEq] at ho₂; subst ho₂
  rw [hf₁, Option.some.injEq] at hf₂; subst hf₂
  have hbump : bumpLast idx₁ k₁ = bumpLast idx₂ k₂ := by rw [← he₁, ← he₂, eq_of_heq hheq]
  obtain ⟨hsp, hby, hal₁⟩ := halign w₁ hw₁ w₂ hw₂ hview.symm
  obtain ⟨-, -, hal₂⟩ := halign w₂ hw₂ w₁ hw₁ hview
  obtain ⟨hne₁, hd₁⟩ := hal₁ L M₀ sz s i rv hSafe hL hM hS hpre hcuts cid t iter₁ idx₁ hg hit₁ hg₁ hi₁
  obtain ⟨hne₂, hd₂⟩ := hal₂ L M₀ sz s i rv hSafe hL hM hS hpre hcuts cid' t' iter₂ idx₂ hg' hit₂ hg₂ hi₂
  have hidx_eq : idx₂ = idx₁ :=
    KernelSummary.eq_of_bumpLast_aligned hne₁ hne₂ hd₁ (hsp ▸ hd₂) hk₁ (hsp ▸ hk₂) hbump
  subst hidx_eq
  obtain ⟨e₀, he₀⟩ := (hrun₁ 0 hspan₁).1.exists_toInts
  obtain ⟨p₁, t₁, wt₁, hev₁, -, -, hst₁, -⟩ := (hrun₁ 0 hspan₁).2 e₀ he₀
  obtain ⟨p₂, t₂, wt₂, hev₂, -, -, hst₂, -⟩ := (hrun₂ 0 hspan₂).2 e₀ he₀
  rw [hev₁, Option.some.injEq] at hev₂; cases hev₂
  have ha_eq : a₂ = a₁ := by rw [hst₁, hst₂]; simp
  refine ⟨by rw [ha_eq], hby, .inl ⟨hsp, hview.symm, by rw [hi₁, hi₂]⟩⟩

/-- Full `RunVal`-parameterized Structural Correctness Bundle for `E` against `S` under domain
condition `Safe L M₀ sz rv`. -/
structure RunValAllStructuralUnder (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → RunVal 𝕜 → Prop) : Prop where
  view_forms : S.HasViewForms
  output_places : ∀ L M₀ M₁ sz s i rv, Safe L M₀ sz rv →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfiesRV L M₀ rv → E.WritesPlacedRV S L M₀ sz s i rv →
    CellsReadInMemory (S.spec sz) S.params S.binding L M₀ → E.PreservesUnwrittenRV L M₀ M₁ rv →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
          eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx])
  cuts_hold : ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfiesRV L M₀ rv → ∀ cl ∈ E.cutLines, E.CutLineHoldsAtRV L M₀ rv cl
  writes_land : ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfiesRV L M₀ rv → ∀ w ∈ E.writes, E.WriteEventLandsRV S L M₀ sz s i rv w
  read_events_land : ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfiesRV L M₀ rv → ∀ r ∈ E.reads, E.ReadEventLandsRV S L M₀ sz s i rv r
  one_writer : ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
    E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfiesRV L M₀ rv → E.WritesPlacedRV S L M₀ sz s i rv →
    ∀ w₁ ∈ E.writes, E.OneWriterWithRV S L M₀ sz s i rv w₁
  elements_written : ∀ k : Nat, E.isAtomicAccumView k = false →
    ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
      E.LaunchFits S.block L → MemIntFits M₀ → S.Specialized L →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfiesRV L M₀ rv →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t iter,
          w.writerAtRV L M₀ rv idx.toInts = some (cid, t, iter) ∧ InGrid L E.ntid cid t ∧
          LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
          HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

end StructuralSummary
end RunValEval
end RunValStructural

/-! ## 9. `RunVal`-Parameterized Nested-Loop TMA/Box Structural Correctness

Combines `RunValEval` (opaque runtime oracle for `ctaTrips`, `carried`, `cutValue`, and `spec`)
with `NestedBoxStructural` (nested loops via `LoopSummary.outers` and TMA box elements via
`boxElems`) for persistent K-grouped TMA kernels. -/

section RunValNestedBoxStructural
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Outer loop iteration bounds under `evalIntRV`. -/
def LoopSummary.InOutersRV (rv : RunVal 𝕜) (M₀ : Mem 𝕜) :
    List (Nat × SymTerm × SymTerm) → (Var → Option (Val 𝕜)) → List ℕ → Nat → Prop
  | [], _, ks, _ => ks = []
  | (_, trips, _) :: rest, env, k :: ks, d =>
    (∃ n, evalIntRV rv env M₀ trips = some n ∧ (k : ℤ) < n) ∧
    LoopSummary.InOutersRV rv M₀ rest (fun v => if v = .iter d then some (.int k) else env v) ks (d + 1)
  | _ :: _, _, [], _ => False

/-- Outer loop trip-count validity obligations under `evalIntRV`. -/
def LoopSummary.OutersCountedRV (rv : RunVal 𝕜) (M₀ : Mem 𝕜) :
    List (Nat × SymTerm × SymTerm) → (Var → Option (Val 𝕜)) → Nat → Prop
  | [], _, _ => True
  | (_, trips, tripsHold) :: rest, env, d =>
    HoldsInRV rv env M₀ tripsHold ∧
    ∀ k : ℕ, (∃ n, evalIntRV rv env M₀ trips = some n ∧ (k : ℤ) < n) →
      LoopSummary.OutersCountedRV rv M₀ rest (fun v => if v = .iter d then some (.int k) else env v) (d + 1)

/-- Environment for a thread `(cid, t)` at outer loop iterations `outers`, innermost loop iteration
`iter`, and TMA box element `box` (before applying `withRunVal rv`). -/
def nestedIterBoxEnvRV (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (outers : List ℕ) (iter : Nat) (boxElems : Option Nat) (box : Nat) :
    Var → Option (Val 𝕜) :=
  boxEnvAt boxElems (LoopSummary.envAt l? (LoopSummary.bindOuters (threadEnv L cid t) outers 0) iter) box

/-- Nested-loop outer iterations of `l?` under `rv` (`outers = []` when `l? = none`). -/
def LoopSummary.InOuterLoopsRV (rv : RunVal 𝕜) (l? : Option LoopSummary) (env : Var → Option (Val 𝕜))
    (M₀ : Mem 𝕜) (outers : List ℕ) : Prop :=
  match l? with
  | none => outers = []
  | some l => LoopSummary.InOutersRV rv M₀ l.outers env outers 0

/-- Nested-loop trip-count validity for all outer loops and the innermost loop of `l?` under `rv`. -/
def LoopSummary.NestedTripsCountedRV (rv : RunVal 𝕜) (l? : Option LoopSummary)
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : Prop :=
  match l? with
  | none => True
  | some l =>
    LoopSummary.OutersCountedRV rv M₀ l.outers env 0 ∧
    ∀ outers, LoopSummary.InOutersRV rv M₀ l.outers env outers 0 →
      LoopSummary.TripsCountedRV rv (some l) (LoopSummary.bindOuters env outers 0) M₀

/-- Nested-loop TMA/box write `w` runs at `(cid, t, outers, iter, box)` under `rv` and overlaps `[a, a + n)`. -/
def WriteEventSummary.NestedBoxOverlapsRV (w : WriteEventSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (ntid : Nat) (rv : RunVal 𝕜) (cid : Dim3) (t : Nat) (outers : List ℕ) (iter box : Nat)
    (a n : Nat) : Prop :=
  InGrid L ntid cid t ∧
  LoopSummary.InOuterLoopsRV rv w.loop (threadEnv L cid t) M₀ outers ∧
  LoopSummary.InIterationRV rv w.loop (LoopSummary.bindOuters (threadEnv L cid t) outers 0) M₀ iter ∧
  InBox w.boxElems box ∧
  HoldsInRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ w.guard ∧
  ∃ start : ℤ, evalIntRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ w.addr = some start ∧
    start.toNat < a + n ∧ a < start.toNat + w.bytes

namespace StructuralSummary
variable (S : MemSpec 𝕜) (E : StructuralSummary)

/-- Memory `M₁` preserves every cell `(a, wc)` of `M₀` that no running nested-loop TMA/box write overlaps under `rv`. -/
def NestedBoxPreservesUnwrittenRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (rv : RunVal 𝕜) : Prop :=
  ∀ (a : Nat) (wc : Width),
    (∀ w ∈ E.writes, ∀ cid t outers iter box, ¬ w.NestedBoxOverlapsRV L M₀ E.ntid rv cid t outers iter box a wc.bytes) →
    MemRead.load M₁ a wc = MemRead.load M₀ a wc

/-- Write `w` lands on its run of output elements (or disjoint padding cells) under `rv` at every
grid thread, outer iterations, inner iteration, and TMA box element. -/
def NestedBoxWriteEventLandsRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz)
    (rv : RunVal 𝕜) (w : WriteEventSummary) : Prop :=
  ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
    LoopSummary.NestedTripsCountedRV rv w.loop (threadEnv L cid t) M₀ ∧
    ∀ outers, LoopSummary.InOuterLoopsRV rv w.loop (threadEnv L cid t) M₀ outers →
      ∀ iter, LoopSummary.InIterationRV rv w.loop (LoopSummary.bindOuters (threadEnv L cid t) outers 0) M₀ iter →
        ∀ box, InBox w.boxElems box →
          let env := nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box
          HoldsInRV rv env M₀ w.guard →
          ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.outputs[w.elem.view]? = some view ∧
            ∃ f_layout, view.f_layout = some f_layout ∧
            ∃ idx, w.elem.indicesAtRV rv env M₀ = some idx ∧
            ∃ start, evalIntRV rv env M₀ w.addr = some start ∧ 0 < w.span ∧
              (widthOfBytes w.bytes).isSome ∧
              ((∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
                ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
                  target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
                  (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) ∨
              (view.hasBuffer S.binding S.params L ∧ ∀ k < w.span, ¬ view.shape.InShape (bumpLast idx k) ∧
                ∃ p w_t, view.BufferCell S.params S.binding L p w_t ∧ w.span * w_t.bytes = w.bytes ∧
                  start = (p - k * w_t.bytes) % 2 ^ 64 ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
                  ∀ (k' : ℕ) (o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))), layout.outputs[k']? = some o →
                    ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt S.params S.binding L M₀ e q wo →
                      p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p))

/-- The pointer of element `e` of `view` in `M₀`: either `⟪view.var[e] + f_layout[e]⟫` when
`view.f_layout = some f_layout`, or `⟪a + b⟫` when `view.f_layout = none` and `view.var[e] = a[b]`
is a direct memory dereference (e.g., `grouped_layout[g]`, matching `Spec.Lowering.eval` / `cellsRead`). -/
def TensorLayoutElemPtrAt {T : Type} (view : TensorLayout T)
    (binding : Binding) (params : List Param) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (e : view.shape.Index) (p : ℤ) (target : SrcType) : Prop :=
  (∃ f_layout, view.f_layout = some f_layout ∧
    eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target)) ∨
  (view.f_layout = none ∧ ∃ a b, view.var[e] = .get a b ∧
    (binding (Layout.Expr.get a b).toString).isSome = false ∧
    eval binding params L M₀ (a + b) = some (.pointer p target))

/-- Global read `r` lands on its lifted run of input view elements under `rv` at every grid thread,
outer iterations, inner iteration, and TMA box element. -/
def NestedBoxReadEventLandsRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz)
    (rv : RunVal 𝕜) (r : ReadEventSummary) : Prop :=
  match r.lift with
  | .memory => True
  | .unlifted _ => False
  | .elems elem span =>
    ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
      LoopSummary.NestedTripsCountedRV rv r.loop (threadEnv L cid t) M₀ ∧
      ∀ outers, LoopSummary.InOuterLoopsRV rv r.loop (threadEnv L cid t) M₀ outers →
        ∀ iter, LoopSummary.InIterationRV rv r.loop (LoopSummary.bindOuters (threadEnv L cid t) outers 0) M₀ iter →
          ∀ box, InBox r.boxElems box →
            let env := nestedIterBoxEnvRV L cid t r.loop outers iter r.boxElems box
            HoldsInRV rv env M₀ r.guard →
            ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.inputs[elem.view]? = some view ∧
              ∃ idx, elem.indicesAtRV rv env M₀ = some idx ∧
              ∃ start, evalIntRV rv env M₀ r.addr = some start ∧ 0 < span ∧
                ∀ j < span, ((view.hasBuffer S.binding S.params L ∧
                    ∃ p w_t, view.BufferCell S.params S.binding L p w_t ∧ span * w_t.bytes = r.bytes ∧
                      start = (p - j * w_t.bytes) % 2 ^ 64) ∨
                  view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
                  ∃ p target w_t, TensorLayoutElemPtrAt view S.binding S.params L M₀ e p target ∧
                    target.ptxWidth = some w_t ∧ span * w_t.bytes = r.bytes ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
                    (span = 1 ∨ (p - j * w_t.bytes) % r.bytes = 0 ∧ (∃ f, target = .float f) ∧
                      ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x))

def NestedBoxWritesPlacedRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz)
    (rv : RunVal 𝕜) : Prop :=
  ViewsInMemory (S.spec sz) S.params S.binding L M₀ ∧
    OutputsApart (S.spec sz) S.params S.binding S.stateViews L M₀ ∧
    OutputBuffersPlaced (S.spec sz) S.params S.binding S.stateViews L M₀ ∧
    ∀ w ∈ E.writes, E.NestedBoxWriteEventLandsRV S L M₀ sz s i rv w

def NestedBoxRunsOverPaddingRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (rv : RunVal 𝕜)
    (w : WriteEventSummary) (cid : Dim3) (t : Nat) (outers : List ℕ) (iter box : Nat) : Prop :=
  ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
    ∀ idx, w.elem.indicesAtRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ = some idx →
      ∀ k < w.span, ¬ o.shape.InShape (bumpLast idx k)

def NestedBoxOneWriterWithRV (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz)
    (rv : RunVal 𝕜) (w₁ : WriteEventSummary) : Prop :=
  ∀ w₂ ∈ E.writes, ∀ (cid cid' : Dim3) (t t' : Nat) (outers₁ outers₂ : List ℕ) (iter₁ iter₂ box₁ box₂ : Nat) (a₁ a₂ : ℤ),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    LoopSummary.InOuterLoopsRV rv w₁.loop (threadEnv L cid t) M₀ outers₁ →
    LoopSummary.InOuterLoopsRV rv w₂.loop (threadEnv L cid' t') M₀ outers₂ →
    LoopSummary.InIterationRV rv w₁.loop (LoopSummary.bindOuters (threadEnv L cid t) outers₁ 0) M₀ iter₁ →
    LoopSummary.InIterationRV rv w₂.loop (LoopSummary.bindOuters (threadEnv L cid' t') outers₂ 0) M₀ iter₂ →
    InBox w₁.boxElems box₁ → InBox w₂.boxElems box₂ →
    HoldsInRV rv (nestedIterBoxEnvRV L cid t w₁.loop outers₁ iter₁ w₁.boxElems box₁) M₀ w₁.guard →
    HoldsInRV rv (nestedIterBoxEnvRV L cid' t' w₂.loop outers₂ iter₂ w₂.boxElems box₂) M₀ w₂.guard →
    evalIntRV rv (nestedIterBoxEnvRV L cid t w₁.loop outers₁ iter₁ w₁.boxElems box₁) M₀ w₁.addr = some a₁ →
    evalIntRV rv (nestedIterBoxEnvRV L cid' t' w₂.loop outers₂ iter₂ w₂.boxElems box₂) M₀ w₂.addr = some a₂ →
    a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes) →
    a₂.toNat = a₁.toNat ∧ w₂.bytes = w₁.bytes ∧
      ((w₂.span = w₁.span ∧ w₂.elem.view = w₁.elem.view ∧
        w₂.elem.indicesAtRV rv (nestedIterBoxEnvRV L cid' t' w₂.loop outers₂ iter₂ w₂.boxElems box₂) M₀ =
          w₁.elem.indicesAtRV rv (nestedIterBoxEnvRV L cid t w₁.loop outers₁ iter₁ w₁.boxElems box₁) M₀) ∨
       (NestedBoxRunsOverPaddingRV S L M₀ sz rv w₁ cid t outers₁ iter₁ box₁ ∧
        NestedBoxRunsOverPaddingRV S L M₀ sz rv w₂ cid' t' outers₂ iter₂ box₂))

/-- General `OutputPlaces` under `RunVal` + nested-loop TMA/box when every guarded write lands in-shape. -/
theorem outputPlacesNestedBoxRV_of_noPadding {Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → RunVal 𝕜 → Prop}
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (rv : RunVal 𝕜),
      Safe L M₀ sz rv → E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfiesRV L M₀ rv →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t : Nat) (outers : List ℕ) (iter box : Nat), InGrid L E.ntid cid t →
      LoopSummary.InOuterLoopsRV rv w.loop (threadEnv L cid t) M₀ outers →
      LoopSummary.InIterationRV rv w.loop (LoopSummary.bindOuters (threadEnv L cid t) outers 0) M₀ iter →
      InBox w.boxElems box →
      HoldsInRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAtRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k)) :
    ∀ L M₀ M₁ sz s i rv, Safe L M₀ sz rv →
      E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfiesRV L M₀ rv → E.NestedBoxWritesPlacedRV S L M₀ sz s i rv →
      CellsReadInMemory (S.spec sz) S.params S.binding L M₀ → E.NestedBoxPreservesUnwrittenRV L M₀ M₁ rv →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
        ∀ idx : view.shape.Index,
          eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
            eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx]) := by
  intro L M₀ M₁ sz s i rv hSafe hL hT hM hSp hpre hcuts hplaced hcells hpres layout hlay view hview f_layout hf_layout idx
  obtain ⟨hmem, hapart, _, hwl⟩ := hplaced
  obtain ⟨k', hk'_lt, rfl⟩ := List.getElem_of_mem hview
  have hk' : layout.outputs[k']? = some layout.outputs[k'] := List.getElem?_eq_some_iff.mpr ⟨hk'_lt, rfl⟩
  apply eval_eq_of_cellsRead S.binding S.params L M₁ M₀
  intro c hc hc0
  have hc_expr : c ∈ cellsRead S.binding S.params L M₀ ((layout.outputs[k']).expr idx) := by
    simpa [TensorLayout.expr, hf_layout] using hc
  have hc_pos := Width.bytes_pos c.2
  obtain ⟨_, hc64⟩ := (hcells layout hlay).2 layout.outputs[k'] hview idx c hc_expr
  apply hpres c.1.toNat c.2
  intro w hw cid t outers iter box ⟨hg, hout, hit, hbox, hgd, start, hstart, hlt1, hlt2⟩
  obtain ⟨-, hland⟩ := hwl w hw cid t hg
  obtain ⟨o, ho, fo, hfo, widx, hwidx, s', hs', hspan, -, hrun⟩ := hland outers hout iter hit box hbox hgd layout hlay
  rw [hstart, Option.some.injEq] at hs'; subst hs'
  obtain ⟨m, hms, hmc, hm_eq⟩ : ∃ m, start ≤ m ∧ c.1 ≤ m ∧ (m = start ∨ m = c.1) :=
    ⟨max start c.1, le_max_left _ _, le_max_right _ _, max_choice start c.1⟩
  rcases hrun with hrun | ⟨-, hpad⟩
  · have hrc := run_cellsL S hfo ((hmem layout hlay).2 o (List.mem_of_getElem? ho)) hrun
    obtain ⟨ha0, ha64, hpos⟩ := run_addr_rangeL hrc hspan
    obtain ⟨j, hj, p, wt, ⟨e, -, hcell⟩, hp0, hp1⟩ := elem_of_byteL hrc hspan hms (by omega) (by omega)
    have hdisj := (hapart layout hlay w.elem.view o ho e p wt hcell).2.2.2 k' layout.outputs[k'] hk' idx c hc_expr
    omega
  · obtain ⟨k, hk, hsh⟩ := hnopad w hw L M₀ sz s i rv hSafe hL hT hM hSp hpre hcuts layout hlay o ho cid t outers iter box hg hout hit hbox hgd widx hwidx
    exact absurd hsh (hpad k hk).1

/-- General `OneWriter` under `RunVal` + nested-loop TMA/box when every write has `span = 1` and lands in-shape. -/
theorem oneWriterNestedBoxRV_of_span1_noPadding {Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → RunVal 𝕜 → Prop}
    (hspan1 : ∀ w ∈ E.writes, w.span = 1)
    (hbytes_eq : ∀ w₁ ∈ E.writes, ∀ w₂ ∈ E.writes, w₂.elem.view = w₁.elem.view → w₂.bytes = w₁.bytes)
    (hlayout_of_pre : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      ∃ layout, (S.spec sz).Layout = some layout)
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (rv : RunVal 𝕜),
      Safe L M₀ sz rv → E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfiesRV L M₀ rv →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t : Nat) (outers : List ℕ) (iter box : Nat), InGrid L E.ntid cid t →
      LoopSummary.InOuterLoopsRV rv w.loop (threadEnv L cid t) M₀ outers →
      LoopSummary.InIterationRV rv w.loop (LoopSummary.bindOuters (threadEnv L cid t) outers 0) M₀ iter →
      InBox w.boxElems box →
      HoldsInRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAtRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ = some idx →
      o.shape.InShape idx) :
    ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
      E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfiesRV L M₀ rv → E.NestedBoxWritesPlacedRV S L M₀ sz s i rv →
      ∀ w₁ ∈ E.writes, E.NestedBoxOneWriterWithRV S L M₀ sz s i rv w₁ := by
  intro L M₀ sz s i rv hSafe hL hT hM hSp hpre hcuts hplaced w₁ hw₁ w₂ hw₂
    cid cid' t t' outers₁ outers₂ iter₁ iter₂ box₁ box₂ a₁ a₂
    hg hg' hout₁ hout₂ hit₁ hit₂ hbox₁ hbox₂ hg₁ hg₂ ha₁ ha₂ hmeet
  obtain ⟨hmem, hapart, -, hwl⟩ := hplaced
  obtain ⟨layout, hl⟩ := hlayout_of_pre L M₀ sz s i hpre
  obtain ⟨-, hland₁⟩ := hwl w₁ hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hwl w₂ hw₂ cid' t' hg'
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hi₁, s₁, hs₁, hspan₁, -, hrun₁⟩ := hland₁ outers₁ hout₁ iter₁ hit₁ box₁ hbox₁ hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hi₂, s₂, hs₂, hspan₂, -, hrun₂⟩ := hland₂ outers₂ hout₂ iter₂ hit₂ box₂ hbox₂ hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁; subst hs₁
  rw [ha₂, Option.some.injEq] at hs₂; subst hs₂
  have hsp1 := hspan1 w₁ hw₁
  have hsp2 := hspan1 w₂ hw₂
  have hsh₁ := hnopad w₁ hw₁ L M₀ sz s i rv hSafe hL hT hM hSp hpre hcuts layout hl o₁ ho₁ cid t outers₁ iter₁ box₁ hg hout₁ hit₁ hbox₁ hg₁ idx₁ hi₁
  have hsh₂ := hnopad w₂ hw₂ L M₀ sz s i rv hSafe hL hT hM hSp hpre hcuts layout hl o₂ ho₂ cid' t' outers₂ iter₂ box₂ hg' hout₂ hit₂ hbox₂ hg₂ idx₂ hi₂
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩
  swap; · exact absurd (by rwa [bumpLast_zero_eq]) (hpad₁ 0 hspan₁).1
  rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  swap; · exact absurd (by rwa [bumpLast_zero_eq]) (hpad₂ 0 hspan₂).1
  obtain ⟨m, hma, hmb, hm⟩ : ∃ m, a₁ ≤ m ∧ a₂ ≤ m ∧ (m = a₁ ∨ m = a₂) :=
    ⟨max a₁ a₂, le_max_left _ _, le_max_right _ _, max_choice a₁ a₂⟩
  have hc₁ := run_cellsL S hf₁ ((hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)) hrun₁
  have hc₂ := run_cellsL S hf₂ ((hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂)) hrun₂
  obtain ⟨h0₁, h64₁, hpos₁⟩ := run_addr_rangeL hc₁ hspan₁
  obtain ⟨h0₂, h64₂, hpos₂⟩ := run_addr_rangeL hc₂ hspan₂
  obtain ⟨k₁, hk₁, p, wv, ⟨e₁, he₁, hcv⟩, hp⟩ := elem_of_byteL hc₁ hspan₁ hma (by omega) (by omega)
  obtain ⟨k₂, hk₂, q, wo, ⟨e₂, he₂, hco⟩, hq⟩ := elem_of_byteL hc₂ hspan₂ hmb (by omega) (by omega)
  have hone : w₁.elem.view = w₂.elem.view ∧ HEq e₁ e₂ := by
    by_contra hne
    have := (hapart layout hl w₁.elem.view o₁ ho₁ e₁ p wv hcv).2.1 w₂.elem.view o₂ ho₂ e₂ q wo hco
      (fun hk hh => hne ⟨hk, hh⟩)
    omega
  obtain ⟨hview, hheq⟩ := hone
  have hk10 : k₁ = 0 := by omega
  have hk20 : k₂ = 0 := by omega
  subst hk10 hk20
  rw [bumpLast_zero_eq] at he₁ he₂
  rw [← hview, ho₁, Option.some.injEq] at ho₂; subst ho₂
  have hidx_eq : idx₂ = idx₁ := by rw [← he₁, ← he₂, eq_of_heq hheq]
  subst hidx_eq
  rw [hf₁, Option.some.injEq] at hf₂; subst hf₂
  obtain ⟨e, he⟩ := (hrun₁ 0 hspan₁).1.exists_toInts
  obtain ⟨p1, t1, wt1, hev1, -, -, ha1_eq, -⟩ := (hrun₁ 0 hspan₁).2 e he
  obtain ⟨p2, t2, wt2, hev2, -, -, ha2_eq, -⟩ := (hrun₂ 0 hspan₂).2 e he
  rw [hev1, Option.some.injEq] at hev2; cases hev2
  have ha_eq : a₂ = a₁ := by rw [ha1_eq, ha2_eq]; simp
  refine ⟨by rw [ha_eq], hbytes_eq w₁ hw₁ w₂ hw₂ hview.symm, .inl ⟨by omega, hview.symm, ?_⟩⟩
  rw [hi₁, hi₂]

/-- Full `RunVal`-parameterized Nested-Loop TMA/Box Structural Correctness Bundle for `E` against `S`
under runtime oracle contract `Safe L M₀ sz rv`. -/
structure RunValNestedBoxAllStructuralUnder (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → RunVal 𝕜 → Prop) : Prop where
  view_forms : HasViewFormsOfLayout S
  output_places : ∀ L M₀ M₁ sz s i rv, Safe L M₀ sz rv →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfiesRV L M₀ rv → E.NestedBoxWritesPlacedRV S L M₀ sz s i rv →
    CellsReadInMemory (S.spec sz) S.params S.binding L M₀ → E.NestedBoxPreservesUnwrittenRV L M₀ M₁ rv →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) =
          eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx])
  cuts_hold : ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfiesRV L M₀ rv → ∀ cl ∈ E.cutLines, E.CutLineHoldsAtRV L M₀ rv cl
  writes_land : ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfiesRV L M₀ rv → ∀ w ∈ E.writes, E.NestedBoxWriteEventLandsRV S L M₀ sz s i rv w
  read_events_land : ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfiesRV L M₀ rv → ∀ r ∈ E.reads, E.NestedBoxReadEventLandsRV S L M₀ sz s i rv r
  one_writer : ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
    E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfiesRV L M₀ rv → E.NestedBoxWritesPlacedRV S L M₀ sz s i rv →
    ∀ w₁ ∈ E.writes, E.NestedBoxOneWriterWithRV S L M₀ sz s i rv w₁
  elements_written : ∀ k : Nat, E.isAtomicAccumView k = false →
    ∀ L M₀ sz s i rv, Safe L M₀ sz rv →
      E.LaunchFits S.block L → TmaMapsFit L → MemIntFits M₀ → S.pre L M₀ →
      (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      E.CutValSatisfiesRV L M₀ rv →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t outers iter box,
          InGrid L E.ntid cid t ∧
          LoopSummary.InOuterLoopsRV rv w.loop (threadEnv L cid t) M₀ outers ∧
          LoopSummary.InIterationRV rv w.loop (LoopSummary.bindOuters (threadEnv L cid t) outers 0) M₀ iter ∧
          InBox w.boxElems box ∧
          HoldsInRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAtRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

end StructuralSummary
end RunValNestedBoxStructural

end PtxSem.Symbolic.Reconstruct.StructuralCert
