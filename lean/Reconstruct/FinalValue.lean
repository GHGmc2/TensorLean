import Reconstruct.StructuralCert
import Reconstruct.Numerics.Core
import Reconstruct.Numerics.Widening
import Reconstruct.Numerics.InfReplay
import Reconstruct.Bridge
import Reconstruct.SummaryTactic

/-!
# Release-Clean Functional Exact-Value Proof Core (`Reconstruct.FinalValue`)

Pure, zero-`Check`, zero-`ErrorBound`, zero-SMT, zero-`sorry`, zero-`native_decide` proof-checking
infrastructure connecting `StructuralSummary` (`Reconstruct.StructuralCert`), `KernelNumericsSummary`
(`Reconstruct.Numerics.Core`), and `MemSpec` (`Spec.Lowering.MemSpec`) for standalone `Functional/`
(`final_values`) proofs of looped & shared-memory CUDA/PTX kernels:

1. **`ExactDefsRun`, `EnvBaseAgree`, & `EnvCtaAgree`**:
   The exact-value half of `KernelNumericsSummary.DefsRun` (all `readDefs`, `familyDefs`, `folds`,
   and `wgDefs` exact equations), directly implied by `DefsRun.toExact` so `Functional/` composes
   seamlessly with `Numerics/WriteFits.lean`.
2. **Unified Functional Value Obligations (`WriteExactValueAt`, `AllFinalValuesUnder`, `AllFinalValues`)**:
   Pairs every write `w` of `StructuralSummary` with its exact PTX expression `nw.ptxValue` in
   `KernelNumericsSummary` and proves that under `Safe`, `LaunchFits`, `LoweredSpec.pre`,
   `EnvBaseAgree`, and `ExactDefsRun`, `exactVal env M₀ nw.ptxValue` evaluates to a `Val 𝕜` whose
   every lane `k < w.span` (`valElementOf w.span k`) matches `(S.spec sz).f_math` / `f_machine`.
3. **`ReadEventLands` → `M₀.load` Spec-Value Extraction (`span = 1, 2, 4`)**:
   Reuses already-proved `Structural.read_events_land` to extract exact spec tensor elements from
   `M₀.load` without duplicating address arithmetic.
4. **General `exactVal` Algebraic, Loop-Fold & Reflective Pure-Int Evaluation Lemmas**:
   - Exact `fp32` `add`/`sub`/`mul`/`fma`/`exp`/`log`, `cvtPack .bf16x2`, `pack .b64`, `lo`/`hi`,
     and `bf16x2` bit-unpack idioms (`and.b32 _ 0xFFFF0000`, `shl.b32 _ 16`).
   - Exact `fp32` sum-fold (`exactVal_sumFold_fp32`) and FMA-fold (`exactVal_fmaFold_fp32`).
   - General reflective pure-integer evaluator `evalPureIntWith` for arbitrary `(tid, partIndex, ...)`
     index/swizzle terms (`by decide`, zero `native_decide`).
-/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.FinalValue

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.Numerics PtxSem.Symbolic.Reconstruct.Bridge
open PtxSem.Symbolic.Reconstruct.TermEquiv

section ExactDefs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. `EnvBaseAgree`, `EnvCtaAgree` & `ExactDefsRun` -/

/-- Whether `v` is a call-table / fold / read-definition slot governed by `ExactDefsRun` / `DefsRun`
rather than the base thread/CTA/launch/cut environment. -/
def isCallTableVar : Var → Bool
  | .carriedAt .. | .carriedHwAt ..
  | .readAt .. | .readHwAt ..
  | .familyAt .. | .familyHwAt ..
  | .wgElemAt .. | .wgElemHwAt ..
  | .dotTyAt .. | .dotLenAt .. | .dotFactorHwAt ..
  | .familyDotTyAt .. | .familyDotLenAt .. | .familyDotFactorHwAt .. => true
  | _ => false

/-- Whether `v` is a thread-dependent special register (`%tid.*`, `%laneid`, `%cluster_cta*`) that
`Numerics.envAt` (which updates `.tid` and `.iter d`) does not rewrite. Symbolic execution lowers
thread indices to `Var.tid`, so these never appear in `StructuralSummary` or `KernelNumericsSummary`. -/
def isThreadLocalSreg : Var → Bool
  | .sreg .tidX | .sreg .tidY | .sreg .tidZ | .sreg .laneid
  | .sreg .clusterCtarank | .sreg .clusterCtaidX | .sreg .clusterCtaidY | .sreg .clusterCtaidZ => true
  | _ => false

/-- `env` agrees with base environment `base` on every non-call-table variable (`.tid`, `.iter`,
`.sreg`, `.param`, `.cutAt`, `.outIndex`, `.bound`, `.partIndex`, `.boxElem`, `.tmap*`, etc.). -/
def EnvBaseAgree (base env : Var → Option (Val 𝕜)) : Prop :=
  ∀ v : Var, isCallTableVar v = false → env v = base v

/-- `env` agrees with `base` on every non-call-table, non-thread-local-sreg variable (in particular
`.tid`, `.iter`, `.param`, `.sreg .ctaidX/Y/Z`, `.sreg .nctaidX/Y/Z`, `.cutAt`, `.partIndex`, `.tmap*`). -/
def EnvCtaAgree (base env : Var → Option (Val 𝕜)) : Prop :=
  ∀ v : Var, isCallTableVar v = false → isThreadLocalSreg v = false → env v = base v

theorem EnvBaseAgree.toCtaAgree {base env : Var → Option (Val 𝕜)} (h : EnvBaseAgree base env) :
    EnvCtaAgree base env :=
  fun v hv _ => h v hv

theorem EnvBaseAgree.refl (env : Var → Option (Val 𝕜)) : EnvBaseAgree env env :=
  fun _ _ => rfl

theorem EnvCtaAgree.refl (env : Var → Option (Val 𝕜)) : EnvCtaAgree env env :=
  fun _ _ _ => rfl

theorem EnvCtaAgree.symm {a b : Var → Option (Val 𝕜)} (h : EnvCtaAgree a b) : EnvCtaAgree b a :=
  fun v hv hs => (h v hv hs).symm

theorem EnvCtaAgree.trans {a b c : Var → Option (Val 𝕜)} (h1 : EnvCtaAgree a b) (h2 : EnvCtaAgree b c) :
    EnvCtaAgree a c :=
  fun v hv hs => (h2 v hv hs).trans (h1 v hv hs)

theorem EnvBaseAgree.envAt {base env : Var → Option (Val 𝕜)} (h : EnvBaseAgree base env)
    (d : ℕ) (t k : ℤ) :
    EnvBaseAgree (Numerics.envAt base d t k) (Numerics.envAt env d t k) := by
  intro v hv
  simp only [Numerics.envAt]
  split_ifs
  · rfl
  · rfl
  · exact h v hv

theorem EnvBaseAgree.envAtIndices {base env : Var → Option (Val 𝕜)} (h : EnvBaseAgree base env)
    (d : ℕ) (t k : ℤ) (vs : List Var) (is : List ℤ) :
    EnvBaseAgree (Numerics.envAtIndices base d t k vs is) (Numerics.envAtIndices env d t k vs is) := by
  intro v hv
  simp only [Numerics.envAtIndices]
  cases (vs.zip is).lookup v with
  | some _ => rfl
  | none => exact h.envAt d t k v hv

theorem EnvBaseAgree.envAtElem {base env : Var → Option (Val 𝕜)} (h : EnvBaseAgree base env)
    (d : ℕ) (t k n : ℤ) :
    EnvBaseAgree (Numerics.envAtElem base d t k n) (Numerics.envAtElem env d t k n) := by
  intro v hv
  simp only [Numerics.envAtElem]
  split_ifs
  · rfl
  · exact h.envAt d t k v hv

theorem EnvBaseAgree.setTid {base env : Var → Option (Val 𝕜)} (h : EnvBaseAgree base env) (t' : ℤ) :
    EnvBaseAgree (envSetTid base t') (envSetTid env t') := by
  intro v hv
  simp only [envSetTid]
  split_ifs
  · rfl
  · exact h v hv

/-- Base value environment at `(cuts, L, cid, t, l?, iter)`: equals `cutIterEnv` for looped sites,
and binds the depth-0 slot `Var.iter 0 ↦ 0` for non-loop sites so `KernelNumericsSummary` depth-0
`readOf`/`familyReadOf` calls evaluate cleanly. -/
def writeBaseEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (iter : Nat) : Var → Option (Val 𝕜) :=
  Numerics.envAt (cutThreadEnv cuts L cid t) (match l? with | some l => l.depth | none => 0) t iter

/-- `Numerics.envAt` over `writeBaseEnv cuts L cid t none 0` agrees with `cutIterEnv` of a depth-`l.depth`
loop `(some l)` at any thread `t'` and iteration `k'` on every non-call-table, non-thread-local-sreg
variable (when `l.depth = 0`, `.iter 0` is overwritten with `k'`). -/
theorem envCtaAgree_envAt_cutIterEnv {env : Var → Option (Val 𝕜)} {cuts : CutVal} {L : Launch 𝕜}
    {cid : Dim3} {t t' k' : Nat} {l : LoopSummary} (hd : l.depth = 0)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env) :
    EnvCtaAgree (cutIterEnv cuts L cid t' (some l) k') (Numerics.envAt env l.depth t' k') := by
  intro v hv hs
  simp only [Numerics.envAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal]
  by_cases h1 : v = .tid
  · subst h1; simp [threadEnv]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v = .iter l.depth
    · subst h2; simp
    · simp only [h2, ↓reduceIte]
      rw [hbase v hv]
      have h2' : v ≠ .iter 0 := hd ▸ h2
      simp only [writeBaseEnv, Numerics.envAt, h1, h2', ↓reduceIte, cutThreadEnv, withCutVal]
      cases v with
      | tid => exact absurd rfl h1
      | sreg r =>
        cases r <;> simp [isThreadLocalSreg] at hs <;> simp [threadEnv, Launch.sreg]
      | _ => rfl

/-- `writeBaseEnv cuts L cid t none 0` agrees with `cutIterEnv cuts L cid t none 0` on every variable
except `.iter 0`. -/
theorem writeBaseEnv_eq_cutIterEnv_of_ne_iter0 {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {v : Var} (h : v ≠ .iter 0) :
    writeBaseEnv cuts L cid t none 0 v = cutIterEnv cuts L cid t none 0 v := by
  simp only [writeBaseEnv, Numerics.envAt, cutIterEnv, LoopSummary.envAt, h, ↓reduceIte]
  by_cases h1 : v = .tid
  · subst h1; simp [cutThreadEnv, withCutVal, threadEnv]
  · simp [h1]

/-- `Numerics.envAtIndices` over `writeBaseEnv cuts L cid t none 0` agrees with
`cutIterEnv cuts L cid t' (some l) k'` on every variable not in `vs` (and not call-table /
thread-local-sreg). -/
theorem envCtaAgree_envAtIndices_cutIterEnv_of_not_mem {env : Var → Option (Val 𝕜)} {cuts : CutVal}
    {L : Launch 𝕜} {cid : Dim3} {t t' k' : Nat} {l : LoopSummary} {vs : List Var} {is : List ℤ}
    (hd : l.depth = 0)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    {v : Var} (hv : isCallTableVar v = false) (hs : isThreadLocalSreg v = false)
    (hnot : (vs.zip is).lookup v = none) :
    Numerics.envAtIndices env l.depth t' k' vs is v = cutIterEnv cuts L cid t' (some l) k' v := by
  simp only [Numerics.envAtIndices, hnot]
  exact envCtaAgree_envAt_cutIterEnv hd hbase v hv hs

/-- Whether `f : Fn2` reads a call-table slot (`readOf`, `readIn`, `carried`). -/
def isCallFn2 : Fn2 → Bool
  | .readOf .. | .readIn .. | .carried .. => true
  | _ => false

/-- Whether `SymTerm` `x` references any call-table variable, thread-local `SReg`, or call operator
(`readOf`, `familyReadOf`, `carried`, `wgElemOf`). Terms with `hasCallTerm x = false` evaluate
identically across any two `EnvCtaAgree` (and in particular `EnvBaseAgree`) environments. -/
def hasCallTerm : SymTerm → Bool
  | .const _ | .unknown => false
  | .var v => isCallTableVar v || isThreadLocalSreg v
  | .app1 _ a => hasCallTerm a
  | .app2 f a b => isCallFn2 f || hasCallTerm a || hasCallTerm b
  | .app3 (.familyReadOf ..) _ _ _ | .app3 (.wgElemOf ..) _ _ _ => true
  | .app3 _ a b c => hasCallTerm a || hasCallTerm b || hasCallTerm c

private theorem tensorRef_cell_of_ctaAgree {base env : Var → Option (Val 𝕜)}
    (h : EnvCtaAgree base env) (M₀ : Mem 𝕜) (t : TensorRef) (w : Width) (i j : ℤ) :
    t.cell env M₀ w i j = t.cell base M₀ w i j := by
  cases t with
  | tmap a =>
    simp only [TensorRef.cell, h (.tmapBase a) rfl rfl, h (.tmapStride a 1) rfl rfl]
  | ptr p ss =>
    match ss with
    | [] => simp only [TensorRef.cell, h (.param p .w64) rfl rfl]
    | [s₁, s₂] =>
      simp only [TensorRef.cell, h (.param p .w64) rfl rfl, h (.param s₁ .w32) rfl rfl, h (.param s₂ .w32) rfl rfl]
    | [_] | _ :: _ :: _ :: _ => rfl

private theorem fn2_evalVal_of_ctaAgree {base env : Var → Option (Val 𝕜)}
    (h : EnvCtaAgree base env) (M₀ : Mem 𝕜) {f : Fn2} (hf : isCallFn2 f = false) (u v : Val 𝕜) :
    f.evalVal env M₀ u v = f.evalVal base M₀ u v := by
  match f with
  | .readOf .. | .readIn .. | .carried .. => simp [isCallFn2] at hf
  | .initElem t w =>
    cases u <;> cases v <;> try rfl
    exact tensorRef_cell_of_ctaAgree h M₀ t w _ _
  | .cutValue s w =>
    cases u <;> cases v <;> try rfl
    exact h (.cutAt s _ _) rfl rfl
  | .ibin .. | .shl .. | .shr .. | .mulWide .. | .setp .. | .pbin .. | .pack ..
  | .addx2 .. | .fbin .. | .fsetp .. | .cvtPack .. | .cvtToF8x2 .. | .mmaAcc | .mmaSum
  | .real .. | .realCmp .. | .idxCons | .zbin .. | .zcmp .. | .tripsOf .. =>
    cases u <;> cases v <;> rfl

private theorem envCtaAgree_bound_update {base env : Var → Option (Val 𝕜)}
    (h : EnvCtaAgree base env) (k : ℕ) (X : Option (Val 𝕜)) :
    EnvCtaAgree (fun v => if v == Var.bound k then X else base v)
                (fun v => if v == Var.bound k then X else env v) := by
  intro v hv hs
  by_cases hvb : (v == Var.bound k) = true
  · simp [hvb]
  · simp [hvb, h v hv hs]

theorem EnvCtaAgree.evalVal_eq {M₀ : Mem 𝕜} :
    ∀ {x : SymTerm} {base env : Var → Option (Val 𝕜)},
      EnvCtaAgree base env → hasCallTerm x = false →
      x.evalVal env M₀ = x.evalVal base M₀
  | .const _, _, _, _, _ => rfl
  | .unknown, _, _, _, _ => rfl
  | .var v, _, _, h, hx => by
    simp only [hasCallTerm, Bool.or_eq_false_iff] at hx
    exact h v hx.1 hx.2
  | .app1 f a, _, _, h, hx => by
    simp only [hasCallTerm] at hx
    simp only [SymTerm.evalVal, EnvCtaAgree.evalVal_eq h hx]
  | .app2 f a b, _, _, h, hx => by
    simp only [hasCallTerm, Bool.or_eq_false_iff] at hx
    simp only [SymTerm.evalVal, EnvCtaAgree.evalVal_eq h hx.1.2, EnvCtaAgree.evalVal_eq h hx.2]
    cases a.evalVal _ M₀ <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
    cases b.evalVal _ M₀ <;> simp only [Option.bind_none, Option.bind_some]
    exact fn2_evalVal_of_ctaAgree h M₀ hx.1.1 _ _
  | .app3 f a b c, base, env, h, hx => by
    match f with
    | .familyReadOf .. | .wgElemOf .. => simp [hasCallTerm] at hx
    | .reduce op k =>
      simp only [hasCallTerm, Bool.or_eq_false_iff] at hx
      have ha := EnvCtaAgree.evalVal_eq (M₀ := M₀) h hx.1.1
      have hb := EnvCtaAgree.evalVal_eq (M₀ := M₀) h hx.1.2
      have hc := EnvCtaAgree.evalVal_eq (M₀ := M₀) h hx.2
      have hbody : ∀ z : ℤ,
          c.evalVal (fun v => if v == Var.bound k then some (.int z) else env v) M₀ =
          c.evalVal (fun v => if v == Var.bound k then some (.int z) else base v) M₀ :=
        fun z => EnvCtaAgree.evalVal_eq (M₀ := M₀) (envCtaAgree_bound_update h k (some (.int z))) hx.2
      have hmma : ∀ u v : Val 𝕜, Fn2.mmaSum.evalVal env M₀ u v = Fn2.mmaSum.evalVal base M₀ u v :=
        fun u v => fn2_evalVal_of_ctaAgree h M₀ rfl u v
      cases op <;> simp only [SymTerm.evalVal, ha, hb, hc, hbody, hmma]
    | .selp | .bfe _ | .madLo _ | .madWide _ | .prmt | .ffma _ _ | .ffmaMix _ _ _ | .substHoles _ _ =>
      simp only [hasCallTerm, Bool.or_eq_false_iff] at hx
      simp only [SymTerm.evalVal, EnvCtaAgree.evalVal_eq h hx.1.1,
        EnvCtaAgree.evalVal_eq h hx.1.2, EnvCtaAgree.evalVal_eq h hx.2]

theorem EnvCtaAgree.evalInt_eq {base env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : SymTerm}
    (h : EnvCtaAgree base env) (hx : hasCallTerm x = false) :
    evalInt env M₀ x = evalInt base M₀ x := by
  simp only [evalInt, h.evalVal_eq hx]

theorem EnvCtaAgree.holdsIn_iff {base env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c : SymTerm}
    (h : EnvCtaAgree base env) (hc : hasCallTerm c = false) :
    HoldsIn env M₀ c ↔ HoldsIn base M₀ c := by
  simp only [HoldsIn, h.evalVal_eq hc]

theorem EnvBaseAgree.evalVal_eq {base env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : SymTerm}
    (h : EnvBaseAgree base env) (hx : hasCallTerm x = false) :
    x.evalVal env M₀ = x.evalVal base M₀ :=
  h.toCtaAgree.evalVal_eq hx

theorem EnvBaseAgree.evalInt_eq {base env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : SymTerm}
    (h : EnvBaseAgree base env) (hx : hasCallTerm x = false) :
    evalInt env M₀ x = evalInt base M₀ x :=
  h.toCtaAgree.evalInt_eq hx

theorem EnvBaseAgree.holdsIn_iff {base env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c : SymTerm}
    (h : EnvBaseAgree base env) (hc : hasCallTerm c = false) :
    HoldsIn env M₀ c ↔ HoldsIn base M₀ c :=
  h.toCtaAgree.holdsIn_iff hc

/-- Exact-mode evaluation equations for `readDefs`, `familyDefs`, `folds`, and `wgDefs` of a
`KernelNumericsSummary` (the exact half of `KernelNumericsSummary.DefsRun`, independent of
hardware rounding `unspecified`). -/
def _root_.PtxSem.Symbolic.Reconstruct.Numerics.KernelNumericsSummary.ExactDefsRun
    (N : KernelNumericsSummary) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : Prop :=
  (∀ d ∈ N.readDefs, ∀ t k : ℤ,
    env (.readAt d.group d.site d.part t k) = exactVal (Numerics.envAt env d.depth t k) M₀ d.body) ∧
  (∀ d ∈ N.familyDefs, ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
    env (.familyAt d.group d.site d.part t k is) =
      exactVal (Numerics.envAtIndices env d.depth t k d.indices is) M₀ d.body) ∧
  (∀ f ∈ N.folds, f.thread = .var .tid → ∀ t : ℤ,
    env (.carriedAt f.site f.reg.1 f.reg.2 t (Numerics.foldKey env f.depth 0)) =
      exactVal (Numerics.envAt env f.depth t 0) M₀ f.init ∧
    ∀ k : ℤ, 0 ≤ k →
      (∀ n, (f.trips.bind fun c => c.evalVal (Numerics.envAt env f.depth t k) M₀) = some (.int n) → k < n) →
      env (.carriedAt f.site f.reg.1 f.reg.2 t (Numerics.foldKey env f.depth (k + 1))) =
        exactVal (Numerics.envAt env f.depth t k) M₀ f.update) ∧
  (∀ d ∈ N.wgDefs, ∀ t k n : ℤ,
    env (.wgElemAt d.group d.site d.part t k n) = exactVal (Numerics.envAtElem env d.depth t k n) M₀ d.body)

/-- `KernelNumericsSummary.DefsRun` (used in `Numerics/WriteFits.lean`) directly implies
`ExactDefsRun`, enabling end-to-end composition of `Functional` and `Numerics` proofs. -/
theorem _root_.PtxSem.Symbolic.Reconstruct.Numerics.KernelNumericsSummary.DefsRun.toExact
    {N : KernelNumericsSummary} {unspecified}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (h : N.DefsRun unspecified env M₀) : N.ExactDefsRun env M₀ :=
  ⟨fun d hd t k => (h.1 d hd t k).1,
   fun d hd t k is hlen => (h.2.1 d hd t k is hlen).1,
   fun f hf hth t =>
     ⟨(h.2.2.1 f hf hth t).1,
      fun k hk hlt => ((h.2.2.1 f hf hth t).2.2 k hk hlt).1⟩,
   fun d hd t k n => (h.2.2.2.1 d hd t k n).1⟩

/-! ## 2. Unified Functional Exact-Value Obligations -/

/-- Decode a PTX value `u` as source type `target`: for `.float F`, decodes both typed floats
(`.num F x`) and IEEE-754 bit patterns (`.int bits`, e.g., `st.global.u32 [p], 0` zero-clearing
a `float` buffer or bit-level `±∞` constants, matching `PtxSem.Semantics.FP.ofVal` and
`Fn1.decodeFloat`) via `FP.ofVal F`, coinciding identically with `SrcType.decode` on every `.num F x`. -/
def decodeVal : SrcType → Val 𝕜 → Option (SrcValue 𝕜)
  | .float format, u => (FP.ofVal format u).map .real
  | target, u => target.decode u

/-- Functional exact-value contract for a single write `(w, val)` of `E : StructuralSummary`
against `S : MemSpec 𝕜` under `N : KernelNumericsSummary` (`ExactDefsRun`) and `Safe`.
Matches `Reconstruct.Summary.WriteValues` across arbitrary vector spans (`span ∈ {1, 2, 4, 8, 16}`),
generalized to looped & shared-memory kernels with `readDefs`, `familyDefs`, `folds`, and `wgDefs`. -/
def WriteExactValueAt (S : MemSpec 𝕜) (E : StructuralSummary) (N : KernelNumericsSummary)
    (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop)
    (w : WriteEventSummary) (val : SymTerm) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz)
    (cuts : CutVal) (env : Var → Option (Val 𝕜)),
    Safe L M₀ sz →
    E.LaunchFits S.block L →
    MemIntFits M₀ →
    MemRead.CellsDisjoint M₀ →
    S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    E.CutValSatisfies L M₀ cuts →
    ∀ (cid : Dim3) (t iter : Nat),
      InGrid L E.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
      EnvBaseAgree (writeBaseEnv cuts L cid t w.loop iter) env →
      N.ExactDefsRun env M₀ →
      ∀ layout, (S.spec sz).Layout = some layout →
      ∀ view, layout.outputs[w.elem.view]? = some view →
      ∀ idx, w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx →
      ∃ v : Val 𝕜, exactVal env M₀ val = some v ∧
        ∀ k < w.span, ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ u : Val 𝕜, valElementOf w.span k v = some u ∧
            ∀ f_layout, view.f_layout = some f_layout →
              ∀ p target, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) →
                SrcValue.Same (decodeVal target u)
                  ⌞(view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[e]⌟

/-- Full Functional Correctness Bundle for `(E, N)` against `S` under optional `Safe` predicate:
1. Every write of `StructuralSummary` aligns 1-to-1 (`site`, `outputView`, `span`) with
   `KernelNumericsSummary.writes`;
2. Every write's exact PTX value (`exactVal env M₀ nw.ptxValue`) evaluates to the exact spec output
   value `(S.spec sz).f_math` / `f_machine` on every in-shape lane `k < w.span`. -/
structure AllFinalValuesUnder (S : MemSpec 𝕜) (E : StructuralSummary) (N : KernelNumericsSummary)
    (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop) : Prop where
  writes_len : E.writes.length = N.writes.length
  writes_aligned : ∀ j (hj : j < E.writes.length),
    let w := E.writes[j]
    let nw := N.writes[j]'(writes_len ▸ hj)
    w.site = nw.site ∧ w.elem.view = nw.outputView ∧ w.span = nw.span
  write_values : ∀ j (hj : j < E.writes.length),
    WriteExactValueAt S E N Safe (E.writes[j]) (N.writes[j]'(writes_len ▸ hj)).ptxValue

/-- Unconditional Functional Correctness Bundle (`Safe := True`). -/
abbrev AllFinalValues (S : MemSpec 𝕜) (E : StructuralSummary) (N : KernelNumericsSummary) : Prop :=
  AllFinalValuesUnder S E N (fun _ _ _ => True)

/-! ## 3. General `ReadEventLands` → `M₀.load` Spec-Value Extraction -/

theorem bumpLast_zero : ∀ xs : List ℤ, bumpLast xs 0 = xs
  | [] => rfl
  | [_] => by simp [bumpLast]
  | x :: y :: rest => by simp [bumpLast, bumpLast_zero (y :: rest)]

/-- From `HasViewForms` and `LoweredSpec.pre`, any input view element `e` whose spec entry is
present (`some (.real x)`) matches `read M₀ p (.float F)` via `SrcValue.Same`. -/
theorem srcValue_same_of_loweredPre {S : MemSpec 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {sz : S.Sizes} {s : S.State sz} {i : S.In sz}
    {layout : Spec.Layout (S.State sz) (S.In sz) (S.Out sz)}
    {view : TensorLayout (S.State sz × S.In sz)}
    {f_layout : view.shape.Tensor Layout.Expr}
    (hforms : S.HasViewForms)
    (hpre : (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀)
    (hlay : (S.spec sz).Layout = some layout)
    (hvin : view ∈ layout.inputs)
    (hf : view.f_layout = some f_layout)
    {e : view.shape.Index} {p : ℤ} {target : SrcType}
    (hev : eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target))
    (hpres : (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)).isSome = true) :
    SrcValue.Same (read M₀ p target) ⌞(view.tensor (s, i))[e]⌟ := by
  obtain ⟨layout', hlay', hins, -⟩ := hforms sz
  rw [hlay] at hlay'; cases hlay'
  dsimp only [LoweredSpec.of] at hpre
  rw [hlay] at hpre
  simp only [lower] at hpre
  have hvv := hpre.2 view hvin
  rw [hins view hvin, Tolerance.holds_none] at hvv
  have hve := hvv e
  have habs : Spec.Lowering.absent (𝕜 := 𝕜) (view.tensor (s, i))[e] = false :=
    Summary.absent_eq_false_of_isSome hpres
  dsimp only [getElem] at hev habs hve ⊢
  simp only [hf, deref, habs, Bool.false_eq_true, ↓reduceIte, hev, Tolerance.ElemHolds] at hve
  exact hve

/-- General scalar (`span = 1`) global-read extraction from `StructuralSummary.ReadEventLands`:
gives the exact loaded float value `M₀.load a.toNat w_t = some (.num F x)` directly from
`Structural.read_events_land` + `LoweredSpec.pre` without repeating address proofs. -/
theorem load_span1_of_readEventLands {S : MemSpec 𝕜} {E : StructuralSummary}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {s : S.State sz} {i : S.In sz} {cuts : CutVal}
    {r : ReadEventSummary} {elem : ViewElem}
    (hlift : r.lift = .elems elem 1)
    (hforms : S.HasViewForms)
    (hmem : ViewsInMemory (S.spec sz) S.params S.binding L M₀)
    (hpre_sz : (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀)
    (hread : E.ReadEventLands S L M₀ sz s i cuts r)
    {cid : Dim3} {t iter : Nat}
    (hgrid : InGrid L E.ntid cid t)
    (hiter : LoopSummary.InIteration r.loop (cutThreadEnv cuts L cid t) M₀ iter)
    (hguard : HoldsIn (cutIterEnv cuts L cid t r.loop iter) M₀ r.guard)
    {layout : Spec.Layout (S.State sz) (S.In sz) (S.Out sz)}
    (hlay : (S.spec sz).Layout = some layout) :
    ∃ (view : TensorLayout (S.State sz × S.In sz)) (_ : layout.inputs[elem.view]? = some view)
      (f_layout : view.shape.Tensor Layout.Expr) (_ : view.f_layout = some f_layout)
      (idx : List ℤ) (_ : elem.indicesAt (cutIterEnv cuts L cid t r.loop iter) M₀ = some idx)
      (a : ℤ) (_ : evalInt (cutIterEnv cuts L cid t r.loop iter) M₀ r.addr = some a),
      0 ≤ a ∧ a < 2 ^ 64 ∧
      ∀ (e : view.shape.Index), e.toInts = idx →
        ∃ (target : SrcType) (w_t : Width),
          eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer a target) ∧
          target.ptxWidth = some w_t ∧ w_t.bytes = r.bytes ∧
          ∀ (F : Spec.Numerics.FloatFormat) (x : ExtReal 𝕜),
            target = .float F →
            (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x) →
            MemRead.load M₀ a.toNat w_t = some (.num F x) := by
  unfold StructuralSummary.ReadEventLands at hread
  rw [hlift] at hread
  obtain ⟨-, hbody⟩ := hread cid t hgrid
  obtain ⟨view, hview, f_layout, hf, idx, hidx, start, hstart, -, hrun⟩ := hbody iter hiter hguard layout hlay
  obtain ⟨hbuf_or_sh, hat⟩ := hrun 0 (by decide)
  rw [bumpLast_zero] at hbuf_or_sh hat
  have hvin : view ∈ layout.inputs := List.mem_of_getElem? hview
  have hinm := (hmem layout hlay).1 view hvin f_layout hf
  have hstart_bounds : 0 ≤ start ∧ start < 2 ^ 64 := by
    rcases hbuf_or_sh with ⟨_, p, w_t, _, _, hst⟩ | hsh
    · simp only [Nat.cast_zero, zero_mul, sub_zero] at hst
      rw [hst]; exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
    · obtain ⟨e, he⟩ := hsh.exists_toInts
      obtain ⟨p, target, w_t, hev, hwt, -, hst, -⟩ := hat e he
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hst
      rw [hst]; exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  refine ⟨view, hview, f_layout, hf, idx, hidx, start, hstart, hstart_bounds.1, hstart_bounds.2, ?_⟩
  intro e he
  obtain ⟨p, target, w_t, hev, hwt, hbytes, hst, -⟩ := hat e he
  obtain ⟨hp0, hplt⟩ := hinm e p target w_t hev hwt
  have hwpos := Width.bytes_pos w_t
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hst
  have hst_eq : start = p := by
    rw [hst, Int.emod_eq_of_lt hp0 (by omega)]
  subst hst_eq
  refine ⟨target, w_t, hev, hwt, by omega, ?_⟩
  intro F x ht hx
  subst ht
  have hsame := srcValue_same_of_loweredPre hforms hpre_sz hlay hvin hf hev (by simp [hx])
  rw [hx] at hsame
  exact (Summary.load_of_same_float hwt hsame).2

/-- General packed-2 (`span = 2`) global-read extraction from `StructuralSummary.ReadEventLands`:
given an in-shape 2-element aligned float read (`e₀`, `e₁`), proves
`M₀.load a.toNat rW = some (.pair (.num F₀ x₀) (.num F₁ x₁))`. -/
theorem load_span2_of_readEventLands {S : MemSpec 𝕜} {E : StructuralSummary}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {s : S.State sz} {i : S.In sz} {cuts : CutVal}
    {r : ReadEventSummary} {elem : ViewElem} {rW : Width}
    (hlift : r.lift = .elems elem 2)
    (hrW : rW.bytes = r.bytes)
    (hforms : S.HasViewForms)
    (hcells : MemRead.CellsDisjoint M₀)
    (hmem : ViewsInMemory (S.spec sz) S.params S.binding L M₀)
    (hpre_sz : (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀)
    (hread : E.ReadEventLands S L M₀ sz s i cuts r)
    {cid : Dim3} {t iter : Nat}
    (hgrid : InGrid L E.ntid cid t)
    (hiter : LoopSummary.InIteration r.loop (cutThreadEnv cuts L cid t) M₀ iter)
    (hguard : HoldsIn (cutIterEnv cuts L cid t r.loop iter) M₀ r.guard)
    {layout : Spec.Layout (S.State sz) (S.In sz) (S.Out sz)}
    (hlay : (S.spec sz).Layout = some layout) :
    ∃ (view : TensorLayout (S.State sz × S.In sz)) (_ : layout.inputs[elem.view]? = some view)
      (f_layout : view.shape.Tensor Layout.Expr) (_ : view.f_layout = some f_layout)
      (idx : List ℤ) (_ : elem.indicesAt (cutIterEnv cuts L cid t r.loop iter) M₀ = some idx)
      (a : ℤ) (_ : evalInt (cutIterEnv cuts L cid t r.loop iter) M₀ r.addr = some a),
      0 ≤ a ∧ a < 2 ^ 64 ∧
      ∀ (e₀ e₁ : view.shape.Index),
        e₀.toInts = bumpLast idx 0 → e₁.toInts = bumpLast idx 1 →
        ∃ (f₀ f₁ : Spec.Numerics.FloatFormat) (x₀ x₁ : ExtReal 𝕜),
          (⌞(view.tensor (s, i))[e₀]⌟ : Option (SrcValue 𝕜)) = some (.real x₀) ∧
          (⌞(view.tensor (s, i))[e₁]⌟ : Option (SrcValue 𝕜)) = some (.real x₁) ∧
          MemRead.load M₀ a.toNat rW = some (.pair (.num f₀ x₀) (.num f₁ x₁)) := by
  unfold StructuralSummary.ReadEventLands at hread
  rw [hlift] at hread
  obtain ⟨-, hbody⟩ := hread cid t hgrid
  obtain ⟨view, hview, f_layout, hf, idx, hidx, start, hstart, -, hrun⟩ := hbody iter hiter hguard layout hlay
  have hvin : view ∈ layout.inputs := List.mem_of_getElem? hview
  have hinm := (hmem layout hlay).1 view hvin f_layout hf
  have hstart_bounds : 0 ≤ start ∧ start < 2 ^ 64 := by
    obtain ⟨h0, hat0⟩ := hrun 0 (by decide)
    rcases h0 with ⟨_, p, w_t, _, _, hst⟩ | hsh
    · simp only [Nat.cast_zero, zero_mul, sub_zero] at hst
      rw [hst]; exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
    · obtain ⟨e, he⟩ := hsh.exists_toInts
      obtain ⟨p, target, w_t, hev, hwt, -, hst, -⟩ := hat0 e he
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hst
      rw [hst]; exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  refine ⟨view, hview, f_layout, hf, idx, hidx, start, hstart, hstart_bounds.1, hstart_bounds.2, ?_⟩
  intro e₀ e₁ he₀ he₁
  obtain ⟨p₀, t₀, w₀, hev₀, hw₀, hb₀, hs₀, hal₀⟩ := (hrun 0 (by decide)).2 e₀ he₀
  obtain ⟨p₁, t₁, w₁, hev₁, hw₁, hb₁, hs₁, hal₁⟩ := (hrun 1 (by decide)).2 e₁ he₁
  have hw10 : w₀ = w₁ := Summary.width_eq_of_bytes (by omega)
  subst hw10
  rcases hal₀ with h | ⟨hal_r, ⟨f₀, rfl⟩, x₀, hx₀⟩; · omega
  rcases hal₁ with h | ⟨-, ⟨f₁, rfl⟩, x₁, hx₁⟩; · omega
  obtain ⟨hp0, hplt0⟩ := hinm e₀ p₀ (.float f₀) w₀ hev₀ hw₀
  obtain ⟨hp1, hplt1⟩ := hinm e₁ p₁ (.float f₁) w₀ hev₁ hw₁
  obtain ⟨hst_eq, hp1_eq⟩ := Summary.run_places_of_width (span := 2) (w := rW) (by decide) (by decide)
    (by omega) ⟨hp0, hplt0⟩ ⟨hp1, hplt1⟩ hs₀ hs₁ (.inr (by simpa [hrW] using hal_r))
  have hl₀ := Summary.load_of_same_float hw₀
    (by rw [← hx₀]; exact srcValue_same_of_loweredPre hforms hpre_sz hlay hvin hf hev₀ (by simp [hx₀]))
  have hl₁ := Summary.load_of_same_float hw₁
    (by rw [← hx₁]; exact srcValue_same_of_loweredPre hforms hpre_sz hlay hvin hf hev₁ (by simp [hx₁]))
  have hd : w₀.double? = some rW := Summary.double_of_bytes (by omega)
  have hal_nat : p₀.toNat % rW.bytes = 0 := Summary.toNat_emod_eq_zero hp0 (by simpa [hrW] using hal_r)
  have hload : MemRead.load M₀ p₀.toNat rW = some (.pair (.num f₀ x₀) (.num f₁ x₁)) := by
    have h1' : MemRead.load M₀ (p₀.toNat + w₀.bytes) w₀ = some (.num f₁ x₁) := by
      rw [show p₀.toNat + w₀.bytes = p₁.toNat by omega]; exact hl₁.2
    exact MemRead.load_double_of_halves hcells hd hal_nat hl₀.2 h1'
  rw [hst_eq]
  exact ⟨f₀, f₁, x₀, x₁, hx₀, hx₁, hload⟩

private theorem partAt_ne_int_zero {d j : ℕ} {v : Val 𝕜} {f : Spec.Numerics.FloatFormat} {x : ExtReal 𝕜}
    (hp : v.partAt d j = some (.num f x)) : v ≠ .int 0 := by
  intro h; subst h; cases d <;> simp [Val.partAt] at hp

private theorem load_half_w32_or_parts {m : Mem 𝕜} (hm : MemRead.CellsDisjoint m) {b : ℕ} (hb : b % 4 = 0)
    {g₀ g₁ : Spec.Numerics.FloatFormat} {y₀ y₁ : ExtReal 𝕜}
    (h₀ : MemRead.load m b .w16 = some (.num g₀ y₀))
    (h₁ : MemRead.load m (b + 2) .w16 = some (.num g₁ y₁))
    (hno64 : ∀ v, MemRead.cellAt? m (b - b % 8) .w64 ≠ some v)
    (hno128 : ∀ v, MemRead.cellAt? m (b - b % 16) .w128 ≠ some v) :
    (MemRead.cellAt? m b .w32 <|> MemRead.loadParts m 3 b .w32) =
      some (.pair (.num g₀ y₀) (.num g₁ y₁)) := by
  rcases MemRead.load_num_cases h₀ with c₀ | ⟨d₀, w₀, hm₀, -, v₀, c₀, hp₀⟩
  · have hr₀ := MemRead.rd_of_cellAt? c₀
    have hc32 : MemRead.cellAt? m b .w32 = none := by simp [MemRead.cellAt?, hr₀]
    rcases MemRead.load_num_cases h₁ with c₁ | ⟨d₁, w₁, hm₁, -, v₁, c₁, hp₁⟩
    · simp only [hc32, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or,
        MemRead.loadParts, Width.half?, Width.bytes, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, c₀, c₁, Option.some_or]
    · exfalso
      have hr₁ := MemRead.rd_of_cellAt? c₁
      obtain ⟨hb1, -⟩ := Width.bytes_of_wider hm₁
      rcases Width.mem_wider hm₁ with h | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h | h
      · cases h.1
      · have hsub : b + 2 - (b + 2) % 4 = b := by omega
        simp only [Width.bytes] at hr₁
        rw [hsub, hr₀, Option.some.injEq, Cell.mk.injEq] at hr₁
        cases hr₁.1
      · simp only [Width.bytes] at hr₁
        have hsub : b + 2 - (b + 2) % 8 = b - b % 8 := by omega
        rw [hsub] at hr₁
        exact hno64 v₁ (MemRead.cellAt?_of_rd hr₁)
      · simp only [Width.bytes] at hr₁
        have hsub : b + 2 - (b + 2) % 16 = b - b % 16 := by omega
        rw [hsub] at hr₁
        exact hno128 v₁ (MemRead.cellAt?_of_rd hr₁)
      · cases h.1
      · cases h.1
  · rcases Width.mem_wider hm₀ with h | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h | h
    · cases h.1
    · have hsub : b - b % 4 = b := by omega
      simp only [Width.bytes, hb, Nat.sub_zero, Nat.zero_div] at c₀ hp₀
      have hr₀ := MemRead.rd_of_cellAt? c₀
      rcases MemRead.load_num_cases h₁ with c₁ | ⟨d₁, w₁, hm₁, -, v₁, c₁, hp₁⟩
      · exfalso
        have hr₁ := MemRead.rd_of_cellAt? c₁
        rcases hm b (b + 2) _ _ hr₀ hr₁ (by omega) with hx | hx <;> simp only [Width.bytes] at hx <;> omega
      · rcases Width.mem_wider hm₁ with h' | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h' | h'
        · cases h'.1
        · have hsub1 : b + 2 - (b + 2) % 4 = b := by omega
          have hmod1 : (b + 2) % 4 / 2 = 1 := by omega
          simp only [Width.bytes, hsub1, hmod1] at c₁ hp₁
          rw [c₀, Option.some.injEq] at c₁; subst c₁
          have hpair := Val.partAt_pair (d := 0) (j := 0) hp₀ hp₁
          simp only [Val.partAt, ↓reduceIte, Option.some.injEq] at hpair
          subst hpair
          simp only [c₀, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or]
        · exfalso
          simp only [Width.bytes] at c₁
          have hsub1 : b + 2 - (b + 2) % 8 = b - b % 8 := by omega
          rw [hsub1] at c₁
          exact hno64 v₁ c₁
        · exfalso
          simp only [Width.bytes] at c₁
          have hsub1 : b + 2 - (b + 2) % 16 = b - b % 16 := by omega
          rw [hsub1] at c₁
          exact hno128 v₁ c₁
        · cases h'.1
        · cases h'.1
    · exfalso; exact hno64 v₀ (by simpa [Width.bytes] using c₀)
    · exfalso; exact hno128 v₀ (by simpa [Width.bytes] using c₀)
    · cases h.1
    · cases h.1

/-- Four adjacent aligned 16-bit float loads (`a % 8 = 0`) read together at `.w64` produce
`.pair (.pair (.num f₀ x₀) (.num f₁ x₁)) (.pair (.num f₂ x₂) (.num f₃ x₃))` under `CellsDisjoint`,
regardless of whether memory stores them as `.w16`, `.w32`, `.w64`, or `.w128` cells. -/
theorem load_quad_of_nums {m : Mem 𝕜} (hm : MemRead.CellsDisjoint m) {a : ℕ} (ha : a % 8 = 0)
    {f₀ f₁ f₂ f₃ : Spec.Numerics.FloatFormat} {x₀ x₁ x₂ x₃ : ExtReal 𝕜}
    (h₀ : MemRead.load m a .w16 = some (.num f₀ x₀))
    (h₁ : MemRead.load m (a + 2) .w16 = some (.num f₁ x₁))
    (h₂ : MemRead.load m (a + 4) .w16 = some (.num f₂ x₂))
    (h₃ : MemRead.load m (a + 6) .w16 = some (.num f₃ x₃)) :
    MemRead.load m a .w64 =
      some (.pair (.pair (.num f₀ x₀) (.num f₁ x₁)) (.pair (.num f₂ x₂) (.num f₃ x₃))) := by
  have hpart_same : ∀ {A : ℕ} {d : ℕ} {c : Width} {v : Val 𝕜} {k : ℕ}
      {f : Spec.Numerics.FloatFormat} {x : ExtReal 𝕜},
      (d, c) ∈ Width.w16.wider → c.bytes ≥ 8 → A % c.bytes = 0 →
      A ≤ a → a + 8 ≤ A + c.bytes →
      MemRead.rd m A = some ⟨c, v⟩ →
      k < 4 →
      MemRead.load m (a + 2 * k) .w16 = some (.num f x) →
      v.partAt d ((a + 2 * k) % c.bytes / 2) = some (.num f x) := by
    intro A d c v k f x hdc hcb hAmod hAa hAend hrc hk hlk
    rcases MemRead.load_num_cases hlk with ck | ⟨dk, ck_w, hmk, -, vk, ck, hpk⟩
    · exfalso
      have hrk := MemRead.rd_of_cellAt? ck
      by_cases heq : a + 2 * k = A
      · rw [heq, hrc, Option.some.injEq, Cell.mk.injEq] at hrk
        rw [hrk.1] at hcb; simp [Width.bytes] at hcb
      · rcases hm A (a + 2 * k) _ _ hrc hrk (Ne.symm heq) with hx | hx
        · dsimp only at hx; omega
        · dsimp only at hx; rw [show Width.w16.bytes = 2 from rfl] at hx; omega
    · have hrk := MemRead.rd_of_cellAt? ck
      obtain ⟨hckb, -⟩ := Width.bytes_of_wider hmk
      have hckpos := ck_w.bytes_pos
      have hsub_le : a + 2 * k - (a + 2 * k) % ck_w.bytes ≤ a + 2 * k := Nat.sub_le _ _
      have hsub_gt : a + 2 * k < a + 2 * k - (a + 2 * k) % ck_w.bytes + ck_w.bytes := by
        have := Nat.mod_lt (a + 2 * k) hckpos; omega
      have hsameA : A = a + 2 * k - (a + 2 * k) % ck_w.bytes := by
        by_contra hneq
        rcases hm A (a + 2 * k - (a + 2 * k) % ck_w.bytes) _ _ hrc hrk hneq with hx | hx <;>
          simp only at hx <;> omega
      rw [← hsameA, hrc, Option.some.injEq, Cell.mk.injEq] at hrk
      obtain ⟨hc_eq, hv_eq⟩ := hrk
      subst hc_eq; subst hv_eq
      have hd_eq : dk = d := by
        have h0 := (Width.bytes_of_wider hdc).1
        have h1 := (Width.bytes_of_wider hmk).1
        exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right (by decide : 0 < Width.w16.bytes) (h1.symm.trans h0))
      subst hd_eq
      exact hpk
  rcases MemRead.load_num_cases h₀ with c₀ | ⟨d₀, w₀, hm₀, -, v₀, c₀, hp₀⟩
  · -- `.w16` cell at `a`
    have hr₀ := MemRead.rd_of_cellAt? c₀
    have hc64 : MemRead.cellAt? m a .w64 = none := by simp [MemRead.cellAt?, hr₀]
    have hz : MemRead.zeroAt m a Width.w64.bytes = false :=
      MemRead.zeroAt_of_cell (by decide) hr₀ (Or.inl (by simp))
    have hno64 : ∀ b, b = a ∨ b = a + 4 → ∀ v, MemRead.cellAt? m (b - b % 8) .w64 ≠ some v := by
      intro b hb v hv
      have hsub : b - b % 8 = a := by rcases hb with rfl | rfl <;> omega
      rw [hsub, hc64] at hv; cases hv
    have hno128 : ∀ b, b = a ∨ b = a + 4 → ∀ v, MemRead.cellAt? m (b - b % 16) .w128 ≠ some v := by
      intro b hb v hv
      have hr128 := MemRead.rd_of_cellAt? hv
      have hsub : b - b % 16 = a - a % 16 := by rcases hb with rfl | rfl <;> omega
      rw [hsub] at hr128
      by_cases heq : a - a % 16 = a
      · rw [heq, hr₀, Option.some.injEq, Cell.mk.injEq] at hr128; cases hr128.1
      · rcases hm (a - a % 16) a _ _ hr128 hr₀ heq with hx | hx <;> simp only [Width.bytes] at hx <;> omega
    have hwide : Width.w64.wider.findSome? (fun (x : ℕ × Width) =>
        if a % x.2.bytes % Width.w64.bytes = 0 then
          (MemRead.cellAt? m (a - a % x.2.bytes) x.2).bind fun v =>
            Val.partAt x.1 (a % x.2.bytes / Width.w64.bytes) v <|>
            Val.intSliceAt x.1 x.2 Width.w64 (a % x.2.bytes / Width.w64.bytes) v
        else none) = none := by
      have h128 : MemRead.cellAt? m (a - a % 16) .w128 = none := by
        cases h : MemRead.cellAt? m (a - a % 16) .w128 with
        | none => rfl
        | some v => exact absurd h (hno128 a (Or.inl rfl) v)
      simp [Width.wider, Width.bytes, h128]
    have hp01 := load_half_w32_or_parts hm (by omega) h₀ h₁ (hno64 a (Or.inl rfl)) (hno128 a (Or.inl rfl))
    have hp23 := load_half_w32_or_parts hm (by omega) h₂ (by simpa [Nat.add_assoc] using h₃)
      (hno64 (a + 4) (Or.inr rfl)) (hno128 (a + 4) (Or.inr rfl))
    have hc32a : MemRead.cellAt? m a .w32 = none := by simp [MemRead.cellAt?, hr₀]
    unfold MemRead.load
    rw [hc64, hz, hwide]
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Bool.false_eq_true, ↓reduceIte,
      Width.half?, Width.bytes, hc32a, Option.bind_eq_bind, Option.bind_none]
    conv_lhs => unfold MemRead.loadParts
    simp only [Width.half?, Width.bytes, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [hp01, hp23, hc32a]; rfl
  · rcases Width.mem_wider hm₀ with h | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h | h
    · cases h.1
    · -- `.w32` cell at `a`
      simp only [Width.bytes, show a - a % 4 = a by omega] at c₀
      have hr₀ := MemRead.rd_of_cellAt? c₀
      have hc64 : MemRead.cellAt? m a .w64 = none := by simp [MemRead.cellAt?, hr₀]
      have hz : MemRead.zeroAt m a Width.w64.bytes = false :=
        MemRead.zeroAt_of_cell (by decide) hr₀ (Or.inl (partAt_ne_int_zero hp₀))
      have hno64 : ∀ b, b = a ∨ b = a + 4 → ∀ v, MemRead.cellAt? m (b - b % 8) .w64 ≠ some v := by
        intro b hb v hv
        have hsub : b - b % 8 = a := by rcases hb with rfl | rfl <;> omega
        rw [hsub, hc64] at hv; cases hv
      have hno128 : ∀ b, b = a ∨ b = a + 4 → ∀ v, MemRead.cellAt? m (b - b % 16) .w128 ≠ some v := by
        intro b hb v hv
        have hr128 := MemRead.rd_of_cellAt? hv
        have hsub : b - b % 16 = a - a % 16 := by rcases hb with rfl | rfl <;> omega
        rw [hsub] at hr128
        by_cases heq : a - a % 16 = a
        · rw [heq, hr₀, Option.some.injEq, Cell.mk.injEq] at hr128; cases hr128.1
        · rcases hm (a - a % 16) a _ _ hr128 hr₀ heq with hx | hx <;> simp only [Width.bytes] at hx <;> omega
      have hwide : Width.w64.wider.findSome? (fun (x : ℕ × Width) =>
          if a % x.2.bytes % Width.w64.bytes = 0 then
            (MemRead.cellAt? m (a - a % x.2.bytes) x.2).bind fun v =>
              Val.partAt x.1 (a % x.2.bytes / Width.w64.bytes) v <|>
              Val.intSliceAt x.1 x.2 Width.w64 (a % x.2.bytes / Width.w64.bytes) v
          else none) = none := by
        have h128 : MemRead.cellAt? m (a - a % 16) .w128 = none := by
          cases h : MemRead.cellAt? m (a - a % 16) .w128 with
          | none => rfl
          | some v => exact absurd h (hno128 a (Or.inl rfl) v)
        simp [Width.wider, Width.bytes, h128]
      have hp01 := load_half_w32_or_parts hm (by omega) h₀ h₁ (hno64 a (Or.inl rfl)) (hno128 a (Or.inl rfl))
      have hp23 := load_half_w32_or_parts hm (by omega) h₂ (by simpa [Nat.add_assoc] using h₃)
        (hno64 (a + 4) (Or.inr rfl)) (hno128 (a + 4) (Or.inr rfl))
      rw [c₀, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, Option.some.injEq] at hp01
      subst hp01
      unfold MemRead.load
      rw [hc64, hz, hwide]
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Bool.false_eq_true, ↓reduceIte,
        Width.half?, Width.bytes, c₀, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      cases hc2 : MemRead.cellAt? m (a + 4) .w32 with
      | some v2 =>
        rw [hc2] at hp23
        simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, Option.some.injEq] at hp23
        subst hp23
        simp
      | none =>
        simp only [Option.bind_none, Option.none_or]
        conv_lhs => unfold MemRead.loadParts
        simp only [Width.half?, Width.bytes, Option.bind_eq_bind, Option.bind_some, Option.pure_def, c₀,
          Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or]
        rw [show (MemRead.cellAt? m (a + 4) .w32).or (MemRead.loadParts m 3 (a + 4) .w32) =
            some (.pair (.num f₂ x₂) (.num f₃ x₃)) from by simpa [Option.orElse_eq_or] using hp23]
        rfl
    · -- `.w64` cell at `a`
      simp only [Width.bytes, ha, Nat.sub_zero, Nat.zero_div] at c₀ hp₀
      have hr₀ := MemRead.rd_of_cellAt? c₀
      have hp1 : v₀.partAt 2 1 = some (.num f₁ x₁) := by
        simpa [Width.bytes, show (a + 2) % 8 / 2 = 1 by omega] using
          hpart_same (A := a) (d := 2) (c := .w64) (k := 1) hm₀ (by decide) ha (le_refl a) (by simp [Width.bytes]) hr₀ (by decide) h₁
      have hp2 : v₀.partAt 2 2 = some (.num f₂ x₂) := by
        simpa [Width.bytes, show (a + 4) % 8 / 2 = 2 by omega] using
          hpart_same (A := a) (d := 2) (c := .w64) (k := 2) hm₀ (by decide) ha (le_refl a) (by simp [Width.bytes]) hr₀ (by decide) h₂
      have hp3 : v₀.partAt 2 3 = some (.num f₃ x₃) := by
        simpa [Width.bytes, show (a + 6) % 8 / 2 = 3 by omega] using
          hpart_same (A := a) (d := 2) (c := .w64) (k := 3) hm₀ (by decide) ha (le_refl a) (by simp [Width.bytes]) hr₀ (by decide) h₃
      have hq0 := Val.partAt_pair (d := 1) (j := 0) hp₀ hp1
      have hq1 := Val.partAt_pair (d := 1) (j := 1) hp2 hp3
      have hq := Val.partAt_pair (d := 0) (j := 0) hq0 hq1
      simp only [Val.partAt, ↓reduceIte, Option.some.injEq] at hq
      subst hq
      simp [MemRead.load, c₀]
    · -- `.w128` cell covering `a`
      simp only [Width.bytes] at c₀ hp₀
      have hr₀ := MemRead.rd_of_cellAt? c₀
      set A := a - a % 16
      have hAmod : A % 16 = 0 := by omega
      have hAa : A ≤ a := Nat.sub_le _ _
      have hAend : a + 8 ≤ A + 16 := by omega
      set p := a % 16 / 8
      have hp_lt : p < 2 := by omega
      have hp0' : v₀.partAt 3 (4 * p) = some (.num f₀ x₀) := by
        rwa [show a % 16 / 2 = 4 * p by omega] at hp₀
      have hp1 : v₀.partAt 3 (4 * p + 1) = some (.num f₁ x₁) := by
        simpa [Width.bytes, show (a + 2) % 16 / 2 = 4 * p + 1 by omega] using
          hpart_same (A := A) (d := 3) (c := .w128) (k := 1) hm₀ (by decide) hAmod hAa hAend hr₀ (by decide) h₁
      have hp2 : v₀.partAt 3 (4 * p + 2) = some (.num f₂ x₂) := by
        simpa [Width.bytes, show (a + 4) % 16 / 2 = 4 * p + 2 by omega] using
          hpart_same (A := A) (d := 3) (c := .w128) (k := 2) hm₀ (by decide) hAmod hAa hAend hr₀ (by decide) h₂
      have hp3 : v₀.partAt 3 (4 * p + 3) = some (.num f₃ x₃) := by
        simpa [Width.bytes, show (a + 6) % 16 / 2 = 4 * p + 3 by omega] using
          hpart_same (A := A) (d := 3) (c := .w128) (k := 3) hm₀ (by decide) hAmod hAa hAend hr₀ (by decide) h₃
      have hq0 := Val.partAt_pair (d := 2) (j := 2 * p)
        (by rwa [show 2 * (2 * p) = 4 * p by omega])
        (by rwa [show 2 * (2 * p) + 1 = 4 * p + 1 by omega])
      have hq1 := Val.partAt_pair (d := 2) (j := 2 * p + 1)
        (by rwa [show 2 * (2 * p + 1) = 4 * p + 2 by omega])
        (by rwa [show 2 * (2 * p + 1) + 1 = 4 * p + 3 by omega])
      have hq := Val.partAt_pair (d := 1) (j := p) hq0 hq1
      have hinside : ∀ n, 0 < n → n < Width.w128.bytes → MemRead.rd m (A + n) = none := fun n hn hn' =>
        MemRead.rd_inside_none hm hr₀ (by omega) (Nat.add_lt_add_left hn' A)
      have hlp := MemRead.load_part_cell (w := .w64) (c := .w128) (d := 1) (k := p)
        (by decide) hr₀ hAmod hinside hp_lt hq
      rwa [show A + p * Width.w64.bytes = a by simp [Width.bytes, A, p]; omega] at hlp
    · cases h.1
    · cases h.1

/-- General packed-4 (`span = 4`) global-read extraction from `StructuralSummary.ReadEventLands`:
given 4 in-shape aligned 16-bit float elements (`e₀..e₃`) loaded at `.w64`, proves
`M₀.load a.toNat .w64 = some (.pair (.pair (.num f₀ x₀) (.num f₁ x₁)) (.pair (.num f₂ x₂) (.num f₃ x₃)))`. -/
theorem load_span4_of_readEventLands {S : MemSpec 𝕜} {E : StructuralSummary}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {s : S.State sz} {i : S.In sz} {cuts : CutVal}
    {r : ReadEventSummary} {elem : ViewElem}
    (hlift : r.lift = .elems elem 4)
    (hrbytes : r.bytes = 8)
    (hforms : S.HasViewForms)
    (hcells : MemRead.CellsDisjoint M₀)
    (hmem : ViewsInMemory (S.spec sz) S.params S.binding L M₀)
    (hpre_sz : (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀)
    (hread : E.ReadEventLands S L M₀ sz s i cuts r)
    {cid : Dim3} {t iter : Nat}
    (hgrid : InGrid L E.ntid cid t)
    (hiter : LoopSummary.InIteration r.loop (cutThreadEnv cuts L cid t) M₀ iter)
    (hguard : HoldsIn (cutIterEnv cuts L cid t r.loop iter) M₀ r.guard)
    {layout : Spec.Layout (S.State sz) (S.In sz) (S.Out sz)}
    (hlay : (S.spec sz).Layout = some layout) :
    ∃ (view : TensorLayout (S.State sz × S.In sz)) (_ : layout.inputs[elem.view]? = some view)
      (f_layout : view.shape.Tensor Layout.Expr) (_ : view.f_layout = some f_layout)
      (idx : List ℤ) (_ : elem.indicesAt (cutIterEnv cuts L cid t r.loop iter) M₀ = some idx)
      (a : ℤ) (_ : evalInt (cutIterEnv cuts L cid t r.loop iter) M₀ r.addr = some a),
      0 ≤ a ∧ a < 2 ^ 64 ∧
      ∀ (e₀ e₁ e₂ e₃ : view.shape.Index),
        e₀.toInts = bumpLast idx 0 → e₁.toInts = bumpLast idx 1 →
        e₂.toInts = bumpLast idx 2 → e₃.toInts = bumpLast idx 3 →
        ∃ (f₀ f₁ f₂ f₃ : Spec.Numerics.FloatFormat) (x₀ x₁ x₂ x₃ : ExtReal 𝕜),
          (⌞(view.tensor (s, i))[e₀]⌟ : Option (SrcValue 𝕜)) = some (.real x₀) ∧
          (⌞(view.tensor (s, i))[e₁]⌟ : Option (SrcValue 𝕜)) = some (.real x₁) ∧
          (⌞(view.tensor (s, i))[e₂]⌟ : Option (SrcValue 𝕜)) = some (.real x₂) ∧
          (⌞(view.tensor (s, i))[e₃]⌟ : Option (SrcValue 𝕜)) = some (.real x₃) ∧
          MemRead.load M₀ a.toNat .w64 =
            some (.pair (.pair (.num f₀ x₀) (.num f₁ x₁)) (.pair (.num f₂ x₂) (.num f₃ x₃))) := by
  unfold StructuralSummary.ReadEventLands at hread
  rw [hlift] at hread
  obtain ⟨-, hbody⟩ := hread cid t hgrid
  obtain ⟨view, hview, f_layout, hf, idx, hidx, start, hstart, -, hrun⟩ := hbody iter hiter hguard layout hlay
  have hvin : view ∈ layout.inputs := List.mem_of_getElem? hview
  have hinm := (hmem layout hlay).1 view hvin f_layout hf
  have hstart_bounds : 0 ≤ start ∧ start < 2 ^ 64 := by
    obtain ⟨h0, hat0⟩ := hrun 0 (by decide)
    rcases h0 with ⟨_, p, w_t, _, _, hst⟩ | hsh
    · simp only [Nat.cast_zero, zero_mul, sub_zero] at hst
      rw [hst]; exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
    · obtain ⟨e, he⟩ := hsh.exists_toInts
      obtain ⟨p, target, w_t, hev, hwt, -, hst, -⟩ := hat0 e he
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hst
      rw [hst]; exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  refine ⟨view, hview, f_layout, hf, idx, hidx, start, hstart, hstart_bounds.1, hstart_bounds.2, ?_⟩
  intro e₀ e₁ e₂ e₃ he₀ he₁ he₂ he₃
  obtain ⟨p₀, t₀, w₀, hev₀, hw₀, hb₀, hs₀, hal₀⟩ := (hrun 0 (by decide)).2 e₀ he₀
  obtain ⟨p₁, t₁, w₁, hev₁, hw₁, hb₁, hs₁, hal₁⟩ := (hrun 1 (by decide)).2 e₁ he₁
  obtain ⟨p₂, t₂, w₂, hev₂, hw₂, hb₂, hs₂, hal₂⟩ := (hrun 2 (by decide)).2 e₂ he₂
  obtain ⟨p₃, t₃, w₃, hev₃, hw₃, hb₃, hs₃, hal₃⟩ := (hrun 3 (by decide)).2 e₃ he₃
  have hw0_eq : w₀ = .w16 := Summary.width_eq_of_bytes (by change w₀.bytes = 2; omega)
  have hw1_eq : w₁ = .w16 := Summary.width_eq_of_bytes (by change w₁.bytes = 2; omega)
  have hw2_eq : w₂ = .w16 := Summary.width_eq_of_bytes (by change w₂.bytes = 2; omega)
  have hw3_eq : w₃ = .w16 := Summary.width_eq_of_bytes (by change w₃.bytes = 2; omega)
  subst hw0_eq; subst hw1_eq; subst hw2_eq; subst hw3_eq
  rcases hal₀ with h | ⟨hal_r, ⟨f₀, rfl⟩, x₀, hx₀⟩; · omega
  rcases hal₁ with h | ⟨-, ⟨f₁, rfl⟩, x₁, hx₁⟩; · omega
  rcases hal₂ with h | ⟨-, ⟨f₂, rfl⟩, x₂, hx₂⟩; · omega
  rcases hal₃ with h | ⟨-, ⟨f₃, rfl⟩, x₃, hx₃⟩; · omega
  obtain ⟨hp0, hplt0⟩ := hinm e₀ p₀ (.float f₀) .w16 hev₀ hw₀
  obtain ⟨hp1, hplt1⟩ := hinm e₁ p₁ (.float f₁) .w16 hev₁ hw₁
  obtain ⟨hp2, hplt2⟩ := hinm e₂ p₂ (.float f₂) .w16 hev₂ hw₂
  obtain ⟨hp3, hplt3⟩ := hinm e₃ p₃ (.float f₃) .w16 hev₃ hw₃
  simp only [Width.bytes] at hplt0 hplt1 hplt2 hplt3
  have hal8 : p₀ % 8 = 0 := by simpa [hrbytes] using hal_r
  have hst0 : start = p₀ := by
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hs₀
    rw [hs₀, Int.emod_eq_of_lt hp0 (by omega)]
  have hst1 : p₁ = p₀ + 2 := by
    simp only [Nat.cast_one, one_mul, Width.bytes, Nat.cast_ofNat] at hs₁
    rw [hst0] at hs₁
    omega
  have hst2 : p₂ = p₀ + 4 := by
    simp only [Nat.cast_ofNat, Width.bytes] at hs₂
    rw [hst0] at hs₂
    omega
  have hst3 : p₃ = p₀ + 6 := by
    simp only [Nat.cast_ofNat, Width.bytes] at hs₃
    rw [hst0] at hs₃
    omega
  have hl₀ := (Summary.load_of_same_float hw₀
    (by rw [← hx₀]; exact srcValue_same_of_loweredPre hforms hpre_sz hlay hvin hf hev₀ (by simp [hx₀]))).2
  have hl₁ := (Summary.load_of_same_float hw₁
    (by rw [← hx₁]; exact srcValue_same_of_loweredPre hforms hpre_sz hlay hvin hf hev₁ (by simp [hx₁]))).2
  have hl₂ := (Summary.load_of_same_float hw₂
    (by rw [← hx₂]; exact srcValue_same_of_loweredPre hforms hpre_sz hlay hvin hf hev₂ (by simp [hx₂]))).2
  have hl₃ := (Summary.load_of_same_float hw₃
    (by rw [← hx₃]; exact srcValue_same_of_loweredPre hforms hpre_sz hlay hvin hf hev₃ (by simp [hx₃]))).2
  have hal_nat : p₀.toNat % 8 = 0 := Summary.toNat_emod_eq_zero hp0 (by omega)
  have hload := load_quad_of_nums hcells hal_nat hl₀
    (by rwa [show p₀.toNat + 2 = p₁.toNat by omega])
    (by rwa [show p₀.toNat + 4 = p₂.toNat by omega])
    (by rwa [show p₀.toNat + 6 = p₃.toNat by omega])
  rw [hst0]
  exact ⟨f₀, f₁, f₂, f₃, x₀, x₁, x₂, x₃, hx₀, hx₁, hx₂, hx₃, hload⟩

/-! ## 4. General `exactVal` Algebraic & Loop-Fold Lemmas -/

theorem exactVal_const (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (z : ℤ) :
    exactVal env M₀ (.const z) = some (.int z) := rfl

theorem exactVal_var (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (v : Var) :
    exactVal env M₀ (.var v) = env v := rfl

theorem exactVal_initCell {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {w : Width} {addr : SymTerm} {a : ℤ}
    (ha : exactVal env M₀ addr = some (.int a)) (h0 : 0 ≤ a) :
    exactVal env M₀ (.app1 (.initCell w) addr) = MemRead.load M₀ a.toNat w := by
  unfold exactVal at ha ⊢
  rw [readExp_of_readsMath_false (t := .app1 (.initCell w) addr) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some, Fn1.evalVal, h0, ↓reduceIte]

theorem exactVal_selp_true {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c a b : SymTerm}
    (hc : exactVal env M₀ c = some (.int 1)) :
    exactVal env M₀ (.app3 .selp c a b) = exactVal env M₀ a := by
  unfold exactVal at hc ⊢
  rw [readExp_of_readsMath_false (t := .app3 .selp c a b) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, hc, Option.bind_some, ↓reduceIte]

theorem exactVal_selp_false {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c a b : SymTerm} {z : ℤ}
    (hc : exactVal env M₀ c = some (.int z)) (hz : z ≠ 1) :
    exactVal env M₀ (.app3 .selp c a b) = exactVal env M₀ b := by
  unfold exactVal at hc ⊢
  rw [readExp_of_readsMath_false (t := .app3 .selp c a b) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, hc, Option.bind_some,
    Val.int.injEq, hz, ↓reduceIte]

theorem exactVal_readOf {N : KernelNumericsSummary} {env0 env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {d : ReadDefSummary} {tTerm kTerm : SymTerm} {tv kv : ℤ}
    (hruns : N.ExactDefsRun env0 M₀) (hagree : EnvGlobalAgree env0 env)
    (hd : d ∈ N.readDefs)
    (ht : exactVal env M₀ tTerm = some (.int tv)) (hk : exactVal env M₀ kTerm = some (.int kv)) :
    exactVal env M₀ (.app2 (.readOf d.group d.site d.part) tTerm kTerm) =
      exactVal (Numerics.envAt env0 d.depth tv kv) M₀ d.body := by
  unfold exactVal at ht hk ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.readOf ..) tTerm kTerm) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ht, hk, Option.bind_some, Fn2.evalVal]
  rw [hagree (.readAt d.group d.site d.part tv kv) rfl]
  exact hruns.1 d hd tv kv

theorem exactVal_familyReadOf {N : KernelNumericsSummary} {env0 env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {d : ReadDefSummary} {tTerm kTerm idxTerm : SymTerm} {tv kv : ℤ} {is : List ℤ}
    (hruns : N.ExactDefsRun env0 M₀) (hagree : EnvGlobalAgree env0 env)
    (hd : d ∈ N.familyDefs)
    (ht : exactVal env M₀ tTerm = some (.int tv)) (hk : exactVal env M₀ kTerm = some (.int kv))
    (his : idxTerm.readExp.indexInts env = some is) (hlen : is.length = d.indices.length) :
    exactVal env M₀ (.app3 (.familyReadOf d.group d.site d.part) tTerm kTerm idxTerm) =
      exactVal (Numerics.envAtIndices env0 d.depth tv kv d.indices is) M₀ d.body := by
  unfold exactVal at ht hk ⊢
  rw [readExp_of_readsMath_false (t := .app3 (.familyReadOf ..) tTerm kTerm idxTerm) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ht, hk, his, Option.bind_some]
  rw [hagree (.familyAt d.group d.site d.part tv kv is) rfl]
  exact hruns.2.1 d hd tv kv is hlen

theorem exactVal_carried {env0 env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {s c i : Nat} {tTerm kTerm : SymTerm} {tv kv : ℤ}
    (hagree : EnvGlobalAgree env0 env)
    (ht : exactVal env M₀ tTerm = some (.int tv)) (hk : exactVal env M₀ kTerm = some (.int kv)) :
    exactVal env M₀ (.app2 (.carried s c i) tTerm kTerm) = env0 (.carriedAt s c i tv kv) := by
  unfold exactVal at ht hk ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.carried s c i) tTerm kTerm) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ht, hk, Option.bind_some, Fn2.evalVal]
  exact hagree (.carriedAt s c i tv kv) rfl

theorem FP.ofVal_fp32_int_zero : FP.ofVal (𝕜 := 𝕜) .fp32 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
  have h := decodeDy_sound (𝕜 := 𝕜) (F := .fp32) (z := 0) (d := ⟨0, -149⟩) (by decide)
  simpa [Dy.toField] using h

theorem FP.bin_add_coe (x y : 𝕜) :
    FP.bin .add ((x : 𝕜) : ExtReal 𝕜) ((y : 𝕜) : ExtReal 𝕜) = some (((x + y : 𝕜) : ExtReal 𝕜)) := rfl

theorem FP.bin_sub_coe (x y : 𝕜) :
    FP.bin .sub ((x : 𝕜) : ExtReal 𝕜) ((y : 𝕜) : ExtReal 𝕜) = some (((x - y : 𝕜) : ExtReal 𝕜)) := rfl

theorem FP.bin_mul_coe (x y : 𝕜) :
    FP.bin .mul ((x : 𝕜) : ExtReal 𝕜) ((y : 𝕜) : ExtReal 𝕜) = some (((x * y : 𝕜) : ExtReal 𝕜)) := rfl

theorem FP.fma_coe (a b c : 𝕜) :
    FP.fma ((a : 𝕜) : ExtReal 𝕜) ((b : 𝕜) : ExtReal 𝕜) ((c : 𝕜) : ExtReal 𝕜) =
      some (((a * b + c : 𝕜) : ExtReal 𝕜)) := rfl

theorem exactVal_fbin_add_f32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {m : FMods}
    {a b : SymTerm} {va vb : Val 𝕜} {xa xb : 𝕜}
    (hsat : m.sat = false)
    (ha : exactVal env M₀ a = some va) (hb : exactVal env M₀ b = some vb)
    (hxa : FP.ofVal .fp32 va = some (xa : ExtReal 𝕜))
    (hxb : FP.ofVal .fp32 vb = some (xb : ExtReal 𝕜)) :
    exactVal env M₀ (.app2 (.fbin .add m .f32) a b) = some (.num .fp32 ((xa + xb : 𝕜) : ExtReal 𝕜)) := by
  unfold exactVal at ha hb ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.fbin .add m .f32) a b) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal_fbin_nosat env M₀ .add m hsat .f32 rfl, FP.scalar, FTy.packed, FTy.fmt,
    Bool.false_eq_true, ↓reduceIte, hxa, hxb, FP.bin_add_coe, Option.map_some]

theorem exactVal_fbin_sub_f32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {m : FMods}
    {a b : SymTerm} {va vb : Val 𝕜} {xa xb : 𝕜}
    (hsat : m.sat = false)
    (ha : exactVal env M₀ a = some va) (hb : exactVal env M₀ b = some vb)
    (hxa : FP.ofVal .fp32 va = some (xa : ExtReal 𝕜))
    (hxb : FP.ofVal .fp32 vb = some (xb : ExtReal 𝕜)) :
    exactVal env M₀ (.app2 (.fbin .sub m .f32) a b) = some (.num .fp32 ((xa - xb : 𝕜) : ExtReal 𝕜)) := by
  unfold exactVal at ha hb ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.fbin .sub m .f32) a b) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal_fbin_nosat env M₀ .sub m hsat .f32 rfl, FP.scalar, FTy.packed, FTy.fmt,
    Bool.false_eq_true, ↓reduceIte, hxa, hxb, FP.bin_sub_coe, Option.map_some]

theorem exactVal_fbin_mul_f32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {m : FMods}
    {a b : SymTerm} {va vb : Val 𝕜} {xa xb : 𝕜}
    (hrm : readsMath (.app2 (.fbin .mul m .f32) a b) = false)
    (hsat : m.sat = false)
    (ha : exactVal env M₀ a = some va) (hb : exactVal env M₀ b = some vb)
    (hxa : FP.ofVal .fp32 va = some (xa : ExtReal 𝕜))
    (hxb : FP.ofVal .fp32 vb = some (xb : ExtReal 𝕜)) :
    exactVal env M₀ (.app2 (.fbin .mul m .f32) a b) = some (.num .fp32 ((xa * xb : 𝕜) : ExtReal 𝕜)) := by
  unfold exactVal at ha hb ⊢
  rw [readExp_of_readsMath_false hrm]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal_fbin_nosat env M₀ .mul m hsat .f32 rfl, FP.scalar, FTy.packed, FTy.fmt,
    Bool.false_eq_true, ↓reduceIte, hxa, hxb, FP.bin_mul_coe, Option.map_some]

theorem exactVal_ffma_f32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {m : FMods}
    {a b c : SymTerm} {va vb vc : Val 𝕜} {xa xb xc : 𝕜}
    (hrm : readsMath (.app3 (.ffma m .f32) a b c) = false)
    (hsat : m.sat = false)
    (ha : exactVal env M₀ a = some va) (hb : exactVal env M₀ b = some vb)
    (hc : exactVal env M₀ c = some vc)
    (hxa : FP.ofVal .fp32 va = some (xa : ExtReal 𝕜))
    (hxb : FP.ofVal .fp32 vb = some (xb : ExtReal 𝕜))
    (hxc : FP.ofVal .fp32 vc = some (xc : ExtReal 𝕜)) :
    exactVal env M₀ (.app3 (.ffma m .f32) a b c) = some (.num .fp32 ((xa * xb + xc : 𝕜) : ExtReal 𝕜)) := by
  unfold exactVal at ha hb hc ⊢
  rw [readExp_of_readsMath_false hrm]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, hc, Option.bind_some,
    Fn3.evalVal_ffma m hsat .f32 rfl, FP.scalar, FTy.packed, FTy.fmt,
    Bool.false_eq_true, ↓reduceIte, hxa, hxb, hxc, FP.fma_coe, Option.map_some]

/-- Exact evaluation of `cvt.rn.bf16x2.f32 d, a, b`: puts `b` in the low lane and `a` in the high lane. -/
theorem exactVal_cvtPack_bf16x2 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : Val 𝕜} {xa xb : ExtReal 𝕜}
    (ha : exactVal env M₀ a = some va) (hb : exactVal env M₀ b = some vb)
    (hxa : FP.ofVal .fp32 va = some xa) (hxb : FP.ofVal .fp32 vb = some xb) :
    exactVal env M₀ (.app2 (.cvtPack .bf16x2) a b) = some (.pair (.num .bf16 xb) (.num .bf16 xa)) := by
  unfold exactVal at ha hb ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.cvtPack .bf16x2) a b) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal_cvtPack env M₀ .bf16x2 rfl, FTy.fmt, hxa, hxb]

theorem exactVal_pack_b64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {u v : Val 𝕜}
    (ha : exactVal env M₀ a = some u) (hb : exactVal env M₀ b = some v)
    (hnot : ∀ x y, ¬ (u = .int x ∧ v = .int y)) :
    exactVal env M₀ (.app2 (.pack .b64) a b) = some (.pair u v) := by
  unfold exactVal at ha hb ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.pack .b64) a b) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some]
  exact evalVal_pack_b64_pair env M₀ u v hnot

theorem exactVal_lo_b64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {u v : Val 𝕜} (ha : exactVal env M₀ a = some (.pair u v)) :
    exactVal env M₀ (.app1 (.lo .b64) a) = some u := by
  unfold exactVal at ha ⊢
  rw [readExp_of_readsMath_false (t := .app1 (.lo .b64) a) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some]
  exact evalVal_lo_b64_pair M₀ u v

theorem exactVal_hi_b64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {u v : Val 𝕜} (ha : exactVal env M₀ a = some (.pair u v)) :
    exactVal env M₀ (.app1 (.hi .b64) a) = some v := by
  unfold exactVal at ha ⊢
  rw [readExp_of_readsMath_false (t := .app1 (.hi .b64) a) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some]
  exact evalVal_hi_b64_pair M₀ u v

theorem exactVal_lo_b64_int_zero {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} (ha : exactVal env M₀ a = some (.int 0)) :
    exactVal env M₀ (.app1 (.lo .b64) a) = some (.int 0) := by
  unfold exactVal at ha ⊢
  rw [readExp_of_readsMath_false (t := .app1 (.lo .b64) a) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some]
  rfl

theorem exactVal_hi_b64_int_zero {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} (ha : exactVal env M₀ a = some (.int 0)) :
    exactVal env M₀ (.app1 (.hi .b64) a) = some (.int 0) := by
  unfold exactVal at ha ⊢
  rw [readExp_of_readsMath_false (t := .app1 (.hi .b64) a) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some]
  rfl

/-- Exact `bf16` high-half widening via `and.b32 a, 0xFFFF0000` (4294901760), handling both
a packed `.pair (.num .bf16 lo) (.num .bf16 hi)` word and an OOB zero-filled `.int 0` word. -/
theorem exactVal_bf16x2_and_hi {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {v : Val 𝕜} {x : ExtReal 𝕜}
    (ha : exactVal env M₀ a = some v)
    (hv : (∃ lo : ExtReal 𝕜, v = .pair (.num .bf16 lo) (.num .bf16 x)) ∨ (v = .int 0 ∧ x = ((0 : 𝕜) : ExtReal 𝕜))) :
    ∃ r : Val 𝕜,
      exactVal env M₀ (.app2 (.ibin .and { basic := .b, width := .w32 }) a (.const 4294901760)) = some r ∧
      FP.ofVal .fp32 r = some x := by
  unfold exactVal at ha ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.ibin .and { basic := .b, width := .w32 }) a (.const 4294901760)) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some, SymTerm.readExp]
  rcases hv with ⟨lo, rfl⟩ | ⟨rfl, rfl⟩
  · have hword : (Val.pair (.num .bf16 lo) (.num .bf16 x) : Val 𝕜).IsWordOf .bf16 :=
      Or.inr ⟨.num .bf16 lo, .num .bf16 x, rfl, Or.inr ⟨lo, rfl⟩, Or.inr ⟨x, rfl⟩⟩
    cases hz : (Val.pair (.num .bf16 lo) (.num .bf16 x) : Val 𝕜).bits? .w32 with
    | some z =>
      have hr := ErrorBound.Fn2.evalVal_and_pairBits env M₀ .b (m := 4294901760) hz
      obtain ⟨u, hu, hfp⟩ := ErrorBound.widen_and env M₀ .b hword hr
      rw [ErrorBound.Fn1.evalVal_hi_b32_pair, Option.some.injEq] at hu
      subst hu
      exact ⟨_, hr, by simpa [FP.ofVal] using hfp⟩
    | none =>
      have hr : Fn2.evalVal env M₀ (.ibin .and { basic := .b, width := .w32 })
          (.pair (.num .bf16 lo) (.num .bf16 x)) (.int 4294901760) =
          some (.pair (.int 0) (.num .bf16 x)) := by
        rw [ErrorBound.Fn2.evalVal_and_pairLanes env M₀ .b hz]
        simp [laneBin, laneWidth?, Val.floatWidth?, FloatFormat.regWidth?, FloatFormat.bf16, Val.lanes,
          Width.half?, Width.bits, laneLogic, floatMask, signMask, IBin.eval, bitsOf, Val.ofLanes,
          List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
          List.mapM_cons, List.mapM_nil, List.range']
      refine ⟨.pair (.int 0) (.num .bf16 x), hr, ?_⟩
      simp [FP.ofVal, FP.pairVal, FloatBits.width, FloatFormat.bf16, FloatFormat.fp32]
  · refine ⟨.int 0, ?_, FP.ofVal_fp32_int_zero⟩
    rfl

/-- Exact `bf16` low-half widening via `shl.b32 a, 16`, handling both a packed
`.pair (.num .bf16 lo) (.num .bf16 hi)` word and an OOB zero-filled `.int 0` word. -/
theorem exactVal_bf16x2_shl_lo {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {v : Val 𝕜} {x : ExtReal 𝕜}
    (ha : exactVal env M₀ a = some v)
    (hv : (∃ hi : ExtReal 𝕜, v = .pair (.num .bf16 x) (.num .bf16 hi)) ∨ (v = .int 0 ∧ x = ((0 : 𝕜) : ExtReal 𝕜))) :
    ∃ r : Val 𝕜,
      exactVal env M₀ (.app2 (.shl { basic := .b, width := .w32 }) a (.const 16)) = some r ∧
      FP.ofVal .fp32 r = some x := by
  unfold exactVal at ha ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.shl { basic := .b, width := .w32 }) a (.const 16)) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some, SymTerm.readExp]
  rcases hv with ⟨hi, rfl⟩ | ⟨rfl, rfl⟩
  · have h16 : (Val.int 16 : Val 𝕜).bits? .w32 = some 16 := rfl
    have hr : Fn2.evalVal env M₀ (.shl { basic := .b, width := .w32 })
        (.pair (.num .bf16 x) (.num .bf16 hi)) (.int 16) =
        some (.pair (.int 0) (.num .bf16 x)) := by
      simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
        Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, withInt, withSome,
        PtxSem.Semantics.upd, h16, Width.half?, Width.bits]
    refine ⟨.pair (.int 0) (.num .bf16 x), hr, ?_⟩
    simp [FP.ofVal, FP.pairVal, FloatBits.width, FloatFormat.bf16, FloatFormat.fp32]
  · refine ⟨.int 0, ?_, FP.ofVal_fp32_int_zero⟩
    rfl

theorem exactVal_fbin_max_f32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {m : FMods}
    {a b : SymTerm} {va vb : Val 𝕜} {xa xb : ExtReal 𝕜}
    (hsat : m.sat = false)
    (ha : exactVal env M₀ a = some va) (hb : exactVal env M₀ b = some vb)
    (hxa : FP.ofVal .fp32 va = some xa) (hxb : FP.ofVal .fp32 vb = some xb) :
    exactVal env M₀ (.app2 (.fbin .max m .f32) a b) = some (.num .fp32 (max xa xb)) := by
  unfold exactVal at ha hb ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.fbin .max m .f32) a b) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal_fbin_nosat env M₀ .max m hsat .f32 rfl, FP.scalar, FTy.packed, FTy.fmt,
    Bool.false_eq_true, ↓reduceIte, hxa, hxb, FP.bin, Option.map_some]

theorem exactVal_fbin_sub_f32_ext {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {m : FMods}
    {a b : SymTerm} {va vb : Val 𝕜} {xa xb r : ExtReal 𝕜}
    (hsat : m.sat = false)
    (ha : exactVal env M₀ a = some va) (hb : exactVal env M₀ b = some vb)
    (hxa : FP.ofVal .fp32 va = some xa) (hxb : FP.ofVal .fp32 vb = some xb)
    (hsub : FP.sub xa xb = some r) :
    exactVal env M₀ (.app2 (.fbin .sub m .f32) a b) = some (.num .fp32 r) := by
  unfold exactVal at ha hb ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.fbin .sub m .f32) a b) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal_fbin_nosat env M₀ .sub m hsat .f32 rfl, FP.scalar, FTy.packed, FTy.fmt,
    Bool.false_eq_true, ↓reduceIte, hxa, hxb, FP.bin, hsub, Option.map_some]

theorem FP.sub_bot_coe (y : 𝕜) : FP.sub (⊥ : ExtReal 𝕜) (y : ExtReal 𝕜) = some ⊥ := rfl
theorem FP.sub_bot_top : FP.sub (⊥ : ExtReal 𝕜) ⊤ = some ⊥ := rfl
theorem FP.sub_coe_top (x : 𝕜) : FP.sub (x : ExtReal 𝕜) ⊤ = some ⊥ := rfl

theorem exactVal_exp_f32_mulR_bot {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {m m' : FMods}
    {t : SymTerm} {vt : Val 𝕜}
    (ht : exactVal env M₀ t = some vt) (hx : FP.ofVal .fp32 vt = some ⊥) :
    exactVal env M₀ (.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) t (.const fp32Log2e))) =
      some (.num .fp32 ((0 : 𝕜) : ExtReal 𝕜)) := by
  unfold exactVal at ht ⊢
  have hre : (SymTerm.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) t (.const fp32Log2e))).readExp =
      .app1 (.fun1 .exp m .f32) t.readExp := by
    simp [SymTerm.readExp]
  rw [hre]
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ht, Option.bind_some,
    Fn1.evalVal_fun1 M₀ .exp m .f32 rfl, FP.scalar, FTy.packed, FTy.fmt,
    Bool.false_eq_true, ↓reduceIte, hx, FP.un, Option.map_some]

theorem exactVal_fsetp_f32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (cmp : Cmp) (uo : Bool)
    {a b : SymTerm} {va vb : Val 𝕜} {xa xb : ExtReal 𝕜}
    (ha : exactVal env M₀ a = some va) (hb : exactVal env M₀ b = some vb)
    (hxa : FP.ofVal .fp32 va = some xa) (hxb : FP.ofVal .fp32 vb = some xb) :
    exactVal env M₀ (.app2 (.fsetp cmp uo .f32 false) a b) =
      some (.int (if cmp.eval xa xb then 1 else 0)) := by
  unfold exactVal at ha hb ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.fsetp cmp uo .f32 false) a b) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some]
  exact evalVal_fsetp_f32 env M₀ cmp uo hxa hxb

theorem exactVal_substTid_noMath {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {σ t : SymTerm} {t' : ℤ}
    (hσ_nm : noMathOps σ = true) (ht_nm : noMathOps t = true) (hsafe : substTidSafe t = true)
    (hσ : exactVal env M₀ σ = some (.int t')) :
    exactVal env M₀ (substTid σ t) = exactVal (envSetTid env t') M₀ t := by
  have hσ_ev : σ.evalVal env M₀ = some (.int t') := by
    rwa [exactVal, readExp_of_noMathOps hσ_nm] at hσ
  rw [exactVal, readExp_of_noMathOps (noMathOps_substTid hσ_nm ht_nm),
    evalVal_substTid hσ_ev hsafe, exactVal, readExp_of_noMathOps ht_nm]

theorem exactVal_pbin_and_eq_one {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (h : exactVal env M₀ (.app2 (.pbin .and) a b) = some (.int 1)) :
    exactVal env M₀ a = some (.int 1) ∧ exactVal env M₀ b = some (.int 1) := by
  unfold exactVal at h ⊢
  rw [readExp_of_readsMath_false (t := .app2 (.pbin .and) a b) rfl] at h
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind] at h
  cases ha : a.readExp.evalVal env M₀ with
  | none => simp [ha] at h
  | some va =>
    rw [ha] at h
    cases hb : b.readExp.evalVal env M₀ with
    | none => simp [hb] at h
    | some vb =>
      rw [hb] at h; simp only [Option.bind_some] at h
      cases va with
      | int x =>
        cases vb with
        | int y =>
          have h' : Fn2.eval (.pbin .and) x y = some 1 := by
            rw [Fn2.evalVal_int (by decide : Fn2.isData (.pbin .and) = false) (fun _ _ h => by cases h)] at h
            cases he : Fn2.eval (.pbin .and) x y <;> simp [he] at h; exact congrArg some h
          simp only [Fn2.eval, Option.some.injEq] at h'
          split_ifs at h' with hx
          · simp only [Bool.and_eq_true, beq_iff_eq] at hx
            exact ⟨by rw [hx.1], by rw [hx.2]⟩
          · omega
        | num _ _ | pair _ _ =>
          change Scratch.run (.pbin .and ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) .pred 0 [_, _] = some (.int 1) at h
          simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
            Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h
      | num _ _ | pair _ _ =>
        change Scratch.run (.pbin .and ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) .pred 0 [_, _] = some (.int 1) at h
        simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
          Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h

theorem exactVal_exp_f32_mulR {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {m m' : FMods}
    {t : SymTerm} {vt : Val 𝕜} {x : 𝕜}
    (ht : exactVal env M₀ t = some vt) (hx : FP.ofVal .fp32 vt = some (x : ExtReal 𝕜)) :
    exactVal env M₀ (.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) t (.const fp32Log2e))) =
      some (.num .fp32 ((Spec.exp x : 𝕜) : ExtReal 𝕜)) := by
  unfold exactVal at ht ⊢
  have hre : (SymTerm.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) t (.const fp32Log2e))).readExp =
      .app1 (.fun1 .exp m .f32) t.readExp := by
    simp [SymTerm.readExp]
  rw [hre]
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ht, Option.bind_some,
    Fn1.evalVal_fun1 M₀ .exp m .f32 rfl, FP.scalar, FTy.packed, FTy.fmt,
    Bool.false_eq_true, ↓reduceIte, hx, FP.un, Option.map_some]

theorem exactVal_ffma_lg2_ln2_f32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {m m' : FMods}
    {t d : SymTerm} {vt vd : Val 𝕜} {x y : 𝕜}
    (hsat : m.sat = false) (hxpos : 0 < x)
    (ht : exactVal env M₀ t = some vt) (hx : FP.ofVal .fp32 vt = some (x : ExtReal 𝕜))
    (hd : exactVal env M₀ d = some vd) (hy : FP.ofVal .fp32 vd = some (y : ExtReal 𝕜)) :
    exactVal env M₀ (.app3 (.ffma m .f32) (.app1 (.fun1 .lg2 m' .f32) t) (.const fp32Ln2) d) =
      some (.num .fp32 ((Spec.log x + y : 𝕜) : ExtReal 𝕜)) := by
  unfold exactVal at ht hd ⊢
  have hre : (SymTerm.app3 (.ffma m .f32) (.app1 (.fun1 .lg2 m' .f32) t) (.const fp32Ln2) d).readExp =
      .app2 (.fbin .add m .f32) (.app1 (.fun1 .log m' .f32) t.readExp) d.readExp := by
    simp [SymTerm.readExp]
  have hlog : FP.un .log ((x : 𝕜) : ExtReal 𝕜) = some ((Spec.log x : 𝕜) : ExtReal 𝕜) := by
    simp [FP.un, hxpos]
  rw [hre]
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ht, hd, Option.bind_some,
    Fn1.evalVal_fun1 M₀ .log m' .f32 rfl, FP.scalar, FTy.packed, FTy.fmt,
    Bool.false_eq_true, ↓reduceIte, hx, hlog, Option.map_some,
    Fn2.evalVal_fbin_nosat env M₀ .add m hsat .f32 rfl, hy]
  simp [FP.ofVal, FP.bin_add_coe]

/-- Exact lane projection for scalar (`span = 1`) values. -/
theorem valElementOf_span1 (a : Val 𝕜) :
    valElementOf 1 0 a = some a := rfl

/-- Exact lane projection for 2-element packed values (`st.global.b32` of `bf16x2`). -/
theorem valElementOf_span2 (a b : Val 𝕜) (k : ℕ) :
    valElementOf 2 k (.pair a b) =
      if k = 0 then some a else if k = 1 then some b else none := by
  rcases k with _ | _ | k <;> rfl

/-- Exact lane projection for 4-element packed values (`st.global.b64` of two `bf16x2` pairs). -/
theorem valElementOf_span4 (a b c d : Val 𝕜) (k : ℕ) :
    valElementOf 4 k (.pair (.pair a b) (.pair c d)) =
      if k = 0 then some a else if k = 1 then some b else if k = 2 then some c
      else if k = 3 then some d else none := by
  rcases k with _ | _ | _ | _ | k <;> rfl

/-- Exact `SrcValue.Same` discharge for a `.float F` target on any `u : Val 𝕜` whose IEEE-754
value `FP.ofVal F u` equals `some x` (covering both `.num F x` and bit patterns such as
`Val.int 0 ↦ +0.0`). -/
theorem srcValue_same_float_ofVal {F : Spec.Numerics.FloatFormat} {u : Val 𝕜} {x y : ExtReal 𝕜}
    (hu : FP.ofVal F u = some x) (hxy : x = y) :
    SrcValue.Same (decodeVal (.float F) u) (some (.real y)) := by
  subst hxy
  simp [decodeVal, hu, SrcValue.Same]

/-- Exact `SrcValue.Same` discharge for a `.float F` target on `.num F x` for any `ExtReal 𝕜`
(finite reals as well as `⊥` / `⊤`). -/
theorem srcValue_same_float_num_ext {F : Spec.Numerics.FloatFormat} {x y : ExtReal 𝕜} (hxy : x = y) :
    SrcValue.Same (decodeVal (.float F) (.num F x)) (some (.real y)) := by
  subst hxy
  simp [decodeVal, FP.ofVal, SrcValue.Same]

/-- Exact `SrcValue.Same` discharge for a `.float F` target on `.num F (x : ExtReal 𝕜)`. -/
theorem srcValue_same_float_num {F : Spec.Numerics.FloatFormat} {x y : 𝕜} (hxy : x = y) :
    SrcValue.Same (decodeVal (.float F) (.num F (x : ExtReal 𝕜))) (some (.real (y : ExtReal 𝕜))) := by
  subst hxy
  exact srcValue_same_float_num_ext rfl

/-! ## 5. Exact Loop-Fold Induction Lemmas (`sumFold`, `fmaFold`) -/

/-- Exact evaluation of an fp32 additive accumulation fold (`init = 0`,
`update = add.f32 term (carried tid iter)` with `trips = some tripsTerm`, `trips = N ≥ 1`):
`carried(t, N)` evaluates to `some (.num .fp32 (∑ k ∈ Finset.range N, a k))`! -/
theorem exactVal_sumFold_fp32 {N_sum : KernelNumericsSummary}
    {env0 env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {f : FoldSummary} {m : FMods} {term tripsTerm tArg : SymTerm}
    {tv : ℤ} {N : ℕ} {a : ℕ → 𝕜}
    (hruns : N_sum.ExactDefsRun env0 M₀)
    (hagree : EnvGlobalAgree env0 env)
    (hf : f ∈ N_sum.folds)
    (hth : f.thread = .var .tid)
    (hinit : f.init = .const 0)
    (hupd : f.update = .app2 (.fbin .add m .f32) term (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))))
    (hsat : m.sat = false)
    (htrips_eq : f.trips = some tripsTerm)
    (hN_pos : 1 ≤ N)
    (htArg : exactVal env M₀ tArg = some (.int tv))
    (htrips_eval : exactVal env M₀ tripsTerm = some (.int (N : ℤ)))
    (htrips_loop : ∀ k : ℕ, k < N →
      tripsTerm.evalVal (Numerics.envAt env0 f.depth tv (k : ℤ)) M₀ = some (.int (N : ℤ)))
    (hterm : ∀ k : ℕ, k < N →
      ∃ vk : Val 𝕜, exactVal (Numerics.envAt env0 f.depth tv (k : ℤ)) M₀ term = some vk ∧
        FP.ofVal .fp32 vk = some ((a k : 𝕜) : ExtReal 𝕜))
    (hd0 : f.depth = 0 := by first | rfl | assumption) :
    exactVal env M₀ (.app2 (.carried f.site f.reg.1 f.reg.2) tArg tripsTerm) =
      some (.num .fp32 (((∑ k ∈ Finset.range N, a k : 𝕜) : ExtReal 𝕜))) := by
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ vk : Val 𝕜, env0 (.carriedAt f.site f.reg.1 f.reg.2 tv (k : ℤ)) = some vk ∧
        FP.ofVal .fp32 vk = some (((∑ j ∈ Finset.range k, a j : 𝕜) : ExtReal 𝕜)) ∧
        (1 ≤ k → vk = .num .fp32 (((∑ j ∈ Finset.range k, a j : 𝕜) : ExtReal 𝕜))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := (hruns.2.2.1 f hf hth tv).1
      rw [hinit, hd0] at h0
      refine ⟨.int 0, h0, ?_, fun h => by omega⟩
      simpa using FP.ofVal_fp32_int_zero (𝕜 := 𝕜)
    | succ k ih =>
      intro hle
      have hklt : k < N := by omega
      obtain ⟨vk, hvk, hfpk, -⟩ := ih (by omega)
      have hsucc := (hruns.2.2.1 f hf hth tv).2 (k : ℤ) (Nat.cast_nonneg k) (by
        intro n hn
        rw [htrips_eq, Option.bind_some, htrips_loop k hklt] at hn
        cases hn
        exact_mod_cast hklt)
      rw [hupd, hd0] at hsucc
      have hcar : exactVal (Numerics.envAt env0 0 tv (k : ℤ)) M₀
          (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter 0))) = some vk := by
        rw [exactVal_carried (tv := tv) (kv := (k : ℤ)) ((EnvGlobalAgree.refl env0).envAt 0 tv (k : ℤ))
          (by rw [exactVal_var]; simp [Numerics.envAt])
          (by rw [exactVal_var]; simp [Numerics.envAt])]
        exact hvk
      obtain ⟨vt, hvt, hfpt⟩ := hterm k hklt
      rw [hd0] at hvt
      have hadd := exactVal_fbin_add_f32 hsat hvt hcar hfpt hfpk
      rw [hadd] at hsucc
      have hsum : a k + ∑ j ∈ Finset.range k, a j = ∑ j ∈ Finset.range (k + 1), a j := by
        rw [Finset.sum_range_succ, add_comm]
      rw [hsum] at hsucc
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      rw [hcast]
      exact ⟨.num .fp32 (((∑ j ∈ Finset.range (k + 1), a j : 𝕜) : ExtReal 𝕜)), hsucc, rfl, fun _ => rfl⟩
  rw [exactVal_carried hagree htArg htrips_eval]
  obtain ⟨vN, hvN, -, hnum⟩ := hstep N (le_refl N)
  rw [hvN, hnum hN_pos]

/-- Exact evaluation of an fp32 FMA accumulation fold (`init = 0`,
`update = fma.f32 wTerm vTerm (carried tid iter)` with `trips = some tripsTerm`, `trips = N ≥ 1`):
`carried(t, N)` evaluates to `some (.num .fp32 (∑ k ∈ Finset.range N, w k * v k))`! -/
theorem exactVal_fmaFold_fp32 {N_sum : KernelNumericsSummary}
    {env0 env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {f : FoldSummary} {m : FMods} {wTerm vTerm tripsTerm tArg : SymTerm}
    {tv : ℤ} {N : ℕ} {wFn vFn : ℕ → 𝕜}
    (hruns : N_sum.ExactDefsRun env0 M₀)
    (hagree : EnvGlobalAgree env0 env)
    (hf : f ∈ N_sum.folds)
    (hth : f.thread = .var .tid)
    (hinit : f.init = .const 0)
    (hupd : f.update = .app3 (.ffma m .f32) wTerm vTerm (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))))
    (hrm : readsMath (.app3 (.ffma m .f32) wTerm vTerm (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth)))) = false)
    (hsat : m.sat = false)
    (htrips_eq : f.trips = some tripsTerm)
    (hN_pos : 1 ≤ N)
    (htArg : exactVal env M₀ tArg = some (.int tv))
    (htrips_eval : exactVal env M₀ tripsTerm = some (.int (N : ℤ)))
    (htrips_loop : ∀ k : ℕ, k < N →
      tripsTerm.evalVal (Numerics.envAt env0 f.depth tv (k : ℤ)) M₀ = some (.int (N : ℤ)))
    (hwTerm : ∀ k : ℕ, k < N →
      ∃ vk : Val 𝕜, exactVal (Numerics.envAt env0 f.depth tv (k : ℤ)) M₀ wTerm = some vk ∧
        FP.ofVal .fp32 vk = some ((wFn k : 𝕜) : ExtReal 𝕜))
    (hvTerm : ∀ k : ℕ, k < N →
      ∃ vk : Val 𝕜, exactVal (Numerics.envAt env0 f.depth tv (k : ℤ)) M₀ vTerm = some vk ∧
        FP.ofVal .fp32 vk = some ((vFn k : 𝕜) : ExtReal 𝕜))
    (hd0 : f.depth = 0 := by first | rfl | assumption) :
    exactVal env M₀ (.app2 (.carried f.site f.reg.1 f.reg.2) tArg tripsTerm) =
      some (.num .fp32 (((∑ k ∈ Finset.range N, wFn k * vFn k : 𝕜) : ExtReal 𝕜))) := by
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ vk : Val 𝕜, env0 (.carriedAt f.site f.reg.1 f.reg.2 tv (k : ℤ)) = some vk ∧
        FP.ofVal .fp32 vk = some (((∑ j ∈ Finset.range k, wFn j * vFn j : 𝕜) : ExtReal 𝕜)) ∧
        (1 ≤ k → vk = .num .fp32 (((∑ j ∈ Finset.range k, wFn j * vFn j : 𝕜) : ExtReal 𝕜))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := (hruns.2.2.1 f hf hth tv).1
      rw [hinit, hd0] at h0
      refine ⟨.int 0, h0, ?_, fun h => by omega⟩
      simpa using FP.ofVal_fp32_int_zero (𝕜 := 𝕜)
    | succ k ih =>
      intro hle
      have hklt : k < N := by omega
      obtain ⟨vk, hvk, hfpk, -⟩ := ih (by omega)
      have hsucc := (hruns.2.2.1 f hf hth tv).2 (k : ℤ) (Nat.cast_nonneg k) (by
        intro n hn
        rw [htrips_eq, Option.bind_some, htrips_loop k hklt] at hn
        cases hn
        exact_mod_cast hklt)
      rw [hupd, hd0] at hsucc
      rw [hd0] at hrm
      have hcar : exactVal (Numerics.envAt env0 0 tv (k : ℤ)) M₀
          (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter 0))) = some vk := by
        rw [exactVal_carried (tv := tv) (kv := (k : ℤ)) ((EnvGlobalAgree.refl env0).envAt 0 tv (k : ℤ))
          (by rw [exactVal_var]; simp [Numerics.envAt])
          (by rw [exactVal_var]; simp [Numerics.envAt])]
        exact hvk
      obtain ⟨vw, hvw, hfpw⟩ := hwTerm k hklt
      obtain ⟨vv, hvv, hfpv⟩ := hvTerm k hklt
      rw [hd0] at hvw hvv
      have hfma := exactVal_ffma_f32 hrm hsat hvw hvv hcar hfpw hfpv hfpk
      rw [hfma] at hsucc
      have hsum : wFn k * vFn k + ∑ j ∈ Finset.range k, wFn j * vFn j =
          ∑ j ∈ Finset.range (k + 1), wFn j * vFn j := by
        rw [Finset.sum_range_succ, add_comm]
      rw [hsum] at hsucc
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      rw [hcast]
      exact ⟨.num .fp32 (((∑ j ∈ Finset.range (k + 1), wFn j * vFn j : 𝕜) : ExtReal 𝕜)), hsucc, rfl, fun _ => rfl⟩
  rw [exactVal_carried hagree htArg htrips_eval]
  obtain ⟨vN, hvN, -, hnum⟩ := hstep N (le_refl N)
  rw [hvN, hnum hN_pos]

/-! ## 6. General Reflective Pure-Integer Evaluator (`evalPureIntWith`) -/

/-- Whether `f : Fn3` is a pure integer ternary operator (`bfe`, `madLo`, `madWide`, `prmt`). -/
def isPureIntFn3 : Fn3 → Bool
  | .bfe _ | .madLo _ | .madWide _ | .prmt => true
  | _ => false

/-- Whether `t` is built purely from `.const`, variables supported by `hasVar`, and pure integer
operations (including `.selp`). Generalizes `isTidOnlyIntTerm` to `(tid, partIndex, ...)` swizzles. -/
def isPureIntTermWith (hasVar : Var → Bool) : SymTerm → Bool
  | .const _ => true
  | .var v => hasVar v
  | .app1 f a => !f.isData && isPureIntTermWith hasVar a
  | .app2 f a b => isPureIntFn2 f && isPureIntTermWith hasVar a && isPureIntTermWith hasVar b
  | .app3 .selp c a b =>
    isPureIntTermWith hasVar c && isPureIntTermWith hasVar a && isPureIntTermWith hasVar b
  | .app3 f a b c =>
    isPureIntFn3 f && isPureIntTermWith hasVar a && isPureIntTermWith hasVar b && isPureIntTermWith hasVar c
  | .unknown => false

/-- Kernel-reducible integer evaluator under a finite variable table `vval : Var → Option ℤ`. -/
def evalPureIntWith (vval : Var → Option ℤ) : SymTerm → Option ℤ
  | .const z => some z
  | .var v => vval v
  | .app1 f a => (evalPureIntWith vval a).bind f.eval
  | .app2 f a b => (evalPureIntWith vval a).bind fun x => (evalPureIntWith vval b).bind fun y => f.eval x y
  | .app3 .selp c a b => (evalPureIntWith vval c).bind fun vc =>
      if vc == 1 then evalPureIntWith vval a else evalPureIntWith vval b
  | .app3 f a b c =>
      (evalPureIntWith vval a).bind fun x =>
      (evalPureIntWith vval b).bind fun y =>
      (evalPureIntWith vval c).bind fun z => f.eval x y z
  | .unknown => none

private theorem fn2_evalVal_of_isPureIntFn2 (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    {f : Fn2} (hf : isPureIntFn2 f = true) (x y : ℤ) :
    f.evalVal env M₀ (.int x) (.int y) = (f.eval x y).map .int := by
  cases f <;> simp [isPureIntFn2, Fn2.isData, Fn2.evalVal] at hf ⊢

theorem evalVal_of_isPureIntTermWith {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {hasVar : Var → Bool} {vval : Var → Option ℤ}
    (hv : ∀ v, hasVar v = true → ∃ z, vval v = some z ∧ env v = some (.int z)) :
    ∀ {t : SymTerm}, isPureIntTermWith hasVar t = true →
      t.evalVal env M₀ = (evalPureIntWith vval t).map .int
  | .const z, _ => rfl
  | .var v, h => by
    obtain ⟨z, hzv, hze⟩ := hv v h
    simp [SymTerm.evalVal, evalPureIntWith, hzv, hze]
  | .unknown, h => by simp [isPureIntTermWith] at h
  | .app1 f a, h => by
    simp only [isPureIntTermWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [SymTerm.evalVal, evalVal_of_isPureIntTermWith hv h.2, evalPureIntWith]
    cases evalPureIntWith vval a with
    | none => rfl
    | some x => exact Fn1.evalVal_int h.1 M₀ x
  | .app2 f a b, h => by
    simp only [isPureIntTermWith, Bool.and_eq_true] at h
    rw [SymTerm.evalVal, evalVal_of_isPureIntTermWith hv h.1.2, evalVal_of_isPureIntTermWith hv h.2,
      evalPureIntWith]
    cases evalPureIntWith vval a with
    | none => rfl
    | some x =>
      cases evalPureIntWith vval b with
      | none => rfl
      | some y => exact fn2_evalVal_of_isPureIntFn2 env M₀ h.1.1 x y
  | .app3 f a b c, h => by
    cases f with
    | selp =>
      simp only [isPureIntTermWith, Bool.and_eq_true] at h
      rw [SymTerm.evalVal, evalVal_of_isPureIntTermWith hv h.1.1, evalPureIntWith]
      cases evalPureIntWith vval a with
      | none => rfl
      | some vc =>
        by_cases h1 : vc = 1
        · subst h1; simpa using evalVal_of_isPureIntTermWith hv h.1.2
        · have hne : (vc == 1) = false := beq_false_of_ne h1
          simpa [h1, hne] using evalVal_of_isPureIntTermWith hv h.2
    | bfe t | madLo t | madWide t | prmt =>
      simp only [isPureIntTermWith, isPureIntFn3, Bool.true_and, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, evalVal_of_isPureIntTermWith hv h.1.1,
        evalVal_of_isPureIntTermWith hv h.1.2, evalVal_of_isPureIntTermWith hv h.2,
        evalPureIntWith, Option.bind_eq_bind]
      cases evalPureIntWith vval a with
      | none => rfl
      | some x =>
        cases evalPureIntWith vval b with
        | none => rfl
        | some y =>
          cases evalPureIntWith vval c with
          | none => rfl
          | some z =>
            simp only [Option.map_some, Option.bind_some]
            exact Fn3.evalVal_int (𝕜 := 𝕜) (f := _) rfl x y z
    | ffma _ _ | ffmaMix _ _ _ | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ _ =>
      simp [isPureIntTermWith, isPureIntFn3] at h

theorem eval_of_isPureIntTermWith {env : Var → Option (Val 𝕜)}
    {hasVar : Var → Bool} {vval : Var → Option ℤ}
    (hv : ∀ v, hasVar v = true → ∃ z, vval v = some z ∧ env v = some (.int z)) :
    ∀ {t : SymTerm}, isPureIntTermWith hasVar t = true →
      t.eval (fun v => match env v with | some (.int k) => some k | _ => none) = evalPureIntWith vval t
  | .const _, _ => rfl
  | .var v, h => by
    obtain ⟨z, hzv, hze⟩ := hv v h
    simp [SymTerm.eval, evalPureIntWith, hzv, hze]
  | .unknown, h => by simp [isPureIntTermWith] at h
  | .app1 f a, h => by
    simp only [isPureIntTermWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [SymTerm.eval, eval_of_isPureIntTermWith hv h.2, evalPureIntWith]
    cases evalPureIntWith vval a with
    | none => rfl
    | some x =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact Fn1.evalIn_of_not_isData _ (by simp [h.1]) x
  | .app2 f a b, h => by
    simp only [isPureIntTermWith, Bool.and_eq_true] at h
    rw [SymTerm.eval, eval_of_isPureIntTermWith hv h.1.2, eval_of_isPureIntTermWith hv h.2, evalPureIntWith]
    cases evalPureIntWith vval a <;> cases evalPureIntWith vval b <;> rfl
  | .app3 f a b c, h => by
    cases f with
    | selp =>
      simp only [isPureIntTermWith, Bool.and_eq_true] at h
      rw [SymTerm.eval, eval_of_isPureIntTermWith hv h.1.1, evalPureIntWith]
      cases evalPureIntWith vval a with
      | none => rfl
      | some vc =>
        by_cases h1 : vc = 1
        · subst h1; simpa using eval_of_isPureIntTermWith hv h.1.2
        · have hne : (vc == 1) = false := beq_false_of_ne h1
          simpa [h1, hne] using eval_of_isPureIntTermWith hv h.2
    | bfe t | madLo t | madWide t | prmt =>
      simp only [isPureIntTermWith, isPureIntFn3, Bool.true_and, Bool.and_eq_true] at h
      simp only [SymTerm.eval, eval_of_isPureIntTermWith hv h.1.1,
        eval_of_isPureIntTermWith hv h.1.2, eval_of_isPureIntTermWith hv h.2, evalPureIntWith]
      cases evalPureIntWith vval a <;> cases evalPureIntWith vval b <;> cases evalPureIntWith vval c <;> rfl
    | ffma _ _ | ffmaMix _ _ _ | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ _ =>
      simp [isPureIntTermWith, isPureIntFn3] at h

theorem noMathOps_of_isPureIntTermWith {hasVar : Var → Bool} :
    ∀ {t : SymTerm}, isPureIntTermWith hasVar t = true → noMathOps t = true
  | .const _, _ | .var _, _ => rfl
  | .unknown, h => by simp [isPureIntTermWith] at h
  | .app1 f a, h => by
    simp only [isPureIntTermWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ha := noMathOps_of_isPureIntTermWith h.2
    cases f with
    | fun1 op _ _ => cases op <;> simp [Fn1.isData] at h
    | _ => exact ha
  | .app2 f a b, h => by
    simp only [isPureIntTermWith, Bool.and_eq_true] at h
    have ha := noMathOps_of_isPureIntTermWith h.1.2
    have hb := noMathOps_of_isPureIntTermWith h.2
    cases f with
    | fbin op _ _ => cases op <;> simp [isPureIntFn2, Fn2.isData] at h
    | _ => simp [noMathOps, ha, hb]
  | .app3 f a b c, h => by
    cases f with
    | selp =>
      simp only [isPureIntTermWith, Bool.and_eq_true] at h
      simp [noMathOps, noMathOps_of_isPureIntTermWith h.1.1,
        noMathOps_of_isPureIntTermWith h.1.2, noMathOps_of_isPureIntTermWith h.2]
    | bfe _ | madLo _ | madWide _ | prmt =>
      simp only [isPureIntTermWith, isPureIntFn3, Bool.true_and, Bool.and_eq_true] at h
      simp [noMathOps, noMathOps_of_isPureIntTermWith h.1.1,
        noMathOps_of_isPureIntTermWith h.1.2, noMathOps_of_isPureIntTermWith h.2]
    | ffma _ _ | ffmaMix _ _ _ | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ _ =>
      simp [isPureIntTermWith, isPureIntFn3] at h

theorem exactVal_of_isPureIntTermWith {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {hasVar : Var → Bool} {vval : Var → Option ℤ}
    (hv : ∀ v, hasVar v = true → ∃ z, vval v = some z ∧ env v = some (.int z))
    {t : SymTerm} (ht : isPureIntTermWith hasVar t = true) :
    exactVal env M₀ t = (evalPureIntWith vval t).map .int := by
  rw [exactVal, readExp_of_noMathOps (noMathOps_of_isPureIntTermWith ht)]
  exact evalVal_of_isPureIntTermWith hv ht

/-- `exactVal` of an `idxCons` singleton `[z]` (for 1-index `familyReadOf` calls). -/
theorem indexInts_singleton_const (env : Var → Option (Val 𝕜)) (z : ℤ) :
    (SymTerm.app2 .idxCons (.const z) (.const 0)).readExp.indexInts env = some [z] := by
  simp [SymTerm.readExp, SymTerm.indexInts, SymTerm.eval]

/-- `exactVal` of an `idxCons` pair `[z₀, z₁]` (for 2-index `familyReadOf` calls). -/
theorem indexInts_pair_const (env : Var → Option (Val 𝕜)) (z₀ z₁ : ℤ) :
    (SymTerm.app2 .idxCons (.const z₀) (.app2 .idxCons (.const z₁) (.const 0))).readExp.indexInts env =
      some [z₀, z₁] := by
  simp [SymTerm.readExp, SymTerm.indexInts, SymTerm.eval]

/-- `exactVal` of an `idxCons` singleton `[t]` where `t` is a pure integer term evaluated by
`evalPureIntWith`. -/
theorem indexInts_singleton_of_pure {env : Var → Option (Val 𝕜)}
    {hasVar : Var → Bool} {vval : Var → Option ℤ}
    (hv : ∀ v, hasVar v = true → ∃ z, vval v = some z ∧ env v = some (.int z))
    {t : SymTerm} {z : ℤ}
    (ht : isPureIntTermWith hasVar t = true) (he : evalPureIntWith vval t = some z) :
    (SymTerm.app2 .idxCons t (.const 0)).readExp.indexInts env = some [z] := by
  have hre : (SymTerm.app2 .idxCons t (.const 0)).readExp = .app2 .idxCons t (.const 0) := by
    rw [readExp_of_readsMath_false rfl, readExpChildren,
      readExp_of_noMathOps (noMathOps_of_isPureIntTermWith ht)]
    rfl
  rw [hre]
  have hev : t.eval (fun v => match env v with | some (.int k) => some k | _ => none) = some z := by
    rw [eval_of_isPureIntTermWith hv ht, he]
  change (t.eval (fun v => match env v with | some (.int k) => some k | _ => none)).bind
    (fun z => (SymTerm.indexInts env (.const 0)).map (fun rest => z :: rest)) = some [z]
  rw [hev]
  rfl

/-! ## 7. Override-Aware Pure-Integer & `selp`-Tree Reflective Evaluator -/

/-- Kernel-reducible pure-integer evaluator with an arbitrary known-subterm override `over`
(e.g., substituting a proved CTA-level boolean guard `t_44 ↦ 1` inside a shared-memory swizzle).
Returns `none` on any unsupported variable or non-integer operator, so `= some z` is directly sound
for `exactVal` without a separate syntax predicate. -/
def evalPureIntOver (vval : Var → Option ℤ) (over : SymTerm → Option ℤ) : SymTerm → Option ℤ
  | .const z => match over (.const z) with | some r => some r | none => some z
  | .var v => match over (.var v) with | some r => some r | none => vval v
  | .app1 f a => match over (.app1 f a) with
    | some r => some r
    | none => if f.isData then none else (evalPureIntOver vval over a).bind f.eval
  | .app2 f a b => match over (.app2 f a b) with
    | some r => some r
    | none => if !isPureIntFn2 f then none else
        (evalPureIntOver vval over a).bind fun x =>
        (evalPureIntOver vval over b).bind fun y => f.eval x y
  | .app3 .selp c a b => match over (.app3 .selp c a b) with
    | some r => some r
    | none => (evalPureIntOver vval over c).bind fun vc =>
        if vc == 1 then evalPureIntOver vval over a else evalPureIntOver vval over b
  | .app3 f a b c => match over (.app3 f a b c) with
    | some r => some r
    | none => if !isPureIntFn3 f then none else
        (evalPureIntOver vval over a).bind fun x =>
        (evalPureIntOver vval over b).bind fun y =>
        (evalPureIntOver vval over c).bind fun z => f.eval x y z
  | .unknown => over .unknown

private theorem readsMath_app1_of_not_isData {f : Fn1} (hf : f.isData = false) (a : SymTerm) :
    readsMath (.app1 f a) = false := by
  cases f with
  | fun1 op _ _ => cases op <;> simp [Fn1.isData] at hf
  | _ => rfl

private theorem readsMath_app2_of_isPureIntFn2 {f : Fn2} (hf : isPureIntFn2 f = true) (a b : SymTerm) :
    readsMath (.app2 f a b) = false := by
  cases f with
  | fbin op _ _ => cases op <;> simp [isPureIntFn2, Fn2.isData] at hf
  | _ => rfl

theorem exactVal_of_evalPureIntOver {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {vval : Var → Option ℤ} {over : SymTerm → Option ℤ}
    (hv : ∀ v z, vval v = some z → env v = some (.int z))
    (hover : ∀ t z, over t = some z → exactVal env M₀ t = some (.int z)) :
    ∀ {t : SymTerm} {z : ℤ}, evalPureIntOver vval over t = some z →
      exactVal env M₀ t = some (.int z)
  | .const c, z, h => by
    unfold evalPureIntOver at h
    cases ho : over (.const c) with
    | some z0 => rw [ho] at h; cases h; exact hover _ _ ho
    | none => rw [ho] at h; cases h; rfl
  | .var v, z, h => by
    unfold evalPureIntOver at h
    cases ho : over (.var v) with
    | some z0 => rw [ho] at h; cases h; exact hover _ _ ho
    | none => rw [ho] at h; exact hv v z h
  | .unknown, z, h => hover _ _ h
  | .app1 f a, z, h => by
    unfold evalPureIntOver at h
    cases ho : over (.app1 f a) with
    | some z0 => rw [ho] at h; cases h; exact hover _ _ ho
    | none =>
      rw [ho] at h
      cases hd : f.isData with
      | true => simp [hd] at h
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨xa, hxa, hf⟩ := h
        have iha := exactVal_of_evalPureIntOver hv hover hxa
        unfold exactVal at iha ⊢
        rw [readExp_of_readsMath_false (readsMath_app1_of_not_isData hd a)]
        simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, iha, Option.bind_some,
          Fn1.evalVal_int hd M₀ xa, hf, Option.map_some]
  | .app2 f a b, z, h => by
    unfold evalPureIntOver at h
    cases ho : over (.app2 f a b) with
    | some z0 => rw [ho] at h; cases h; exact hover _ _ ho
    | none =>
      rw [ho] at h
      cases hp : isPureIntFn2 f with
      | false => simp [hp] at h
      | true =>
        simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨xa, hxa, h2⟩ := h
        rw [Option.bind_eq_some_iff] at h2
        obtain ⟨xb, hxb, hf⟩ := h2
        have iha := exactVal_of_evalPureIntOver hv hover hxa
        have ihb := exactVal_of_evalPureIntOver hv hover hxb
        unfold exactVal at iha ihb ⊢
        rw [readExp_of_readsMath_false (readsMath_app2_of_isPureIntFn2 hp a b)]
        simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, iha, ihb, Option.bind_some,
          fn2_evalVal_of_isPureIntFn2 env M₀ hp xa xb, hf, Option.map_some]
  | .app3 f a b c, z, h => by
    cases ho : over (.app3 f a b c) with
    | some z0 =>
      cases f <;> simp only [evalPureIntOver, ho, Option.some.injEq] at h <;> subst h <;> exact hover _ _ ho
    | none =>
      cases f with
      | selp =>
        simp only [evalPureIntOver, ho] at h
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨vc, hvc, hbr⟩ := h
        have ihc := exactVal_of_evalPureIntOver hv hover hvc
        by_cases h1 : vc = 1
        · subst h1
          simp only [beq_self_eq_true, ↓reduceIte] at hbr
          rw [exactVal_selp_true ihc]
          exact exactVal_of_evalPureIntOver hv hover hbr
        · have hne : (vc == 1) = false := beq_false_of_ne h1
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hbr
          rw [exactVal_selp_false ihc h1]
          exact exactVal_of_evalPureIntOver hv hover hbr
      | bfe t | madLo t | madWide t | prmt =>
        simp only [evalPureIntOver, ho, isPureIntFn3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨xa, hxa, h2⟩ := h
        rw [Option.bind_eq_some_iff] at h2
        obtain ⟨xb, hxb, h3⟩ := h2
        rw [Option.bind_eq_some_iff] at h3
        obtain ⟨xc, hxc, hf⟩ := h3
        have iha := exactVal_of_evalPureIntOver hv hover hxa
        have ihb := exactVal_of_evalPureIntOver hv hover hxb
        have ihc := exactVal_of_evalPureIntOver hv hover hxc
        unfold exactVal at iha ihb ihc ⊢
        rw [readExp_of_readsMath_false rfl]
        simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, iha, ihb, ihc,
          Option.bind_some]
        rw [Fn3.evalVal_int (𝕜 := 𝕜) rfl, hf]
        rfl
      | ffma _ _ | ffmaMix _ _ _ | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ _ =>
        simp [evalPureIntOver, ho, isPureIntFn3] at h

/-- Recursively resolve nested `.selp` trees whose branch conditions reduce under `evalPureIntOver`. -/
def resolveSelpOver (vval : Var → Option ℤ) (over : SymTerm → Option ℤ) : SymTerm → Option SymTerm
  | .app3 .selp c a b =>
    match evalPureIntOver vval over c with
    | some z => if z == 1 then resolveSelpOver vval over a else resolveSelpOver vval over b
    | none => none
  | t => some t

theorem exactVal_resolveSelpOver {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {vval : Var → Option ℤ} {over : SymTerm → Option ℤ}
    (hv : ∀ v z, vval v = some z → env v = some (.int z))
    (hover : ∀ t z, over t = some z → exactVal env M₀ t = some (.int z)) :
    ∀ {t r : SymTerm}, resolveSelpOver vval over t = some r →
      exactVal env M₀ t = exactVal env M₀ r
  | .app3 .selp c a b, r, h => by
    unfold resolveSelpOver at h
    cases hc : evalPureIntOver vval over c with
    | none => simp [hc] at h
    | some vc =>
      simp only [hc] at h
      have ihc := exactVal_of_evalPureIntOver hv hover hc
      by_cases h1 : vc = 1
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte] at h
        rw [exactVal_selp_true ihc]
        exact exactVal_resolveSelpOver hv hover h
      · have hne : (vc == 1) = false := beq_false_of_ne h1
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        rw [exactVal_selp_false ihc h1]
        exact exactVal_resolveSelpOver hv hover h
  | .const _, _, h | .var _, _, h | .unknown, _, h | .app1 _ _, _, h | .app2 _ _ _, _, h => by
    simp only [resolveSelpOver, Option.some.injEq] at h; subst h; rfl
  | .app3 (.bfe _) _ _ _, _, h | .app3 (.madLo _) _ _ _, _, h | .app3 (.madWide _) _ _ _, _, h
  | .app3 .prmt _ _ _, _, h | .app3 (.ffma _ _) _ _ _, _, h | .app3 (.ffmaMix _ _ _) _ _ _, _, h
  | .app3 (.wgElemOf _ _ _) _ _ _, _, h | .app3 (.familyReadOf _ _ _) _ _ _, _, h
  | .app3 (.reduce _ _) _ _ _, _, h | .app3 (.substHoles _ _) _ _ _, _, h => by
    simp only [resolveSelpOver, Option.some.injEq] at h; subst h; rfl

end ExactDefs

/-! ## 7. Decoupled Standalone `FunctionalSummary` (Zero Dependency on `Structural/` or `Numerics/`) -/

/-- Static summary of one global output write for a standalone, decoupled `Functional/` proof:
carries the write's guard, output view element, span, enclosing loop, and exact PTX value expression
(`w.value`) without importing `StructuralSummary` or `KernelNumericsSummary`. -/
structure FunctionalWriteSummary where
  site     : Nat
  guard    : SymTerm
  span     : Nat
  elem     : ViewElem
  loop     : Option LoopSummary := none
  boxElems : Option Nat := none
  value    : SymTerm
  deriving Repr, Inhabited

/-- Standalone, decoupled static functional summary of a compiled PTX kernel entry.
Contains everything needed to state and verify `final_values` (`AllFinalValuesUnder` /
`AllFinalValues`) inside `ProofCore` with zero dependency on `Structural/`, `Numerics/`,
`DLF/`, `DRF/`, `Check.*`, or SMT. -/
structure FunctionalSummary where
  ntid       : Nat
  params     : List (Nat × Width)
  writes     : List FunctionalWriteSummary
  cutLines   : List CutLineSummary := []
  cutFacts   : List SymTerm := []
  readDefs   : List ReadDefSummary := []
  familyDefs : List ReadDefSummary := []
  wgDefs     : List ReadDefSummary := []
  folds      : List FoldSummary := []
  deriving Repr, Inhabited

/-- Whether parameter `(off, w)` is used as an integer (rather than a floating-point value)
anywhere in `F : FunctionalSummary`. -/
def FunctionalSummary.isIntParam (F : FunctionalSummary) (off : Nat) (w : Width) : Bool :=
  F.writes.any (fun wr =>
    usesParamAsInt off w true wr.guard ||
    usesParamAsInt off w true wr.value ||
    wr.elem.indices.any (usesParamAsInt off w true) ||
    (match wr.loop with
     | some l =>
       usesParamAsInt off w true l.trips || usesParamAsInt off w true l.tripsHold ||
       usesParamAsInt off w true l.entry ||
       l.outers.any (fun (_, tr, th) => usesParamAsInt off w true tr || usesParamAsInt off w true th)
     | none => false)) ||
  F.cutLines.any (fun cl =>
    usesParamAsInt off w true cl.runs || cl.rawVals.any (usesParamAsInt off w true) ||
    cl.rawHolds.any (usesParamAsInt off w true)) ||
  F.cutFacts.any (usesParamAsInt off w true) ||
  F.readDefs.any (fun d => usesParamAsInt off w true d.body) ||
  F.familyDefs.any (fun d => usesParamAsInt off w true d.body) ||
  F.wgDefs.any (fun d => usesParamAsInt off w true d.body) ||
  F.folds.any (fun f =>
    usesParamAsInt off w true f.init || usesParamAsInt off w true f.update ||
    (match f.trips with | some tr => usesParamAsInt off w true tr | none => false))

/-- Launch parameter well-formedness contract for a decoupled `FunctionalSummary`
(identical to `StructuralSummary.LaunchFits`, zero `Structural/` import required). -/
def FunctionalSummary.LaunchFits {𝕜 : Type} (F : FunctionalSummary) (block : Dim3) (L : Launch 𝕜) : Prop :=
  L.ntid = some block ∧ block.size = F.ntid ∧ L.nctaid.x < 2 ^ 31 ∧ L.nctaid.y < 2 ^ 16 ∧ L.nctaid.z < 2 ^ 16 ∧
  ∀ p ∈ F.params,
    (ParamFits L p.1 p.2 ∧ 0 ≤ paramInt L p.1 p.2 ∧ paramInt L p.1 p.2 < 2 ^ p.2.bits) ∨
    (F.isIntParam p.1 p.2 = false ∧ ∃ fmt x, MemRead.load L.param p.1 p.2 = some (.num fmt x))

theorem FunctionalSummary.LaunchFits.param_int_of_true {𝕜 : Type} {F : FunctionalSummary} {L : Launch 𝕜}
    {off : Nat} {w : Width}
    (h : (ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits) ∨
      (F.isIntParam off w = false ∧ ∃ fmt x, MemRead.load L.param off w = some (.num fmt x)))
    (ht : F.isIntParam off w = true) :
    ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits :=
  h.resolve_right fun h' => by rw [ht] at h'; exact Bool.noConfusion h'.1

theorem FunctionalSummary.LaunchFits.intParam_facts {𝕜 : Type} {F : FunctionalSummary} {block : Dim3} {L : Launch 𝕜}
    {off : Nat} {w : Width}
    (hL : F.LaunchFits block L) (hmem : (off, w) ∈ F.params) (hint : F.isIntParam off w = true) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
      MemRead.intAt? L.param off w = some (paramInt L off w) ∧
      0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  obtain ⟨hpf, h0, hlt⟩ := FunctionalSummary.LaunchFits.param_int_of_true (hL.2.2.2.2.2 (off, w) hmem) hint
  exact ⟨load_param_of_fits hpf, intAt?_param hpf, h0, hlt⟩

section DecoupledObligations
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Abstract cut valuation satisfies all `F.cutFacts` across the launch grid. -/
def FunctionalSummary.CutValSatisfies (F : FunctionalSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) : Prop :=
  ∀ f ∈ F.cutFacts, ∀ (cid : Dim3) (t : Nat), InGrid L F.ntid cid t →
    HoldsIn (cutThreadEnv cuts L cid t) M₀ f

theorem FunctionalSummary.cutValSatisfies_of_nil {F : FunctionalSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {cuts : CutVal} (h : F.cutFacts = []) : F.CutValSatisfies L M₀ cuts := by
  intro f hf; rw [h] at hf; cases hf

/-- Exact-mode evaluation equations for `readDefs`, `familyDefs`, `folds`, and `wgDefs` of a
decoupled `FunctionalSummary`. -/
def FunctionalSummary.ExactDefsRun (F : FunctionalSummary) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : Prop :=
  (∀ d ∈ F.readDefs, ∀ t k : ℤ,
    env (.readAt d.group d.site d.part t k) = exactVal (Numerics.envAt env d.depth t k) M₀ d.body) ∧
  (∀ d ∈ F.familyDefs, ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
    env (.familyAt d.group d.site d.part t k is) =
      exactVal (Numerics.envAtIndices env d.depth t k d.indices is) M₀ d.body) ∧
  (∀ f ∈ F.folds, f.thread = .var .tid → ∀ t : ℤ,
    env (.carriedAt f.site f.reg.1 f.reg.2 t 0) = exactVal (Numerics.envAt env f.depth t 0) M₀ f.init ∧
    ∀ k : ℤ, 0 ≤ k →
      (∀ n, (f.trips.bind fun c => c.evalVal (Numerics.envAt env f.depth t k) M₀) = some (.int n) → k < n) →
      env (.carriedAt f.site f.reg.1 f.reg.2 t (k + 1)) =
        exactVal (Numerics.envAt env f.depth t k) M₀ f.update) ∧
  (∀ d ∈ F.wgDefs, ∀ t k n : ℤ,
    env (.wgElemAt d.group d.site d.part t k n) = exactVal (Numerics.envAtElem env d.depth t k n) M₀ d.body)

/-- Decoupled functional exact-value obligation for a single write `w` of `F : FunctionalSummary`
against `S : MemSpec 𝕜` under optional `Safe` domain and explicit `CutOk` contract on abstract
`Fn2.cutValue` sites (defaults to `True` when the kernel uses no cuts). -/
def FunctionalSummary.WriteExactValueAt (F : FunctionalSummary) (S : MemSpec 𝕜)
    (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop)
    (CutOk : Launch 𝕜 → Mem 𝕜 → (sz : S.Sizes) → S.State sz → S.In sz → CutVal → Prop)
    (w : FunctionalWriteSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz)
    (cuts : CutVal) (env : Var → Option (Val 𝕜)),
    Safe L M₀ sz →
    F.LaunchFits S.block L →
    MemIntFits M₀ →
    MemRead.CellsDisjoint M₀ →
    S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    CutOk L M₀ sz s i cuts →
    ∀ (cid : Dim3) (t iter : Nat),
      InGrid L F.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
      EnvBaseAgree (writeBaseEnv cuts L cid t w.loop iter) env →
      F.ExactDefsRun env M₀ →
      ∀ layout, (S.spec sz).Layout = some layout →
      ∀ view, layout.outputs[w.elem.view]? = some view →
      ∀ idx, w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx →
      ∃ v : Val 𝕜, exactVal env M₀ w.value = some v ∧
        ∀ k < w.span, ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ u : Val 𝕜, valElementOf w.span k v = some u ∧
            ∀ f_layout, view.f_layout = some f_layout →
              ∀ p target, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) →
                SrcValue.Same (decodeVal target u)
                  ⌞(view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[e]⌟

/-- Decoupled full Functional Correctness Bundle for `F : FunctionalSummary` under `Safe` and
explicit `CutOk` contracts on `Fn2.cutValue` sites. -/
def FunctionalSummary.AllFinalValuesWithCuts (F : FunctionalSummary) (S : MemSpec 𝕜)
    (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop)
    (CutOk : Launch 𝕜 → Mem 𝕜 → (sz : S.Sizes) → S.State sz → S.In sz → CutVal → Prop) : Prop :=
  ∀ j (hj : j < F.writes.length), F.WriteExactValueAt S Safe CutOk F.writes[j]

/-- Decoupled full Functional Correctness Bundle for `F : FunctionalSummary` under `Safe` (no cuts). -/
abbrev FunctionalSummary.AllFinalValuesUnder (F : FunctionalSummary) (S : MemSpec 𝕜)
    (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop) : Prop :=
  F.AllFinalValuesWithCuts S Safe (fun _ _ _ _ _ _ => True)

/-- Decoupled unconditional Functional Correctness Bundle (`Safe := True`, no cuts). -/
abbrev FunctionalSummary.AllFinalValues (F : FunctionalSummary) (S : MemSpec 𝕜) : Prop :=
  F.AllFinalValuesUnder S (fun _ _ _ => True)

private def isMathConstApp2 : Fn2 → SymTerm → SymTerm → Bool
  | .fbin .mul _ .f32, _, .const c => c == fp32Log2e || c == fp32Ln2
  | .fbin .mul _ .f32, .const c, _ => c == fp32Log2e || c == fp32Ln2
  | _, _, _ => false

private def readMathConstApp2 (g : Fn2) (a b : SymTerm) : SymTerm :=
  match g, a, b with
  | .fbin .mul m .f32, x, .const c =>
    if c = fp32Log2e then
      .app2 (.fbin .div m .f32) x (.app1 (.fun1 .log m .f32) (.const 1073741824))
    else if c = fp32Ln2 then
      .app2 (.fbin .mul m .f32) x (.app1 (.fun1 .log m .f32) (.const 1073741824))
    else .app2 g a b
  | .fbin .mul m .f32, .const c, x =>
    if c = fp32Log2e then
      .app2 (.fbin .div m .f32) x (.app1 (.fun1 .log m .f32) (.const 1073741824))
    else if c = fp32Ln2 then
      .app2 (.fbin .mul m .f32) (.app1 (.fun1 .log m .f32) (.const 1073741824)) x
    else .app2 g a b
  | _, _, _ => .app2 g a b

private theorem readMathConstApp2_of_false {g : Fn2} {a b : SymTerm}
    (h : isMathConstApp2 g a b = false) :
    readMathConstApp2 g a b = .app2 g a b := by
  unfold readMathConstApp2 isMathConstApp2 at *
  split <;> simp_all

/-- Replaces standalone compiler-rounded transcendental fp32 constants (`fp32Log2e = float(M_LOG2E)`
and `fp32Ln2 = float(M_LN2)`) with their exact mathematical counterparts (`1 / log 2`, `log 2`),
matching `Check.KernelToSpec.decodedConstant?` (their 24-bit constant-rounding error belongs to
`Numerics/`). Applied after `SymTerm.readExp`. -/
def readMathConst : SymTerm → SymTerm
  | .app1 g a => .app1 g (readMathConst a)
  | .app2 g a b => readMathConstApp2 g (readMathConst a) (readMathConst b)
  | .app3 g a b c => .app3 g (readMathConst a) (readMathConst b) (readMathConst c)
  | t => t

/-- Whether `t` contains no standalone `mul.f32` with `fp32Log2e` or `fp32Ln2`. -/
def noMathConst : SymTerm → Bool
  | .app1 _ a => noMathConst a
  | .app2 g a b => !isMathConstApp2 g a b && noMathConst a && noMathConst b
  | .app3 _ a b c => noMathConst a && noMathConst b && noMathConst c
  | _ => true

theorem readMathConst_eq_self : ∀ {t : SymTerm}, noMathConst t = true → readMathConst t = t
  | .const _, _ | .var _, _ | .unknown, _ => rfl
  | .app1 _ _, h => by simp only [noMathConst] at h; simp only [readMathConst, readMathConst_eq_self h]
  | .app2 _ _ _, h => by
    simp only [noMathConst, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [readMathConst, readMathConst_eq_self h.1.2, readMathConst_eq_self h.2]
    exact readMathConstApp2_of_false h.1.1
  | .app3 _ _ _ _, h => by
    simp only [noMathConst, Bool.and_eq_true] at h
    simp only [readMathConst, readMathConst_eq_self h.1.1, readMathConst_eq_self h.1.2, readMathConst_eq_self h.2]

/-- Exact mathematical value of `t` with standalone `fp32Log2e`/`fp32Ln2` read as `1 / log 2` / `log 2`
(matching `Check.KernelToSpec.decodedConstant?`). Equals `exactVal env M₀ t` whenever `noMathConst t.readExp = true`. -/
def exactValMath (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (t : SymTerm) : Option (Val 𝕜) :=
  (readMathConst t.readExp).evalVal env M₀

theorem exactValMath_eq_exactVal {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : SymTerm}
    (h : noMathConst t.readExp = true) :
    exactValMath env M₀ t = exactVal env M₀ t := by
  unfold exactValMath exactVal; rw [readMathConst_eq_self h]

/-- Exact lane projection for `FunctionalSummary` writes: `valElementOf span k v` on packed pairs,
and `some (.int 0)` on an all-zero wide integer word `.int 0` for any `k < span` (matching PTX
wide zero stores such as `st.global.v2.u64 [p], {0, 0}` clearing `span = 2` contiguous `fp32`s). -/
def valLaneOf {𝕜 : Type} (span k : ℕ) (v : Val 𝕜) : Option (Val 𝕜) :=
  match v with
  | .int 0 => if k < span then some (.int 0) else none
  | _ => valElementOf span k v

theorem valLaneOf_span1 {𝕜 : Type} (a : Val 𝕜) :
    valLaneOf 1 0 a = some a := by
  cases a with
  | int z => by_cases h : z = 0 <;> simp [valLaneOf, valElementOf, Val.partAt, h]
  | _ => rfl

theorem valLaneOf_zero {𝕜 : Type} {span k : ℕ} (hk : k < span) :
    valLaneOf span k (.int 0 : Val 𝕜) = some (.int 0) := by
  simp [valLaneOf, hk]

theorem valLaneOf_pair {𝕜 : Type} (span k : ℕ) (a b : Val 𝕜) :
    valLaneOf span k (.pair a b) = valElementOf span k (.pair a b) := rfl

/-- Decoupled functional exact-value obligation for a single write `w` using `exactValMath`
(exact mathematical reading of standalone `fp32Log2e`/`fp32Ln2`, matching `Check.KernelToSpec.decodedConstant?`). -/
def FunctionalSummary.WriteExactMathValueAt (F : FunctionalSummary) (S : MemSpec 𝕜)
    (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop)
    (CutOk : Launch 𝕜 → Mem 𝕜 → (sz : S.Sizes) → S.State sz → S.In sz → CutVal → Prop)
    (w : FunctionalWriteSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz)
    (cuts : CutVal) (env : Var → Option (Val 𝕜)),
    Safe L M₀ sz →
    F.LaunchFits S.block L →
    MemIntFits M₀ →
    MemRead.CellsDisjoint M₀ →
    S.pre L M₀ →
    (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    CutOk L M₀ sz s i cuts →
    ∀ (cid : Dim3) (t iter : Nat),
      InGrid L F.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
      EnvBaseAgree (writeBaseEnv cuts L cid t w.loop iter) env →
      F.ExactDefsRun env M₀ →
      ∀ layout, (S.spec sz).Layout = some layout →
      ∀ view, layout.outputs[w.elem.view]? = some view →
      ∀ idx, w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx →
      ∃ v : Val 𝕜, exactValMath env M₀ w.value = some v ∧
        ∀ k < w.span, ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ u : Val 𝕜, valLaneOf w.span k v = some u ∧
            ∀ f_layout, view.f_layout = some f_layout →
              ∀ p target, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) →
                SrcValue.Same (decodeVal target u)
                  ⌞(view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[e]⌟

/-- Decoupled full Functional Correctness Bundle using `exactValMath` (standalone `fp32Log2e`/`fp32Ln2`
read as `1 / log 2` / `log 2`, matching `Check.KernelToSpec.decodedConstant?`). -/
def FunctionalSummary.AllFinalValuesMathWithCuts (F : FunctionalSummary) (S : MemSpec 𝕜)
    (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop)
    (CutOk : Launch 𝕜 → Mem 𝕜 → (sz : S.Sizes) → S.State sz → S.In sz → CutVal → Prop) : Prop :=
  ∀ j (hj : j < F.writes.length), F.WriteExactMathValueAt S Safe CutOk F.writes[j]

abbrev FunctionalSummary.AllFinalValuesMathUnder (F : FunctionalSummary) (S : MemSpec 𝕜)
    (Safe : Launch 𝕜 → Mem 𝕜 → S.Sizes → Prop) : Prop :=
  F.AllFinalValuesMathWithCuts S Safe (fun _ _ _ _ _ _ => True)

abbrev FunctionalSummary.AllFinalValuesMath (F : FunctionalSummary) (S : MemSpec 𝕜) : Prop :=
  F.AllFinalValuesMathUnder S (fun _ _ _ => True)

end DecoupledObligations

end PtxSem.Symbolic.Reconstruct.FinalValue
