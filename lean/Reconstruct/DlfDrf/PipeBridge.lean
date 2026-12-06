import Reconstruct.DlfDrf.PipeDlf

/-!
# General Symbolic-to-Affine Bridge for Pipeline DLF (`Reconstruct.DlfDrf.PipeBridge`)

Public, `ProofCore`-only general bridge connecting any concrete `DlfSummary` (whose synchronization
schedule depends on CTA-uniform symbolic parameters, TMA descriptor byte counts, and loop indices)
to `PipeDlf.AffSpec`:

1. **Three-variable affine domain `Aff3` (`aX * x + aQ * q + aJ * j + aC`)** and `AffDom`
   bounding `(x, q, x + nQ * q + nC, j)` so 32-bit/64-bit signed/unsigned arithmetic,
   `not.b32`, `cvt`, `shl`, `shr`, `setp`, `selp`, `div`, `rem`, `zbin`, `zcmp`, `pbin`
   evaluate cleanly without overflow.
2. **Six-valued symbolic abstract domain `SymVal`** (`aff`, `u32`, `par`, `mod4`, `slot`, `anyInt`)
   with O(|DAG|) shared-subterm atom extension (`extendAtoms`), parametric `iterBind? : Option Aff3`
   (supporting top-level `none`, unrolled loop body `P * j + d`, and parametric tail iterations
   `P * (tQ * q + tC) + d`), and exact soundness against `evalInt`.
3. **General loop-unrolling & `DlfSummary`-to-`AffSpec` matcher** (`checkDlfMatchesAffSpec`)
   handling arbitrary unroll factor `P ≥ 1` and tail count `tail ≥ 0` per group.
4. **Master bridge theorem (`DlfSummary.conditionsHold_of_pipeBridge`)** transferring all six
   `SyncModel` conditions (`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait`,
   `WellNumbered`) from `AffSpec.checkAll = true` onto `S.syncModel` / `S.syncPlan`.

Zero `Check`, zero `HB`, zero SMT, zero `sorryAx`, zero `native_decide`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

section PipeBridgeCore

/-! ## 1. `numberRawActs` Collapse for Non-Symmetric Summaries & `SyncModel` Transport -/

private theorem numberRawActs_foldl_false (raw : List (SyncAct × ℤ × Bool))
    (acc : List (SyncAct × ℤ)) (cnts : List (Nat × Nat))
    (hfalse : ∀ p ∈ raw, p.2.2 = false) :
    raw.foldl (init := (acc, cnts)) (fun (ac, cn) (act, fixedNum, isSym) =>
      if !isSym then (ac ++ [(act, fixedNum)], cn)
      else match act with
        | .contrib o a =>
          let r := (cn.lookup o).getD 0
          let cn' := (o, r + 1) :: cn.filter (·.1 != o)
          (ac ++ [(.contrib o a, (r : ℤ)), (.waitRound o, (r : ℤ))], cn')
        | _ => (ac, cn)) =
    (acc ++ raw.map (fun p => (p.1, p.2.1)), cnts) := by
  induction raw generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨act, num, isSym⟩
    have hp : isSym = false := hfalse _ List.mem_cons_self
    subst hp
    have hrest : ∀ q ∈ rest, q.2.2 = false := fun q hq => hfalse q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons, Bool.not_false, ↓reduceIte, List.map_cons]
    rw [ih (acc ++ [(act, num)]) hrest]
    simp [List.append_assoc]

theorem numberRawActs_of_all_false (raw : List (SyncAct × ℤ × Bool))
    (hfalse : ∀ p ∈ raw, p.2.2 = false) :
    DlfSummary.numberRawActs raw = (raw.map (fun p => (p.1, p.2.1)), []) := by
  unfold DlfSummary.numberRawActs
  have h := numberRawActs_foldl_false raw [] [] hfalse
  simp only [List.nil_append] at h
  exact h

/-- Transport all 6 `SyncModel` conditions across identical thread arrays, `need`, and `phases`. -/
theorem syncModel_conditions_transport {T₁ T₂ : Nat}
    {M₁ : SyncModel T₁} {P₁ : SyncPlan T₁}
    {M₂ : SyncModel T₂} {P₂ : SyncPlan T₂}
    (hT : T₁ = T₂)
    (hprog : ∀ (t : Fin T₁), M₁.prog t = M₂.prog ⟨t.1, hT ▸ t.2⟩)
    (hneed : ∀ o J, M₁.need o J = M₂.need o J)
    (hnum : ∀ (t : Fin T₁) (i : Nat), P₁.num (t, i) = P₂.num (⟨t.1, hT ▸ t.2⟩, i))
    (hph : ∀ o, P₁.phases o = P₂.phases o)
    (hcond : M₂.Exact P₂ ∧ M₂.Enough P₂ ∧ M₂.NoEarlyArrival P₂ ∧
             M₂.NoLapping P₂ ∧ M₂.NoCircularWait P₂ ∧ M₂.WellNumbered P₂) :
    M₁.Exact P₁ ∧ M₁.Enough P₁ ∧ M₁.NoEarlyArrival P₁ ∧
    M₁.NoLapping P₁ ∧ M₁.NoCircularWait P₁ ∧ M₁.WellNumbered P₁ := by
  subst hT
  have hM : M₁ = M₂ := by
    cases M₁; cases M₂; congr 1
    · funext t; exact hprog t
    · funext o J; exact hneed o J
  have hP : P₁ = P₂ := by
    cases P₁; cases P₂; congr 1
    · funext ⟨t, i⟩; exact hnum t i
    · funext o; exact hph o
  rw [hM, hP]; exact hcond

/-- Transfer all 6 `SyncModel` conditions from an `AffSpec` `AS` at `q ≥ 1` to `S.syncModel` /
`S.syncPlan` when evaluated threads, `need`, and `phases` agree. -/
theorem DlfSummary.conditionsHold_of_affSpec_eq {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DlfSummary} {AS : AffSpec} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal} {q : Nat}
    (hq : 1 ≤ q)
    (hchk : AS.checkAll = true)
    (hdyn : S.dynamicCopyWg = false)
    (hhasDyn : S.hasDynamicObjects = true)
    (hnoSym0 : (S.evalCtaThread L cid M₀ cuts 0).1.2 = [])
    (hths : S.allEvaluatedThreads L cid M₀ cuts = AS.evalAllThreads q)
    (hobjIds : S.objects.map (·.objId) = AS.objects.map (·.objId))
    (hobjVals : ∀ (k : Nat) (obS : SyncObjSummary) (obA : AffObj),
      S.objects[k]? = some obS → AS.objects[k]? = some obA →
      (∀ J : Nat, max 1 ((evalInt (cutThreadEnv cuts L cid 0) M₀
        (if obS.periodicNeeds.isEmpty then (obS.roundNeeds.lookup J).getD obS.need
         else (obS.periodicNeeds[J % obS.periodicNeeds.length]?).getD obS.need)).getD 1).toNat = obA.needAt J) ∧
      ((evalInt (cutThreadEnv cuts L cid 0) M₀ obS.phases).getD 0).toNat = (obA.phases.eval q 0).toNat)
    (hextF : S.usesExtEval = false) :
    let M := S.syncModel L cid M₀ cuts
    let P := S.syncPlan L cid M₀ cuts
    M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P := by
  have hcond := AffSpec.conditionsHold_of_checkAll hq hchk
  have hT : S.numSyncThreads L cid M₀ cuts = (AS.evalAllThreads q).size := by
    unfold DlfSummary.numSyncThreads; rw [hths]
  have hfindMatch : ∀ (o : Nat),
      (S.objects.find? (·.objId == o) = none ∧ AS.objects.find? (·.objId == o) = none) ∨
      ∃ (k : Nat) (obS : SyncObjSummary) (obA : AffObj),
        S.objects[k]? = some obS ∧ AS.objects[k]? = some obA ∧
        S.objects.find? (·.objId == o) = some obS ∧ AS.objects.find? (·.objId == o) = some obA := by
    intro o
    have hgo : ∀ (xs : List SyncObjSummary) (ys : List AffObj),
        xs.map (·.objId) = ys.map (·.objId) →
        (xs.find? (·.objId == o) = none ∧ ys.find? (·.objId == o) = none) ∨
        ∃ (k : Nat) (obS : SyncObjSummary) (obA : AffObj),
          xs[k]? = some obS ∧ ys[k]? = some obA ∧
          xs.find? (·.objId == o) = some obS ∧ ys.find? (·.objId == o) = some obA := by
      intro xs
      induction xs with
      | nil =>
        intro ys heq; cases ys with | nil => left; exact ⟨rfl, rfl⟩ | cons _ _ => simp at heq
      | cons x xs ih =>
        intro ys heq
        cases ys with
        | nil => simp at heq
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at heq
          obtain ⟨hhead, htail⟩ := heq
          simp only [List.find?_cons, hhead]
          by_cases hm : (y.objId == o) = true
          · rw [hm]; right; exact ⟨0, x, y, rfl, rfl, rfl, rfl⟩
          · have hmf : (y.objId == o) = false := by cases h : (y.objId == o) <;> simp_all
            rw [hmf]
            rcases ih ys htail with ⟨h1, h2⟩ | ⟨k, obS, obA, h1, h2, h3, h4⟩
            · left; exact ⟨h1, h2⟩
            · right; exact ⟨k + 1, obS, obA, h1, h2, h3, h4⟩
    exact hgo S.objects AS.objects hobjIds
  apply syncModel_conditions_transport (M₂ := AS.toSyncModel q) (P₂ := AS.toSyncPlan q) hT
  · intro t; unfold DlfSummary.syncModel AffSpec.toSyncModel; dsimp only; congr 1; simp [hths]
  · intro o J
    unfold DlfSummary.syncModel AffSpec.toSyncModel; dsimp only
    rw [if_neg (by simp [hdyn]), if_neg (by simp [hextF]), hnoSym0]; dsimp only [List.lookup_nil]
    rcases hfindMatch o with ⟨h1, h2⟩ | ⟨k, obS, obA, h1, h2, h3, h4⟩
    · rw [h1, h2, hhasDyn, hths]; rfl
    · rw [h3, h4]
      exact (hobjVals k obS obA h1 h2).1 J
  · intro t i; unfold DlfSummary.syncPlan AffSpec.toSyncPlan; dsimp only; simp [hths]
  · intro o
    unfold DlfSummary.syncPlan AffSpec.toSyncPlan; dsimp only
    rw [if_neg (by simp [hdyn]), if_neg (by simp [hextF]), hnoSym0]; dsimp only [List.lookup_nil]
    rcases hfindMatch o with ⟨h1, h2⟩ | ⟨k, obS, obA, h1, h2, h3, h4⟩
    · rw [h1, h2, hhasDyn, hths]; rfl
    · rw [h3, h4]; exact (hobjVals k obS obA h1 h2).2
  · exact hcond

/-! ## 2. Three-Variable Affine Expressions `Aff3` & Domain `AffDom` -/

/-- Affine integer expression `aX * x + aQ * q + aJ * j + aC`. -/
structure Aff3 where
  aX : ℤ := 0
  aQ : ℤ := 0
  aJ : ℤ := 0
  aC : ℤ := 0
  deriving DecidableEq, Inhabited, Repr

/-- Parameter & loop domain for sound `Aff3` arithmetic:
- `0 ≤ x ≤ xMax`, `1 ≤ q ≤ qMax`
- `0 ≤ x + nQ * q + nC ≤ sumMax`
- `0 ≤ j < tQ * q + tC` (for top-level pre/post, `tQ = 0, tC = 1` so `j = 0`). -/
structure AffDom where
  xMax   : ℤ := 0
  qMax   : ℤ := 33554432
  nQ     : ℤ := 0
  nC     : ℤ := 0
  sumMax : ℤ := 33554432
  tQ     : Nat := 0
  tC     : ℤ := 1
  deriving DecidableEq, Inhabited, Repr

def AffDom.Holds (D : AffDom) (x : ℤ) (q j : Nat) : Prop :=
  0 ≤ x ∧ x ≤ D.xMax ∧
  1 ≤ q ∧ (q : ℤ) ≤ D.qMax ∧
  0 ≤ x + D.nQ * (q : ℤ) + D.nC ∧ x + D.nQ * (q : ℤ) + D.nC ≤ D.sumMax ∧
  (j : ℤ) < (D.tQ : ℤ) * (q : ℤ) + D.tC

def AffDom.withLoop (D : AffDom) (tQ : Nat) (tC : ℤ) : AffDom :=
  { D with tQ, tC }

namespace Aff3

@[inline] def eval (e : Aff3) (x : ℤ) (q j : Nat) : ℤ :=
  e.aX * x + e.aQ * (q : ℤ) + e.aJ * (j : ℤ) + e.aC

@[inline] def const (c : ℤ) : Aff3 := ⟨0, 0, 0, c⟩
@[inline] def add (a b : Aff3) : Aff3 := ⟨a.aX + b.aX, a.aQ + b.aQ, a.aJ + b.aJ, a.aC + b.aC⟩
@[inline] def sub (a b : Aff3) : Aff3 := ⟨a.aX - b.aX, a.aQ - b.aQ, a.aJ - b.aJ, a.aC - b.aC⟩
@[inline] def neg (a : Aff3) : Aff3 := ⟨-a.aX, -a.aQ, -a.aJ, -a.aC⟩
@[inline] def mulC (k : ℤ) (a : Aff3) : Aff3 := ⟨k * a.aX, k * a.aQ, k * a.aJ, k * a.aC⟩

theorem eval_add (a b : Aff3) (x : ℤ) (q j : Nat) :
    (a.add b).eval x q j = a.eval x q j + b.eval x q j := by simp [eval, add]; ring

theorem eval_sub (a b : Aff3) (x : ℤ) (q j : Nat) :
    (a.sub b).eval x q j = a.eval x q j - b.eval x q j := by simp [eval, sub]; ring

theorem eval_neg (a : Aff3) (x : ℤ) (q j : Nat) :
    a.neg.eval x q j = -a.eval x q j := by simp [eval, neg]; ring

theorem eval_mulC (k : ℤ) (a : Aff3) (x : ℤ) (q j : Nat) :
    (a.mulC k).eval x q j = k * a.eval x q j := by simp [eval, mulC]; ring

def minOnBox (e : Aff3) (D : AffDom) : ℤ :=
  let xLo := if e.aX ≥ 0 then 0 else e.aX * D.xMax
  let (qEff, cEff) :=
    if e.aJ ≥ 0 then (e.aQ, e.aC)
    else (e.aQ + e.aJ * (D.tQ : ℤ), e.aC + e.aJ * (D.tC - 1))
  let qLo := if qEff ≥ 0 then qEff else qEff * D.qMax
  xLo + qLo + cEff

def minOnSum (e : Aff3) (D : AffDom) : ℤ :=
  let sLo := if e.aX ≥ 0 then 0 else e.aX * D.sumMax
  let qBase := e.aQ - e.aX * D.nQ
  let cBase := e.aC - e.aX * D.nC
  let (qEff, cEff) :=
    if e.aJ ≥ 0 then (qBase, cBase)
    else (qBase + e.aJ * (D.tQ : ℤ), cBase + e.aJ * (D.tC - 1))
  let qLo := if qEff ≥ 0 then qEff else qEff * D.qMax
  sLo + qLo + cEff

def lowerBound (e : Aff3) (D : AffDom) : ℤ := max (minOnBox e D) (minOnSum e D)
def upperBound (e : Aff3) (D : AffDom) : ℤ := -(lowerBound e.neg D)

def nonnegOn (e : Aff3) (D : AffDom) : Bool := Aff.zBle 0 (lowerBound e D)
def leOn (a b : Aff3) (D : AffDom) : Bool := nonnegOn (b.sub a) D
def ltOn (a b : Aff3) (D : AffDom) : Bool := leOn (a.add (const 1)) b D
def inBounds (e : Aff3) (D : AffDom) (lo hi : ℤ) : Bool :=
  Aff.zBle lo (lowerBound e D) && Aff.zBle (upperBound e D) hi

theorem minOnBox_le {e : Aff3} {D : AffDom} {x : ℤ} {q j : Nat} (hD : D.Holds x q j) :
    minOnBox e D ≤ e.eval x q j := by
  obtain ⟨hx0, hxM, hq1, hqM, _, _, hjLt⟩ := hD
  unfold minOnBox eval
  have hqZ : (1 : ℤ) ≤ (q : ℤ) := by omega
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
  have hjLe : (j : ℤ) ≤ (D.tQ : ℤ) * (q : ℤ) + (D.tC - 1) := by omega
  have hxB : (if e.aX ≥ 0 then 0 else e.aX * D.xMax) ≤ e.aX * x := by
    split_ifs with h <;> nlinarith
  by_cases hJ : e.aJ ≥ 0
  · simp only [hJ, ↓reduceIte]
    have hqB : (if e.aQ ≥ 0 then e.aQ else e.aQ * D.qMax) ≤ e.aQ * (q : ℤ) := by
      split_ifs with hq' <;> nlinarith
    nlinarith
  · simp only [hJ, ↓reduceIte]
    have hqB : (if e.aQ + e.aJ * ↑D.tQ ≥ 0 then e.aQ + e.aJ * ↑D.tQ else (e.aQ + e.aJ * ↑D.tQ) * D.qMax) ≤
        (e.aQ + e.aJ * ↑D.tQ) * (q : ℤ) := by
      split_ifs with hq' <;> nlinarith
    nlinarith

theorem minOnSum_le {e : Aff3} {D : AffDom} {x : ℤ} {q j : Nat} (hD : D.Holds x q j) :
    minOnSum e D ≤ e.eval x q j := by
  obtain ⟨_, _, hq1, hqM, hs0, hsM, hjLt⟩ := hD
  set s : ℤ := x + D.nQ * (q : ℤ) + D.nC
  have heEq : e.eval x q j = e.aX * s + (e.aQ - e.aX * D.nQ) * (q : ℤ) + e.aJ * (j : ℤ) + (e.aC - e.aX * D.nC) := by
    simp only [eval, s]; ring
  rw [heEq]; unfold minOnSum
  have hqZ : (1 : ℤ) ≤ (q : ℤ) := by omega
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
  have hjLe : (j : ℤ) ≤ (D.tQ : ℤ) * (q : ℤ) + (D.tC - 1) := by omega
  have hsB : (if e.aX ≥ 0 then 0 else e.aX * D.sumMax) ≤ e.aX * s := by
    split_ifs with h <;> nlinarith
  by_cases hJ : e.aJ ≥ 0
  · simp only [hJ, ↓reduceIte]
    have hqB : (if e.aQ - e.aX * D.nQ ≥ 0 then e.aQ - e.aX * D.nQ else (e.aQ - e.aX * D.nQ) * D.qMax) ≤
        (e.aQ - e.aX * D.nQ) * (q : ℤ) := by
      split_ifs with hq' <;> nlinarith
    nlinarith
  · simp only [hJ, ↓reduceIte]
    have hqB : (if e.aQ - e.aX * D.nQ + e.aJ * ↑D.tQ ≥ 0 then e.aQ - e.aX * D.nQ + e.aJ * ↑D.tQ
        else (e.aQ - e.aX * D.nQ + e.aJ * ↑D.tQ) * D.qMax) ≤
        (e.aQ - e.aX * D.nQ + e.aJ * ↑D.tQ) * (q : ℤ) := by
      split_ifs with hq' <;> nlinarith
    nlinarith

theorem lowerBound_le {e : Aff3} {D : AffDom} {x : ℤ} {q j : Nat} (hD : D.Holds x q j) :
    lowerBound e D ≤ e.eval x q j := max_le (minOnBox_le hD) (minOnSum_le hD)

theorem le_upperBound {e : Aff3} {D : AffDom} {x : ℤ} {q j : Nat} (hD : D.Holds x q j) :
    e.eval x q j ≤ upperBound e D := by
  have h := lowerBound_le (e := e.neg) hD; rw [eval_neg] at h; unfold upperBound; linarith

theorem nonnegOn_sound {e : Aff3} {D : AffDom} (h : nonnegOn e D = true)
    {x : ℤ} {q j : Nat} (hD : D.Holds x q j) : 0 ≤ e.eval x q j := by
  unfold nonnegOn at h; rw [Aff.zBle_eq_true] at h; exact le_trans h (lowerBound_le hD)

theorem leOn_sound {a b : Aff3} {D : AffDom} (h : leOn a b D = true)
    {x : ℤ} {q j : Nat} (hD : D.Holds x q j) : a.eval x q j ≤ b.eval x q j := by
  have hnn := nonnegOn_sound h hD; rw [eval_sub] at hnn; linarith

theorem ltOn_sound {a b : Aff3} {D : AffDom} (h : ltOn a b D = true)
    {x : ℤ} {q j : Nat} (hD : D.Holds x q j) : a.eval x q j < b.eval x q j := by
  have hle := leOn_sound h hD; rw [eval_add] at hle
  have hc : (const 1).eval x q j = 1 := by simp [eval, const]
  rw [hc] at hle; linarith

theorem inBounds_sound {e : Aff3} {D : AffDom} {lo hi : ℤ} (h : inBounds e D lo hi = true)
    {x : ℤ} {q j : Nat} (hD : D.Holds x q j) : lo ≤ e.eval x q j ∧ e.eval x q j ≤ hi := by
  unfold inBounds at h; simp only [Bool.and_eq_true, Aff.zBle_eq_true] at h
  exact ⟨le_trans h.1 (lowerBound_le hD), le_trans (le_upperBound hD) h.2⟩

end Aff3

/-! ## 3. Six-Valued Symbolic Abstract Domain `SymVal` & Sound Evaluator -/

/-- Abstract symbolic value for a `SymTerm` over `(x, q, j, tid)`:
- `aff e`: exact mathematical integer `e.eval x q j`
- `u32 e`: 32-bit two's-complement `(e.eval x q j) % 2^32`, with `-2^31 ≤ e.eval x q j < 2^31`
- `par e`: exact parity bit `(e.eval x q j) % 2 ∈ {0, 1}`
- `mod4 e`: exact mod-4 residue `(e.eval x q j) % 4 ∈ {0, 1, 2, 3}` (with `0 ≤ e.eval x q j`)
- `slot base step`: exact `base + tid + step * j` (for TMA copy slots)
- `anyInt`: guaranteed total integer evaluation (value unconstrained). -/
inductive SymVal where
  | aff (e : Aff3)
  | u32 (e : Aff3)
  | par (e : Aff3)
  | parOff (off e : Aff3)
  | mod4 (e : Aff3)
  | slot (base step : Nat)
  | anyInt
  deriving DecidableEq, Inhabited, Repr

def SymVal.Matches (v : SymVal) (x : ℤ) (q j tid : Nat) (z : ℤ) : Prop :=
  match v with
  | .aff e => z = e.eval x q j
  | .u32 e => z = (e.eval x q j) % (2 ^ 32) ∧ -2147483648 ≤ e.eval x q j ∧ e.eval x q j < 2147483648
  | .par e => z = (e.eval x q j) % 2
  | .parOff off e => z = off.eval x q j + (e.eval x q j) % 2
  | .mod4 e => z = (e.eval x q j) % 4 ∧ 0 ≤ e.eval x q j
  | .slot b s => z = (b : ℤ) + (tid : ℤ) + (s : ℤ) * (j : ℤ)
  | .anyInt => True

def simplifyPar (e : Aff3) : SymVal :=
  if e.aX % 2 == 0 && e.aQ % 2 == 0 && e.aJ % 2 == 0 then
    .aff (Aff3.const (e.aC % 2))
  else
    .par e

def simplifyParOff (off e : Aff3) : SymVal :=
  if e.aX % 2 == 0 && e.aQ % 2 == 0 && e.aJ % 2 == 0 then
    .aff (off.add (Aff3.const (e.aC % 2)))
  else if off == Aff3.const 0 then
    .par e
  else
    .parOff off e

private theorem simplifyPar_matches {e : Aff3} {x : ℤ} {q j tid : Nat} {z : ℤ}
    (hz : z = (e.eval x q j) % 2) : (simplifyPar e).Matches x q j tid z := by
  unfold simplifyPar
  by_cases h : (e.aX % 2 == 0 && e.aQ % 2 == 0 && e.aJ % 2 == 0) = true
  · rw [if_pos h]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hX, hQ⟩, hJ⟩ := h
    have h1 : e.aX = 2 * (e.aX / 2) := by omega
    have h2 : e.aQ = 2 * (e.aQ / 2) := by omega
    have h3 : e.aJ = 2 * (e.aJ / 2) := by omega
    have hlin : e.eval x q j = e.aC + 2 * ((e.aX / 2) * x + (e.aQ / 2) * (q : ℤ) + (e.aJ / 2) * (j : ℤ)) := by
      unfold Aff3.eval
      conv_lhs => rw [h1, h2, h3]
      ring
    simp only [SymVal.Matches, Aff3.eval, Aff3.const, zero_mul, zero_add]
    rw [hz, hlin, Int.add_mul_emod_self_left]
  · rw [if_neg h]; exact hz

private theorem simplifyParOff_matches {off e : Aff3} {x : ℤ} {q j tid : Nat} {z : ℤ}
    (hz : z = off.eval x q j + (e.eval x q j) % 2) : (simplifyParOff off e).Matches x q j tid z := by
  unfold simplifyParOff
  by_cases h : (e.aX % 2 == 0 && e.aQ % 2 == 0 && e.aJ % 2 == 0) = true
  · rw [if_pos h]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hX, hQ⟩, hJ⟩ := h
    have h1 : e.aX = 2 * (e.aX / 2) := by omega
    have h2 : e.aQ = 2 * (e.aQ / 2) := by omega
    have h3 : e.aJ = 2 * (e.aJ / 2) := by omega
    have hlin : e.eval x q j = e.aC + 2 * ((e.aX / 2) * x + (e.aQ / 2) * (q : ℤ) + (e.aJ / 2) * (j : ℤ)) := by
      unfold Aff3.eval
      conv_lhs => rw [h1, h2, h3]
      ring
    have hce : (Aff3.const (e.aC % 2)).eval x q j = e.aC % 2 := by simp [Aff3.eval, Aff3.const]
    simp only [SymVal.Matches]
    rw [Aff3.eval_add, hce, hz, hlin, Int.add_mul_emod_self_left]
  · rw [if_neg h]
    by_cases h0 : (off == Aff3.const 0) = true
    · rw [if_pos h0]
      have ho : off = Aff3.const 0 := beq_iff_eq.mp h0
      subst ho; simp only [SymVal.Matches, Aff3.eval, Aff3.const, zero_mul, zero_add] at hz ⊢; exact hz
    · rw [if_neg h0]; exact hz

def specializeOnPar (ec : Aff3) (bit : ℤ) : SymVal → Option Aff3
  | .aff e => some e
  | .par e =>
    if (e.aX - ec.aX) % 2 == 0 && (e.aQ - ec.aQ) % 2 == 0 && (e.aJ - ec.aJ) % 2 == 0 then
      some (Aff3.const ((bit + (e.aC - ec.aC)) % 2))
    else none
  | .parOff off e =>
    if (e.aX - ec.aX) % 2 == 0 && (e.aQ - ec.aQ) % 2 == 0 && (e.aJ - ec.aJ) % 2 == 0 then
      some (off.add (Aff3.const ((bit + (e.aC - ec.aC)) % 2)))
    else none
  | _ => none

private theorem specializeOnPar_sound {ec : Aff3} {bit : ℤ} {v : SymVal} {res : Aff3}
    (h : specializeOnPar ec bit v = some res) {x : ℤ} {q j tid : Nat} {z : ℤ}
    (hbit : (ec.eval x q j) % 2 = bit) (hm : v.Matches x q j tid z) :
    z = res.eval x q j := by
  have hmodDiff : ∀ (e : Aff3),
      (e.aX - ec.aX) % 2 = 0 → (e.aQ - ec.aQ) % 2 = 0 → (e.aJ - ec.aJ) % 2 = 0 →
      (e.eval x q j) % 2 = (bit + (e.aC - ec.aC)) % 2 := by
    intro e hX hQ hJ
    have h1 : e.aX = ec.aX + 2 * ((e.aX - ec.aX) / 2) := by omega
    have h2 : e.aQ = ec.aQ + 2 * ((e.aQ - ec.aQ) / 2) := by omega
    have h3 : e.aJ = ec.aJ + 2 * ((e.aJ - ec.aJ) / 2) := by omega
    have hlin : e.eval x q j = ec.eval x q j + (e.aC - ec.aC) +
        2 * (((e.aX - ec.aX) / 2) * x + ((e.aQ - ec.aQ) / 2) * (q : ℤ) + ((e.aJ - ec.aJ) / 2) * (j : ℤ)) := by
      unfold Aff3.eval
      conv_lhs => rw [h1, h2, h3]
      ring
    rw [hlin, Int.add_mul_emod_self_left, Int.add_emod, hbit]; omega
  cases v with
  | aff e =>
    unfold specializeOnPar at h; injection h with hr; subst hr; exact hm
  | par e =>
    unfold specializeOnPar at h; dsimp only at h
    by_cases hc : ((e.aX - ec.aX) % 2 == 0 && (e.aQ - ec.aQ) % 2 == 0 && (e.aJ - ec.aJ) % 2 == 0) = true
    · rw [if_pos hc] at h; injection h with hr; subst hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Aff3.eval, Aff3.const, zero_mul, zero_add]
      rw [hm, hmodDiff e hc.1.1 hc.1.2 hc.2]
    · rw [if_neg hc] at h; cases h
  | parOff off e =>
    unfold specializeOnPar at h; dsimp only at h
    by_cases hc : ((e.aX - ec.aX) % 2 == 0 && (e.aQ - ec.aQ) % 2 == 0 && (e.aJ - ec.aJ) % 2 == 0) = true
    · rw [if_pos hc] at h; injection h with hr; subst hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hce : (Aff3.const ((bit + (e.aC - ec.aC)) % 2)).eval x q j = (bit + (e.aC - ec.aC)) % 2 := by
        simp [Aff3.eval, Aff3.const]
      rw [Aff3.eval_add, hce, hm, hmodDiff e hc.1.1 hc.1.2 hc.2]
    · rw [if_neg hc] at h; cases h
  | _ => simp [specializeOnPar] at h

def evalSelpOnPar (ec : Aff3) (va vb : SymVal) : SymVal :=
  match specializeOnPar ec 1 va, specializeOnPar ec 0 vb with
  | some ea, some eb =>
    if ea == eb then .aff ea
    else if ea == eb.add (Aff3.const 1) then simplifyParOff eb ec
    else if eb == ea.add (Aff3.const 1) then simplifyParOff ea (ec.add (Aff3.const 1))
    else .anyInt
  | _, _ => .anyInt

private theorem evalSelpOnPar_sound {ec : Aff3} {va vb : SymVal}
    {x zc za zb : ℤ} {q j tid : Nat}
    (hcM : zc = (ec.eval x q j) % 2)
    (haM : va.Matches x q j tid za) (hbM : vb.Matches x q j tid zb) :
    (evalSelpOnPar ec va vb).Matches x q j tid (if zc = 1 then za else zb) := by
  unfold evalSelpOnPar
  cases ha : specializeOnPar ec 1 va with
  | none => trivial
  | some ea =>
    cases hb : specializeOnPar ec 0 vb with
    | none => trivial
    | some eb =>
      dsimp only
      have hpar : ec.eval x q j % 2 = 0 ∨ ec.eval x q j % 2 = 1 := by omega
      by_cases h1 : (ea == eb) = true
      · rw [if_pos h1]; have heq : ea = eb := beq_iff_eq.mp h1; subst heq
        by_cases hz1 : zc = 1
        · rw [if_pos hz1]; exact specializeOnPar_sound ha (by omega) haM
        · rw [if_neg hz1]; exact specializeOnPar_sound hb (by omega) hbM
      · rw [if_neg h1]
        by_cases h2 : (ea == eb.add (Aff3.const 1)) = true
        · rw [if_pos h2]; have heq : ea = eb.add (Aff3.const 1) := beq_iff_eq.mp h2; subst heq
          apply simplifyParOff_matches
          have h1c : (Aff3.const 1).eval x q j = 1 := by simp [Aff3.eval, Aff3.const]
          by_cases hz1 : zc = 1
          · rw [if_pos hz1, specializeOnPar_sound ha (by omega) haM, Aff3.eval_add, h1c]; omega
          · rw [if_neg hz1, specializeOnPar_sound hb (by omega) hbM]; omega
        · rw [if_neg h2]
          by_cases h3 : (eb == ea.add (Aff3.const 1)) = true
          · rw [if_pos h3]; have heq : eb = ea.add (Aff3.const 1) := beq_iff_eq.mp h3; subst heq
            apply simplifyParOff_matches
            have h1c : (Aff3.const 1).eval x q j = 1 := by simp [Aff3.eval, Aff3.const]
            by_cases hz1 : zc = 1
            · rw [if_pos hz1, specializeOnPar_sound ha (by omega) haM, Aff3.eval_add (a := ec), h1c]; omega
            · rw [if_neg hz1, specializeOnPar_sound hb (by omega) hbM, Aff3.eval_add, Aff3.eval_add (a := ec), h1c]; omega
          · rw [if_neg h3]; trivial

def SymVal.asConst? : SymVal → Option ℤ
  | .aff e => if e.aX == 0 && e.aQ == 0 && e.aJ == 0 then some e.aC else none
  | _ => none

private theorem SymVal.asConst?_matches {v : SymVal} {c : ℤ} (h : v.asConst? = some c)
    {x : ℤ} {q j tid : Nat} {z : ℤ} (hm : v.Matches x q j tid z) : z = c := by
  cases v with
  | aff e =>
    unfold SymVal.asConst? at h; dsimp only at h
    by_cases h0 : (e.aX == 0 && e.aQ == 0 && e.aJ == 0) = true
    · rw [if_pos h0] at h; injection h with hc; subst hc
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      simp only [SymVal.Matches, Aff3.eval, h0.1.1, h0.1.2, h0.2, zero_mul, zero_add] at hm
      exact hm
    · rw [if_neg h0] at h; cases h
  | _ => simp [SymVal.asConst?] at h

def asSigned32 (D : AffDom) : SymVal → Option Aff3
  | .aff e =>
    if e.inBounds D (-2147483648) 2147483647 then some e
    else if e.aX == 0 && e.aQ == 0 && e.aJ == 0 && 2147483648 ≤ e.aC && e.aC < 4294967296 then
      some (Aff3.const (e.aC - 4294967296))
    else none
  | .u32 e => some e
  | _ => none

private theorem toSigned_w32_of_range {z : ℤ} (hlo : -2147483648 ≤ z) (hhi : z < 2147483648) :
    toSigned .w32 z = z := by
  unfold toSigned Width.bits; norm_num only; split_ifs <;> omega

private theorem toSigned_w32_mod {z : ℤ} (hlo : -2147483648 ≤ z) (hhi : z < 2147483648) :
    toSigned .w32 (z % 2 ^ 32) = z := by
  unfold toSigned Width.bits; norm_num only
  by_cases h0 : 0 ≤ z
  · rw [Int.emod_eq_of_lt h0 (by omega)]; split_ifs <;> omega
  · have hm : z % 4294967296 = z + 4294967296 := by
      have := Int.emod_eq_of_lt (a := z + 4294967296) (b := 4294967296) (by omega) (by omega)
      rw [Int.add_emod_right] at this; exact this
    rw [hm]; split_ifs <;> omega

private theorem toSigned_w64_of_range {z : ℤ}
    (hlo : -9223372036854775808 ≤ z) (hhi : z < 9223372036854775808) :
    toSigned .w64 z = z := by
  unfold toSigned Width.bits; norm_num only; split_ifs <;> omega

private theorem asSigned32_sound_both {D : AffDom} {v : SymVal} {e : Aff3}
    (h : asSigned32 D v = some e) {x : ℤ} {q j tid : Nat} {z : ℤ}
    (hD : D.Holds x q j) (hm : v.Matches x q j tid z) :
    toSigned .w32 z = e.eval x q j ∧ toSigned .w32 (z % 2 ^ 32) = e.eval x q j := by
  cases v with
  | aff a =>
    unfold asSigned32 at h; dsimp only at h
    by_cases h1 : a.inBounds D (-2147483648) 2147483647 = true
    · rw [if_pos h1] at h; injection h with he; subst he
      obtain ⟨hlo, hhi⟩ := Aff3.inBounds_sound h1 hD
      rw [hm]; exact ⟨toSigned_w32_of_range hlo (by omega), toSigned_w32_mod hlo (by omega)⟩
    · rw [if_neg h1] at h
      by_cases h2 : (a.aX == 0 && a.aQ == 0 && a.aJ == 0 && 2147483648 ≤ a.aC && a.aC < 4294967296) = true
      · rw [if_pos h2] at h; injection h with he; subst he
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        obtain ⟨⟨⟨⟨hX, hQ⟩, hJ⟩, hlo⟩, hhi⟩ := h2
        simp only [SymVal.Matches, Aff3.eval, hX, hQ, hJ, zero_mul, zero_add] at hm
        rw [hm]; simp only [Aff3.eval, Aff3.const, zero_mul, zero_add]
        have hmod : a.aC % 2 ^ 32 = a.aC := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]
        have hts : toSigned .w32 a.aC = a.aC - 4294967296 := by
          unfold toSigned Width.bits; norm_num only; split_ifs <;> omega
        exact ⟨hts, hts⟩
      · rw [if_neg h2] at h; cases h
  | u32 a =>
    unfold asSigned32 at h; dsimp only at h; injection h with he; subst he
    rw [hm.1, Int.emod_emod_of_dvd _ (dvd_refl _)]
    have hts := toSigned_w32_mod hm.2.1 hm.2.2
    exact ⟨hts, hts⟩
  | _ => simp [asSigned32] at h

private theorem asSigned32_sound {D : AffDom} {v : SymVal} {e : Aff3}
    (h : asSigned32 D v = some e) {x : ℤ} {q j tid : Nat} {z : ℤ}
    (hD : D.Holds x q j) (hm : v.Matches x q j tid z) :
    toSigned .w32 z = e.eval x q j := (asSigned32_sound_both h hD hm).1

def mkResult32 (D : AffDom) (e : Aff3) : Option SymVal :=
  if e.inBounds D 0 2147483647 then some (.aff e)
  else if e.inBounds D (-2147483648) 2147483647 then some (.u32 e)
  else some .anyInt

private theorem mkResult32_matches {D : AffDom} {e : Aff3} {v : SymVal}
    (h : mkResult32 D e = some v) {x : ℤ} {q j tid : Nat} (hD : D.Holds x q j) :
    v.Matches x q j tid ((e.eval x q j) % (2 ^ 32)) := by
  unfold mkResult32 at h
  by_cases h1 : e.inBounds D 0 2147483647 = true
  · rw [if_pos h1] at h; injection h with hv; subst hv
    obtain ⟨hlo, hhi⟩ := Aff3.inBounds_sound h1 hD
    simp only [SymVal.Matches]; rw [Int.emod_eq_of_lt hlo (by omega)]
  · rw [if_neg h1] at h
    by_cases h2 : e.inBounds D (-2147483648) 2147483647 = true
    · rw [if_pos h2] at h; injection h with hv; subst hv
      obtain ⟨hlo, hhi⟩ := Aff3.inBounds_sound h2 hD
      exact ⟨rfl, hlo, by omega⟩
    · rw [if_neg h2] at h; injection h with hv; subst hv; trivial

def mkResult64 (D : AffDom) (e : Aff3) : Option SymVal :=
  if e.inBounds D 0 4611686018427387903 then some (.aff e) else some .anyInt

private theorem mkResult64_matches {D : AffDom} {e : Aff3} {v : SymVal}
    (h : mkResult64 D e = some v) {x : ℤ} {q j tid : Nat} (hD : D.Holds x q j) :
    v.Matches x q j tid ((e.eval x q j) % (2 ^ 64)) := by
  unfold mkResult64 at h
  by_cases h1 : e.inBounds D 0 4611686018427387903 = true
  · rw [if_pos h1] at h; injection h with hv; subst hv
    obtain ⟨hlo, hhi⟩ := Aff3.inBounds_sound h1 hD
    simp only [SymVal.Matches]; rw [Int.emod_eq_of_lt hlo (by omega)]
  · rw [if_neg h1] at h; injection h with hv; subst hv; trivial

def evalCmpAff3 (D : AffDom) (cmp : Cmp) (ea eb : Aff3) : Option ℤ :=
  match cmp with
  | .eq => if ea == eb then some 1 else if ea.ltOn eb D || eb.ltOn ea D then some 0 else none
  | .ne => if ea == eb then some 0 else if ea.ltOn eb D || eb.ltOn ea D then some 1 else none
  | .lt => if ea.ltOn eb D then some 1 else if eb.leOn ea D then some 0 else none
  | .le => if ea.leOn eb D then some 1 else if eb.ltOn ea D then some 0 else none
  | .ge => if eb.leOn ea D then some 1 else if ea.ltOn eb D then some 0 else none
  | .gt => if eb.ltOn ea D then some 1 else if ea.leOn eb D then some 0 else none
  | .num | .nan => none

private theorem evalCmpAff3_sound {D : AffDom} {cmp : Cmp} {ea eb : Aff3} {r : ℤ}
    (h : evalCmpAff3 D cmp ea eb = some r) {x : ℤ} {q j : Nat} (hD : D.Holds x q j) :
    (if cmp.eval (ea.eval x q j) (eb.eval x q j) then (1 : ℤ) else 0) = r := by
  cases cmp with
  | eq =>
    unfold evalCmpAff3 at h; dsimp only at h
    by_cases h1 : (ea == eb) = true
    · rw [if_pos h1] at h; injection h with hr; subst hr
      have heq := beq_iff_eq.mp h1; subst heq; simp [Cmp.eval]
    · rw [if_neg h1] at h
      by_cases h2 : (ea.ltOn eb D || eb.ltOn ea D) = true
      · rw [if_pos h2] at h; injection h with hr; subst hr
        rcases Bool.or_eq_true_iff.mp h2 with hlt | hgt
        · have := Aff3.ltOn_sound hlt hD; simp [Cmp.eval, show ea.eval x q j ≠ eb.eval x q j by omega]
        · have := Aff3.ltOn_sound hgt hD; simp [Cmp.eval, show ea.eval x q j ≠ eb.eval x q j by omega]
      · rw [if_neg h2] at h; cases h
  | ne =>
    unfold evalCmpAff3 at h; dsimp only at h
    by_cases h1 : (ea == eb) = true
    · rw [if_pos h1] at h; injection h with hr; subst hr
      have heq := beq_iff_eq.mp h1; subst heq; simp [Cmp.eval]
    · rw [if_neg h1] at h
      by_cases h2 : (ea.ltOn eb D || eb.ltOn ea D) = true
      · rw [if_pos h2] at h; injection h with hr; subst hr
        rcases Bool.or_eq_true_iff.mp h2 with hlt | hgt
        · have := Aff3.ltOn_sound hlt hD; simp [Cmp.eval, show ea.eval x q j ≠ eb.eval x q j by omega]
        · have := Aff3.ltOn_sound hgt hD; simp [Cmp.eval, show ea.eval x q j ≠ eb.eval x q j by omega]
      · rw [if_neg h2] at h; cases h
  | lt =>
    unfold evalCmpAff3 at h; dsimp only at h
    by_cases h1 : ea.ltOn eb D = true
    · rw [if_pos h1] at h; injection h with hr; subst hr
      have := Aff3.ltOn_sound h1 hD; simp [Cmp.eval, this]
    · rw [if_neg h1] at h
      by_cases h2 : eb.leOn ea D = true
      · rw [if_pos h2] at h; injection h with hr; subst hr
        have := Aff3.leOn_sound h2 hD; simp [Cmp.eval, show ¬(ea.eval x q j < eb.eval x q j) by omega]
      · rw [if_neg h2] at h; cases h
  | le =>
    unfold evalCmpAff3 at h; dsimp only at h
    by_cases h1 : ea.leOn eb D = true
    · rw [if_pos h1] at h; injection h with hr; subst hr
      have := Aff3.leOn_sound h1 hD; simp [Cmp.eval, this]
    · rw [if_neg h1] at h
      by_cases h2 : eb.ltOn ea D = true
      · rw [if_pos h2] at h; injection h with hr; subst hr
        have := Aff3.ltOn_sound h2 hD; simp [Cmp.eval, show ¬(ea.eval x q j ≤ eb.eval x q j) by omega]
      · rw [if_neg h2] at h; cases h
  | ge =>
    unfold evalCmpAff3 at h; dsimp only at h
    by_cases h1 : eb.leOn ea D = true
    · rw [if_pos h1] at h; injection h with hr; subst hr
      have := Aff3.leOn_sound h1 hD; simp [Cmp.eval, this]
    · rw [if_neg h1] at h
      by_cases h2 : ea.ltOn eb D = true
      · rw [if_pos h2] at h; injection h with hr; subst hr
        have := Aff3.ltOn_sound h2 hD; simp [Cmp.eval, show ¬(eb.eval x q j ≤ ea.eval x q j) by omega]
      · rw [if_neg h2] at h; cases h
  | gt =>
    unfold evalCmpAff3 at h; dsimp only at h
    by_cases h1 : eb.ltOn ea D = true
    · rw [if_pos h1] at h; injection h with hr; subst hr
      have := Aff3.ltOn_sound h1 hD; simp [Cmp.eval, this]
    · rw [if_neg h1] at h
      by_cases h2 : ea.leOn eb D = true
      · rw [if_pos h2] at h; injection h with hr; subst hr
        have := Aff3.leOn_sound h2 hD; simp [Cmp.eval, show ¬(eb.eval x q j < ea.eval x q j) by omega]
      · rw [if_neg h2] at h; cases h
  | num => simp [evalCmpAff3] at h
  | nan => simp [evalCmpAff3] at h

def isTotalFn2 : Fn2 → Bool
  | .ibin .add _ | .ibin .sub _ | .ibin .mulLo _ | .ibin .mulHi _
  | .ibin .and _ | .ibin .or _ | .ibin .xor _ | .ibin .min _ | .ibin .max _
  | .shl _ | .shr _ | .setp _ _ | .pbin _ | .zcmp _
  | .zbin .add .int | .zbin .sub .int | .zbin .mul .int | .zbin .ediv .int
  | .zbin .emod .int | .zbin .min .int | .zbin .max .int => true
  | _ => false

def isTotalFn1 : Fn1 → Bool
  | .iun _ _ | .popc _ | .cvt .. | .lo _ | .hi _ | .pnot | .assumed _ => true
  | _ => false

/-- Pure exact symbolic evaluator for binary operators `Fn2` over `SymVal`. -/
def evalSymFn2 (D : AffDom) (f : Fn2) (va vb : SymVal) : Option SymVal :=
  match f with
  | .pbin .and =>
    match va.asConst?, vb.asConst? with
    | some ca, some cb =>
      some (.aff (Aff3.const (if ca == 1 && cb == 1 then 1 else 0)))
    | some ca, none =>
      if ca == 0 then some (.aff (Aff3.const 0))
      else if ca == 1 then match vb with | .par eb => some (simplifyPar eb) | _ => none
      else some (.aff (Aff3.const 0))
    | none, some cb =>
      if cb == 0 then some (.aff (Aff3.const 0))
      else if cb == 1 then match va with | .par ea => some (simplifyPar ea) | _ => none
      else some (.aff (Aff3.const 0))
    | none, none => none
  | .pbin .or =>
    match va.asConst?, vb.asConst? with
    | some ca, some cb =>
      some (.aff (Aff3.const (if ca == 1 || cb == 1 then 1 else 0)))
    | some ca, none =>
      if ca == 1 then some (.aff (Aff3.const 1))
      else match vb with | .par eb => some (simplifyPar eb) | _ => none
    | none, some cb =>
      if cb == 1 then some (.aff (Aff3.const 1))
      else match va with | .par ea => some (simplifyPar ea) | _ => none
    | none, none => none
  | .pbin .xor =>
    match va.asConst?, vb.asConst? with
    | some ca, some cb => some (.aff (Aff3.const (if (ca == 1) != (cb == 1) then 1 else 0)))
    | _, _ => none
  | .zbin .add .int =>
    match va, vb with
    | .aff ea, .aff eb => some (.aff (ea.add eb))
    | .aff ea, .par eb => some (simplifyParOff ea eb)
    | .par ea, .aff eb => some (simplifyParOff eb ea)
    | .aff ea, .parOff ob eb => some (simplifyParOff (ea.add ob) eb)
    | .parOff oa ea, .aff eb => some (simplifyParOff (oa.add eb) ea)
    | .slot ba sa, .aff eb =>
      if eb.aX == 0 && eb.aQ == 0 && eb.aJ ≥ 0 && eb.aC ≥ 0 then
        some (.slot (ba + eb.aC.toNat) (sa + eb.aJ.toNat))
      else none
    | .aff ea, .slot bb sb =>
      if ea.aX == 0 && ea.aQ == 0 && ea.aJ ≥ 0 && ea.aC ≥ 0 then
        some (.slot (bb + ea.aC.toNat) (sb + ea.aJ.toNat))
      else none
    | _, _ => none
  | .zbin .sub .int =>
    match va, vb with
    | .aff ea, .aff eb => some (.aff (ea.sub eb))
    | .par ea, .aff eb => some (simplifyParOff eb.neg ea)
    | .parOff oa ea, .aff eb => some (simplifyParOff (oa.sub eb) ea)
    | _, _ => none
  | .zbin .mul .int =>
    match va.asConst?, vb with
    | some ca, .aff eb => some (.aff (eb.mulC ca))
    | _, _ =>
      match vb.asConst?, va with
      | some cb, .aff ea => some (.aff (ea.mulC cb))
      | _, _ => none
  | .zbin .ediv .int =>
    match va, vb.asConst? with
    | .aff ea, some d =>
      if d > 0 && ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0 then
        some (.aff ⟨ea.aX / d, ea.aQ / d, ea.aJ / d, ea.aC / d⟩)
      else none
    | _, _ => none
  | .zbin .emod .int =>
    match va, vb.asConst? with
    | .aff ea, some d =>
      if d > 0 && ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0 then
        some (.aff (Aff3.const (ea.aC % d)))
      else if d == 2 then some (simplifyPar ea)
      else none
    | .par ea, some d => if d == 2 then some (simplifyPar ea) else none
    | .parOff oa ea, some d => if d == 2 then some (simplifyPar (oa.add ea)) else none
    | _, _ => none
  | .ibin .add { basic := .s, width := .w32 } =>
    match asSigned32 D va, asSigned32 D vb with
    | some ea, some eb => mkResult32 D (ea.add eb)
    | _, _ => none
  | .ibin .add { basic := .u, width := .w32 } =>
    match va, vb with
    | .aff ea, .aff eb =>
      if ea.inBounds D 0 2147483647 && eb.inBounds D 0 2147483647 then
        mkResult32 D (ea.add eb)
      else none
    | _, _ => none
  | .ibin .mulLo { basic := .s, width := .w32 } =>
    match asSigned32 D va, vb.asConst? with
    | some ea, some cb =>
      if -2147483648 ≤ cb && cb < 2147483648 then mkResult32 D (ea.mulC cb) else none
    | _, _ =>
      match va.asConst?, asSigned32 D vb with
      | some ca, some eb =>
        if -2147483648 ≤ ca && ca < 2147483648 then mkResult32 D (eb.mulC ca) else none
      | _, _ => none
  | .ibin .mulLo { basic := .u, width := .w32 } =>
    match va, vb.asConst? with
    | .aff ea, some cb =>
      if ea.inBounds D 0 2147483647 && 0 ≤ cb && cb < 2147483648 then
        mkResult32 D (ea.mulC cb)
      else none
    | _, _ =>
      match va.asConst?, vb with
      | some ca, .aff eb =>
        if eb.inBounds D 0 2147483647 && 0 ≤ ca && ca < 2147483648 then
          mkResult32 D (eb.mulC ca)
        else none
      | _, _ => none
  | .ibin .sub { basic := .s, width := .w32 } =>
    match asSigned32 D va, asSigned32 D vb with
    | some ea, some eb => mkResult32 D (ea.sub eb)
    | _, _ => none
  | .ibin .max { basic := .s, width := .w32 } =>
    match asSigned32 D va, asSigned32 D vb with
    | some ea, some eb =>
      if ea.leOn eb D then mkResult32 D eb
      else if eb.leOn ea D then mkResult32 D ea
      else none
    | _, _ => none
  | .ibin .add { basic := .s, width := .w64 } =>
    match va, vb with
    | .aff ea, .aff eb =>
      if ea.inBounds D (-4611686018427387904) 4611686018427387903 &&
         eb.inBounds D (-4611686018427387904) 4611686018427387903 then
        mkResult64 D (ea.add eb)
      else none
    | _, _ => none
  | .ibin .sub { basic := .s, width := .w64 } =>
    match va, vb with
    | .aff ea, .aff eb =>
      if ea.inBounds D (-4611686018427387904) 4611686018427387903 &&
         eb.inBounds D (-4611686018427387904) 4611686018427387903 then
        mkResult64 D (ea.sub eb)
      else none
    | _, _ => none
  | .ibin .sub { basic := .b, width := .w64 } =>
    match va, vb with
    | .aff ea, .aff eb =>
      if ea.inBounds D 0 4611686018427387903 &&
         eb.inBounds D 0 4611686018427387903 &&
         eb.leOn ea D then
        mkResult64 D (ea.sub eb)
      else none
    | _, _ => none
  | .ibin .max { basic := .s, width := .w64 } =>
    match va, vb with
    | .aff ea, .aff eb =>
      if ea.inBounds D (-4611686018427387904) 4611686018427387903 &&
         eb.inBounds D (-4611686018427387904) 4611686018427387903 then
        if ea.leOn eb D then mkResult64 D eb
        else if eb.leOn ea D then mkResult64 D ea
        else none
      else none
    | _, _ => none
  | .ibin .div { basic := .s, width := .w64 } =>
    match vb.asConst? with
    | some d =>
      if 0 < d && d < 2147483648 then
        match va with
        | .aff ea =>
          if ea.inBounds D 0 4611686018427387903 &&
             ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0 then
            mkResult64 D ⟨ea.aX / d, ea.aQ / d, ea.aJ / d, ea.aC / d⟩
          else some .anyInt
        | _ => some .anyInt
      else none
    | none => none
  | .ibin .rem { basic := .s, width := .w64 } =>
    match vb.asConst? with
    | some d => if 0 < d && d < 2147483648 then some .anyInt else none
    | none => none
  | .ibin .div { basic := .u, width := .w32 } =>
    match vb.asConst? with
    | some d =>
      if 0 < d && d < 2147483648 then
        match va with
        | .aff ea =>
          if ea.inBounds D 0 2147483647 &&
             ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0 then
            mkResult32 D ⟨ea.aX / d, ea.aQ / d, ea.aJ / d, ea.aC / d⟩
          else some .anyInt
        | .mod4 ea =>
          if d == 2 && ea.aX % 2 == 0 && ea.aQ % 2 == 0 && ea.aJ % 2 == 0 then
            some (simplifyPar ⟨ea.aX / 2, ea.aQ / 2, ea.aJ / 2, ea.aC / 2⟩)
          else some .anyInt
        | _ => some .anyInt
      else none
    | none => none
  | .ibin .rem { basic := .u, width := .w32 } =>
    match vb.asConst? with
    | some d =>
      if 0 < d && d < 2147483648 then
        match va with
        | .aff ea =>
          if ea.inBounds D 0 2147483647 then
            if ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0 then
              some (.aff (Aff3.const (ea.aC % d)))
            else if d == 2 then some (simplifyPar ea)
            else if d == 4 then some (.mod4 ea)
            else some .anyInt
          else some .anyInt
        | .mod4 ea => if d == 4 then some (.mod4 ea) else some .anyInt
        | .par ea => if d == 2 then some (simplifyPar ea) else some .anyInt
        | _ => some .anyInt
      else none
    | none => none
  | .ibin .and { basic := .b, width := .w32 } =>
    match va, vb.asConst? with
    | .aff ea, some d =>
      if d == 1 && ea.inBounds D 0 2147483647 then some (simplifyPar ea)
      else match (SymVal.aff ea).asConst? with
      | some ca =>
        if 0 ≤ ca && ca < 4294967296 && 0 ≤ d && d < 4294967296 then
          some (.aff (Aff3.const (Int.ofNat (ca.toNat &&& d.toNat))))
        else none
      | none =>
        if 0 ≤ d && d < 65536 && ea.inBounds D 0 2147483647 then
          let k := Nat.log2 d.toNat + 1
          let m : ℤ := (2 : ℤ) ^ k
          if ea.aX % m == 0 && ea.aQ % m == 0 && ea.aJ % m == 0 then
            some (.aff (Aff3.const (Int.ofNat ((ea.aC % m).toNat &&& d.toNat))))
          else none
        else none
    | .u32 ea, some d => if d == 1 then some (simplifyPar ea) else none
    | .par ea, some d => if d == 1 then some (simplifyPar ea) else none
    | _, _ => none
  | .ibin .xor { basic := .b, width := .w32 } =>
    match va, vb.asConst? with
    | .aff ea, some cb =>
      match (SymVal.aff ea).asConst? with
      | some ca =>
        if 0 ≤ ca && ca < 2 && 0 ≤ cb && cb < 2 then
          some (.aff (Aff3.const (if ca == cb then 0 else 1)))
        else none
      | none => none
    | .par ea, some cb =>
      if cb == 1 then some (simplifyPar (ea.add (Aff3.const 1)))
      else if cb == 0 then some (simplifyPar ea)
      else none
    | _, _ => none
  | .shl { basic := .b, width := .w32 } =>
    match va.asConst?, vb.asConst? with
    | some ca, some cs =>
      if 0 ≤ ca && ca < 4294967296 && 0 ≤ cs && cs ≤ 16 then
        some (.aff (Aff3.const ((ca * (2 ^ cs.toNat : ℤ)) % (2 ^ 32))))
      else none
    | _, some cs =>
      match va with
      | .aff ea =>
        if 0 ≤ cs && cs ≤ 16 then
          let s : ℤ := (2 : ℤ) ^ cs.toNat
          if ea.inBounds D 0 (2147483647 / s) then
            mkResult32 D (ea.mulC s)
          else none
        else none
      | _ => none
    | _, _ => none
  | .shr { basic := .u, width := .w32 } =>
    match va, vb.asConst? with
    | .aff ea, some cs =>
      if 0 ≤ cs && cs < 32 && ea.inBounds D 0 2147483647 then
        let d : ℤ := (2 : ℤ) ^ cs.toNat
        if ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0 then
          mkResult32 D ⟨ea.aX / d, ea.aQ / d, ea.aJ / d, ea.aC / d⟩
        else none
      else none
    | _, _ => none
  | .setp cmp { basic := .s, width := .w32 } =>
    match asSigned32 D va, asSigned32 D vb with
    | some ea, some eb => (evalCmpAff3 D cmp ea eb).map fun r => .aff (Aff3.const r)
    | _, _ => none
  | .setp cmp { basic := .s, width := .w64 } =>
    match va, vb with
    | .aff ea, .aff eb =>
      if ea.inBounds D (-4611686018427387904) 4611686018427387903 &&
         eb.inBounds D (-4611686018427387904) 4611686018427387903 then
        (evalCmpAff3 D cmp ea eb).map fun r => .aff (Aff3.const r)
      else none
    | .par ea, .aff eb =>
      match cmp, (SymVal.aff eb).asConst? with
      | .eq, some 1 => some (simplifyPar ea)
      | .eq, some 0 => some (simplifyPar (ea.add (Aff3.const 1)))
      | _, _ => none
    | _, _ => none
  | .setp .eq { basic := .b, width := .w64 } | .setp .eq { basic := .b, width := .w32 } =>
    match va, vb.asConst? with
    | .par ea, some cb =>
      if cb == 1 then some (simplifyPar ea)
      else if cb == 0 then some (simplifyPar (ea.add (Aff3.const 1)))
      else none
    | .aff ea, some cb =>
      (evalCmpAff3 D .eq ea (Aff3.const cb)).map fun r => .aff (Aff3.const r)
    | _, _ => none
  | .zcmp cmp =>
    match va, vb with
    | .aff ea, .aff eb => (evalCmpAff3 D cmp ea eb).map fun r => .aff (Aff3.const r)
    | _, _ => none
  | _ => none

/-- Evaluate a `SymTerm` into `SymVal` over domain `D` with optional `iterBind? : Option Aff3`
(`none` at top level, `some ⟨0, 0, P, d⟩` in unrolled loop body, `some ⟨0, P*tQ, 0, P*tC + d⟩`
in post-loop tail iterations). -/
def evalSymVal (D : AffDom) (tmapVals : List (Nat × ℤ)) (iterBind? : Option Aff3)
    (atoms : List (SymTerm × SymVal)) : Nat → SymTerm → Option SymVal
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .const z => some (.aff (Aff3.const z))
    | .var .tid => some (.slot 0 0)
    | .var (.iter 0) => iterBind?.map SymVal.aff
    | .var (.tmapBytes mo) => (tmapVals.lookup mo).map fun z => .aff (Aff3.const z)
    | .var _ | .unknown => (atoms.find? (fun p => symTermEq p.1 t)).map (·.2)
    | .app1 f a =>
      match atoms.find? (fun p => symTermEq p.1 t) with
      | some (_, v) => some v
      | none =>
        match evalSymVal D tmapVals iterBind? atoms fuel a with
        | none => none
        | some va =>
          let exact? : Option SymVal :=
            match f with
            | .pnot =>
              match va.asConst? with
              | some c => some (.aff (Aff3.const (1 - c)))
              | none =>
                match va with
                | .par e => some (simplifyPar (e.add (Aff3.const 1)))
                | _ => none
            | .iun .not { basic := .b, width := .w32 } =>
              match va with
              | .aff e =>
                if e.inBounds D (-2147483648) 2147483647 then mkResult32 D (e.neg.sub (Aff3.const 1))
                else none
              | _ => none
            | .cvt true .w32 false .w64 .w64 =>
              match asSigned32 D va with
              | some e => if e.inBounds D 0 2147483647 then some (.aff e) else none
              | none => none
            | _ => none
          match exact? with
          | some r => some r
          | none => if isTotalFn1 f then some .anyInt else none
    | .app2 f a b =>
      match atoms.find? (fun p => symTermEq p.1 t) with
      | some (_, v) => some v
      | none =>
        let emodAddPar? : Option SymVal :=
          match f, a, b with
          | .zbin .emod .int, .app2 (.zbin .add .int) a1 a2, .const 2 =>
            match evalSymVal D tmapVals iterBind? atoms fuel a1, evalSymVal D tmapVals iterBind? atoms fuel a2 with
            | some (.aff e1), some (.par e2) => some (simplifyPar (e1.add e2))
            | some (.par e1), some (.aff e2) => some (simplifyPar (e1.add e2))
            | some (.par e1), some (.par e2) => some (simplifyPar (e1.add e2))
            | some (.parOff o1 e1), some (.par e2) => some (simplifyPar ((o1.add e1).add e2))
            | some (.par e1), some (.parOff o2 e2) => some (simplifyPar (e1.add (o2.add e2)))
            | some (.parOff o1 e1), some (.aff e2) => some (simplifyPar ((o1.add e1).add e2))
            | some (.aff e1), some (.parOff o2 e2) => some (simplifyPar (e1.add (o2.add e2)))
            | some (.parOff o1 e1), some (.parOff o2 e2) => some (simplifyPar ((o1.add e1).add (o2.add e2)))
            | _, _ => none
          | _, _, _ => none
        match emodAddPar? with
        | some r => some r
        | none =>
          match evalSymVal D tmapVals iterBind? atoms fuel a, evalSymVal D tmapVals iterBind? atoms fuel b with
          | some va, some vb =>
            match evalSymFn2 D f va vb with
            | some r => some r
            | none => if isTotalFn2 f then some .anyInt else none
          | _, _ => none
    | .app3 .selp c a b =>
      match atoms.find? (fun p => symTermEq p.1 t) with
      | some (_, v) => some v
      | none =>
        match evalSymVal D tmapVals iterBind? atoms fuel c with
        | none => none
        | some vc =>
          match vc.asConst? with
          | some 1 => evalSymVal D tmapVals iterBind? atoms fuel a
          | some _ => evalSymVal D tmapVals iterBind? atoms fuel b
          | none =>
            match evalSymVal D tmapVals iterBind? atoms fuel a, evalSymVal D tmapVals iterBind? atoms fuel b with
            | some va, some vb =>
              match vc with
              | .par ec => some (evalSelpOnPar ec va vb)
              | _ => some .anyInt
            | _, _ => none
    | .app3 _ _ _ _ => (atoms.find? (fun p => symTermEq p.1 t)).map (·.2)

/-- Soundness predicate for an atom table `(t, v)` in environment `(env, M₀)` at `(x, q, j, tid)`. -/
def AtomsSound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : ℤ) (q j tid : Nat)
    (atoms : List (SymTerm × SymVal)) : Prop :=
  ∀ p ∈ atoms, ∃ z, evalInt env M₀ p.1 = some z ∧ p.2.Matches x q j tid z

private theorem evalInt_app1_pure {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {f : Fn1} {a : SymTerm} {za zr : ℤ}
    (ha : evalInt env M₀ a = some za) (hf : f.eval za = some zr)
    (hspec : f.evalVal M₀ (.int za) = (f.eval za).map .int) :
    evalInt env M₀ (.app1 f a) = some zr := by
  unfold evalInt at ha ⊢
  cases hva : a.evalVal env M₀ with
  | none => rw [hva] at ha; cases ha
  | some v =>
    cases v with
    | int z =>
      rw [hva] at ha; injection ha with hz; subst hz
      simp [SymTerm.evalVal, hva, hspec, hf]
    | _ => rw [hva] at ha; cases ha

private theorem evalInt_app2_pure {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {f : Fn2} {a b : SymTerm} {za zb zr : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hf : f.evalVal env M₀ (.int za) (.int zb) = some (.int zr)) :
    evalInt env M₀ (.app2 f a b) = some zr := by
  unfold evalInt at ha hb ⊢
  cases hva : a.evalVal env M₀ with
  | none => rw [hva] at ha; cases ha
  | some va =>
    cases va with
    | int za' =>
      rw [hva] at ha; injection ha with hz; subst hz
      cases hvb : b.evalVal env M₀ with
      | none => rw [hvb] at hb; cases hb
      | some vb =>
        cases vb with
        | int zb' =>
          rw [hvb] at hb; injection hb with hz; subst hz
          simp [SymTerm.evalVal, hva, hvb, hf]
        | _ => rw [hvb] at hb; cases hb
    | _ => rw [hva] at ha; cases ha

private theorem evalInt_selp {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c a b : SymTerm} {zc : ℤ}
    (hc : evalInt env M₀ c = some zc) :
    evalInt env M₀ (.app3 .selp c a b) = if zc = 1 then evalInt env M₀ a else evalInt env M₀ b := by
  unfold evalInt at hc ⊢
  cases hvc : c.evalVal env M₀ with
  | none => rw [hvc] at hc; cases hc
  | some vc =>
    cases vc with
    | int zc' =>
      rw [hvc] at hc; injection hc with hz; subst hz
      simp only [SymTerm.evalVal, hvc]
      by_cases h1 : zc' = 1
      · subst h1; simp
      · simp [h1]
    | _ => rw [hvc] at hc; cases hc

private theorem isTotalFn1_eval {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {f : Fn1} (ht : isTotalFn1 f = true) (M₀ : Mem 𝕜) (x : ℤ) :
    ∃ r, f.evalVal M₀ (.int x) = some (.int r) := by
  cases f <;> simp [isTotalFn1] at ht <;> exact ⟨_, rfl⟩

private theorem isTotalFn2_eval {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {f : Fn2} (ht : isTotalFn2 f = true) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x y : ℤ) :
    ∃ r, f.evalVal env M₀ (.int x) (.int y) = some (.int r) := by
  cases f with
  | ibin op ty =>
    cases op <;> simp [isTotalFn2] at ht <;> simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval]
  | shl _ | shr _ | setp _ _ | pbin _ | zcmp _ =>
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval]
  | zbin op t =>
    cases op <;> cases t <;> simp [isTotalFn2] at ht <;> simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds]
  | _ => simp [isTotalFn2] at ht

private theorem ibin_and_one_eq_mod2 (z : ℤ) (h0 : 0 ≤ z) (hhi : z < 2147483648) :
    (IBin.and.eval { basic := .b, width := .w32 } (({ basic := .b, width := .w32 } : ITy).read z)
      (({ basic := .b, width := .w32 } : ITy).read 1)).map (· % 2 ^ Width.w32.bits) = some (z % 2) := by
  have hrz : ({ basic := .b, width := .w32 } : ITy).read z = z := by simp [ITy.read]
  have hr1 : ({ basic := .b, width := .w32 } : ITy).read 1 = 1 := by simp [ITy.read]
  rw [hrz, hr1]
  simp only [IBin.eval, bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  have hzMod : z % (2 ^ 32 : ℤ) = z := Int.emod_eq_of_lt h0 (by omega)
  have h1Mod : (1 : ℤ) % (2 ^ 32 : ℤ) = 1 := rfl
  rw [hzMod, h1Mod]
  have hbit : (z.toNat &&& (1 : ℤ).toNat) = z.toNat % 2 := by
    have : (1 : ℤ).toNat = 2 ^ 1 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rw [hbit]; omega

private theorem ibin_and_one_eq_mod2_u32 (z : ℤ) (h0 : 0 ≤ z) (hhi : z < 4294967296) :
    (IBin.and.eval { basic := .b, width := .w32 } (({ basic := .b, width := .w32 } : ITy).read z)
      (({ basic := .b, width := .w32 } : ITy).read 1)).map (· % 2 ^ Width.w32.bits) = some (z % 2) := by
  have hrz : ({ basic := .b, width := .w32 } : ITy).read z = z := by simp [ITy.read]
  have hr1 : ({ basic := .b, width := .w32 } : ITy).read 1 = 1 := by simp [ITy.read]
  rw [hrz, hr1]
  simp only [IBin.eval, bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  have hzMod : z % (2 ^ 32 : ℤ) = z := Int.emod_eq_of_lt h0 (by omega)
  have h1Mod : (1 : ℤ) % (2 ^ 32 : ℤ) = 1 := rfl
  rw [hzMod, h1Mod]
  have hbit : (z.toNat &&& (1 : ℤ).toNat) = z.toNat % 2 := by
    have : (1 : ℤ).toNat = 2 ^ 1 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rw [hbit]; omega

private theorem ibin_and_u32_eq (a b : ℤ) (ha : 0 ≤ a ∧ a < 4294967296) (hb : 0 ≤ b ∧ b < 4294967296) :
    (IBin.and.eval { basic := .b, width := .w32 } (({ basic := .b, width := .w32 } : ITy).read a)
      (({ basic := .b, width := .w32 } : ITy).read b)).map (· % 2 ^ Width.w32.bits) =
      some (Int.ofNat (a.toNat &&& b.toNat)) := by
  have hra : ({ basic := .b, width := .w32 } : ITy).read a = a := by simp [ITy.read]
  have hrb : ({ basic := .b, width := .w32 } : ITy).read b = b := by simp [ITy.read]
  rw [hra, hrb]
  simp only [IBin.eval, bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  have haMod : a % (2 ^ 32 : ℤ) = a := Int.emod_eq_of_lt ha.1 (by omega)
  have hbMod : b % (2 ^ 32 : ℤ) = b := Int.emod_eq_of_lt hb.1 (by omega)
  rw [haMod, hbMod]
  have hlt : (a.toNat &&& b.toNat) < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem nat_and_mod_two_pow (z d k : Nat) (hd : d < 2 ^ k) :
    z &&& d = (z % 2 ^ k) &&& d := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi]
  · have hdb : d.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hdb]

private theorem ibin_xor_bit (a b : ℤ) (ha : 0 ≤ a ∧ a < 2) (hb : 0 ≤ b ∧ b < 2) :
    (IBin.xor.eval { basic := .b, width := .w32 } (({ basic := .b, width := .w32 } : ITy).read a)
      (({ basic := .b, width := .w32 } : ITy).read b)).map (· % 2 ^ Width.w32.bits) =
      some (if a == b then 0 else 1) := by
  have ha2 : a = 0 ∨ a = 1 := by omega
  have hb2 : b = 0 ∨ b = 1 := by omega
  rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> decide

private theorem evalInt_ediv_exact {d : ℤ} (hd : d > 0) (e : Aff3) (x : ℤ) (q j : Nat)
    (hX : e.aX % d = 0) (hQ : e.aQ % d = 0) (hJ : e.aJ % d = 0) :
    e.eval x q j / d = (⟨e.aX / d, e.aQ / d, e.aJ / d, e.aC / d⟩ : Aff3).eval x q j := by
  have h1 : e.aX = d * (e.aX / d) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hX)).symm
  have h2 : e.aQ = d * (e.aQ / d) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hQ)).symm
  have h3 : e.aJ = d * (e.aJ / d) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hJ)).symm
  have hlin : e.eval x q j = e.aC + d * ((e.aX / d) * x + (e.aQ / d) * (q : ℤ) + (e.aJ / d) * (j : ℤ)) := by
    unfold Aff3.eval
    conv_lhs => rw [h1, h2, h3]
    ring
  rw [hlin, Int.add_mul_ediv_left _ _ (by omega)]; unfold Aff3.eval; ring

private theorem evalInt_emod_exact {d : ℤ} (hd : d > 0) (e : Aff3) (x : ℤ) (q j : Nat)
    (hX : e.aX % d = 0) (hQ : e.aQ % d = 0) (hJ : e.aJ % d = 0) :
    e.eval x q j % d = e.aC % d := by
  have h1 : e.aX = d * (e.aX / d) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hX)).symm
  have h2 : e.aQ = d * (e.aQ / d) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hQ)).symm
  have h3 : e.aJ = d * (e.aJ / d) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hJ)).symm
  have hlin : e.eval x q j = e.aC + d * ((e.aX / d) * x + (e.aQ / d) * (q : ℤ) + (e.aJ / d) * (j : ℤ)) := by
    unfold Aff3.eval
    conv_lhs => rw [h1, h2, h3]
    ring
  rw [hlin, Int.add_mul_emod_self_left]

private theorem list_mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (k', v') :: rest, k, v, h => by
    unfold List.lookup at h
    by_cases hk : (k == k') = true
    · rw [hk] at h; injection h with hv; subst hv
      have hkEq : k = k' := beq_iff_eq.mp hk; subst hkEq
      exact List.mem_cons_self
    · have hkf : (k == k') = false := by cases hc : (k == k') <;> simp_all
      rw [hkf] at h
      exact List.mem_cons_of_mem _ (list_mem_of_lookup_eq_some h)

private theorem evalInt_mod4_div2 (e : Aff3) (x : ℤ) (q j : Nat) (hnn : 0 ≤ e.eval x q j)
    (hX : e.aX % 2 = 0) (hQ : e.aQ % 2 = 0) (hJ : e.aJ % 2 = 0) :
    ((e.eval x q j) % 4) / 2 = ((⟨e.aX / 2, e.aQ / 2, e.aJ / 2, e.aC / 2⟩ : Aff3).eval x q j) % 2 := by
  have hdiv := evalInt_ediv_exact (d := 2) (by omega) e x q j hX hQ hJ
  rw [← hdiv]; omega

set_option maxHeartbeats 1600000 in
private theorem evalSymFn2_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {D : AffDom} {f : Fn2} {va vb v : SymVal}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x za zb : ℤ} {q j tid : Nat}
    (hD : D.Holds x q j)
    (haM : va.Matches x q j tid za)
    (hbM : vb.Matches x q j tid zb)
    (h : evalSymFn2 D f va vb = some v) :
    ∃ zr, f.evalVal env M₀ (.int za) (.int zb) = some (.int zr) ∧ v.Matches x q j tid zr := by
  cases f with
  | pbin op =>
    cases op with
    | and =>
      simp only [evalSymFn2] at h
      have hev : Fn2.evalVal env M₀ (.pbin .and) (.int za) (.int zb) =
          some (.int (if (za == 1) && (zb == 1) then 1 else 0)) := by simp [Fn2.evalVal, Fn2.isData, Fn2.eval]
      cases hca : va.asConst? with
      | some ca =>
        have hza := SymVal.asConst?_matches hca haM
        cases hcb : vb.asConst? with
        | some cb =>
          have hzb := SymVal.asConst?_matches hcb hbM
          rw [hca, hcb] at h; dsimp only at h; injection h with hv; subst hv
          exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hza, hzb]⟩
        | none =>
          rw [hca, hcb] at h; dsimp only at h
          by_cases h0 : (ca == 0) = true
          · rw [if_pos h0] at h; injection h with hv; subst hv
            have hca0 : ca = 0 := beq_iff_eq.mp h0
            exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hza, hca0]⟩
          · rw [if_neg h0] at h
            by_cases h1 : (ca == 1) = true
            · rw [if_pos h1] at h
              have hca1 : ca = 1 := beq_iff_eq.mp h1
              cases vb with
              | par eb =>
                dsimp only at h; injection h with hv; subst hv
                refine ⟨_, hev, simplifyPar_matches ?_⟩
                simp only [SymVal.Matches] at hbM; rw [hza, hca1, hbM]
                have : eb.eval x q j % 2 = 0 ∨ eb.eval x q j % 2 = 1 := by omega
                rcases this with h' | h' <;> simp [h']
              | _ => simp at h
            · rw [if_neg h1] at h; injection h with hv; subst hv
              have hne : ca ≠ 1 := fun hc => h1 (by simp [hc])
              exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hza, hne]⟩
      | none =>
        cases hcb : vb.asConst? with
        | none => rw [hca, hcb] at h; cases h
        | some cb =>
          have hzb := SymVal.asConst?_matches hcb hbM
          rw [hca, hcb] at h; dsimp only at h
          by_cases h0 : (cb == 0) = true
          · rw [if_pos h0] at h; injection h with hv; subst hv
            have hcb0 : cb = 0 := beq_iff_eq.mp h0
            exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hzb, hcb0]⟩
          · rw [if_neg h0] at h
            by_cases h1 : (cb == 1) = true
            · rw [if_pos h1] at h
              have hcb1 : cb = 1 := beq_iff_eq.mp h1
              cases va with
              | par ea =>
                dsimp only at h; injection h with hv; subst hv
                refine ⟨_, hev, simplifyPar_matches ?_⟩
                simp only [SymVal.Matches] at haM; rw [hzb, hcb1, haM]
                have : ea.eval x q j % 2 = 0 ∨ ea.eval x q j % 2 = 1 := by omega
                rcases this with h' | h' <;> simp [h']
              | _ => simp at h
            · rw [if_neg h1] at h; injection h with hv; subst hv
              have hne : cb ≠ 1 := fun hc => h1 (by simp [hc])
              exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hzb, hne]⟩
    | or =>
      simp only [evalSymFn2] at h
      have hev : Fn2.evalVal env M₀ (.pbin .or) (.int za) (.int zb) =
          some (.int (if (za == 1) || (zb == 1) then 1 else 0)) := by simp [Fn2.evalVal, Fn2.isData, Fn2.eval]
      cases hca : va.asConst? with
      | some ca =>
        have hza := SymVal.asConst?_matches hca haM
        cases hcb : vb.asConst? with
        | some cb =>
          have hzb := SymVal.asConst?_matches hcb hbM
          rw [hca, hcb] at h; dsimp only at h; injection h with hv; subst hv
          exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hza, hzb]⟩
        | none =>
          rw [hca, hcb] at h; dsimp only at h
          by_cases h1 : (ca == 1) = true
          · rw [if_pos h1] at h; injection h with hv; subst hv
            have hca1 : ca = 1 := beq_iff_eq.mp h1
            exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hza, hca1]⟩
          · rw [if_neg h1] at h
            have hne : ca ≠ 1 := fun hc => h1 (by simp [hc])
            cases vb with
            | par eb =>
              dsimp only at h; injection h with hv; subst hv
              refine ⟨_, hev, simplifyPar_matches ?_⟩
              simp only [SymVal.Matches] at hbM; rw [hza, hbM]
              have : eb.eval x q j % 2 = 0 ∨ eb.eval x q j % 2 = 1 := by omega
              rcases this with h' | h' <;> simp [h', hne]
            | _ => simp at h
      | none =>
        cases hcb : vb.asConst? with
        | none => rw [hca, hcb] at h; cases h
        | some cb =>
          have hzb := SymVal.asConst?_matches hcb hbM
          rw [hca, hcb] at h; dsimp only at h
          by_cases h1 : (cb == 1) = true
          · rw [if_pos h1] at h; injection h with hv; subst hv
            have hcb1 : cb = 1 := beq_iff_eq.mp h1
            exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hzb, hcb1]⟩
          · rw [if_neg h1] at h
            have hne : cb ≠ 1 := fun hc => h1 (by simp [hc])
            cases va with
            | par ea =>
              dsimp only at h; injection h with hv; subst hv
              refine ⟨_, hev, simplifyPar_matches ?_⟩
              simp only [SymVal.Matches] at haM; rw [hzb, haM]
              have : ea.eval x q j % 2 = 0 ∨ ea.eval x q j % 2 = 1 := by omega
              rcases this with h' | h' <;> simp [h', hne]
            | _ => simp at h
    | xor =>
      simp only [evalSymFn2] at h
      have hev : Fn2.evalVal env M₀ (.pbin .xor) (.int za) (.int zb) =
          some (.int (if (za == 1) != (zb == 1) then 1 else 0)) := by simp [Fn2.evalVal, Fn2.isData, Fn2.eval]
      cases hca : va.asConst? with
      | none => rw [hca] at h; cases h
      | some ca =>
        cases hcb : vb.asConst? with
        | none => rw [hca, hcb] at h; cases h
        | some cb =>
          rw [hca, hcb] at h; dsimp only at h; injection h with hv; subst hv
          have hza := SymVal.asConst?_matches hca haM
          have hzb := SymVal.asConst?_matches hcb hbM
          exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hza, hzb]⟩
  | zbin op t =>
    cases t with
    | nat => cases op <;> simp [evalSymFn2] at h
    | int =>
    cases op with
    | add =>
      simp only [evalSymFn2] at h
      have hev : Fn2.evalVal env M₀ (.zbin .add .int) (.int za) (.int zb) = some (.int (za + zb)) := by
        simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds]
      cases va <;> cases vb <;> (try (dsimp only at h; cases h; done))
      · dsimp only at h; injection h with hv; subst hv
        exact ⟨_, hev, by simp only [SymVal.Matches] at haM hbM ⊢; rw [Aff3.eval_add, haM, hbM]⟩
      · rename_i ea eb
        dsimp only at h; injection h with hv; subst hv
        exact ⟨_, hev, simplifyParOff_matches (by simp only [SymVal.Matches] at haM hbM; omega)⟩
      · rename_i ea ob eb
        dsimp only at h; injection h with hv; subst hv
        exact ⟨_, hev, simplifyParOff_matches (by simp only [SymVal.Matches] at haM hbM; rw [Aff3.eval_add]; omega)⟩
      · rename_i ea bb sb
        dsimp only at h
        by_cases hc : (ea.aX == 0 && ea.aQ == 0 && ea.aJ ≥ 0 && ea.aC ≥ 0) = true
        · rw [if_pos hc] at h; injection h with hv; subst hv
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨hX, hQ⟩, hJ⟩, hC⟩ := hc
          refine ⟨za + zb, hev, ?_⟩
          simp only [SymVal.Matches, Aff3.eval, hX, hQ, zero_mul, zero_add] at haM hbM ⊢
          rw [haM, hbM]; simp only [Nat.cast_add, Int.toNat_of_nonneg hC, Int.toNat_of_nonneg hJ]; ring
        · rw [if_neg hc] at h; cases h
      · rename_i ea eb
        dsimp only at h; injection h with hv; subst hv
        exact ⟨_, hev, simplifyParOff_matches (by simp only [SymVal.Matches] at haM hbM; omega)⟩
      · rename_i oa ea eb
        dsimp only at h; injection h with hv; subst hv
        exact ⟨_, hev, simplifyParOff_matches (by simp only [SymVal.Matches] at haM hbM; rw [Aff3.eval_add]; omega)⟩
      · rename_i ba sa eb
        dsimp only at h
        by_cases hc : (eb.aX == 0 && eb.aQ == 0 && eb.aJ ≥ 0 && eb.aC ≥ 0) = true
        · rw [if_pos hc] at h; injection h with hv; subst hv
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨hX, hQ⟩, hJ⟩, hC⟩ := hc
          refine ⟨za + zb, hev, ?_⟩
          simp only [SymVal.Matches, Aff3.eval, hX, hQ, zero_mul, zero_add] at haM hbM ⊢
          rw [haM, hbM]; simp only [Nat.cast_add, Int.toNat_of_nonneg hC, Int.toNat_of_nonneg hJ]; ring
        · rw [if_neg hc] at h; cases h
    | sub =>
      simp only [evalSymFn2] at h
      have hev : Fn2.evalVal env M₀ (.zbin .sub .int) (.int za) (.int zb) = some (.int (za - zb)) := by
        simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds]
      cases va <;> cases vb <;> (try (dsimp only at h; cases h; done))
      · dsimp only at h; injection h with hv; subst hv
        exact ⟨_, hev, by simp only [SymVal.Matches] at haM hbM ⊢; rw [Aff3.eval_sub, haM, hbM]⟩
      · rename_i ea eb
        dsimp only at h; injection h with hv; subst hv
        exact ⟨_, hev, simplifyParOff_matches (by simp only [SymVal.Matches] at haM hbM; rw [Aff3.eval_neg]; omega)⟩
      · rename_i oa ea eb
        dsimp only at h; injection h with hv; subst hv
        exact ⟨_, hev, simplifyParOff_matches (by simp only [SymVal.Matches] at haM hbM; rw [Aff3.eval_sub]; omega)⟩
    | mul =>
      simp only [evalSymFn2] at h
      have hev : Fn2.evalVal env M₀ (.zbin .mul .int) (.int za) (.int zb) = some (.int (za * zb)) := by
        simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds]
      cases hca : va.asConst? with
      | some ca =>
        have hza := SymVal.asConst?_matches hca haM
        cases hcb : vb.asConst? with
        | some cb =>
          have hzb := SymVal.asConst?_matches hcb hbM
          cases vb with
          | aff eb =>
            rw [hca] at h; dsimp only at h; injection h with hv; subst hv
            exact ⟨_, hev, by simp only [SymVal.Matches] at hbM ⊢; rw [Aff3.eval_mulC, hza, hbM]⟩
          | _ => simp [SymVal.asConst?] at hcb
        | none =>
          cases vb with
          | aff eb =>
            rw [hca] at h; dsimp only at h; injection h with hv; subst hv
            exact ⟨_, hev, by simp only [SymVal.Matches] at hbM ⊢; rw [Aff3.eval_mulC, hza, hbM]⟩
          | _ => rw [hca] at h; dsimp only at h; rw [hcb] at h; cases h
      | none =>
        rw [hca] at h; dsimp only at h
        cases hcb : vb.asConst? with
        | none => rw [hcb] at h; cases h
        | some cb =>
          have hzb := SymVal.asConst?_matches hcb hbM
          cases va with
          | aff ea =>
            rw [hcb] at h; dsimp only at h; injection h with hv; subst hv
            exact ⟨_, hev, by simp only [SymVal.Matches] at haM ⊢; rw [Aff3.eval_mulC, haM, hzb, mul_comm]⟩
          | _ => rw [hcb] at h; cases h
    | ediv =>
      simp only [evalSymFn2] at h
      have hev : Fn2.evalVal env M₀ (.zbin .ediv .int) (.int za) (.int zb) = some (.int (za / zb)) := by
        simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds]
      cases va <;> (try (dsimp only at h; cases h; done))
      rename_i ea
      cases hcb : vb.asConst? with
      | none => rw [hcb] at h; cases h
      | some d =>
        rw [hcb] at h; dsimp only at h; have hzb := SymVal.asConst?_matches hcb hbM
        by_cases hc : (d > 0 && ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0) = true
        · rw [if_pos hc] at h; injection h with hv; subst hv
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨hd, hX⟩, hQ⟩, hJ⟩ := hc
          exact ⟨_, hev, by simp only [SymVal.Matches]; rw [haM, hzb]; exact evalInt_ediv_exact hd ea x q j hX hQ hJ⟩
        · rw [if_neg hc] at h; cases h
    | emod =>
      simp only [evalSymFn2] at h
      have hev : Fn2.evalVal env M₀ (.zbin .emod .int) (.int za) (.int zb) = some (.int (za % zb)) := by
        simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds]
      cases va <;> (try (dsimp only at h; cases h; done))
      · rename_i ea
        cases hcb : vb.asConst? with
        | none => rw [hcb] at h; cases h
        | some d =>
          rw [hcb] at h; dsimp only at h; have hzb := SymVal.asConst?_matches hcb hbM
          by_cases hc : (d > 0 && ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0) = true
          · rw [if_pos hc] at h; injection h with hv; subst hv
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨hd, hX⟩, hQ⟩, hJ⟩ := hc
            exact ⟨_, hev, by simp only [SymVal.Matches, Aff3.eval, Aff3.const, zero_mul, zero_add]; rw [haM, hzb]; exact evalInt_emod_exact hd ea x q j hX hQ hJ⟩
          · rw [if_neg hc] at h
            by_cases hd2 : (d == 2) = true
            · rw [if_pos hd2] at h; injection h with hv; subst hv
              have hd2' : d = 2 := beq_iff_eq.mp hd2
              exact ⟨_, hev, simplifyPar_matches (by rw [haM, hzb, hd2'])⟩
            · rw [if_neg hd2] at h; cases h
      · rename_i ea
        cases hcb : vb.asConst? with
        | none => rw [hcb] at h; cases h
        | some d =>
          rw [hcb] at h; dsimp only at h; have hzb := SymVal.asConst?_matches hcb hbM
          by_cases hd2 : (d == 2) = true
          · rw [if_pos hd2] at h; injection h with hv; subst hv
            have hd2' : d = 2 := beq_iff_eq.mp hd2
            exact ⟨_, hev, simplifyPar_matches (by rw [haM, hzb, hd2', Int.emod_emod_of_dvd _ (dvd_refl _)])⟩
          · rw [if_neg hd2] at h; cases h
      · rename_i oa ea
        cases hcb : vb.asConst? with
        | none => rw [hcb] at h; cases h
        | some d =>
          rw [hcb] at h; dsimp only at h; have hzb := SymVal.asConst?_matches hcb hbM
          by_cases hd2 : (d == 2) = true
          · rw [if_pos hd2] at h; injection h with hv; subst hv
            have hd2' : d = 2 := beq_iff_eq.mp hd2
            exact ⟨_, hev, simplifyPar_matches (by rw [haM, hzb, hd2', Aff3.eval_add]; omega)⟩
          · rw [if_neg hd2] at h; cases h
    | _ => simp [evalSymFn2] at h
  | ibin op ty =>
    rcases ty with ⟨bs, wd⟩
    cases op with
    | add =>
      cases bs <;> cases wd <;> try (unfold evalSymFn2 at h; cases h)
      · simp only [evalSymFn2] at h
        cases hsa : asSigned32 D va with
        | none => rw [hsa] at h; cases h
        | some ea =>
          cases hsb : asSigned32 D vb with
          | none => rw [hsa, hsb] at h; cases h
          | some eb =>
            rw [hsa, hsb] at h; dsimp only at h
            have hta := asSigned32_sound hsa hD haM
            have htb := asSigned32_sound hsb hD hbM
            have hm := mkResult32_matches (tid := tid) h hD; rw [Aff3.eval_add] at hm
            exact ⟨(toSigned .w32 za + toSigned .w32 zb) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hta, htb]; exact hm⟩
      · simp only [evalSymFn2] at h
        cases va <;> cases vb <;> (try (dsimp only at h; cases h; done))
        rename_i ea eb
        dsimp only at h
        by_cases hb : (ea.inBounds D (-4611686018427387904) 4611686018427387903 && eb.inBounds D (-4611686018427387904) 4611686018427387903) = true
        · rw [if_pos hb] at h
          simp only [Bool.and_eq_true] at hb
          obtain ⟨hloA, hhiA⟩ := Aff3.inBounds_sound hb.1 hD
          obtain ⟨hloB, hhiB⟩ := Aff3.inBounds_sound hb.2 hD
          have hta : toSigned .w64 za = ea.eval x q j := by rw [haM]; exact toSigned_w64_of_range (by omega) (by omega)
          have htb : toSigned .w64 zb = eb.eval x q j := by rw [hbM]; exact toSigned_w64_of_range (by omega) (by omega)
          have hm := mkResult64_matches (tid := tid) h hD; rw [Aff3.eval_add] at hm
          exact ⟨(toSigned .w64 za + toSigned .w64 zb) % 2 ^ 64, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hta, htb]; exact hm⟩
        · rw [if_neg hb] at h; cases h
      · simp only [evalSymFn2] at h
        cases va <;> cases vb <;> (try (dsimp only at h; cases h; done))
        rename_i ea eb
        dsimp only at h
        by_cases hb : (ea.inBounds D 0 2147483647 && eb.inBounds D 0 2147483647) = true
        · rw [if_pos hb] at h
          have hm := mkResult32_matches (tid := tid) h hD; rw [Aff3.eval_add] at hm
          exact ⟨(za + zb) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [haM, hbM]; exact hm⟩
        · rw [if_neg hb] at h; cases h
    | mulLo =>
      cases bs <;> cases wd <;> try (unfold evalSymFn2 at h; cases h)
      · simp only [evalSymFn2] at h
        cases hsa : asSigned32 D va with
        | some ea =>
          cases hcb : vb.asConst? with
          | some cb =>
            rw [hsa, hcb] at h; dsimp only at h
            by_cases hc : (-2147483648 ≤ cb && cb < 2147483648) = true
            · rw [if_pos hc] at h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have hta := asSigned32_sound hsa hD haM
              have hzb := SymVal.asConst?_matches hcb hbM
              have htb : toSigned .w32 zb = cb := by rw [hzb]; exact toSigned_w32_of_range hc.1 hc.2
              have hm := mkResult32_matches (tid := tid) h hD; rw [Aff3.eval_mulC] at hm
              exact ⟨(toSigned .w32 za * toSigned .w32 zb) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hta, htb, mul_comm]; exact hm⟩
            · rw [if_neg hc] at h; cases h
          | none =>
            rw [hsa, hcb] at h; dsimp only at h
            cases hca : va.asConst? with
            | none => rw [hca] at h; cases h
            | some ca =>
              cases hsb : asSigned32 D vb with
              | none => rw [hca, hsb] at h; cases h
              | some eb =>
                rw [hca, hsb] at h; dsimp only at h
                by_cases hc : (-2147483648 ≤ ca && ca < 2147483648) = true
                · rw [if_pos hc] at h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  have hza := SymVal.asConst?_matches hca haM
                  have hta : toSigned .w32 za = ca := by rw [hza]; exact toSigned_w32_of_range hc.1 hc.2
                  have htb := asSigned32_sound hsb hD hbM
                  have hm := mkResult32_matches (tid := tid) h hD; rw [Aff3.eval_mulC] at hm
                  exact ⟨(toSigned .w32 za * toSigned .w32 zb) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hta, htb]; exact hm⟩
                · rw [if_neg hc] at h; cases h
        | none =>
          rw [hsa] at h; dsimp only at h
          cases hca : va.asConst? with
          | none => rw [hca] at h; cases h
          | some ca =>
            cases hsb : asSigned32 D vb with
            | none => rw [hca, hsb] at h; cases h
            | some eb =>
              rw [hca, hsb] at h; dsimp only at h
              by_cases hc : (-2147483648 ≤ ca && ca < 2147483648) = true
              · rw [if_pos hc] at h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                have hza := SymVal.asConst?_matches hca haM
                have hta : toSigned .w32 za = ca := by rw [hza]; exact toSigned_w32_of_range hc.1 hc.2
                have htb := asSigned32_sound hsb hD hbM
                have hm := mkResult32_matches (tid := tid) h hD; rw [Aff3.eval_mulC] at hm
                exact ⟨(toSigned .w32 za * toSigned .w32 zb) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hta, htb]; exact hm⟩
              · rw [if_neg hc] at h; cases h
      · simp only [evalSymFn2] at h
        cases va with
        | aff ea =>
          cases hcb : vb.asConst? with
          | some cb =>
            rw [hcb] at h; dsimp only at h
            by_cases hc : (ea.inBounds D 0 2147483647 && 0 ≤ cb && cb < 2147483648) = true
            · rw [if_pos hc] at h
              have hzb := SymVal.asConst?_matches hcb hbM
              have hm := mkResult32_matches (tid := tid) h hD; rw [Aff3.eval_mulC] at hm
              exact ⟨(za * zb) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [haM, hzb, mul_comm]; exact hm⟩
            · rw [if_neg hc] at h; cases h
          | none =>
            rw [hcb] at h; dsimp only at h
            cases hca : (SymVal.aff ea).asConst? with
            | none => rw [hca] at h; cases h
            | some ca =>
              cases vb with
              | aff eb =>
                rw [hca] at h; dsimp only at h
                by_cases hc : (eb.inBounds D 0 2147483647 && 0 ≤ ca && ca < 2147483648) = true
                · rw [if_pos hc] at h
                  have hza := SymVal.asConst?_matches hca haM
                  have hm := mkResult32_matches (tid := tid) h hD; rw [Aff3.eval_mulC] at hm
                  exact ⟨(za * zb) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hza, hbM]; exact hm⟩
                · rw [if_neg hc] at h; cases h
              | _ => rw [hca] at h; cases h
        | u32 _ | par _ | parOff _ _ | mod4 _ | slot _ _ | anyInt =>
          cases vb <;> simp [SymVal.asConst?] at h
    | sub =>
      cases bs with
      | s =>
        cases wd <;> try (unfold evalSymFn2 at h; cases h)
        · simp only [evalSymFn2] at h
          cases hsa : asSigned32 D va with
          | none => rw [hsa] at h; cases h
          | some ea =>
            cases hsb : asSigned32 D vb with
            | none => rw [hsa, hsb] at h; cases h
            | some eb =>
              rw [hsa, hsb] at h; dsimp only at h
              have hta := asSigned32_sound hsa hD haM
              have htb := asSigned32_sound hsb hD hbM
              have hm := mkResult32_matches (tid := tid) h hD; rw [Aff3.eval_sub] at hm
              exact ⟨(toSigned .w32 za - toSigned .w32 zb) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hta, htb]; exact hm⟩
        · simp only [evalSymFn2] at h
          cases va <;> cases vb <;> (try (dsimp only at h; cases h; done))
          rename_i ea eb
          dsimp only at h
          by_cases hb : (ea.inBounds D (-4611686018427387904) 4611686018427387903 && eb.inBounds D (-4611686018427387904) 4611686018427387903) = true
          · rw [if_pos hb] at h
            simp only [Bool.and_eq_true] at hb
            obtain ⟨hloA, hhiA⟩ := Aff3.inBounds_sound hb.1 hD
            obtain ⟨hloB, hhiB⟩ := Aff3.inBounds_sound hb.2 hD
            have hta : toSigned .w64 za = ea.eval x q j := by rw [haM]; exact toSigned_w64_of_range (by omega) (by omega)
            have htb : toSigned .w64 zb = eb.eval x q j := by rw [hbM]; exact toSigned_w64_of_range (by omega) (by omega)
            have hm := mkResult64_matches (tid := tid) h hD; rw [Aff3.eval_sub] at hm
            exact ⟨(toSigned .w64 za - toSigned .w64 zb) % 2 ^ 64, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hta, htb]; exact hm⟩
          · rw [if_neg hb] at h; cases h
      | b =>
        cases wd <;> try (unfold evalSymFn2 at h; cases h)
        simp only [evalSymFn2] at h
        cases va <;> cases vb <;> (try (dsimp only at h; cases h; done))
        rename_i ea eb
        dsimp only at h
        by_cases hb : (ea.inBounds D 0 4611686018427387903 && eb.inBounds D 0 4611686018427387903 && eb.leOn ea D) = true
        · rw [if_pos hb] at h
          simp only [Bool.and_eq_true] at hb
          have hm := mkResult64_matches (tid := tid) h hD; rw [Aff3.eval_sub] at hm
          exact ⟨(za - zb) % 2 ^ 64, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [haM, hbM]; exact hm⟩
        · rw [if_neg hb] at h; cases h
      | _ => unfold evalSymFn2 at h; cases h
    | max =>
      cases bs <;> cases wd <;> try (unfold evalSymFn2 at h; cases h)
      · simp only [evalSymFn2] at h
        cases hsa : asSigned32 D va with
        | none => rw [hsa] at h; cases h
        | some ea =>
          cases hsb : asSigned32 D vb with
          | none => rw [hsa, hsb] at h; cases h
          | some eb =>
            rw [hsa, hsb] at h; dsimp only at h
            have hta := asSigned32_sound hsa hD haM
            have htb := asSigned32_sound hsb hD hbM
            by_cases h1 : ea.leOn eb D = true
            · rw [if_pos h1] at h
              have hle := Aff3.leOn_sound h1 hD
              have hm := mkResult32_matches (tid := tid) h hD
              exact ⟨max (toSigned .w32 za) (toSigned .w32 zb) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hta, htb, max_eq_right hle]; exact hm⟩
            · rw [if_neg h1] at h
              by_cases h2 : eb.leOn ea D = true
              · rw [if_pos h2] at h
                have hle := Aff3.leOn_sound h2 hD
                have hm := mkResult32_matches (tid := tid) h hD
                exact ⟨max (toSigned .w32 za) (toSigned .w32 zb) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hta, htb, max_eq_left hle]; exact hm⟩
              · rw [if_neg h2] at h; cases h
      · simp only [evalSymFn2] at h
        cases va <;> cases vb <;> (try (dsimp only at h; cases h; done))
        rename_i ea eb
        dsimp only at h
        by_cases hb : (ea.inBounds D (-4611686018427387904) 4611686018427387903 && eb.inBounds D (-4611686018427387904) 4611686018427387903) = true
        · rw [if_pos hb] at h
          simp only [Bool.and_eq_true] at hb
          obtain ⟨hloA, hhiA⟩ := Aff3.inBounds_sound hb.1 hD
          obtain ⟨hloB, hhiB⟩ := Aff3.inBounds_sound hb.2 hD
          have hta : toSigned .w64 za = ea.eval x q j := by rw [haM]; exact toSigned_w64_of_range (by omega) (by omega)
          have htb : toSigned .w64 zb = eb.eval x q j := by rw [hbM]; exact toSigned_w64_of_range (by omega) (by omega)
          by_cases h1 : ea.leOn eb D = true
          · rw [if_pos h1] at h
            have hle := Aff3.leOn_sound h1 hD
            have hm := mkResult64_matches (tid := tid) h hD
            exact ⟨max (toSigned .w64 za) (toSigned .w64 zb) % 2 ^ 64, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hta, htb, max_eq_right hle]; exact hm⟩
          · rw [if_neg h1] at h
            by_cases h2 : eb.leOn ea D = true
            · rw [if_pos h2] at h
              have hle := Aff3.leOn_sound h2 hD
              have hm := mkResult64_matches (tid := tid) h hD
              exact ⟨max (toSigned .w64 za) (toSigned .w64 zb) % 2 ^ 64, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits], by rw [hta, htb, max_eq_left hle]; exact hm⟩
            · rw [if_neg h2] at h; cases h
        · rw [if_neg hb] at h; cases h
    | div =>
      cases bs <;> cases wd <;> try (unfold evalSymFn2 at h; cases h)
      · simp only [evalSymFn2] at h
        cases hcb : vb.asConst? with
        | none => rw [hcb] at h; cases h
        | some d =>
          rw [hcb] at h; dsimp only at h; have hzb := SymVal.asConst?_matches hcb hbM
          by_cases hd : (0 < d && d < 2147483648) = true
          · rw [if_pos hd] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
            have htd : toSigned .w64 zb = d := by rw [hzb]; exact toSigned_w64_of_range (by omega) (by omega)
            have hne0 : toSigned .w64 zb ≠ 0 := by omega
            have hev : Fn2.evalVal env M₀ (.ibin .div { basic := .s, width := .w64 }) (.int za) (.int zb) =
                some (.int (Int.tdiv (toSigned .w64 za) d % 2 ^ 64)) := by
              simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, htd, show d ≠ 0 by omega, show ¬(d = -1) by omega]
            cases va with
            | aff ea =>
              dsimp only at h
              by_cases hc : (ea.inBounds D 0 4611686018427387903 && ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0) = true
              · rw [if_pos hc] at h
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨⟨⟨hbA, hX⟩, hQ⟩, hJ⟩ := hc
                obtain ⟨hloA, hhiA⟩ := Aff3.inBounds_sound hbA hD
                have hta : toSigned .w64 za = ea.eval x q j := by rw [haM]; exact toSigned_w64_of_range (by omega) (by omega)
                have htdiv : Int.tdiv (ea.eval x q j) d = ea.eval x q j / d := Int.tdiv_eq_ediv_of_nonneg hloA
                have hed := evalInt_ediv_exact hd.1 ea x q j hX hQ hJ
                have hm := mkResult64_matches (tid := tid) h hD
                exact ⟨_, hev, by rw [hta, htdiv, hed]; exact hm⟩
              · rw [if_neg hc] at h; injection h with hv; subst hv; exact ⟨_, hev, trivial⟩
            | _ => dsimp only at h; injection h with hv; subst hv; exact ⟨_, hev, trivial⟩
          · rw [if_neg hd] at h; cases h
      · simp only [evalSymFn2] at h
        cases hcb : vb.asConst? with
        | none => rw [hcb] at h; cases h
        | some d =>
          rw [hcb] at h; dsimp only at h; have hzb := SymVal.asConst?_matches hcb hbM
          by_cases hd : (0 < d && d < 2147483648) = true
          · rw [if_pos hd] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
            have hev : Fn2.evalVal env M₀ (.ibin .div { basic := .u, width := .w32 }) (.int za) (.int zb) =
                some (.int (Int.tdiv za d % 2 ^ 32)) := by
              simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, hzb, show d ≠ 0 by omega]
            cases va with
            | aff ea =>
              dsimp only at h
              by_cases hc : (ea.inBounds D 0 2147483647 && ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0) = true
              · rw [if_pos hc] at h
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨⟨⟨hbA, hX⟩, hQ⟩, hJ⟩ := hc
                obtain ⟨hloA, hhiA⟩ := Aff3.inBounds_sound hbA hD
                have htdiv : Int.tdiv (ea.eval x q j) d = ea.eval x q j / d := Int.tdiv_eq_ediv_of_nonneg hloA
                have hed := evalInt_ediv_exact hd.1 ea x q j hX hQ hJ
                have hm := mkResult32_matches (tid := tid) h hD
                exact ⟨_, hev, by rw [haM, htdiv, hed]; exact hm⟩
              · rw [if_neg hc] at h; injection h with hv; subst hv; exact ⟨_, hev, trivial⟩
            | mod4 ea =>
              dsimp only at h
              by_cases hc : (d == 2 && ea.aX % 2 == 0 && ea.aQ % 2 == 0 && ea.aJ % 2 == 0) = true
              · rw [if_pos hc] at h; injection h with hv; subst hv
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨⟨⟨rfl, hX⟩, hQ⟩, hJ⟩ := hc
                obtain ⟨hzM, hnn⟩ := haM
                have hzRange : 0 ≤ za ∧ za < 4 := by rw [hzM]; omega
                have htd : Int.tdiv za 2 = za / 2 := Int.tdiv_eq_ediv_of_nonneg hzRange.1
                have hdivRange : 0 ≤ za / 2 ∧ za / 2 < 2 := by omega
                refine ⟨_, hev, ?_⟩
                rw [htd, Int.emod_eq_of_lt hdivRange.1 (by omega), hzM]
                exact simplifyPar_matches (evalInt_mod4_div2 ea x q j hnn hX hQ hJ)
              · rw [if_neg hc] at h; injection h with hv; subst hv; exact ⟨_, hev, trivial⟩
            | _ => dsimp only at h; injection h with hv; subst hv; exact ⟨_, hev, trivial⟩
          · rw [if_neg hd] at h; cases h
    | rem =>
      cases bs <;> cases wd <;> try (unfold evalSymFn2 at h; cases h)
      · simp only [evalSymFn2] at h
        cases hcb : vb.asConst? with
        | none => rw [hcb] at h; cases h
        | some d =>
          rw [hcb] at h; dsimp only at h; have hzb := SymVal.asConst?_matches hcb hbM
          by_cases hd : (0 < d && d < 2147483648) = true
          · rw [if_pos hd] at h; injection h with hv; subst hv
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
            have htd : toSigned .w64 zb = d := by rw [hzb]; exact toSigned_w64_of_range (by omega) (by omega)
            exact ⟨Int.tmod (toSigned .w64 za) d % 2 ^ 64, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, htd, show d ≠ 0 by omega, show ¬(d = -1) by omega], trivial⟩
          · rw [if_neg hd] at h; cases h
      · simp only [evalSymFn2] at h
        cases hcb : vb.asConst? with
        | none => rw [hcb] at h; cases h
        | some d =>
          rw [hcb] at h; dsimp only at h; have hzb := SymVal.asConst?_matches hcb hbM
          by_cases hd : (0 < d && d < 2147483648) = true
          · rw [if_pos hd] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
            have hev : Fn2.evalVal env M₀ (.ibin .rem { basic := .u, width := .w32 }) (.int za) (.int zb) =
                some (.int (Int.tmod za d % 2 ^ 32)) := by
              simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, hzb, show d ≠ 0 by omega]
            cases va with
            | aff ea =>
              dsimp only at h
              by_cases hbA : ea.inBounds D 0 2147483647 = true
              · rw [if_pos hbA] at h
                obtain ⟨hloA, hhiA⟩ := Aff3.inBounds_sound hbA hD
                have hza0 : 0 ≤ za ∧ za < 2 ^ 32 := by rw [haM]; omega
                have htm : Int.tmod za d % 2 ^ 32 = za % d := by
                  rw [Int.tmod_eq_emod_of_nonneg hza0.1]
                  exact Int.emod_eq_of_lt (Int.emod_nonneg za (by omega)) (by have := Int.emod_lt_of_pos za hd.1; omega)
                by_cases hdiv : (ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0) = true
                · rw [if_pos hdiv] at h; injection h with hv; subst hv
                  simp only [Bool.and_eq_true, beq_iff_eq] at hdiv
                  exact ⟨_, hev, by rw [htm]; simp only [SymVal.Matches, Aff3.eval, Aff3.const, zero_mul, zero_add]; rw [haM]; exact evalInt_emod_exact hd.1 ea x q j hdiv.1.1 hdiv.1.2 hdiv.2⟩
                · rw [if_neg hdiv] at h
                  by_cases hd2 : (d == 2) = true
                  · rw [if_pos hd2] at h; injection h with hv; subst hv
                    have hd2' : d = 2 := beq_iff_eq.mp hd2
                    exact ⟨_, hev, simplifyPar_matches (by rw [htm, haM, hd2'])⟩
                  · rw [if_neg hd2] at h
                    by_cases hd4 : (d == 4) = true
                    · rw [if_pos hd4] at h; injection h with hv; subst hv
                      have hd4' : d = 4 := beq_iff_eq.mp hd4
                      exact ⟨_, hev, ⟨by rw [htm, haM, hd4'], hloA⟩⟩
                    · rw [if_neg hd4] at h; injection h with hv; subst hv; exact ⟨_, hev, trivial⟩
              · rw [if_neg hbA] at h; injection h with hv; subst hv; exact ⟨_, hev, trivial⟩
            | mod4 ea =>
              dsimp only at h
              by_cases hd4 : (d == 4) = true
              · rw [if_pos hd4] at h; injection h with hv; subst hv
                have hd4' : d = 4 := beq_iff_eq.mp hd4
                obtain ⟨hzM, hnn⟩ := haM
                have hzR : 0 ≤ za ∧ za < 4 := by rw [hzM]; omega
                have htm : Int.tmod za 4 % 2 ^ 32 = za := by
                  rw [Int.tmod_eq_emod_of_nonneg hzR.1, Int.emod_eq_of_lt hzR.1 hzR.2, Int.emod_eq_of_lt hzR.1 (by omega)]
                exact ⟨_, hev, ⟨by rw [hd4', htm, hzM], hnn⟩⟩
              · rw [if_neg hd4] at h; injection h with hv; subst hv; exact ⟨_, hev, trivial⟩
            | par ea =>
              dsimp only at h
              by_cases hd2 : (d == 2) = true
              · rw [if_pos hd2] at h; injection h with hv; subst hv
                have hd2' : d = 2 := beq_iff_eq.mp hd2
                have hzR : 0 ≤ za ∧ za < 2 := by rw [haM]; omega
                have htm : Int.tmod za 2 % 2 ^ 32 = za := by
                  rw [Int.tmod_eq_emod_of_nonneg hzR.1, Int.emod_eq_of_lt hzR.1 hzR.2, Int.emod_eq_of_lt hzR.1 (by omega)]
                exact ⟨_, hev, simplifyPar_matches (by rw [hd2', htm, haM])⟩
              · rw [if_neg hd2] at h; injection h with hv; subst hv; exact ⟨_, hev, trivial⟩
            | _ => dsimp only at h; injection h with hv; subst hv; exact ⟨_, hev, trivial⟩
          · rw [if_neg hd] at h; cases h
    | and =>
      cases bs <;> cases wd <;> try (unfold evalSymFn2 at h; cases h)
      simp only [evalSymFn2] at h
      cases hcb : vb.asConst? with
      | none => cases va <;> simp [hcb] at h
      | some d =>
        have hzb := SymVal.asConst?_matches hcb hbM
        cases va with
        | aff ea =>
          rw [hcb] at h; dsimp only at h
          by_cases hc : (d == 1 && ea.inBounds D 0 2147483647) = true
          · rw [if_pos hc] at h; injection h with hv; subst hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨rfl, hbA⟩ := hc
            obtain ⟨hloA, hhiA⟩ := Aff3.inBounds_sound hbA hD
            have hand := ibin_and_one_eq_mod2 za (by rw [haM]; omega) (by rw [haM]; omega)
            have hev : Fn2.evalVal env M₀ (.ibin .and { basic := .b, width := .w32 }) (.int za) (.int zb) = some (.int (za % 2)) := by
              simp [Fn2.evalVal, Fn2.isData, Fn2.eval, hzb, hand]
            exact ⟨_, hev, simplifyPar_matches (by rw [haM])⟩
          · rw [if_neg hc] at h
            cases hca : (SymVal.aff ea).asConst? with
            | some ca =>
              rw [hca] at h; dsimp only at h
              have hza := SymVal.asConst?_matches hca haM
              by_cases hcr : (0 ≤ ca && ca < 4294967296 && 0 ≤ d && d < 4294967296) = true
              · rw [if_pos hcr] at h; injection h with hv; subst hv
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcr
                have hand := ibin_and_u32_eq za zb (by omega) (by omega)
                have hev : Fn2.evalVal env M₀ (.ibin .and { basic := .b, width := .w32 }) (.int za) (.int zb) =
                    some (.int (Int.ofNat (za.toNat &&& zb.toNat))) := by
                  simp [Fn2.evalVal, Fn2.isData, Fn2.eval, hand]
                exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hza, hzb]⟩
              · rw [if_neg hcr] at h; cases h
            | none =>
              rw [hca] at h; dsimp only at h
              by_cases hdr : (0 ≤ d && d < 65536 && ea.inBounds D 0 2147483647) = true
              · rw [if_pos hdr] at h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hdr
                obtain ⟨⟨hd0, hdHi⟩, hbA⟩ := hdr
                obtain ⟨hloA, hhiA⟩ := Aff3.inBounds_sound hbA hD
                set k : Nat := Nat.log2 d.toNat + 1
                set m : ℤ := (2 : ℤ) ^ k
                have hmPos : m > 0 := by positivity
                by_cases hdiv : (ea.aX % m == 0 && ea.aQ % m == 0 && ea.aJ % m == 0) = true
                · rw [if_pos hdiv] at h; injection h with hv; subst hv
                  simp only [Bool.and_eq_true, beq_iff_eq] at hdiv
                  have hand := ibin_and_u32_eq za zb (by rw [haM]; omega) (by rw [hzb]; omega)
                  have hev : Fn2.evalVal env M₀ (.ibin .and { basic := .b, width := .w32 }) (.int za) (.int zb) =
                      some (.int (Int.ofNat (za.toNat &&& zb.toNat))) := by
                    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, hand]
                  have hdLt : d.toNat < 2 ^ k := by
                    by_cases hd0n : d.toNat = 0
                    · simp [hd0n, k]
                    · exact (Nat.log2_lt hd0n).mp (Nat.lt_succ_self _)
                  have hmodEq : za % m = ea.aC % m := by
                    rw [haM]; exact evalInt_emod_exact hmPos ea x q j hdiv.1.1 hdiv.1.2 hdiv.2
                  have hzaNat : za.toNat % 2 ^ k = (ea.aC % m).toNat := by
                    have hza0 : 0 ≤ za := by rw [haM]; omega
                    have hm0 : 0 ≤ ea.aC % m := Int.emod_nonneg _ (by omega)
                    have h1 : ((za.toNat % 2 ^ k : Nat) : ℤ) = ((ea.aC % m).toNat : ℤ) := by
                      rw [Int.natCast_emod, Int.toNat_of_nonneg hza0, Int.toNat_of_nonneg hm0, ← hmodEq]; simp [m]
                    exact Int.ofNat.inj h1
                  have hbit : za.toNat &&& zb.toNat = (ea.aC % m).toNat &&& d.toNat := by
                    rw [hzb, nat_and_mod_two_pow za.toNat d.toNat k hdLt, hzaNat]
                  exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hbit]⟩
                · rw [if_neg hdiv] at h; cases h
              · rw [if_neg hdr] at h; cases h
        | u32 ea =>
          rw [hcb] at h; dsimp only at h
          by_cases hc : (d == 1) = true
          · rw [if_pos hc] at h; injection h with hv; subst hv
            have hd1 : d = 1 := beq_iff_eq.mp hc
            have hzaEq : za = ea.eval x q j % 2 ^ 32 := haM.1
            have hzaR : 0 ≤ za ∧ za < 4294967296 := by
              rw [hzaEq]; exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
            have hand := ibin_and_one_eq_mod2_u32 za hzaR.1 hzaR.2
            have hev : Fn2.evalVal env M₀ (.ibin .and { basic := .b, width := .w32 }) (.int za) (.int zb) = some (.int (za % 2)) := by
              simp [Fn2.evalVal, Fn2.isData, Fn2.eval, hzb, hd1, hand]
            exact ⟨_, hev, simplifyPar_matches (by rw [hzaEq, Int.emod_emod_of_dvd _ (by decide)])⟩
          · rw [if_neg hc] at h; cases h
        | par ea =>
          rw [hcb] at h; dsimp only at h
          by_cases hc : (d == 1) = true
          · rw [if_pos hc] at h; injection h with hv; subst hv
            have hd1 : d = 1 := beq_iff_eq.mp hc
            have hand := ibin_and_one_eq_mod2 za (by rw [haM]; omega) (by rw [haM]; omega)
            have hev : Fn2.evalVal env M₀ (.ibin .and { basic := .b, width := .w32 }) (.int za) (.int zb) = some (.int (za % 2)) := by
              simp [Fn2.evalVal, Fn2.isData, Fn2.eval, hzb, hd1, hand]
            exact ⟨_, hev, simplifyPar_matches (by rw [haM, Int.emod_emod_of_dvd _ (dvd_refl _)])⟩
          · rw [if_neg hc] at h; cases h
        | _ => rw [hcb] at h; cases h
    | xor =>
      cases bs <;> cases wd <;> try (unfold evalSymFn2 at h; cases h)
      simp only [evalSymFn2] at h
      cases hcb : vb.asConst? with
      | none => cases va <;> simp [hcb] at h
      | some cb =>
        have hzb := SymVal.asConst?_matches hcb hbM
        cases va with
        | aff ea =>
          rw [hcb] at h; dsimp only at h
          cases hca : (SymVal.aff ea).asConst? with
          | none => rw [hca] at h; cases h
          | some ca =>
            rw [hca] at h; dsimp only at h
            have hza := SymVal.asConst?_matches hca haM
            by_cases hc : (0 ≤ ca && ca < 2 && 0 ≤ cb && cb < 2) = true
            · rw [if_pos hc] at h; injection h with hv; subst hv
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have hxor := ibin_xor_bit za zb (by omega) (by omega)
              have hev : Fn2.evalVal env M₀ (.ibin .xor { basic := .b, width := .w32 }) (.int za) (.int zb) =
                  some (.int (if za == zb then 0 else 1)) := by
                simp [Fn2.evalVal, Fn2.isData, Fn2.eval, hxor]
              exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hza, hzb]⟩
            · rw [if_neg hc] at h; cases h
        | par ea =>
          rw [hcb] at h; dsimp only at h
          by_cases h1 : (cb == 1) = true
          · rw [if_pos h1] at h; injection h with hv; subst hv
            have hcb1 : cb = 1 := beq_iff_eq.mp h1
            have hxor := ibin_xor_bit za zb (by rw [haM]; omega) (by rw [hzb, hcb1]; omega)
            have hev : Fn2.evalVal env M₀ (.ibin .xor { basic := .b, width := .w32 }) (.int za) (.int zb) =
                some (.int (if za == zb then 0 else 1)) := by
              simp [Fn2.evalVal, Fn2.isData, Fn2.eval, hxor]
            refine ⟨_, hev, simplifyPar_matches ?_⟩
            have h1c : (Aff3.const 1).eval x q j = 1 := by simp [Aff3.eval, Aff3.const]
            rw [Aff3.eval_add, h1c, hzb, hcb1, haM]
            have : ea.eval x q j % 2 = 0 ∨ ea.eval x q j % 2 = 1 := by omega
            rcases this with h' | h'
            · simp only [h', show ((0 : ℤ) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [h', beq_self_eq_true, ↓reduceIte]; omega
          · rw [if_neg h1] at h
            by_cases h0 : (cb == 0) = true
            · rw [if_pos h0] at h; injection h with hv; subst hv
              have hcb0 : cb = 0 := beq_iff_eq.mp h0
              have hxor := ibin_xor_bit za zb (by rw [haM]; omega) (by rw [hzb, hcb0]; omega)
              have hev : Fn2.evalVal env M₀ (.ibin .xor { basic := .b, width := .w32 }) (.int za) (.int zb) =
                  some (.int (if za == zb then 0 else 1)) := by
                simp [Fn2.evalVal, Fn2.isData, Fn2.eval, hxor]
              refine ⟨_, hev, simplifyPar_matches ?_⟩
              rw [hzb, hcb0, haM]
              have : ea.eval x q j % 2 = 0 ∨ ea.eval x q j % 2 = 1 := by omega
              rcases this with h' | h' <;> simp [h']
            · rw [if_neg h0] at h; cases h
        | _ => rw [hcb] at h; cases h
    | _ => simp [evalSymFn2] at h
  | shl ty =>
    rcases ty with ⟨bs, wd⟩
    cases bs <;> cases wd <;> try (unfold evalSymFn2 at h; cases h)
    simp only [evalSymFn2] at h
    cases hcb : vb.asConst? with
    | none => cases va.asConst? <;> simp [hcb] at h
    | some cs =>
      have hzb := SymVal.asConst?_matches hcb hbM
      cases hca : va.asConst? with
      | some ca =>
        rw [hca, hcb] at h; dsimp only at h
        have hza := SymVal.asConst?_matches hca haM
        by_cases hc : (0 ≤ ca && ca < 4294967296 && 0 ≤ cs && cs ≤ 16) = true
        · rw [if_pos hc] at h; injection h with hv; subst hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hmin : min cs.toNat 32 = cs.toNat := by omega
          exact ⟨(ca * (2 ^ cs.toNat : ℤ)) % (2 ^ 32), by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Width.bits, hza, hzb, hmin], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · rw [if_neg hc] at h; cases h
      | none =>
        rw [hca, hcb] at h; dsimp only at h
        cases va <;> (try (dsimp only at h; cases h; done))
        rename_i ea
        dsimp only at h
        by_cases hcs : (0 ≤ cs && cs ≤ 16) = true
        · rw [if_pos hcs] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
          set s : ℤ := (2 : ℤ) ^ cs.toNat
          by_cases hbA : ea.inBounds D 0 (2147483647 / s) = true
          · rw [if_pos hbA] at h
            have hmin : min cs.toNat 32 = cs.toNat := by omega
            have hm := mkResult32_matches (tid := tid) h hD; rw [Aff3.eval_mulC] at hm
            exact ⟨(za * s) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Width.bits, hzb, hmin, s], by rw [haM, mul_comm]; exact hm⟩
          · rw [if_neg hbA] at h; cases h
        · rw [if_neg hcs] at h; cases h
  | shr ty =>
    rcases ty with ⟨bs, wd⟩
    cases bs <;> cases wd <;> try (unfold evalSymFn2 at h; cases h)
    simp only [evalSymFn2] at h
    cases va <;> (try (dsimp only at h; cases h; done))
    rename_i ea
    cases hcb : vb.asConst? with
    | none => rw [hcb] at h; cases h
    | some cs =>
      rw [hcb] at h; dsimp only at h
      have hzb := SymVal.asConst?_matches hcb hbM
      by_cases hc : (0 ≤ cs && cs < 32 && ea.inBounds D 0 2147483647) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hcs0, hcs32⟩, hbA⟩ := hc
        set d : ℤ := (2 : ℤ) ^ cs.toNat
        have hdPos : d > 0 := by positivity
        by_cases hdiv : (ea.aX % d == 0 && ea.aQ % d == 0 && ea.aJ % d == 0) = true
        · rw [if_pos hdiv] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hdiv
          have hmin : min cs.toNat 32 = cs.toNat := by omega
          have hed := evalInt_ediv_exact hdPos ea x q j hdiv.1.1 hdiv.1.2 hdiv.2
          have hm := mkResult32_matches (tid := tid) h hD
          exact ⟨(za / d) % 2 ^ 32, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits, hzb, hmin, d], by rw [haM, hed]; exact hm⟩
        · rw [if_neg hdiv] at h; cases h
      · rw [if_neg hc] at h; cases h
  | setp cmp ty =>
    rcases ty with ⟨bs, wd⟩
    cases bs with
    | s =>
      cases wd with
      | w32 =>
        simp only [evalSymFn2] at h
        cases hsa : asSigned32 D va with
        | none => rw [hsa] at h; cases h
        | some ea =>
          cases hsb : asSigned32 D vb with
          | none => rw [hsa, hsb] at h; cases h
          | some eb =>
            rw [hsa, hsb] at h; dsimp only at h
            cases hc : evalCmpAff3 D cmp ea eb with
            | none => rw [hc] at h; cases h
            | some r =>
              rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
              have hta := asSigned32_sound hsa hD haM
              have htb := asSigned32_sound hsb hD hbM
              have hcs := evalCmpAff3_sound hc hD
              exact ⟨r, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, hta, htb, hcs],
                by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      | w64 =>
        simp only [evalSymFn2] at h
        cases va <;> cases vb <;> (try (dsimp only at h; cases h; done))
        · rename_i ea eb
          dsimp only at h
          by_cases hb : (ea.inBounds D (-4611686018427387904) 4611686018427387903 && eb.inBounds D (-4611686018427387904) 4611686018427387903) = true
          · rw [if_pos hb] at h
            cases hc : evalCmpAff3 D cmp ea eb with
            | none => rw [hc] at h; cases h
            | some r =>
              rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
              simp only [Bool.and_eq_true] at hb
              obtain ⟨hloA, hhiA⟩ := Aff3.inBounds_sound hb.1 hD
              obtain ⟨hloB, hhiB⟩ := Aff3.inBounds_sound hb.2 hD
              have hta : toSigned .w64 za = ea.eval x q j := by rw [haM]; exact toSigned_w64_of_range (by omega) (by omega)
              have htb : toSigned .w64 zb = eb.eval x q j := by rw [hbM]; exact toSigned_w64_of_range (by omega) (by omega)
              have hcs := evalCmpAff3_sound hc hD
              exact ⟨r, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, hta, htb, hcs],
                by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · rw [if_neg hb] at h; cases h
        · rename_i ea eb
          dsimp only at h
          cases cmp <;> (try (cases h; done))
          cases hcb : (SymVal.aff eb).asConst? with
          | none => rw [hcb] at h; cases h
          | some cb =>
            rw [hcb] at h
            have hzb := SymVal.asConst?_matches hcb hbM
            have hta : toSigned .w64 za = za := toSigned_w64_of_range (by rw [haM]; omega) (by rw [haM]; omega)
            cases cb with
            | ofNat n =>
              cases n with
              | zero =>
                injection h with hv; subst hv
                refine ⟨if toSigned .w64 za = toSigned .w64 zb then 1 else 0,
                  by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Cmp.eval], simplifyPar_matches ?_⟩
                have h1c : (Aff3.const 1).eval x q j = 1 := by simp [Aff3.eval, Aff3.const]
                have hzb0 : zb = 0 := hzb
                rw [hta, toSigned_w64_of_range (by omega) (by omega), hzb0, haM, Aff3.eval_add, h1c]
                have : ea.eval x q j % 2 = 0 ∨ ea.eval x q j % 2 = 1 := by omega
                rcases this with h' | h' <;> simp [h'] <;> omega
              | succ n =>
                cases n with
                | zero =>
                  injection h with hv; subst hv
                  refine ⟨if toSigned .w64 za = toSigned .w64 zb then 1 else 0,
                    by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Cmp.eval], simplifyPar_matches ?_⟩
                  have hzb1 : zb = 1 := hzb
                  rw [hta, toSigned_w64_of_range (by omega) (by omega), hzb1, haM]
                  have : ea.eval x q j % 2 = 0 ∨ ea.eval x q j % 2 = 1 := by omega
                  rcases this with h' | h' <;> simp [h']
                | succ _ => cases h
            | negSucc _ => cases h
      | _ => simp [evalSymFn2] at h
    | b =>
      cases cmp with
      | eq =>
        have hev : Fn2.evalVal env M₀ (.setp .eq { basic := .b, width := wd }) (.int za) (.int zb) =
            some (.int (if za = zb then 1 else 0)) := by
          simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Cmp.eval]
        cases wd with
        | w32 | w64 =>
          simp only [evalSymFn2] at h
          cases hcb : vb.asConst? with
          | none => cases va <;> simp [hcb] at h
          | some cb =>
            have hzb := SymVal.asConst?_matches hcb hbM
            cases va with
            | par ea =>
              rw [hcb] at h; dsimp only at h
              by_cases h1 : (cb == 1) = true
              · rw [if_pos h1] at h; injection h with hv; subst hv
                have hcb1 : cb = 1 := beq_iff_eq.mp h1
                refine ⟨_, hev, simplifyPar_matches ?_⟩
                rw [hzb, hcb1, haM]
                have : ea.eval x q j % 2 = 0 ∨ ea.eval x q j % 2 = 1 := by omega
                rcases this with h' | h' <;> simp [h']
              · rw [if_neg h1] at h
                by_cases h0 : (cb == 0) = true
                · rw [if_pos h0] at h; injection h with hv; subst hv
                  have hcb0 : cb = 0 := beq_iff_eq.mp h0
                  refine ⟨_, hev, simplifyPar_matches ?_⟩
                  have h1c : (Aff3.const 1).eval x q j = 1 := by simp [Aff3.eval, Aff3.const]
                  rw [Aff3.eval_add, h1c, hzb, hcb0, haM]
                  have : ea.eval x q j % 2 = 0 ∨ ea.eval x q j % 2 = 1 := by omega
                  rcases this with h' | h'
                  · simp only [h', ↓reduceIte]; omega
                  · simp only [h', show (1 : ℤ) ≠ 0 by omega, ↓reduceIte]; omega
                · rw [if_neg h0] at h; cases h
            | aff ea =>
              rw [hcb] at h; dsimp only at h
              cases hc : evalCmpAff3 D .eq ea (Aff3.const cb) with
              | none => rw [hc] at h; cases h
              | some r =>
                rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                have hcs := evalCmpAff3_sound hc hD
                simp only [Aff3.eval, Aff3.const, zero_mul, zero_add, Cmp.eval, decide_eq_true_eq] at hcs
                have hrEq : (if za = zb then (1 : ℤ) else 0) = r := by rw [haM, hzb]; exact hcs
                exact ⟨_, hev, by simp [SymVal.Matches, Aff3.eval, Aff3.const, hrEq]⟩
            | _ => rw [hcb] at h; cases h
        | _ => simp [evalSymFn2] at h
      | _ => simp [evalSymFn2] at h
    | _ => simp [evalSymFn2] at h
  | zcmp cmp =>
    simp only [evalSymFn2] at h
    cases va <;> cases vb <;> (try (dsimp only at h; cases h; done))
    rename_i ea eb
    simp only at h
    cases hc : evalCmpAff3 D cmp ea eb with
    | none => rw [hc] at h; cases h
    | some r =>
      rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      have hcs := evalCmpAff3_sound hc hD
      exact ⟨r, by simp only [SymVal.Matches] at haM hbM; simp [Fn2.evalVal, haM, hbM, hcs], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
  | _ => simp [evalSymFn2] at h

set_option maxHeartbeats 1600000 in
/-- Core soundness of `evalSymVal`: any term returning `some v` evaluates under `evalInt`
to `some z` satisfying `v.Matches x q j tid z`! -/
theorem evalSymVal_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {iterBind? : Option Aff3} {atoms : List (SymTerm × SymVal)}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : ℤ} {q j tid : Nat}
    (hD : D.Holds x q j)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hiter : ∀ eI, iterBind? = some eI → env (.iter 0) = some (.int (eI.eval x q j)))
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2))
    (hatoms : AtomsSound env M₀ x q j tid atoms) :
    ∀ (fuel : Nat) (t : SymTerm) (v : SymVal),
      evalSymVal D tmapVals iterBind? atoms fuel t = some v →
      ∃ z, evalInt env M₀ t = some z ∧ v.Matches x q j tid z
  | 0, _, _, h => by simp [evalSymVal] at h
  | fuel + 1, t, v, h => by
    have hlookupAtom : ∀ {p : SymTerm × SymVal},
        atoms.find? (fun p => symTermEq p.1 t) = some p →
        ∃ z, evalInt env M₀ t = some z ∧ p.2.Matches x q j tid z := by
      intro p hfind
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : symTermEq p.1 t = true := List.find?_some (p := fun p : SymTerm × SymVal => symTermEq p.1 t) hfind
      have heq := (symTermEq_iff p.1 t).mp hpred
      rw [← heq]; exact hatoms p hmem
    cases t with
    | const z =>
      simp only [evalSymVal, Option.some.injEq] at h; subst h
      exact ⟨z, by simp [evalInt, SymTerm.evalVal], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    | var vr =>
      cases vr with
      | tid =>
        simp only [evalSymVal, Option.some.injEq] at h; subst h
        exact ⟨tid, by simp [evalInt, SymTerm.evalVal, htid], by simp [SymVal.Matches]⟩
      | iter d =>
        cases d with
        | zero =>
          simp only [evalSymVal] at h
          cases hib : iterBind? with
          | none => rw [hib] at h; cases h
          | some eI =>
            rw [hib] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            exact ⟨eI.eval x q j, by simp [evalInt, SymTerm.evalVal, hiter eI hib], rfl⟩
        | succ d' =>
          simp only [evalSymVal] at h
          cases hfa : atoms.find? (fun p => symTermEq p.1 (.var (.iter (d' + 1)))) with
          | none => rw [hfa] at h; cases h
          | some p => rw [hfa] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; exact hlookupAtom hfa
      | tmapBytes mo =>
        simp only [evalSymVal] at h
        cases hlk : tmapVals.lookup mo with
        | none => rw [hlk] at h; cases h
        | some z =>
          rw [hlk] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hmem := list_mem_of_lookup_eq_some hlk
          exact ⟨z, by simp [evalInt, SymTerm.evalVal, htmaps (mo, z) hmem], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      | _ =>
        simp only [evalSymVal] at h
        cases hfa : atoms.find? (fun p => symTermEq p.1 _) with
        | none => rw [hfa] at h; cases h
        | some p => rw [hfa] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; exact hlookupAtom hfa
    | unknown =>
      simp only [evalSymVal] at h
      cases hfa : atoms.find? (fun p => symTermEq p.1 .unknown) with
      | none => rw [hfa] at h; cases h
      | some p => rw [hfa] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; exact hlookupAtom hfa
    | app1 f a =>
      unfold evalSymVal at h; dsimp only at h
      cases hfa : atoms.find? (fun p => symTermEq p.1 (.app1 f a)) with
      | some p => rw [hfa] at h; injection h with hv; subst hv; exact hlookupAtom hfa
      | none =>
        rw [hfa] at h
        cases hva : evalSymVal D tmapVals iterBind? atoms fuel a with
        | none => rw [hva] at h; cases h
        | some va =>
          rw [hva] at h
          obtain ⟨za, haEv, haM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel a va hva
          have hfallback : (if isTotalFn1 f then some SymVal.anyInt else none) = some v →
              ∃ z, evalInt env M₀ (.app1 f a) = some z ∧ v.Matches x q j tid z := by
            intro hf'
            by_cases ht : isTotalFn1 f = true
            · rw [if_pos ht] at hf'; injection hf' with hv; subst hv
              obtain ⟨r, hr⟩ := isTotalFn1_eval ht M₀ za
              refine ⟨r, ?_, trivial⟩
              unfold evalInt at haEv ⊢
              cases h1 : a.evalVal env M₀ with
              | none => rw [h1] at haEv; cases haEv
              | some u =>
                cases u with
                | int z' => rw [h1] at haEv; injection haEv with hz; subst hz; simp [SymTerm.evalVal, h1, hr]
                | _ => rw [h1] at haEv; cases haEv
            · rw [if_neg ht] at hf'; cases hf'
          cases f with
          | pnot =>
            dsimp only at h
            cases hca : va.asConst? with
            | some c =>
              rw [hca] at h; dsimp only at h; injection h with hv; subst hv
              have hzc := SymVal.asConst?_matches hca haM
              exact ⟨1 - c, evalInt_app1_pure haEv (by simp [Fn1.eval, hzc]) rfl,
                by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            | none =>
              rw [hca] at h
              cases va with
              | par e =>
                dsimp only at h; injection h with hv; subst hv
                exact ⟨1 - za, evalInt_app1_pure haEv (by simp [Fn1.eval]) rfl,
                  simplifyPar_matches (by rw [haM, Aff3.eval_add]; simp only [Aff3.eval, Aff3.const, zero_mul, zero_add]; omega)⟩
              | _ => exact hfallback h
          | iun op ty =>
            cases op with
            | not =>
              cases ty with
              | mk bs wd =>
                cases bs <;> cases wd <;> try exact hfallback h
                cases va with
                | aff e =>
                  dsimp only at h
                  by_cases hb : e.inBounds D (-2147483648) 2147483647 = true
                  · rw [if_pos hb] at h
                    cases hmk : mkResult32 D (e.neg.sub (Aff3.const 1)) with
                    | none => rw [hmk] at h; exact hfallback h
                    | some r =>
                      rw [hmk] at h; injection h with hv; subst hv
                      have hm := mkResult32_matches (tid := tid) hmk hD
                      rw [Aff3.eval_sub, Aff3.eval_neg] at hm
                      simp only [Aff3.eval, Aff3.const, zero_mul, zero_add] at hm
                      exact ⟨(-za - 1) % 2 ^ 32, evalInt_app1_pure haEv (by simp [Fn1.eval, Width.bits]) rfl,
                        by rw [haM]; exact hm⟩
                  · rw [if_neg hb] at h; exact hfallback h
                | _ => exact hfallback h
            | _ => exact hfallback h
          | cvt ss st sd dt dw =>
            cases ss <;> cases st <;> cases sd <;> cases dt <;> cases dw <;> try exact hfallback h
            dsimp only at h
            cases has : asSigned32 D va with
            | none => rw [has] at h; exact hfallback h
            | some e =>
              rw [has] at h; dsimp only at h
              by_cases hb : e.inBounds D 0 2147483647 = true
              · rw [if_pos hb] at h; injection h with hv; subst hv
                have htsMod : toSigned .w32 (za % 2 ^ 32) = e.eval x q j := (asSigned32_sound_both has hD haM).2
                obtain ⟨hlo, hhi⟩ := Aff3.inBounds_sound hb hD
                refine ⟨e.eval x q j, evalInt_app1_pure haEv ?_ rfl, rfl⟩
                simp only [Fn1.eval, Width.bits, ↓reduceIte, Bool.false_eq_true, false_and, Option.some.injEq]
                rw [htsMod, Int.emod_eq_of_lt hlo (by omega), Int.emod_eq_of_lt hlo (by omega)]
              · rw [if_neg hb] at h; exact hfallback h
          | _ => exact hfallback h
    | app2 f a b =>
      unfold evalSymVal at h; dsimp only at h
      cases hfa : atoms.find? (fun p => symTermEq p.1 (.app2 f a b)) with
      | some p => rw [hfa] at h; injection h with hv; subst hv; exact hlookupAtom hfa
      | none =>
        rw [hfa] at h; dsimp only at h
        cases hem : (match f, a, b with
          | .zbin .emod .int, .app2 (.zbin .add .int) a1 a2, .const 2 =>
            match evalSymVal D tmapVals iterBind? atoms fuel a1, evalSymVal D tmapVals iterBind? atoms fuel a2 with
            | some (.aff e1), some (.par e2) => some (simplifyPar (e1.add e2))
            | some (.par e1), some (.aff e2) => some (simplifyPar (e1.add e2))
            | some (.par e1), some (.par e2) => some (simplifyPar (e1.add e2))
            | some (.parOff o1 e1), some (.par e2) => some (simplifyPar ((o1.add e1).add e2))
            | some (.par e1), some (.parOff o2 e2) => some (simplifyPar (e1.add (o2.add e2)))
            | some (.parOff o1 e1), some (.aff e2) => some (simplifyPar ((o1.add e1).add e2))
            | some (.aff e1), some (.parOff o2 e2) => some (simplifyPar (e1.add (o2.add e2)))
            | some (.parOff o1 e1), some (.parOff o2 e2) => some (simplifyPar ((o1.add e1).add (o2.add e2)))
            | _, _ => none
          | _, _, _ => none) with
        | some r =>
          rw [hem] at h; injection h with hv; subst hv
          cases f <;> try (simp at hem)
          rename_i op ty; cases op <;> cases ty <;> try (simp at hem)
          cases a <;> try (simp at hem)
          rename_i fa a1 a2; cases fa <;> try (simp at hem)
          rename_i opa tya; cases opa <;> cases tya <;> try (simp at hem)
          cases b <;> try (simp at hem)
          rename_i cb; by_cases hcb2 : cb = 2
          · subst hcb2
            simp only at hem
            cases h1 : evalSymVal D tmapVals iterBind? atoms fuel a1 with
            | none => rw [h1] at hem; cases hem
            | some v1 =>
              cases h2 : evalSymVal D tmapVals iterBind? atoms fuel a2 with
              | none => rw [h1, h2] at hem; cases v1 <;> cases hem
              | some v2 =>
                rw [h1, h2] at hem
                obtain ⟨z1, hz1, hm1⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel a1 v1 h1
                obtain ⟨z2, hz2, hm2⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel a2 v2 h2
                have haddEv : evalInt env M₀ (.app2 (.zbin .add .int) a1 a2) = some (z1 + z2) :=
                  evalInt_app2_pure hz1 hz2 (by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds])
                have h2Ev : evalInt env M₀ (.const 2) = some 2 := by simp [evalInt, SymTerm.evalVal]
                have hmodEv : evalInt env M₀ (.app2 (.zbin .emod .int) (.app2 (.zbin .add .int) a1 a2) (.const 2)) =
                    some ((z1 + z2) % 2) :=
                  evalInt_app2_pure haddEv h2Ev (by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds])
                cases v1 <;> cases v2 <;> try (cases hem; done)
                all_goals
                  injection hem with hr; subst hr
                  exact ⟨(z1 + z2) % 2, hmodEv, simplifyPar_matches (by simp only [SymVal.Matches] at hm1 hm2; simp only [Aff3.eval_add]; rw [hm1, hm2]; omega)⟩
          · cases cb with
            | ofNat n =>
              cases n with
              | zero => simp at hem
              | succ n =>
                cases n with
                | zero => simp at hem
                | succ n =>
                  cases n with
                  | zero => exact absurd rfl hcb2
                  | succ _ => cases hem
            | negSucc _ => simp at hem
        | none =>
          rw [hem] at h
          cases hva : evalSymVal D tmapVals iterBind? atoms fuel a with
          | none => rw [hva] at h; cases h
          | some va =>
            cases hvb : evalSymVal D tmapVals iterBind? atoms fuel b with
            | none => rw [hva, hvb] at h; cases h
            | some vb =>
              rw [hva, hvb] at h
              obtain ⟨za, haEv, haM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel a va hva
              obtain ⟨zb, hbEv, hbM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel b vb hvb
              have hfallback2 : (if isTotalFn2 f then some SymVal.anyInt else none) = some v →
                  ∃ z, evalInt env M₀ (.app2 f a b) = some z ∧ v.Matches x q j tid z := by
                intro hf'
                by_cases ht : isTotalFn2 f = true
                · rw [if_pos ht] at hf'; injection hf' with hv; subst hv
                  obtain ⟨r, hr⟩ := isTotalFn2_eval ht env M₀ za zb
                  exact ⟨r, evalInt_app2_pure haEv hbEv hr, trivial⟩
                · rw [if_neg ht] at hf'; cases hf'
              dsimp only at h
              cases hfn : evalSymFn2 D f va vb with
              | some r =>
                rw [hfn] at h; injection h with hv; subst hv
                obtain ⟨zr, hzr, hmr⟩ := evalSymFn2_sound (env := env) (M₀ := M₀) hD haM hbM hfn
                exact ⟨zr, evalInt_app2_pure haEv hbEv hzr, hmr⟩
              | none =>
                rw [hfn] at h; exact hfallback2 h
    | app3 f c a b =>
      cases f with
      | selp =>
        unfold evalSymVal at h; dsimp only at h
        cases hfa : atoms.find? (fun p => symTermEq p.1 (.app3 .selp c a b)) with
        | some p => rw [hfa] at h; injection h with hv; subst hv; exact hlookupAtom hfa
        | none =>
          rw [hfa] at h
          cases hvc : evalSymVal D tmapVals iterBind? atoms fuel c with
          | none => rw [hvc] at h; cases h
          | some vc =>
            rw [hvc] at h; dsimp only at h
            obtain ⟨zc, hcEv, hcM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel c vc hvc
            have hsp := evalInt_selp (a := a) (b := b) hcEv
            cases hcc : vc.asConst? with
            | some cc =>
              rw [hcc] at h; have hzc := SymVal.asConst?_matches hcc hcM
              by_cases hc1 : cc = 1
              · subst hc1
                obtain ⟨za, haEv, haM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel a v h
                exact ⟨za, by rw [hsp, if_pos hzc]; exact haEv, haM⟩
              · have hm : (match some cc with | some 1 => evalSymVal D tmapVals iterBind? atoms fuel a | some _ => evalSymVal D tmapVals iterBind? atoms fuel b | none => none) =
                    evalSymVal D tmapVals iterBind? atoms fuel b := by
                  cases cc with
                  | ofNat n =>
                    cases n with
                    | zero => rfl
                    | succ n => cases n with | zero => exact absurd rfl hc1 | succ _ => rfl
                  | negSucc _ => rfl
                have h' : evalSymVal D tmapVals iterBind? atoms fuel b = some v := by
                  cases cc with
                  | ofNat n =>
                    cases n with
                    | zero => exact h
                    | succ n => cases n with | zero => exact absurd rfl hc1 | succ _ => exact h
                  | negSucc _ => exact h
                obtain ⟨zb, hbEv, hbM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel b v h'
                exact ⟨zb, by rw [hsp, if_neg (by omega)]; exact hbEv, hbM⟩
            | none =>
              rw [hcc] at h; dsimp only at h
              cases hva : evalSymVal D tmapVals iterBind? atoms fuel a with
              | none => rw [hva] at h; cases h
              | some va =>
                cases hvb : evalSymVal D tmapVals iterBind? atoms fuel b with
                | none => rw [hva, hvb] at h; cases h
                | some vb =>
                  rw [hva, hvb] at h; dsimp only at h
                  obtain ⟨za, haEv, haM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel a va hva
                  obtain ⟨zb, hbEv, hbM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel b vb hvb
                  cases vc with
                  | par ec =>
                    dsimp only at h; injection h with hv; subst hv
                    refine ⟨if zc = 1 then za else zb, ?_, evalSelpOnPar_sound hcM haM hbM⟩
                    by_cases hz1 : zc = 1 <;> simp [hsp, hz1, haEv, hbEv]
                  | _ =>
                    dsimp only at h; injection h with hv; subst hv
                    by_cases hz1 : zc = 1
                    · exact ⟨za, by rw [hsp, if_pos hz1]; exact haEv, trivial⟩
                    · exact ⟨zb, by rw [hsp, if_neg hz1]; exact hbEv, trivial⟩
      | _ =>
        unfold evalSymVal at h; dsimp only at h
        cases hfa : atoms.find? (fun p => symTermEq p.1 _) with
        | none => rw [hfa] at h; cases h
        | some p => rw [hfa] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; exact hlookupAtom hfa

/-! ## 4. Linear-Time Shared-Subterm Atom Extension (`extendAtoms`) -/

def extendAtoms (D : AffDom) (tmapVals : List (Nat × ℤ)) (iterBind? : Option Aff3) (fuel : Nat)
    (atoms : List (SymTerm × SymVal)) : List SymTerm → Option (List (SymTerm × SymVal))
  | [] => some atoms
  | t :: rest =>
    match evalSymVal D tmapVals iterBind? atoms fuel t with
    | some v => extendAtoms D tmapVals iterBind? fuel ((t, v) :: atoms) rest
    | none => none

theorem extendAtoms_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {iterBind? : Option Aff3} {fuel : Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : ℤ} {q j tid : Nat}
    (hD : D.Holds x q j)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hiter : ∀ eI, iterBind? = some eI → env (.iter 0) = some (.int (eI.eval x q j)))
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2)) :
    ∀ (shared : List SymTerm) (atoms atoms' : List (SymTerm × SymVal)),
      AtomsSound env M₀ x q j tid atoms →
      extendAtoms D tmapVals iterBind? fuel atoms shared = some atoms' →
      AtomsSound env M₀ x q j tid atoms'
  | [], atoms, atoms', ha, he => by
    unfold extendAtoms at he; injection he with h; subst h; exact ha
  | t :: rest, atoms, atoms', ha, he => by
    unfold extendAtoms at he
    cases hv : evalSymVal D tmapVals iterBind? atoms fuel t with
    | none => rw [hv] at he; cases he
    | some v =>
      rw [hv] at he
      have htv := evalSymVal_sound hD htid hiter htmaps ha fuel t v hv
      have ha' : AtomsSound env M₀ x q j tid ((t, v) :: atoms) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact htv
        · exact ha p hp'
      exact extendAtoms_sound hD htid hiter htmaps rest ((t, v) :: atoms) atoms' ha' he

/-! ## 5. General `DlfSummary` → `AffSpec` Structural Matcher & Soundness -/

def aff3EqAff (e : Aff3) (a : Aff) : Bool :=
  e.aX == 0 && e.aQ == a.aQ && e.aJ == a.aJ && e.aC == a.aC

private theorem aff3EqAff_sound {e : Aff3} {a : Aff} (h : aff3EqAff e a = true)
    (x : ℤ) (q j : Nat) : e.eval x q j = a.eval q j := by
  unfold aff3EqAff at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp [Aff3.eval, Aff.eval, h.1.1.1, h.1.1.2, h.1.2, h.2]

def parMatchesNum (v : SymVal) (num : Aff) : Bool :=
  match v with
  | .aff e | .par e =>
    e.aX % 2 == 0 && (e.aQ - num.aQ) % 2 == 0 && (e.aJ - num.aJ) % 2 == 0 && (e.aC - num.aC) % 2 == 0
  | _ => false

private theorem parMatchesNum_sound {v : SymVal} {num : Aff} (h : parMatchesNum v num = true)
    {x : ℤ} {q j tid : Nat} {z : ℤ} (hm : v.Matches x q j tid z) :
    (z % 2).toNat = ((num.eval q j) % 2).toNat := by
  have hmodEq : ∀ (e : Aff3),
      e.aX % 2 = 0 → (e.aQ - num.aQ) % 2 = 0 → (e.aJ - num.aJ) % 2 = 0 → (e.aC - num.aC) % 2 = 0 →
      e.eval x q j % 2 = num.eval q j % 2 := by
    intro e hX hQ hJ hC
    have h1 : e.aX = 2 * (e.aX / 2) := by omega
    have h2 : e.aQ = num.aQ + 2 * ((e.aQ - num.aQ) / 2) := by omega
    have h3 : e.aJ = num.aJ + 2 * ((e.aJ - num.aJ) / 2) := by omega
    have h4 : e.aC = num.aC + 2 * ((e.aC - num.aC) / 2) := by omega
    have hlin : e.eval x q j = num.eval q j + 2 * ((e.aX / 2) * x + ((e.aQ - num.aQ) / 2) * (q : ℤ) + ((e.aJ - num.aJ) / 2) * (j : ℤ) + (e.aC - num.aC) / 2) := by
      unfold Aff3.eval Aff.eval
      conv_lhs => rw [h1, h2, h3, h4]
      ring
    rw [hlin, Int.add_mul_emod_self_left]
  cases v with
  | aff e =>
    unfold parMatchesNum at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [SymVal.Matches] at hm; rw [hm, hmodEq e h.1.1.1 h.1.1.2 h.1.2 h.2]
  | par e =>
    unfold parMatchesNum at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [SymVal.Matches] at hm
    rw [hm, Int.emod_emod_of_dvd _ (dvd_refl _), hmodEq e h.1.1.1 h.1.1.2 h.1.2 h.2]
  | _ => simp [parMatchesNum] at h

/-- Warp handling mode for `PipeBridge`:
- `none`: `explicitWarpSync = false` (`.warpSyncNum` is a no-op, matching `evalItems`).
- `some none`: `explicitWarpSync = true` on a multi-warp group (`.warpSyncNum` rejected).
- `some (some w)`: `explicitWarpSync = true` on a single-warp group with `∀ t ∈ threads, t / 32 = w`. -/
def groupWarpMode (explicitWarp : Bool) (threads : List Nat) : Option (Option Nat) :=
  if !explicitWarp then none
  else
    match threads.head? with
    | some t0 =>
      let w := t0 / 32
      if threads.all (· / 32 == w) then some (some w) else some none
    | none => some none

private def WarpModeMatches (warpMode : Option (Option Nat)) (warpTid? : Option Nat) (tid : Nat) : Prop :=
  (warpMode = none ∧ warpTid? = none) ∨
  (∃ w, warpMode = some (some w) ∧ warpTid? = some tid ∧ tid / 32 = w) ∨
  (warpMode = some none ∧ warpTid? = some tid)

private theorem groupWarpMode_matches (explicitWarp : Bool) (threads : List Nat) {t : Nat}
    (htMem : t ∈ threads) :
    WarpModeMatches (groupWarpMode explicitWarp threads) (if explicitWarp then some t else none) t := by
  cases explicitWarp with
  | false => left; exact ⟨rfl, rfl⟩
  | true =>
    unfold groupWarpMode; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hhd : threads with
    | nil => rw [hhd] at htMem; cases htMem
    | cons t0 rest =>
      simp only [List.head?_cons]
      by_cases hall : (t0 :: rest).all (· / 32 == t0 / 32) = true
      · rw [if_pos hall]; right; left
        refine ⟨t0 / 32, rfl, rfl, ?_⟩
        rw [hhd] at htMem
        exact beq_iff_eq.mp (List.all_eq_true.mp hall t htMem)
      · rw [if_neg hall]; right; right; exact ⟨rfl, rfl⟩

def matchSyncOp (D : AffDom) (tmapVals : List (Nat × ℤ)) (iterBind? : Option Aff3) (fuel : Nat)
    (atoms : List (SymTerm × SymVal)) (guard : SymTerm) (op : SyncOpSym) (numTerm : SymTerm)
    (warpMode : Option (Option Nat) := none) :
    Option (List AffOp → Option (List AffOp)) :=
  match evalSymVal D tmapVals iterBind? atoms fuel guard with
  | none => none
  | some vg =>
    match vg.asConst? with
    | none => none
    | some 0 => some (fun rem => some rem)
    | some 1 =>
      match op with
      | .warpCollective _ _ | .wgCommit _ | .mbarExpectTx _ _ =>
        some (fun rem => some rem)
      | .warpSyncNum objIdx _ =>
        match warpMode with
        | none => some (fun rem => some rem)
        | some none => none
        | some (some w) =>
          match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
          | some (.aff eN) =>
            some fun
              | .contrib o₁ amt num₁ _ :: .waitRound o₂ num₂ _ :: rest =>
                if o₁ == warpObjId w objIdx && amt == 1 && o₂ == warpObjId w objIdx &&
                   aff3EqAff eN num₁ && aff3EqAff eN num₂ then some rest else none
              | _ => none
          | _ => none
      | .barArrive id _ =>
        match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
        | some (.aff eN) =>
          some fun
            | .contrib o amt num _ :: rest =>
              if o == barObjId id && amt == 1 && aff3EqAff eN num then some rest else none
            | _ => none
        | _ => none
      | .barSyncAt id _ | .barSyncNum id _ =>
        match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
        | some (.aff eN) =>
          some fun
            | .contrib o₁ amt num₁ _ :: .waitRound o₂ num₂ _ :: rest =>
              if o₁ == barObjId id && amt == 1 && o₂ == barObjId id &&
                 aff3EqAff eN num₁ && aff3EqAff eN num₂ then some rest else none
            | _ => none
        | _ => none
      | .mbarArrive b c _ _ =>
        match evalSymVal D tmapVals iterBind? atoms fuel c, evalSymVal D tmapVals iterBind? atoms fuel numTerm with
        | some vc, some (.aff eN) =>
          match vc.asConst? with
          | some amtZ =>
            let amt := max 1 amtZ.toNat
            some fun
              | .contrib o a num _ :: rest =>
                if o == mbarObjId b && a == amt && aff3EqAff eN num then some rest else none
              | _ => none
          | none => none
        | _, _ => none
      | .mbarWaitParity b par =>
        match evalSymVal D tmapVals iterBind? atoms fuel par, evalSymVal D tmapVals iterBind? atoms fuel numTerm with
        | some vp, some (.aff eN) =>
          some fun
            | .waitParity o _ num _ :: rest =>
              if o == mbarObjId b && aff3EqAff eN num && parMatchesNum vp num then some rest else none
            | _ => none
        | _, _ => none
      | .tmaLoadAt b slotTerm bytesTerm =>
        match evalSymVal D tmapVals iterBind? atoms fuel slotTerm,
              evalSymVal D tmapVals iterBind? atoms fuel bytesTerm,
              evalSymVal D tmapVals iterBind? atoms fuel numTerm with
        | some (.slot sb ss), some vb, some (.aff eN) =>
          match vb.asConst? with
          | some byZ =>
            let bytes := max 1 byZ.toNat
            some fun
              | .tmaCopy o sb' ss' byts' num _ :: rest =>
                if o == mbarObjId b && sb == sb' && ss == ss' && bytes == byts' && aff3EqAff eN num then
                  some rest
                else none
              | _ => none
          | none => none
        | _, _, _ => none
      | .wgIssue w =>
        match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
        | some (.aff eN) =>
          some fun
            | .wgIssue w' rd _ :: rest =>
              if w == w' && aff3EqAff eN rd then some rest else none
            | _ => none
        | _ => none
      | .wgWait w _ =>
        match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
        | some (.aff eN) =>
          some fun
            | .wgWait w' rd _ :: rest =>
              if w == w' && aff3EqAff eN rd then some rest else none
            | _ => none
        | _ => none
      | _ => none
    | some _ => some (fun rem => some rem)

def matchOpsOnly (D : AffDom) (tmapVals : List (Nat × ℤ)) (iterBind? : Option Aff3) (fuel : Nat)
    (atoms : List (SymTerm × SymVal)) (warpMode : Option (Option Nat) := none) :
    List SyncItemSummary → List AffOp → Option (List AffOp)
  | [], rem => some rem
  | .op _ _ guard op numTerm :: rest, rem =>
    match matchSyncOp D tmapVals iterBind? fuel atoms guard op numTerm warpMode with
    | none => none
    | some f =>
      match f rem with
      | none => none
      | some rem' => matchOpsOnly D tmapVals iterBind? fuel atoms warpMode rest rem'
  | .loop .. :: _, _ => none

private theorem iterListEnv_nil {𝕜 : Type} (env : Var → Option (Val 𝕜)) :
    iterListEnv env [] = env :=
  funext fun v => by cases v <;> rfl

private theorem evalItemsOpt_append {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (warpTid? : Option Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (iters : List (Nat × Nat))
    (xs ys : List SyncItemSummary) :
    DlfSummary.evalItemsOpt warpTid? env M₀ iters (xs ++ ys) =
      let r1 := DlfSummary.evalItemsOpt warpTid? env M₀ iters xs
      let r2 := DlfSummary.evalItemsOpt warpTid? env M₀ iters ys
      (r1.1 ++ r2.1, r1.2 ++ r2.2) := by
  induction xs with
  | nil => simp [DlfSummary.evalItemsOpt]
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append, DlfSummary.evalItemsOpt, ih, List.append_assoc]

private theorem matchOpsOnly_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {iterBind? : Option Aff3} {fuel : Nat}
    {atoms : List (SymTerm × SymVal)} {warpMode : Option (Option Nat)} {warpTid? : Option Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : ℤ} {q j tid : Nat}
    (hD : D.Holds x q j)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hwarp : WarpModeMatches warpMode warpTid? tid)
    (hiter : ∀ eI, iterBind? = some eI → env (.iter 0) = some (.int (eI.eval x q j)))
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2))
    (hatoms : AtomsSound env M₀ x q j tid atoms) :
    ∀ (items : List SyncItemSummary) (rem rem' : List AffOp),
      matchOpsOnly D tmapVals iterBind? fuel atoms warpMode items rem = some rem' →
      ∃ pfx : List AffOp, rem = pfx ++ rem' ∧
        let ev := DlfSummary.evalItemsOpt warpTid? env M₀ [] items
        (∀ p ∈ ev.1, p.2.2 = false) ∧
        ev.1.map (fun p => (p.1, p.2.1)) = (evalAffOps tid q j pfx).1 ∧
        ev.2 = (evalAffOps tid q j pfx).2
  | [], rem, rem', h => by
    unfold matchOpsOnly at h; injection h with hr; subst hr
    exact ⟨[], by simp, by simp [DlfSummary.evalItemsOpt], by simp [DlfSummary.evalItemsOpt, evalAffOps],
      by simp [DlfSummary.evalItemsOpt, evalAffOps]⟩
  | .loop .. :: _, _, _, h => by simp [matchOpsOnly] at h
  | .op site place guard op numTerm :: rest, rem, rem', h => by
    unfold matchOpsOnly at h
    cases hm : matchSyncOp D tmapVals iterBind? fuel atoms guard op numTerm warpMode with
    | none => rw [hm] at h; cases h
    | some f =>
      rw [hm] at h; dsimp only at h
      cases hf : f rem with
      | none => rw [hf] at h; cases h
      | some rem1 =>
        rw [hf] at h; dsimp only at h
        obtain ⟨pfxR, hrem1, hnfR, hactR, hcpR⟩ :=
          matchOpsOnly_sound hD htid hwarp hiter htmaps hatoms rest rem1 rem' h
        have hone : ∃ pfx1 : List AffOp, rem = pfx1 ++ rem1 ∧
            let cur := DlfSummary.evalItemsOpt warpTid? env M₀ [] [.op site place guard op numTerm]
            (∀ p ∈ cur.1, p.2.2 = false) ∧
            cur.1.map (fun p => (p.1, p.2.1)) = (evalAffOps tid q j pfx1).1 ∧
            cur.2 = (evalAffOps tid q j pfx1).2 := by
          unfold matchSyncOp at hm
          cases hvg : evalSymVal D tmapVals iterBind? atoms fuel guard with
          | none => rw [hvg] at hm; cases hm
          | some vg =>
            rw [hvg] at hm
            obtain ⟨zg, hgEv, hgM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel guard vg hvg
            have henvI : iterListEnv env [] = env := iterListEnv_nil env
            dsimp only at hm
            cases hcg : vg.asConst? with
            | none => rw [hcg] at hm; cases hm
            | some cg =>
              rw [hcg] at hm; have hzg := SymVal.asConst?_matches hcg hgM
              by_cases hcg1 : cg = 1
              · subst hcg1
                have hg1 : (evalInt (iterListEnv env []) M₀ guard != some 1) = false := by
                  rw [henvI, hgEv, hzg]; rfl
                cases op with
                | warpCollective _ _ | wgCommit _ | mbarExpectTx _ _ =>
                  injection hm with hfEq; subst hfEq
                  dsimp only at hf; injection hf with hrEq; subst hrEq
                  exact ⟨[], rfl, by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1], by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps], by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps]⟩
                | warpSyncNum objIdx _ =>
                  rcases hwarp with ⟨rfl, rfl⟩ | ⟨w, rfl, rfl, hdiv⟩ | ⟨rfl, rfl⟩
                  · dsimp only at hm; injection hm with hfEq; subst hfEq
                    dsimp only at hf; injection hf with hrEq; subst hrEq
                    exact ⟨[], rfl, by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1], by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps], by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps]⟩
                  · dsimp only at hm
                    cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
                    | none => rw [hvn] at hm; cases hm
                    | some vn =>
                      cases vn with
                      | aff eN =>
                        rw [hvn] at hm; injection hm with hfEq; subst hfEq
                        obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff eN) hvn
                        cases rem with
                        | nil => cases hf
                        | cons h1 tl1 =>
                          cases h1 <;> try cases hf
                          cases tl1 with
                          | nil => cases hf
                          | cons h2 tl2 =>
                            cases h2 <;> try cases hf
                            rename_i o1 amt num1 r1 o2 num2 r2
                            dsimp only at hf
                            by_cases hc : (o1 == warpObjId w objIdx && amt == 1 && o2 == warpObjId w objIdx && aff3EqAff eN num1 && aff3EqAff eN num2) = true
                            · rw [if_pos hc] at hf; injection hf with htl; subst htl
                              simp only [Bool.and_eq_true, beq_iff_eq] at hc
                              obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ha1⟩, ha2⟩ := hc
                              have h1Eq : zn = num1.eval q j := by rw [hnM]; exact aff3EqAff_sound ha1 x q j
                              have h2Eq : zn = num2.eval q j := by rw [hnM]; exact aff3EqAff_sound ha2 x q j
                              exact ⟨[.contrib (warpObjId w objIdx) 1 num1 r1, .waitRound (warpObjId w objIdx) num2 r2], rfl,
                                by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1],
                                by simp [DlfSummary.evalItemsOpt, hg1, henvI, hgEv, hzg, hnEv, hdiv, h1Eq, h2Eq, evalAffOps, AffOp.evalAct, h1Eq.symm.trans h2Eq],
                                by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps, AffOp.evalAct]⟩
                            · rw [if_neg hc] at hf; cases hf
                      | _ => rw [hvn] at hm; cases hm
                  · dsimp only at hm; cases hm
                | barArrive id _ =>
                  dsimp only at hm
                  cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
                  | none => rw [hvn] at hm; cases hm
                  | some vn =>
                    cases vn with
                    | aff eN =>
                      rw [hvn] at hm; injection hm with hfEq; subst hfEq
                      obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff eN) hvn
                      cases rem with
                      | nil => cases hf
                      | cons hd tl =>
                        cases hd <;> try cases hf
                        rename_i o amt num rk
                        dsimp only at hf
                        by_cases hc : (o == barObjId id && amt == 1 && aff3EqAff eN num) = true
                        · rw [if_pos hc] at hf; injection hf with htl; subst htl
                          simp only [Bool.and_eq_true, beq_iff_eq] at hc
                          obtain ⟨⟨rfl, rfl⟩, haff⟩ := hc
                          have hnumEq : zn = num.eval q j := by rw [hnM]; exact aff3EqAff_sound haff x q j
                          exact ⟨[.contrib (barObjId id) 1 num rk], rfl,
                            by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1], by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, henvI, hnEv, hnumEq, evalAffOps, AffOp.evalAct],
                            by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps, AffOp.evalAct]⟩
                        · rw [if_neg hc] at hf; cases hf
                    | _ => rw [hvn] at hm; cases hm
                | barSyncAt id _ =>
                  dsimp only at hm
                  cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
                  | none => rw [hvn] at hm; cases hm
                  | some vn =>
                    cases vn with
                    | aff eN =>
                      rw [hvn] at hm; injection hm with hfEq; subst hfEq
                      obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff eN) hvn
                      cases rem with
                      | nil => cases hf
                      | cons h1 tl1 =>
                        cases h1 <;> try cases hf
                        cases tl1 with
                        | nil => cases hf
                        | cons h2 tl2 =>
                          cases h2 <;> try cases hf
                          rename_i o₁ amt num₁ rk₁ o₂ num₂ rk₂
                          dsimp only at hf
                          by_cases hc : (o₁ == barObjId id && amt == 1 && o₂ == barObjId id && aff3EqAff eN num₁ && aff3EqAff eN num₂) = true
                          · rw [if_pos hc] at hf; injection hf with htl; subst htl
                            simp only [Bool.and_eq_true, beq_iff_eq] at hc
                            obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, haff1⟩, haff2⟩ := hc
                            have h1Eq : zn = num₁.eval q j := by rw [hnM]; exact aff3EqAff_sound haff1 x q j
                            have h2Eq : zn = num₂.eval q j := by rw [hnM]; exact aff3EqAff_sound haff2 x q j
                            exact ⟨[.contrib (barObjId id) 1 num₁ rk₁, .waitRound (barObjId id) num₂ rk₂], rfl,
                              by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1], by simp [DlfSummary.evalItemsOpt, hg1, henvI, hgEv, hzg, hnEv, h1Eq, h2Eq, evalAffOps, AffOp.evalAct, h1Eq.symm.trans h2Eq],
                              by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps, AffOp.evalAct]⟩
                          · rw [if_neg hc] at hf; cases hf
                    | _ => rw [hvn] at hm; cases hm
                | barSyncNum id _ =>
                  dsimp only at hm
                  cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
                  | none => rw [hvn] at hm; cases hm
                  | some vn =>
                    cases vn with
                    | aff eN =>
                      rw [hvn] at hm; injection hm with hfEq; subst hfEq
                      obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff eN) hvn
                      cases rem with
                      | nil => cases hf
                      | cons h1 tl1 =>
                        cases h1 <;> try cases hf
                        cases tl1 with
                        | nil => cases hf
                        | cons h2 tl2 =>
                          cases h2 <;> try cases hf
                          rename_i o₁ amt num₁ rk₁ o₂ num₂ rk₂
                          dsimp only at hf
                          by_cases hc : (o₁ == barObjId id && amt == 1 && o₂ == barObjId id && aff3EqAff eN num₁ && aff3EqAff eN num₂) = true
                          · rw [if_pos hc] at hf; injection hf with htl; subst htl
                            simp only [Bool.and_eq_true, beq_iff_eq] at hc
                            obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, haff1⟩, haff2⟩ := hc
                            have h1Eq : zn = num₁.eval q j := by rw [hnM]; exact aff3EqAff_sound haff1 x q j
                            have h2Eq : zn = num₂.eval q j := by rw [hnM]; exact aff3EqAff_sound haff2 x q j
                            exact ⟨[.contrib (barObjId id) 1 num₁ rk₁, .waitRound (barObjId id) num₂ rk₂], rfl,
                              by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1], by simp [DlfSummary.evalItemsOpt, hg1, henvI, hgEv, hzg, hnEv, h1Eq, h2Eq, evalAffOps, AffOp.evalAct, h1Eq.symm.trans h2Eq],
                              by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps, AffOp.evalAct]⟩
                          · rw [if_neg hc] at hf; cases hf
                    | _ => rw [hvn] at hm; cases hm
                | mbarArrive b c tx _ =>
                  dsimp only at hm
                  cases hvc : evalSymVal D tmapVals iterBind? atoms fuel c with
                  | none => rw [hvc] at hm; cases hm
                  | some vc =>
                    cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
                    | none => rw [hvc, hvn] at hm; cases hm
                    | some vn =>
                      cases vn with
                      | aff eN =>
                        rw [hvc, hvn] at hm; dsimp only at hm
                        cases hca : vc.asConst? with
                        | none => rw [hca] at hm; cases hm
                        | some amtZ =>
                          rw [hca] at hm; injection hm with hfEq; subst hfEq
                          obtain ⟨zc, hcEv, hcM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel c vc hvc
                          obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff eN) hvn
                          have hzc := SymVal.asConst?_matches hca hcM
                          cases rem with
                          | nil => cases hf
                          | cons hd tl =>
                            cases hd <;> try cases hf
                            rename_i o a num rk
                            dsimp only at hf
                            by_cases hc : (o == mbarObjId b && a == max 1 amtZ.toNat && aff3EqAff eN num) = true
                            · rw [if_pos hc] at hf; injection hf with htl; subst htl
                              simp only [Bool.and_eq_true, beq_iff_eq] at hc
                              obtain ⟨⟨rfl, rfl⟩, haff⟩ := hc
                              have hnumEq : zn = num.eval q j := by rw [hnM]; exact aff3EqAff_sound haff x q j
                              exact ⟨[.contrib (mbarObjId b) (max 1 amtZ.toNat) num rk], rfl,
                                by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1], by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, henvI, hcEv, hzc, hnEv, hnumEq, evalAffOps, AffOp.evalAct],
                                by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps, AffOp.evalAct]⟩
                            · rw [if_neg hc] at hf; cases hf
                      | _ => rw [hvc, hvn] at hm; cases hm
                | mbarWaitParity b par =>
                  dsimp only at hm
                  cases hvp : evalSymVal D tmapVals iterBind? atoms fuel par with
                  | none => rw [hvp] at hm; cases hm
                  | some vp =>
                    cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
                    | none => rw [hvp, hvn] at hm; cases hm
                    | some vn =>
                      cases vn with
                      | aff eN =>
                        rw [hvp, hvn] at hm; injection hm with hfEq; subst hfEq
                        obtain ⟨zp, hpEv, hpM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel par vp hvp
                        obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff eN) hvn
                        cases rem with
                        | nil => cases hf
                        | cons hd tl =>
                          cases hd <;> try cases hf
                          rename_i o p' num rk
                          dsimp only at hf
                          by_cases hc : (o == mbarObjId b && aff3EqAff eN num && parMatchesNum vp num) = true
                          · rw [if_pos hc] at hf; injection hf with htl; subst htl
                            simp only [Bool.and_eq_true, beq_iff_eq] at hc
                            obtain ⟨⟨rfl, haff⟩, hpm⟩ := hc
                            have hnumEq : zn = num.eval q j := by rw [hnM]; exact aff3EqAff_sound haff x q j
                            have hparEq := parMatchesNum_sound hpm hpM
                            exact ⟨[.waitParity (mbarObjId b) p' num rk], rfl,
                              by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1], by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, henvI, hpEv, hparEq, hnEv, hnumEq, evalAffOps, AffOp.evalAct],
                              by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps, AffOp.evalAct]⟩
                          · rw [if_neg hc] at hf; cases hf
                      | _ => rw [hvp, hvn] at hm; cases hm
                | tmaLoadAt b slotTerm bytesTerm =>
                  dsimp only at hm
                  cases hvs : evalSymVal D tmapVals iterBind? atoms fuel slotTerm with
                  | none => rw [hvs] at hm; cases hm
                  | some vs =>
                    cases vs with
                    | slot sb ss =>
                      cases hvb : evalSymVal D tmapVals iterBind? atoms fuel bytesTerm with
                      | none => rw [hvs, hvb] at hm; cases hm
                      | some vb =>
                        cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
                        | none => rw [hvs, hvb, hvn] at hm; cases hm
                        | some vn =>
                          cases vn with
                          | aff eN =>
                            rw [hvs, hvb, hvn] at hm; dsimp only at hm
                            cases hcb : vb.asConst? with
                            | none => rw [hcb] at hm; cases hm
                            | some byZ =>
                              rw [hcb] at hm; injection hm with hfEq; subst hfEq
                              obtain ⟨zs, hsEv, hsM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel slotTerm (.slot sb ss) hvs
                              obtain ⟨zb, hbEv, hbM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel bytesTerm vb hvb
                              obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff eN) hvn
                              have hzb := SymVal.asConst?_matches hcb hbM
                              cases rem with
                              | nil => cases hf
                              | cons hd tl =>
                                cases hd <;> try cases hf
                                rename_i o sb' ss' byts' num rk
                                dsimp only at hf
                                by_cases hc : (o == mbarObjId b && sb == sb' && ss == ss' && max 1 byZ.toNat == byts' && aff3EqAff eN num) = true
                                · rw [if_pos hc] at hf; injection hf with htl; subst htl
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hby⟩, haff⟩ := hc
                                  have hnumEq : zn = num.eval q j := by rw [hnM]; exact aff3EqAff_sound haff x q j
                                  have hslNat : zs.toNat = sb + tid + ss * j := by
                                    simp only [SymVal.Matches] at hsM; omega
                                  exact ⟨[.tmaCopy (mbarObjId b) sb ss byts' num rk], rfl,
                                    by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1],
                                    by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, henvI, hsEv, hslNat, evalAffOps, AffOp.evalAct],
                                    by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, henvI, hsEv, hslNat, hbEv, hzb, hby, hnEv, hnumEq, evalAffOps, AffOp.evalAct]⟩
                                · rw [if_neg hc] at hf; cases hf
                          | _ => rw [hvs, hvb, hvn] at hm; cases hm
                    | _ => rw [hvs] at hm; cases hm
                | wgIssue w =>
                  dsimp only at hm
                  cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
                  | none => rw [hvn] at hm; cases hm
                  | some vn =>
                    cases vn with
                    | aff eN =>
                      rw [hvn] at hm; injection hm with hfEq; subst hfEq
                      obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff eN) hvn
                      cases rem with
                      | nil => cases hf
                      | cons hd tl =>
                        cases hd <;> try cases hf
                        rename_i w' rd rk
                        dsimp only at hf
                        by_cases hc : (w == w' && aff3EqAff eN rd) = true
                        · rw [if_pos hc] at hf; injection hf with htl; subst htl
                          simp only [Bool.and_eq_true, beq_iff_eq] at hc
                          obtain ⟨rfl, haff⟩ := hc
                          have hnumEq : zn = rd.eval q j := by rw [hnM]; exact aff3EqAff_sound haff x q j
                          exact ⟨[.wgIssue w rd rk], rfl,
                            by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1], by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, henvI, hnEv, hnumEq, evalAffOps, AffOp.evalAct],
                            by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps, AffOp.evalAct]⟩
                        · rw [if_neg hc] at hf; cases hf
                    | _ => rw [hvn] at hm; cases hm
                | wgWait w keep =>
                  dsimp only at hm
                  cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
                  | none => rw [hvn] at hm; cases hm
                  | some vn =>
                    cases vn with
                    | aff eN =>
                      rw [hvn] at hm; injection hm with hfEq; subst hfEq
                      obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff eN) hvn
                      cases rem with
                      | nil => cases hf
                      | cons hd tl =>
                        cases hd <;> try cases hf
                        rename_i w' rd rk
                        dsimp only at hf
                        by_cases hc : (w == w' && aff3EqAff eN rd) = true
                        · rw [if_pos hc] at hf; injection hf with htl; subst htl
                          simp only [Bool.and_eq_true, beq_iff_eq] at hc
                          obtain ⟨rfl, haff⟩ := hc
                          have hnumEq : zn = rd.eval q j := by rw [hnM]; exact aff3EqAff_sound haff x q j
                          exact ⟨[.wgWait w rd rk], rfl,
                            by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1], by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, henvI, hnEv, hnumEq, evalAffOps, AffOp.evalAct],
                            by simp [DlfSummary.evalItemsOpt, henvI, hgEv, hzg, hg1, evalAffOps, AffOp.evalAct]⟩
                        · rw [if_neg hc] at hf; cases hf
                    | _ => rw [hvn] at hm; cases hm
                | _ => simp at hm
              · have hg0 : (evalInt (iterListEnv env []) M₀ guard != some 1) = true := by
                  rw [henvI, hgEv, hzg]
                  simp only [bne_iff_ne, ne_eq, Option.some.injEq]; exact hcg1
                have hmf : f = (fun rem => some rem) := by
                  cases cg with
                  | ofNat n =>
                    cases n with
                    | zero => injection hm with h'; exact h'.symm
                    | succ n => cases n with | zero => exact absurd rfl hcg1 | succ _ => injection hm with h'; exact h'.symm
                  | negSucc _ => injection hm with h'; exact h'.symm
                subst hmf; dsimp only at hf; injection hf with hrEq; subst hrEq
                exact ⟨[], rfl, by simp [DlfSummary.evalItemsOpt, hg0], by simp [DlfSummary.evalItemsOpt, hg0, evalAffOps], by simp [DlfSummary.evalItemsOpt, hg0, evalAffOps]⟩
        obtain ⟨pfx1, hrem, hnf1, hact1, hcp1⟩ := hone
        have hevStep : DlfSummary.evalItemsOpt warpTid? env M₀ [] (.op site place guard op numTerm :: rest) =
            let r1 := DlfSummary.evalItemsOpt warpTid? env M₀ [] [.op site place guard op numTerm]
            let r2 := DlfSummary.evalItemsOpt warpTid? env M₀ [] rest
            (r1.1 ++ r2.1, r1.2 ++ r2.2) :=
          evalItemsOpt_append warpTid? env M₀ [] [.op site place guard op numTerm] rest
        refine ⟨pfx1 ++ pfxR, by rw [hrem, hrem1, List.append_assoc], ?_, ?_, ?_⟩
        · intro p hp; rw [hevStep] at hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact hnf1 p h1
          · exact hnfR p h2
        · rw [hevStep]; dsimp only
          rw [List.map_append, hact1, hactR]; simp [evalAffOps]
        · rw [hevStep]; dsimp only
          rw [hcp1, hcpR]; simp [evalAffOps]

/-- True iff `t` does not reference inner loop variable `Var.iter 1` (and only uses pure Fn3 ops). -/
def noIter1 : SymTerm → Bool
  | .const _ | .unknown => true
  | .var (.iter 1) => false
  | .var _ => true
  | .app1 _ a => noIter1 a
  | .app2 _ a b => noIter1 a && noIter1 b
  | .app3 .selp a b c | .app3 (.bfe _) a b c | .app3 (.madLo _) a b c
  | .app3 (.madWide _) a b c | .app3 .prmt a b c => noIter1 a && noIter1 b && noIter1 c
  | .app3 _ _ _ _ => false

/-- True iff `it` is either a flat `.op` or a depth-1 inner loop whose body is flat `.op`s. -/
def isFlatOrConstLoop1 : SyncItemSummary → Bool
  | .op .. => true
  | .loop 1 _ _ _ _ _ body => body.all (fun | .op .. => true | _ => false)
  | _ => false

/-- Match `count` consecutive iterations `k1, ..., k1 + count - 1` of a constant-trip depth-1 loop
whose body consists solely of `.op` items, binding `Var.iter 1 := k1` in `atoms`. -/
def matchLoop1Passes (D : AffDom) (tmapVals : List (Nat × ℤ)) (iterBind? : Option Aff3) (fuel : Nat)
    (atoms : List (SymTerm × SymVal)) (body : List SyncItemSummary)
    (warpMode : Option (Option Nat) := none) :
    Nat → Nat → List AffOp → Option (List AffOp)
  | _, 0, rem => some rem
  | k1, count + 1, rem =>
    let atoms1 := (.var (.iter 1), .aff (Aff3.const (k1 : ℤ))) :: atoms
    match matchOpsOnly D tmapVals iterBind? fuel atoms1 warpMode body rem with
    | none => none
    | some rem' => matchLoop1Passes D tmapVals iterBind? fuel atoms body warpMode (k1 + 1) count rem'

/-- Match a list of `.op` items and constant-trip inner `.loop 1` items against a prefix of `rem`. -/
def matchFlatItems (D : AffDom) (tmapVals : List (Nat × ℤ)) (iterBind? : Option Aff3) (fuel : Nat)
    (atoms : List (SymTerm × SymVal)) (warpMode : Option (Option Nat) := none) :
    List SyncItemSummary → List AffOp → Option (List AffOp)
  | [], rem => some rem
  | .op _ _ guard op numTerm :: rest, rem =>
    match matchSyncOp D tmapVals iterBind? fuel atoms guard op numTerm warpMode with
    | none => none
    | some f =>
      match f rem with
      | none => none
      | some rem' => matchFlatItems D tmapVals iterBind? fuel atoms warpMode rest rem'
  | .loop 1 _ _ guard trips _ body :: rest, rem =>
    if !body.all (fun | .op .. => true | _ => false) then none
    else
      match evalSymVal D tmapVals iterBind? atoms fuel guard with
      | none => none
      | some vg =>
        match vg.asConst? with
        | some 0 => matchFlatItems D tmapVals iterBind? fuel atoms warpMode rest rem
        | some 1 =>
          match evalSymVal D tmapVals iterBind? atoms fuel trips with
          | some vt =>
            match vt.asConst? with
            | some c =>
              if 0 ≤ c then
                match matchLoop1Passes D tmapVals iterBind? fuel atoms body warpMode 0 c.toNat rem with
                | none => none
                | some rem' => matchFlatItems D tmapVals iterBind? fuel atoms warpMode rest rem'
              else none
            | none => none
          | none => none
        | _ => none
  | .loop _ .. :: _, _ => none

private theorem evalVal_iterListEnv_1_of_noIter1 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (k1 : Nat) :
    ∀ t : SymTerm, noIter1 t = true →
      t.evalVal (iterListEnv env [(1, k1)]) M₀ = t.evalVal env M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, h => by
    cases v with
    | iter d =>
      cases d with
      | zero => rfl
      | succ d' =>
        cases d' with
        | zero => simp [noIter1] at h
        | succ d'' => rfl
    | _ => rfl
  | .app1 f a, h => by
    simp only [noIter1] at h
    simp only [SymTerm.evalVal, evalVal_iterListEnv_1_of_noIter1 env M₀ k1 a h]
  | .app2 f a b, h => by
    simp only [noIter1, Bool.and_eq_true] at h
    have ha := evalVal_iterListEnv_1_of_noIter1 env M₀ k1 a h.1
    have hb := evalVal_iterListEnv_1_of_noIter1 env M₀ k1 b h.2
    simp only [SymTerm.evalVal, ha, hb]
    cases a.evalVal env M₀ with
    | none => rfl
    | some u =>
      cases b.evalVal env M₀ with
      | none => rfl
      | some v =>
        cases f <;> rfl
  | .app3 f c a b, h => by
    cases f <;> try (simp [noIter1] at h; done)
    all_goals (
      simp only [noIter1, Bool.and_eq_true] at h
      have hc := evalVal_iterListEnv_1_of_noIter1 env M₀ k1 c h.1.1
      have ha := evalVal_iterListEnv_1_of_noIter1 env M₀ k1 a h.1.2
      have hb := evalVal_iterListEnv_1_of_noIter1 env M₀ k1 b h.2
      simp only [SymTerm.evalVal, hc, ha, hb])

private theorem evalItemsOpt_iters_env_ops {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (warpTid? : Option Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (iters : List (Nat × Nat)) :
    ∀ (items : List SyncItemSummary), items.all (fun | .op .. => true | _ => false) = true →
      DlfSummary.evalItemsOpt warpTid? env M₀ iters items =
        DlfSummary.evalItemsOpt warpTid? (iterListEnv env iters) M₀ [] items
  | [], _ => by simp [DlfSummary.evalItemsOpt]
  | .op .. :: rest, hall => by
    simp only [List.all_cons, Bool.true_and] at hall
    simp only [DlfSummary.evalItemsOpt, evalItemsOpt_iters_env_ops warpTid? env M₀ iters rest hall, iterListEnv_nil]
  | .loop .. :: _, hall => by simp at hall

private theorem foldl_pair_init_early {α β γ : Type} (f : γ → List α × List β) :
    ∀ (xs : List γ) (a0 : List α) (c0 : List β),
      xs.foldl (init := (a0, c0)) (fun (aa, cc) k => let r := f k; (aa ++ r.1, cc ++ r.2)) =
      let r := xs.foldl (init := ([], [])) (fun (aa, cc) k => let r := f k; (aa ++ r.1, cc ++ r.2))
      (a0 ++ r.1, c0 ++ r.2) := by
  intro xs; induction xs with
  | nil => intro _ _; simp
  | cons x xs ih =>
    intro a0 c0
    simp only [List.foldl_cons, List.nil_append]
    rw [ih (a0 ++ (f x).1) (c0 ++ (f x).2), ih (f x).1 (f x).2]; simp [List.append_assoc]

private theorem matchLoop1Passes_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {iterBind? : Option Aff3} {fuel : Nat}
    {atoms : List (SymTerm × SymVal)} {body : List SyncItemSummary}
    {warpMode : Option (Option Nat)} {warpTid? : Option Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : ℤ} {q j tid : Nat}
    (hbodyOps : body.all (fun | .op .. => true | _ => false) = true)
    (hD : D.Holds x q j)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hwarp : WarpModeMatches warpMode warpTid? tid)
    (hiter : ∀ eI, iterBind? = some eI → env (.iter 0) = some (.int (eI.eval x q j)))
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2))
    (hno1 : atoms.all (fun p => noIter1 p.1) = true)
    (hatoms : AtomsSound env M₀ x q j tid atoms) :
    ∀ (k1 count : Nat) (rem rem' : List AffOp),
      matchLoop1Passes D tmapVals iterBind? fuel atoms body warpMode k1 count rem = some rem' →
      ∃ pfx : List AffOp, rem = pfx ++ rem' ∧
        let ev := (List.range count).foldl (init := ([], [])) fun (aa, cc) idx =>
          let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(1, k1 + idx)] body
          (aa ++ r.1, cc ++ r.2)
        (∀ p ∈ ev.1, p.2.2 = false) ∧
        ev.1.map (fun p => (p.1, p.2.1)) = (evalAffOps tid q j pfx).1 ∧
        ev.2 = (evalAffOps tid q j pfx).2
  | _, 0, rem, rem', h => by
    unfold matchLoop1Passes at h; injection h with hr; subst hr
    exact ⟨[], rfl, by simp, by simp [evalAffOps], by simp [evalAffOps]⟩
  | k1, count + 1, rem, rem', h => by
    unfold matchLoop1Passes at h; dsimp only at h
    set atoms1 := (.var (.iter 1), SymVal.aff (Aff3.const (k1 : ℤ))) :: atoms
    cases hm : matchOpsOnly D tmapVals iterBind? fuel atoms1 warpMode body rem with
    | none => rw [hm] at h; cases h
    | some rem1 =>
      rw [hm] at h; dsimp only at h
      have htid' : iterListEnv env [(1, k1)] .tid = some (.int (tid : ℤ)) := by simp [iterListEnv, htid]
      have hiter' : ∀ eI, iterBind? = some eI → iterListEnv env [(1, k1)] (.iter 0) = some (.int (eI.eval x q j)) := by
        intro eI hEq; simp [iterListEnv, hiter eI hEq]
      have htmaps' : ∀ p ∈ tmapVals, iterListEnv env [(1, k1)] (.tmapBytes p.1) = some (.int p.2) := by
        intro p hp; simp [iterListEnv, htmaps p hp]
      have hatoms1 : AtomsSound (iterListEnv env [(1, k1)]) M₀ x q j tid atoms1 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨(k1 : ℤ), by simp [evalInt, SymTerm.evalVal, iterListEnv], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · obtain ⟨z, hz, hm'⟩ := hatoms p hp'
          have hnoP : noIter1 p.1 = true := List.all_eq_true.mp hno1 p hp'
          have hevEq : evalInt (iterListEnv env [(1, k1)]) M₀ p.1 = evalInt env M₀ p.1 := by
            unfold evalInt; rw [evalVal_iterListEnv_1_of_noIter1 env M₀ k1 p.1 hnoP]
          exact ⟨z, hevEq.trans hz, hm'⟩
      obtain ⟨pfx1, hrem1, hnf1, hact1, hcp1⟩ :=
        matchOpsOnly_sound hD htid' hwarp hiter' htmaps' hatoms1 body rem rem1 hm
      rw [← evalItemsOpt_iters_env_ops warpTid? env M₀ [(1, k1)] body hbodyOps] at hnf1 hact1 hcp1
      obtain ⟨pfxR, hremR, hnfR, hactR, hcpR⟩ :=
        matchLoop1Passes_sound hbodyOps hD htid hwarp hiter htmaps hno1 hatoms (k1 + 1) count rem1 rem' h
      have hfoldEq :
          (List.range (count + 1)).foldl (init := ([], [])) (fun (aa, cc) idx =>
            let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(1, k1 + idx)] body
            (aa ++ r.1, cc ++ r.2)) =
          let r0 := DlfSummary.evalItemsOpt warpTid? env M₀ [(1, k1)] body
          let rRest := (List.range count).foldl (init := ([], [])) (fun (aa, cc) idx =>
            let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(1, k1 + 1 + idx)] body
            (aa ++ r.1, cc ++ r.2))
          (r0.1 ++ rRest.1, r0.2 ++ rRest.2) := by
        rw [List.range_succ_eq_map, List.foldl_cons]
        simp only [List.nil_append, Nat.add_zero, List.foldl_map]
        have hfnEq : (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (idx : Nat) =>
            let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(1, k1 + (idx + 1))] body
            (p.1 ++ r.1, p.2 ++ r.2)) =
          (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (idx : Nat) =>
            let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(1, k1 + 1 + idx)] body
            (p.1 ++ r.1, p.2 ++ r.2)) := by
          funext p idx; rw [show k1 + (idx + 1) = k1 + 1 + idx by omega]
        rw [hfnEq, foldl_pair_init_early (fun idx => DlfSummary.evalItemsOpt warpTid? env M₀ [(1, k1 + 1 + idx)] body)]
      refine ⟨pfx1 ++ pfxR, by rw [hrem1, hremR, List.append_assoc], ?_, ?_, ?_⟩
      · intro p hp; rw [hfoldEq] at hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hnf1 p h1
        · exact hnfR p h2
      · rw [hfoldEq]; dsimp only
        rw [List.map_append, hact1, hactR]; simp [evalAffOps]
      · rw [hfoldEq]; dsimp only
        rw [hcp1, hcpR]; simp [evalAffOps]

private theorem matchFlatItems_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {iterBind? : Option Aff3} {fuel : Nat}
    {atoms : List (SymTerm × SymVal)} {warpMode : Option (Option Nat)} {warpTid? : Option Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : ℤ} {q j tid : Nat}
    (hD : D.Holds x q j)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hwarp : WarpModeMatches warpMode warpTid? tid)
    (hiter : ∀ eI, iterBind? = some eI → env (.iter 0) = some (.int (eI.eval x q j)))
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2))
    (hno1 : atoms.all (fun p => noIter1 p.1) = true)
    (hatoms : AtomsSound env M₀ x q j tid atoms) :
    ∀ (items : List SyncItemSummary) (rem rem' : List AffOp),
      matchFlatItems D tmapVals iterBind? fuel atoms warpMode items rem = some rem' →
      ∃ pfx : List AffOp, rem = pfx ++ rem' ∧
        let ev := DlfSummary.evalItemsOpt warpTid? env M₀ [] items
        (∀ p ∈ ev.1, p.2.2 = false) ∧
        ev.1.map (fun p => (p.1, p.2.1)) = (evalAffOps tid q j pfx).1 ∧
        ev.2 = (evalAffOps tid q j pfx).2
  | [], rem, rem', h => by
    unfold matchFlatItems at h; injection h with hr; subst hr
    exact ⟨[], by simp, by simp [DlfSummary.evalItemsOpt], by simp [DlfSummary.evalItemsOpt, evalAffOps],
      by simp [DlfSummary.evalItemsOpt, evalAffOps]⟩
  | .op site place guard op numTerm :: rest, rem, rem', h => by
    unfold matchFlatItems at h
    cases hm : matchSyncOp D tmapVals iterBind? fuel atoms guard op numTerm warpMode with
    | none => rw [hm] at h; cases h
    | some f =>
      rw [hm] at h; dsimp only at h
      cases hf : f rem with
      | none => rw [hf] at h; cases h
      | some rem1 =>
        rw [hf] at h; dsimp only at h
        have honeEq : matchOpsOnly D tmapVals iterBind? fuel atoms warpMode [.op site place guard op numTerm] rem = some rem1 := by
          simp [matchOpsOnly, hm, hf]
        obtain ⟨pfx1, hrem, hnf1, hact1, hcp1⟩ :=
          matchOpsOnly_sound hD htid hwarp hiter htmaps hatoms [.op site place guard op numTerm] rem rem1 honeEq
        obtain ⟨pfxR, hrem1, hnfR, hactR, hcpR⟩ :=
          matchFlatItems_sound hD htid hwarp hiter htmaps hno1 hatoms rest rem1 rem' h
        have hevStep := evalItemsOpt_append warpTid? env M₀ [] [.op site place guard op numTerm] rest
        simp only [List.singleton_append] at hevStep
        refine ⟨pfx1 ++ pfxR, by rw [hrem, hrem1, List.append_assoc], ?_, ?_, ?_⟩
        · intro p hp; rw [hevStep] at hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact hnf1 p h1
          · exact hnfR p h2
        · rw [hevStep]; dsimp only
          rw [List.map_append, hact1, hactR]; simp [evalAffOps]
        · rw [hevStep]; dsimp only
          rw [hcp1, hcpR]; simp [evalAffOps]
  | .loop d site place guard trips th body :: rest, rem, rem', h => by
    cases d with
    | zero => simp [matchFlatItems] at h
    | succ d' =>
      cases d' with
      | succ _ => simp [matchFlatItems] at h
      | zero =>
        rw [show (0 : Nat) + 1 = 1 from rfl] at h ⊢
        simp only [matchFlatItems] at h
        by_cases hbody : body.all (fun | .op .. => true | _ => false) = true
        · have hnotF : (!body.all (fun | .op .. => true | _ => false)) = false := by simp [hbody]
          rw [hnotF, if_neg Bool.false_ne_true] at h
          cases hvg : evalSymVal D tmapVals iterBind? atoms fuel guard with
          | none => rw [hvg] at h; cases h
          | some vg =>
            rw [hvg] at h; dsimp only at h
            obtain ⟨zg, hgEv, hgM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel guard vg hvg
            cases hcg : vg.asConst? with
            | none => rw [hcg] at h; cases h
            | some cg =>
              rw [hcg] at h; have hzg := SymVal.asConst?_matches hcg hgM
              by_cases hcg0 : cg = 0
              · subst hcg0
                obtain ⟨pfxR, hremR, hnfR, hactR, hcpR⟩ :=
                  matchFlatItems_sound hD htid hwarp hiter htmaps hno1 hatoms rest rem rem' h
                have hlp0 : DlfSummary.evalItemsOpt warpTid? env M₀ [] [.loop 1 site place guard trips th body] = ([], []) := by
                  simp [DlfSummary.evalItemsOpt, iterListEnv_nil, hgEv, hzg]
                have hevStep := evalItemsOpt_append warpTid? env M₀ [] [.loop 1 site place guard trips th body] rest
                simp only [List.singleton_append] at hevStep
                refine ⟨pfxR, hremR, ?_, ?_, ?_⟩
                · intro p hp; rw [hevStep, hlp0] at hp; simpa using hnfR p (by simpa using hp)
                · rw [hevStep, hlp0]; simpa using hactR
                · rw [hevStep, hlp0]; simpa using hcpR
              · by_cases hcg1 : cg = 1
                · subst hcg1
                  cases hvt : evalSymVal D tmapVals iterBind? atoms fuel trips with
                  | none => rw [hvt] at h; cases h
                  | some vt =>
                    rw [hvt] at h; dsimp only at h
                    obtain ⟨zt, htEv, htM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel trips vt hvt
                    cases hct : vt.asConst? with
                    | none => rw [hct] at h; cases h
                    | some ct =>
                      rw [hct] at h; dsimp only at h; have hzt := SymVal.asConst?_matches hct htM
                      by_cases hnn : 0 ≤ ct
                      · rw [if_pos hnn] at h
                        cases hml : matchLoop1Passes D tmapVals iterBind? fuel atoms body warpMode 0 ct.toNat rem with
                        | none => rw [hml] at h; cases h
                        | some rem1 =>
                          rw [hml] at h; dsimp only at h
                          obtain ⟨pfx1, hrem1, hnf1, hact1, hcp1⟩ :=
                            matchLoop1Passes_sound hbody hD htid hwarp hiter htmaps hno1 hatoms 0 ct.toNat rem rem1 hml
                          obtain ⟨pfxR, hremR, hnfR, hactR, hcpR⟩ :=
                            matchFlatItems_sound hD htid hwarp hiter htmaps hno1 hatoms rest rem1 rem' h
                          have hlpEv : DlfSummary.evalItemsOpt warpTid? env M₀ [] [.loop 1 site place guard trips th body] =
                              (List.range ct.toNat).foldl (init := ([], [])) fun (aa, cc) idx =>
                                let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(1, 0 + idx)] body
                                (aa ++ r.1, cc ++ r.2) := by
                            simp [DlfSummary.evalItemsOpt, iterListEnv_nil, hgEv, hzg, htEv, hzt]
                          have hevStep := evalItemsOpt_append warpTid? env M₀ [] [.loop 1 site place guard trips th body] rest
                          simp only [List.singleton_append] at hevStep
                          refine ⟨pfx1 ++ pfxR, by rw [hrem1, hremR, List.append_assoc], ?_, ?_, ?_⟩
                          · intro p hp; rw [hevStep, hlpEv] at hp
                            rcases List.mem_append.mp hp with h1 | h2
                            · exact hnf1 p h1
                            · exact hnfR p h2
                          · rw [hevStep, hlpEv]; dsimp only
                            rw [List.map_append, hact1, hactR]; simp [evalAffOps]
                          · rw [hevStep, hlpEv]; dsimp only
                            rw [hcp1, hcpR]; simp [evalAffOps]
                      · rw [if_neg hnn] at h; cases h
                · cases cg with
                  | ofNat n =>
                    cases n with
                    | zero => exact absurd rfl hcg0
                    | succ n => cases n with | zero => exact absurd rfl hcg1 | succ _ => cases h
                  | negSucc _ => cases h
        · have hnotT : (!body.all (fun | .op .. => true | _ => false)) = true := by
            cases hb : body.all (fun | .op .. => true | _ => false) <;> simp_all
          rw [hnotT] at h; cases h

/-- Per-group loop-unrolling specification for `checkDlfMatchesAffSpec`:
`headCount ≥ 0` is the number of initial peeled iterations (`k = 0 .. headCount - 1`) appended to `gA.pre`,
`unrollP ≥ 1` is the loop body unroll stride (`k = headCount + unrollP * j + d`), and `tailCount ≥ 0` is
the number of tail iterations (`headCount + unrollP * nOuter + d'`, `0 ≤ d' < tailCount`) prepended to `gA.post`. -/
structure GroupUnrollSpec where
  unrollP   : Nat := 1
  tailCount : Nat := 0
  headCount : Nat := 0
  deriving DecidableEq, Inhabited, Repr

/-- Match `count` consecutive loop passes `d, d+1, ..., d+count-1` where iteration index is
`baseIter + d + idx` (`baseIter = ⟨0, baseQ, baseJ, baseC⟩`). Handles BOTH:
- unrolled loop body (`baseQ = 0, baseJ = unrollP, baseC = 0`), AND
- parametric post-loop tail iterations (`baseQ = unrollP * tQ, baseJ = 0, baseC = unrollP * tC`)! -/
def matchIterPasses (D : AffDom) (tmapVals : List (Nat × ℤ)) (fuel : Nat)
    (atoms : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (body : List SyncItemSummary)
    (baseIter : Aff3) (warpMode : Option (Option Nat) := none) : Nat → Nat → List AffOp → Option (List AffOp)
  | _, 0, rem => some rem
  | d, count + 1, rem =>
    let ib := some (baseIter.add (Aff3.const (d : ℤ)))
    match extendAtoms D tmapVals ib fuel atoms sharedLoop with
    | none => none
    | some atomsD =>
      match matchFlatItems D tmapVals ib fuel atomsD warpMode body rem with
      | none => none
      | some rem' => matchIterPasses D tmapVals fuel atoms sharedLoop body baseIter warpMode (d + 1) count rem'

/-- Split `items : List SyncItemSummary` into `(preItems, loop?, postItems)` (at most one depth-0 loop,
whose body may contain `.op` items and constant-trip depth-1 loops). -/
def splitGroupItems : List SyncItemSummary →
    Option (List SyncItemSummary × Option (SymTerm × SymTerm × List SyncItemSummary) × List SyncItemSummary)
  | [] => some ([], none, [])
  | .loop 0 _ _ gd tr _ body :: rest =>
    if rest.all (fun | .op .. => true | _ => false) && body.all isFlatOrConstLoop1 then
      some ([], some (gd, tr, body), rest)
    else none
  | .loop _ .. :: _ => none
  | it@(.op ..) :: rest =>
    match splitGroupItems rest with
    | none => none
    | some (pre, lp?, post) => some (it :: pre, lp?, post)

def checkGroupMatchesAff (D : AffDom) (tmapVals : List (Nat × ℤ)) (fuel : Nat)
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm)
    (gS : SyncGroupSummary) (gA : AffGroup) (us : GroupUnrollSpec)
    (explicitWarp : Bool := false) : Bool :=
  let warpMode := groupWarpMode explicitWarp gS.threads
  gS.threads == gA.threads &&
  match splitGroupItems gS.items with
  | none => false
  | some (preItems, none, postItems) =>
    gA.loop?.isNone &&
    match matchFlatItems D tmapVals none fuel atomsTop warpMode (preItems ++ postItems) (gA.pre ++ gA.post) with
    | some [] => true
    | _ => false
  | some (preItems, some (lGuard, lTrips, bodyItems), postItems) =>
    match matchFlatItems D tmapVals none fuel atomsTop warpMode preItems gA.pre with
    | some remPre =>
      match evalSymVal D tmapVals none atomsTop fuel lGuard with
      | some vg =>
        match vg.asConst? with
        | some 0 =>
          remPre.isEmpty && gA.loop?.isNone &&
          match matchFlatItems D tmapVals none fuel atomsTop warpMode postItems gA.post with
          | some [] => true
          | _ => false
        | some 1 =>
          match evalSymVal D tmapVals none atomsTop fuel lTrips with
          | some (.aff eTr) =>
            match gA.loop? with
            | none =>
              if remPre.isEmpty && eTr.aX == 0 && eTr.aQ == 0 && eTr.aJ == 0 && 0 ≤ eTr.aC then
                let c := eTr.aC.toNat
                match matchIterPasses D tmapVals fuel atomsTop sharedLoop bodyItems (Aff3.const 0) warpMode 0 c gA.post with
                | some remPost =>
                  match matchFlatItems D tmapVals none fuel atomsTop warpMode postItems remPost with
                  | some [] => true
                  | _ => false
                | none => false
              else false
            | some lp =>
              us.unrollP ≥ 1 &&
              eTr.aX == 0 && eTr.aJ == 0 &&
              eTr.aQ == (us.unrollP : ℤ) * (lp.tQ : ℤ) &&
              eTr.aC == (us.headCount : ℤ) + (us.unrollP : ℤ) * lp.tC + (us.tailCount : ℤ) &&
              Aff.leQ (Aff.const 1) ⟨lp.tQ, 0, lp.tC⟩ &&
              let Dlp := D.withLoop lp.tQ lp.tC
              let bodyBase : Aff3 := ⟨0, 0, (us.unrollP : ℤ), (us.headCount : ℤ)⟩
              let tailBase : Aff3 := ⟨0, (us.unrollP : ℤ) * (lp.tQ : ℤ), 0, (us.headCount : ℤ) + (us.unrollP : ℤ) * lp.tC⟩
              (match matchIterPasses D tmapVals fuel atomsTop sharedLoop bodyItems (Aff3.const 0) warpMode 0 us.headCount remPre with
               | some [] => true
               | _ => false) &&
              (match matchIterPasses Dlp tmapVals fuel atomsTop sharedLoop bodyItems bodyBase warpMode 0 us.unrollP lp.body with
               | some [] => true
               | _ => false) &&
              (match matchIterPasses D tmapVals fuel atomsTop sharedLoop bodyItems tailBase warpMode 0 us.tailCount gA.post with
               | some remPost =>
                 match matchFlatItems D tmapVals none fuel atomsTop warpMode postItems remPost with
                 | some [] => true
                 | _ => false
               | none => false)
          | _ => false
        | _ => false
      | none => false
    | none => false

def checkRoundNeedsMatch (D : AffDom) (tmapVals : List (Nat × ℤ)) (fuel : Nat)
    (atomsTop : List (SymTerm × SymVal)) : List (Nat × SymTerm) → List (Nat × Nat) → Bool
  | [], [] => true
  | (rS, tS) :: rs, (rA, nA) :: ra =>
    rS == rA &&
    (match evalSymVal D tmapVals none atomsTop fuel tS with
     | some v =>
       match v.asConst? with
       | some z => max 1 z.toNat == max 1 nA
       | none => false
     | none => false) &&
    checkRoundNeedsMatch D tmapVals fuel atomsTop rs ra
  | _, _ => false

def checkPeriodicNeedsMatch (D : AffDom) (tmapVals : List (Nat × ℤ)) (fuel : Nat)
    (atomsTop : List (SymTerm × SymVal)) : List SymTerm → List Nat → Bool
  | [], [] => true
  | tS :: rs, nA :: ra =>
    (match evalSymVal D tmapVals none atomsTop fuel tS with
     | some v => match v.asConst? with | some z => max 1 z.toNat == max 1 nA | none => false
     | none => false) &&
    checkPeriodicNeedsMatch D tmapVals fuel atomsTop rs ra
  | _, _ => false

def checkObjectsMatchAff (D : AffDom) (tmapVals : List (Nat × ℤ)) (fuel : Nat)
    (atomsTop : List (SymTerm × SymVal)) : List SyncObjSummary → List AffObj → Bool
  | [], [] => true
  | obS :: rs, obA :: ra =>
    obS.objId == obA.objId &&
    (match evalSymVal D tmapVals none atomsTop fuel obS.need,
           evalSymVal D tmapVals none atomsTop fuel obS.phases with
     | some vNd, some (.aff ePh) =>
       match vNd.asConst? with
       | some ndZ => max 1 ndZ.toNat == max 1 obA.need && aff3EqAff ePh obA.phases
       | none => false
     | _, _ => false) &&
    (obS.roundNeeds.isEmpty && obA.roundNeeds.isEmpty) &&
    checkPeriodicNeedsMatch D tmapVals fuel atomsTop obS.periodicNeeds obA.periodicNeeds &&
    checkObjectsMatchAff D tmapVals fuel atomsTop rs ra
  | _, _ => false

def isCtaUniformSReg : SReg → Bool
  | .ctaidX | .ctaidY | .ctaidZ | .nctaidX | .nctaidY | .nctaidZ | .ntidX | .ntidY | .ntidZ => true
  | _ => false

def isCtaUniformFn2 : Fn2 → Bool
  | .ibin _ _ | .shl _ | .shr _ | .mulWide _ | .setp _ _ | .pbin _ | .zbin _ _ | .zcmp _ => true
  | _ => false

def isCtaUniformFn3 : Fn3 → Bool
  | .selp | .bfe _ | .madLo _ | .madWide _ | .prmt => true
  | _ => false

def isCtaUniformAtom : SymTerm → Bool
  | .const _ => true
  | .var .tid | .var (.iter _) | .var (.srcIter _) | .var (.bound _) => false
  | .var (.sreg s) => isCtaUniformSReg s
  | .var _ => true
  | .app1 _ a => isCtaUniformAtom a
  | .app2 f a b => isCtaUniformFn2 f && isCtaUniformAtom a && isCtaUniformAtom b
  | .app3 f a b c => isCtaUniformFn3 f && isCtaUniformAtom a && isCtaUniformAtom b && isCtaUniformAtom c
  | .unknown => true

def isCtaUniformSymVal : SymVal → Bool
  | .aff e | .u32 e | .par e | .mod4 e => e.aJ == 0
  | .parOff o e => o.aJ == 0 && e.aJ == 0
  | .anyInt => true
  | .slot _ _ => false

/-- Master decidable structural bridge checker: verifies that `S : DlfSummary` evaluates identically
to `AS : AffSpec` on domain `D`! -/
def checkDlfMatchesAffSpec (S : DlfSummary) (AS : AffSpec) (D : AffDom)
    (tmapVals : List (Nat × ℤ)) (baseAtoms : List (SymTerm × SymVal))
    (sharedTop sharedLoop : List SymTerm) (unrollSpecs : List GroupUnrollSpec)
    (fuel : Nat := 128) : Bool :=
  (!S.dynamicCopyWg && !S.usesExtEval) &&
  S.hasDynamicObjects &&
  S.ntid == AS.ntid &&
  D.tQ == 0 && D.tC == 1 &&
  S.groups.length == AS.groups.length &&
  unrollSpecs.length == AS.groups.length &&
  baseAtoms.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) &&
  sharedTop.all isCtaUniformAtom &&
  sharedLoop.all noIter1 &&
  match extendAtoms D tmapVals none fuel baseAtoms sharedTop with
  | none => false
  | some atomsTop =>
    atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) &&
    ((S.groups.zip (AS.groups.zip unrollSpecs)).all fun (gS, (gA, us)) =>
      checkGroupMatchesAff D tmapVals fuel atomsTop sharedLoop gS gA us S.explicitWarpSync) &&
    checkObjectsMatchAff D tmapVals fuel atomsTop S.objects AS.objects

/-- Component-wise constructor for `checkDlfMatchesAffSpec = true` so each group and the object table
can be verified in separate `decide +kernel` theorems with bounded Lean kernel `whnf` memory. -/
theorem checkDlfMatchesAffSpec_of_split {S : DlfSummary} {AS : AffSpec} {D : AffDom}
    {tmapVals : List (Nat × ℤ)} {baseAtoms : List (SymTerm × SymVal)}
    {sharedTop sharedLoop : List SymTerm} {unrollSpecs : List GroupUnrollSpec} {fuel : Nat}
    (hhead : (!S.dynamicCopyWg &&
      S.hasDynamicObjects &&
      S.ntid == AS.ntid &&
      D.tQ == 0 && D.tC == 1 &&
      S.groups.length == AS.groups.length &&
      unrollSpecs.length == AS.groups.length &&
      baseAtoms.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) &&
      sharedTop.all isCtaUniformAtom &&
      sharedLoop.all noIter1 &&
      (match extendAtoms D tmapVals none fuel baseAtoms sharedTop with
       | none => false
       | some atomsTop => atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2))) = true)
    (hgrps : (match extendAtoms D tmapVals none fuel baseAtoms sharedTop with
      | none => false
      | some atomsTop =>
        (S.groups.zip (AS.groups.zip unrollSpecs)).all fun (gS, (gA, us)) =>
          checkGroupMatchesAff D tmapVals fuel atomsTop sharedLoop gS gA us S.explicitWarpSync) = true)
    (hobjs : (match extendAtoms D tmapVals none fuel baseAtoms sharedTop with
      | none => false
      | some atomsTop =>
        checkObjectsMatchAff D tmapVals fuel atomsTop S.objects AS.objects) = true)
    (hext : (!S.usesExtEval) = true := by decide) :
    checkDlfMatchesAffSpec S AS D tmapVals baseAtoms sharedTop sharedLoop unrollSpecs fuel = true := by
  unfold checkDlfMatchesAffSpec
  simp only [Bool.and_eq_true] at hhead hext ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, hat⟩ := hhead
  cases he : extendAtoms D tmapVals none fuel baseAtoms sharedTop with
  | none => rw [he] at hat; cases hat
  | some atomsTop =>
    simp only [he, Bool.and_eq_true] at hat hgrps hobjs ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hext⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, ⟨⟨hat, hgrps⟩, hobjs⟩⟩

/-- Per-group index checker for `checkDlfMatchesAffSpec_of_split`. -/
def checkDlfMatchesGroupAt (S : DlfSummary) (AS : AffSpec) (D : AffDom)
    (tmapVals : List (Nat × ℤ)) (baseAtoms : List (SymTerm × SymVal))
    (sharedTop sharedLoop : List SymTerm) (unrollSpecs : List GroupUnrollSpec)
    (fuel gi : Nat) : Bool :=
  match extendAtoms D tmapVals none fuel baseAtoms sharedTop with
  | none => false
  | some atomsTop =>
    match (S.groups.zip (AS.groups.zip unrollSpecs))[gi]? with
    | some (gS, (gA, us)) => checkGroupMatchesAff D tmapVals fuel atomsTop sharedLoop gS gA us S.explicitWarpSync
    | none => true

theorem checkDlfMatchesGroups_of_idx {S : DlfSummary} {AS : AffSpec} {D : AffDom}
    {tmapVals : List (Nat × ℤ)} {baseAtoms : List (SymTerm × SymVal)}
    {sharedTop sharedLoop : List SymTerm} {unrollSpecs : List GroupUnrollSpec} {fuel n : Nat}
    (hlen : (S.groups.zip (AS.groups.zip unrollSpecs)).length = n)
    (hat : (extendAtoms D tmapVals none fuel baseAtoms sharedTop).isSome = true)
    (h : ∀ i < n, checkDlfMatchesGroupAt S AS D tmapVals baseAtoms sharedTop sharedLoop unrollSpecs fuel i = true) :
    (match extendAtoms D tmapVals none fuel baseAtoms sharedTop with
     | none => false
     | some atomsTop =>
       (S.groups.zip (AS.groups.zip unrollSpecs)).all fun (gS, (gA, us)) =>
         checkGroupMatchesAff D tmapVals fuel atomsTop sharedLoop gS gA us S.explicitWarpSync) = true := by
  cases he : extendAtoms D tmapVals none fuel baseAtoms sharedTop with
  | none => rw [he] at hat; cases hat
  | some atomsTop =>
    apply list_all_of_idx hlen
    intro i hi
    have hi' := h i hi
    unfold checkDlfMatchesGroupAt at hi'
    rw [he] at hi'
    dsimp only at hi'
    cases hget : (S.groups.zip (AS.groups.zip unrollSpecs))[i]? with
    | none => rfl
    | some x => rcases x with ⟨gS, gA, us⟩; rw [hget] at hi'; exact hi'

/-! ### Soundness Proofs for Loop Unrolling, Tail Passes & Master Bridge -/

private theorem isCtaUniformAtom_noIter1 : ∀ t : SymTerm, isCtaUniformAtom t = true → noIter1 t = true
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, h => by cases v with | iter _ => simp [isCtaUniformAtom] at h | _ => rfl
  | .app1 _ a, h => isCtaUniformAtom_noIter1 a h
  | .app2 _ a b, h => by
    simp only [isCtaUniformAtom, Bool.and_eq_true] at h
    simp [noIter1, isCtaUniformAtom_noIter1 a h.1.2, isCtaUniformAtom_noIter1 b h.2]
  | .app3 f c a b, h => by
    cases f <;> try (simp [isCtaUniformAtom, isCtaUniformFn3] at h; done)
    all_goals (
      simp only [isCtaUniformAtom, isCtaUniformFn3, Bool.true_and, Bool.and_eq_true] at h
      simp [noIter1, isCtaUniformAtom_noIter1 c h.1.1, isCtaUniformAtom_noIter1 a h.1.2, isCtaUniformAtom_noIter1 b h.2])

private theorem extendAtoms_noIter1 {D : AffDom} {tmapVals : List (Nat × ℤ)} {iterBind? : Option Aff3} {fuel : Nat} :
    ∀ (shared : List SymTerm) (atoms atoms' : List (SymTerm × SymVal)),
      atoms.all (fun p => noIter1 p.1) = true →
      shared.all noIter1 = true →
      extendAtoms D tmapVals iterBind? fuel atoms shared = some atoms' →
      atoms'.all (fun p => noIter1 p.1) = true
  | [], atoms, atoms', ha, _, he => by unfold extendAtoms at he; injection he with h; subst h; exact ha
  | t :: rest, atoms, atoms', ha, hs, he => by
    unfold extendAtoms at he
    simp only [List.all_cons, Bool.and_eq_true] at hs
    cases hv : evalSymVal D tmapVals iterBind? atoms fuel t with
    | none => rw [hv] at he; cases he
    | some v =>
      rw [hv] at he
      exact extendAtoms_noIter1 rest ((t, v) :: atoms) atoms' (by simp [ha, hs.1]) hs.2 he

private theorem iterListEnv_1_0 {𝕜 : Type} (env : Var → Option (Val 𝕜)) (k0 k1 : Nat) :
    iterListEnv env [(1, k1), (0, k0)] = iterListEnv (iterListEnv env [(0, k0)]) [(1, k1)] := by
  funext v
  cases v with
  | iter d =>
    cases d with
    | zero => rfl
    | succ d' => cases d' <;> rfl
  | _ => rfl

private theorem evalItemsOpt_iters_env {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (warpTid? : Option Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (k : Nat) :
    ∀ (items : List SyncItemSummary), items.all isFlatOrConstLoop1 = true →
      DlfSummary.evalItemsOpt warpTid? env M₀ [(0, k)] items =
        DlfSummary.evalItemsOpt warpTid? (iterListEnv env [(0, k)]) M₀ [] items
  | [], _ => by simp [DlfSummary.evalItemsOpt]
  | .op .. :: rest, hall => by
    simp only [List.all_cons, isFlatOrConstLoop1, Bool.true_and] at hall
    simp only [DlfSummary.evalItemsOpt, evalItemsOpt_iters_env warpTid? env M₀ k rest hall, iterListEnv_nil]
  | .loop d site place gd tr th body :: rest, hall => by
    cases d with
    | zero => simp [List.all_cons, isFlatOrConstLoop1] at hall
    | succ d' =>
      cases d' with
      | succ _ => simp [List.all_cons, isFlatOrConstLoop1] at hall
      | zero =>
        simp only [List.all_cons, isFlatOrConstLoop1, Bool.and_eq_true] at hall
        have hbodyOps := hall.1
        have hrest := evalItemsOpt_iters_env warpTid? env M₀ k rest hall.2
        have hstep : ∀ k1 : Nat,
            DlfSummary.evalItemsOpt warpTid? env M₀ [(1, k1), (0, k)] body =
              DlfSummary.evalItemsOpt warpTid? (iterListEnv env [(0, k)]) M₀ [(1, k1)] body := by
          intro k1
          rw [evalItemsOpt_iters_env_ops warpTid? env M₀ [(1, k1), (0, k)] body hbodyOps,
              evalItemsOpt_iters_env_ops warpTid? (iterListEnv env [(0, k)]) M₀ [(1, k1)] body hbodyOps,
              iterListEnv_1_0]
        have hfnEq :
            (fun (x : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (k1 : Nat) =>
              (x.1 ++ (DlfSummary.evalItemsOpt warpTid? env M₀ [(0 + 1, k1), (0, k)] body).1,
               x.2 ++ (DlfSummary.evalItemsOpt warpTid? env M₀ [(0 + 1, k1), (0, k)] body).2)) =
            (fun (x : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (k1 : Nat) =>
              (x.1 ++ (DlfSummary.evalItemsOpt warpTid? (iterListEnv env [(0, k)]) M₀ [(0 + 1, k1)] body).1,
               x.2 ++ (DlfSummary.evalItemsOpt warpTid? (iterListEnv env [(0, k)]) M₀ [(0 + 1, k1)] body).2)) := by
          funext x k1; rw [show (0 : Nat) + 1 = 1 from rfl, hstep k1]
        simp only [DlfSummary.evalItemsOpt, iterListEnv_nil, hrest, hfnEq]

private theorem splitGroupItems_sound :
    ∀ (items pre post : List SyncItemSummary) (lp? : Option (SymTerm × SymTerm × List SyncItemSummary)),
      splitGroupItems items = some (pre, lp?, post) →
      match lp? with
      | none => items = pre ++ post ∧ pre.all (fun | .op .. => true | _ => false) = true ∧ post = []
      | some (gd, tr, body) =>
        ∃ s p th, items = pre ++ [.loop 0 s p gd tr th body] ++ post ∧
          body.all isFlatOrConstLoop1 = true ∧
          post.all (fun | .op .. => true | _ => false) = true
  | [], pre, post, lp?, h => by
    unfold splitGroupItems at h
    injection h with h1; injection h1 with hpre h2; injection h2 with hlp hpost
    subst hpre; subst hlp; subst hpost; exact ⟨rfl, rfl, rfl⟩
  | .loop d s p gd tr th body :: rest, pre, post, lp?, h => by
    cases d with
    | zero =>
      simp only [splitGroupItems] at h
      by_cases hc : (rest.all (fun | .op .. => true | _ => false) && body.all isFlatOrConstLoop1) = true
      · rw [if_pos hc] at h; injection h with h1; injection h1 with hpre h2; injection h2 with hlp hpost
        subst hpre; subst hlp; subst hpost
        simp only [Bool.and_eq_true] at hc
        exact ⟨s, p, th, rfl, hc.2, hc.1⟩
      · rw [if_neg hc] at h; cases h
    | succ _ => simp [splitGroupItems] at h
  | .op s p g o n :: rest, pre, post, lp?, h => by
    unfold splitGroupItems at h
    cases hs : splitGroupItems rest with
    | none => rw [hs] at h; cases h
    | some t =>
      rcases t with ⟨pre', lp', post'⟩
      rw [hs] at h; injection h with h1; injection h1 with hpre h2; injection h2 with hlp hpost
      subst hpre; subst hlp; subst hpost
      have ih := splitGroupItems_sound rest pre' post' lp' hs
      cases lp' with
      | none => obtain ⟨heq, hall, hp0⟩ := ih; exact ⟨by simp [heq], by simp [hall], hp0⟩
      | some l => rcases l with ⟨gd, tr, body⟩; obtain ⟨s', p', th', heq, hb, hp⟩ := ih; exact ⟨s', p', th', by simp [heq], hb, hp⟩

private theorem foldl_pair_init {α β γ : Type} (f : γ → List α × List β) :
    ∀ (xs : List γ) (a0 : List α) (c0 : List β),
      xs.foldl (init := (a0, c0)) (fun (aa, cc) k => let r := f k; (aa ++ r.1, cc ++ r.2)) =
      let r := xs.foldl (init := ([], [])) (fun (aa, cc) k => let r := f k; (aa ++ r.1, cc ++ r.2))
      (a0 ++ r.1, c0 ++ r.2) := by
  intro xs; induction xs with
  | nil => intro _ _; simp
  | cons x xs ih =>
    intro a0 c0
    simp only [List.foldl_cons, List.nil_append]
    rw [ih (a0 ++ (f x).1) (c0 ++ (f x).2), ih (f x).1 (f x).2]; simp [List.append_assoc]

private theorem foldl_range_head_mul_tail {α β : Type} (head P n tail : Nat)
    (f : Nat → List α × List β) :
    (List.range (head + P * n + tail)).foldl (init := ([], [])) (fun (aa, cc) k =>
      let r := f k; (aa ++ r.1, cc ++ r.2)) =
    let headR := (List.range head).foldl (init := ([], [])) (fun (aa, cc) k =>
      let r := f k; (aa ++ r.1, cc ++ r.2))
    let mainR := (List.range n).foldl (init := ([], [])) (fun (aa, cc) j =>
      let r := (List.range P).foldl (init := ([], [])) (fun (a', c') d =>
        let rd := f (head + P * j + d); (a' ++ rd.1, c' ++ rd.2))
      (aa ++ r.1, cc ++ r.2))
    let tailR := (List.range tail).foldl (init := ([], [])) (fun (a', c') d =>
      let rd := f (head + P * n + d); (a' ++ rd.1, c' ++ rd.2))
    (headR.1 ++ mainR.1 ++ tailR.1, headR.2 ++ mainR.2 ++ tailR.2) := by
  have hmapFold : ∀ (base : Nat) (ds : List Nat) (a0 : List α) (c0 : List β),
      (ds.map (base + ·)).foldl (init := (a0, c0)) (fun (aa, cc) k => let r := f k; (aa ++ r.1, cc ++ r.2)) =
      ds.foldl (init := (a0, c0)) (fun (a', c') d => let rd := f (base + d); (a' ++ rd.1, c' ++ rd.2)) := by
    intro base ds; induction ds with
    | nil => intro _ _; rfl
    | cons d ds ihd => intro a0 c0; simp only [List.map_cons, List.foldl_cons]; exact ihd _ _
  have hmul : ∀ (m : Nat),
      (List.range (P * m)).foldl (init := ([], [])) (fun (aa, cc) k => let r := f (head + k); (aa ++ r.1, cc ++ r.2)) =
      (List.range m).foldl (init := ([], [])) (fun (aa, cc) j =>
        let r := (List.range P).foldl (init := ([], [])) (fun (a', c') d =>
          let rd := f (head + P * j + d); (a' ++ rd.1, c' ++ rd.2))
        (aa ++ r.1, cc ++ r.2)) := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      rw [show P * (m + 1) = P * m + P by ring, List.range_add, List.foldl_append, ihm,
          List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hmap2 : ∀ (ds : List Nat) (a0 : List α) (c0 : List β),
          (ds.map (P * m + ·)).foldl (init := (a0, c0)) (fun (aa, cc) k => let r := f (head + k); (aa ++ r.1, cc ++ r.2)) =
          ds.foldl (init := (a0, c0)) (fun (a', c') d => let rd := f (head + P * m + d); (a' ++ rd.1, c' ++ rd.2)) := by
        intro ds; induction ds with
        | nil => intro _ _; rfl
        | cons d ds ihd =>
          intro a0 c0; simp only [List.map_cons, List.foldl_cons]
          rw [show head + (P * m + d) = head + P * m + d by omega]; exact ihd _ _
      rw [hmap2, foldl_pair_init (fun d => f (head + P * m + d))]
  rw [List.range_add (n := head + P * n) (m := tail), List.foldl_append,
      List.range_add (n := head) (m := P * n), List.foldl_append,
      hmapFold head (List.range (P * n)), foldl_pair_init (fun k => f (head + k)), hmul n,
      hmapFold (head + P * n) (List.range tail), foldl_pair_init (fun d => f (head + P * n + d))]

private theorem matchIterPasses_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {fuel : Nat}
    {atoms : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {body : List SyncItemSummary}
    {baseIter : Aff3} {warpMode : Option (Option Nat)} {warpTid? : Option Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : ℤ} {q j tid : Nat}
    (hbodyOps : body.all isFlatOrConstLoop1 = true)
    (hD : D.Holds x q j)
    (hbaseNN : 0 ≤ baseIter.eval x q j)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hwarp : WarpModeMatches warpMode warpTid? tid)
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2))
    (hno1A : atoms.all (fun p => noIter1 p.1) = true)
    (hno1S : sharedLoop.all noIter1 = true)
    (hatoms : ∀ k : Nat, AtomsSound (iterListEnv env [(0, k)]) M₀ x q j tid atoms) :
    ∀ (d count : Nat) (rem rem' : List AffOp),
      matchIterPasses D tmapVals fuel atoms sharedLoop body baseIter warpMode d count rem = some rem' →
      ∃ pfx : List AffOp, rem = pfx ++ rem' ∧
        let ev := (List.range count).foldl (init := ([], [])) fun (aa, cc) idx =>
          let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, (baseIter.eval x q j).toNat + d + idx)] body
          (aa ++ r.1, cc ++ r.2)
        (∀ p ∈ ev.1, p.2.2 = false) ∧
        ev.1.map (fun p => (p.1, p.2.1)) = (evalAffOps tid q j pfx).1 ∧
        ev.2 = (evalAffOps tid q j pfx).2
  | _, 0, rem, rem', h => by
    unfold matchIterPasses at h; injection h with hr; subst hr
    exact ⟨[], rfl, by simp, by simp [evalAffOps], by simp [evalAffOps]⟩
  | d, count + 1, rem, rem', h => by
    unfold matchIterPasses at h; dsimp only at h
    set ib := some (baseIter.add (Aff3.const (d : ℤ)))
    cases he : extendAtoms D tmapVals ib fuel atoms sharedLoop with
    | none => rw [he] at h; cases h
    | some atomsD =>
      rw [he] at h; dsimp only at h
      cases hm : matchFlatItems D tmapVals ib fuel atomsD warpMode body rem with
      | none => rw [hm] at h; cases h
      | some rem1 =>
        rw [hm] at h; dsimp only at h
        set k0 := (baseIter.eval x q j).toNat + d
        have hk0Z : (k0 : ℤ) = (baseIter.add (Aff3.const (d : ℤ))).eval x q j := by
          rw [Aff3.eval_add]
          have hcd : (Aff3.const (d : ℤ)).eval x q j = (d : ℤ) := by simp [Aff3.eval, Aff3.const]
          rw [hcd]
          have htn : ((baseIter.eval x q j).toNat : ℤ) = baseIter.eval x q j := Int.toNat_of_nonneg hbaseNN
          dsimp only [k0]; omega
        have htid' : iterListEnv env [(0, k0)] .tid = some (.int (tid : ℤ)) := by simp [iterListEnv, htid]
        have hiter' : ∀ eI, ib = some eI → iterListEnv env [(0, k0)] (.iter 0) = some (.int (eI.eval x q j)) := by
          intro eI hEq; injection hEq with hEq'; subst hEq'; simp [iterListEnv, hk0Z]
        have htmaps' : ∀ p ∈ tmapVals, iterListEnv env [(0, k0)] (.tmapBytes p.1) = some (.int p.2) := by
          intro p hp; simp [iterListEnv, htmaps p hp]
        have haD := extendAtoms_sound hD htid' hiter' htmaps' sharedLoop atoms atomsD (hatoms k0) he
        have hno1D := extendAtoms_noIter1 sharedLoop atoms atomsD hno1A hno1S he
        obtain ⟨pfx1, hrem1, hnf1, hact1, hcp1⟩ :=
          matchFlatItems_sound hD htid' hwarp hiter' htmaps' hno1D haD body rem rem1 hm
        rw [← evalItemsOpt_iters_env warpTid? env M₀ k0 body hbodyOps] at hnf1 hact1 hcp1
        obtain ⟨pfxR, hremR, hnfR, hactR, hcpR⟩ :=
          matchIterPasses_sound hbodyOps hD hbaseNN htid hwarp htmaps hno1A hno1S hatoms (d + 1) count rem1 rem' h
        have hfoldEq :
            (List.range (count + 1)).foldl (init := ([], [])) (fun (aa, cc) idx =>
              let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, (baseIter.eval x q j).toNat + d + idx)] body
              (aa ++ r.1, cc ++ r.2)) =
            let r0 := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, k0)] body
            let rRest := (List.range count).foldl (init := ([], [])) (fun (aa, cc) idx =>
              let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, (baseIter.eval x q j).toNat + (d + 1) + idx)] body
              (aa ++ r.1, cc ++ r.2))
            (r0.1 ++ rRest.1, r0.2 ++ rRest.2) := by
          rw [List.range_succ_eq_map, List.foldl_cons]
          simp only [List.nil_append, Nat.add_zero, List.foldl_map]
          have hfnEq : (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (idx : Nat) =>
              let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, (baseIter.eval x q j).toNat + d + (idx + 1))] body
              (p.1 ++ r.1, p.2 ++ r.2)) =
            (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (idx : Nat) =>
              let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, (baseIter.eval x q j).toNat + (d + 1) + idx)] body
              (p.1 ++ r.1, p.2 ++ r.2)) := by
            funext p idx
            have hidx : (baseIter.eval x q j).toNat + d + (idx + 1) = (baseIter.eval x q j).toNat + (d + 1) + idx := by omega
            rw [hidx]
          rw [hfnEq, foldl_pair_init (fun idx => DlfSummary.evalItemsOpt warpTid? env M₀ [(0, (baseIter.eval x q j).toNat + (d + 1) + idx)] body)]
        refine ⟨pfx1 ++ pfxR, by rw [hrem1, hremR, List.append_assoc], ?_, ?_, ?_⟩
        · intro p hp; rw [hfoldEq] at hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact hnf1 p h1
          · exact hnfR p h2
        · rw [hfoldEq]; dsimp only
          rw [List.map_append, hact1, hactR]; simp [evalAffOps]
        · rw [hfoldEq]; dsimp only
          rw [hcp1, hcpR]; simp [evalAffOps]

private theorem evalVal_eq_of_ctaUniform {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env₁ env₂ : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (heq : ∀ v, isCtaUniformAtom (.var v) = true → env₁ v = env₂ v) :
    ∀ t : SymTerm, isCtaUniformAtom t = true → t.evalVal env₁ M₀ = t.evalVal env₂ M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, hu => by simp only [SymTerm.evalVal]; exact heq v hu
  | .app1 f a, hu => by
    simp only [isCtaUniformAtom] at hu
    simp only [SymTerm.evalVal, evalVal_eq_of_ctaUniform (M₀ := M₀) heq a hu]
  | .app2 f a b, hu => by
    simp only [isCtaUniformAtom, Bool.and_eq_true] at hu
    have ha := evalVal_eq_of_ctaUniform (M₀ := M₀) heq a hu.1.2
    have hb := evalVal_eq_of_ctaUniform (M₀ := M₀) heq b hu.2
    simp only [SymTerm.evalVal, ha, hb]
    cases a.evalVal env₂ M₀ with
    | none => rfl
    | some u =>
      cases b.evalVal env₂ M₀ with
      | none => rfl
      | some v =>
        cases f <;> (try (simp [isCtaUniformFn2] at hu; done)) <;> cases u <;> cases v <;> rfl
  | .app3 f c a b, hu => by
    simp only [isCtaUniformAtom, Bool.and_eq_true] at hu
    have hc := evalVal_eq_of_ctaUniform (M₀ := M₀) heq c hu.1.1.2
    have ha := evalVal_eq_of_ctaUniform (M₀ := M₀) heq a hu.1.2
    have hb := evalVal_eq_of_ctaUniform (M₀ := M₀) heq b hu.2
    cases f <;> (try (simp [isCtaUniformFn3] at hu; done)) <;> simp [SymTerm.evalVal, hc, ha, hb]

private theorem atomsSound_lift_ctaUniform {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal} {x : ℤ} {q : Nat}
    {atoms : List (SymTerm × SymVal)}
    (huni : atoms.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (h0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atoms)
    (t j : Nat) (iters : List (Nat × Nat)) :
    AtomsSound (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ x q j t atoms := by
  intro p hp
  have hpu := List.all_eq_true.mp huni p hp
  simp only [Bool.and_eq_true] at hpu
  obtain ⟨z, hz0, hm0⟩ := h0 p hp
  have henvEq : ∀ v, isCtaUniformAtom (.var v) = true →
      iterListEnv (cutThreadEnv cuts L cid t) iters v = cutThreadEnv cuts L cid 0 v := by
    intro v hv
    cases v with
    | tid | iter _ | srcIter _ | bound _ => simp [isCtaUniformAtom] at hv
    | sreg s =>
      simp only [isCtaUniformAtom] at hv
      cases s <;> simp [isCtaUniformSReg] at hv <;> rfl
    | _ => rfl
  have hev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ p.1 = some z := by
    unfold evalInt at hz0 ⊢; rw [evalVal_eq_of_ctaUniform henvEq p.1 hpu.1]; exact hz0
  refine ⟨z, hev, ?_⟩
  cases hv : p.2 with
  | anyInt => trivial
  | slot _ _ => rw [hv] at hpu; simp [isCtaUniformSymVal] at hpu
  | aff e =>
    rw [hv] at hpu hm0; have haJ : e.aJ = 0 := beq_iff_eq.mp hpu.2
    simpa [SymVal.Matches, Aff3.eval, haJ] using hm0
  | u32 e =>
    rw [hv] at hpu hm0; have haJ : e.aJ = 0 := beq_iff_eq.mp hpu.2
    simpa [SymVal.Matches, Aff3.eval, haJ] using hm0
  | par e =>
    rw [hv] at hpu hm0; have haJ : e.aJ = 0 := beq_iff_eq.mp hpu.2
    simpa [SymVal.Matches, Aff3.eval, haJ] using hm0
  | parOff o e =>
    rw [hv] at hpu hm0
    simp only [isCtaUniformSymVal, Bool.and_eq_true, beq_iff_eq] at hpu
    simpa [SymVal.Matches, Aff3.eval, hpu.2.1, hpu.2.2] using hm0
  | mod4 e =>
    rw [hv] at hpu hm0; have haJ : e.aJ = 0 := beq_iff_eq.mp hpu.2
    simpa [SymVal.Matches, Aff3.eval, haJ] using hm0

private theorem checkRoundNeedsMatch_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {fuel : Nat} {atomsTop : List (SymTerm × SymVal)}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : ℤ} {q : Nat}
    (hD : D.Holds x q 0)
    (htid : env .tid = some (.int 0))
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2))
    (hatoms : AtomsSound env M₀ x q 0 0 atomsTop)
    {defS : SymTerm} {defA : Nat}
    (hdef : max 1 ((evalInt env M₀ defS).getD 1).toNat = max 1 defA) :
    ∀ (rs : List (Nat × SymTerm)) (ra : List (Nat × Nat)),
      checkRoundNeedsMatch D tmapVals fuel atomsTop rs ra = true →
      ∀ J : Nat,
        max 1 ((evalInt env M₀ ((rs.lookup J).getD defS)).getD 1).toNat =
          max 1 ((ra.lookup J).getD defA)
  | [], [], _, _ => by simpa [List.lookup] using hdef
  | [], _ :: _, h, _ => by simp [checkRoundNeedsMatch] at h
  | _ :: _, [], h, _ => by simp [checkRoundNeedsMatch] at h
  | (rS, tS) :: rs, (rA, nA) :: ra, h, J => by
    unfold checkRoundNeedsMatch at h
    have ⟨h12, hrec⟩ := Bool.and_eq_true_iff.mp h
    have ⟨hrEqB, hvOk⟩ := Bool.and_eq_true_iff.mp h12
    have hrEq : rS = rA := beq_iff_eq.mp hrEqB
    subst hrEq
    by_cases hJ : J = rS
    · subst hJ
      simp only [List.lookup, BEq.rfl, Option.getD_some]
      cases hev : evalSymVal D tmapVals none atomsTop fuel tS with
      | none => rw [hev] at hvOk; cases hvOk
      | some v =>
        rw [hev] at hvOk; dsimp only at hvOk
        cases hc : v.asConst? with
        | none => rw [hc] at hvOk; cases hvOk
        | some z =>
          rw [hc] at hvOk; dsimp only at hvOk
          obtain ⟨zv, hzv, hzm⟩ := evalSymVal_sound hD htid (by simp) htmaps hatoms fuel tS v hev
          have hzeq := SymVal.asConst?_matches hc hzm
          rw [hzv, Option.getD_some, hzeq]; exact beq_iff_eq.mp hvOk
    · have hne : (J == rS) = false := beq_eq_false_iff_ne.mpr hJ
      simpa [List.lookup, hne] using checkRoundNeedsMatch_sound hD htid htmaps hatoms hdef rs ra hrec J

private theorem checkPeriodicNeedsMatch_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {fuel : Nat} {atomsTop : List (SymTerm × SymVal)}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : ℤ} {q : Nat}
    (hD : D.Holds x q 0) (htid : env .tid = some (.int 0))
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2))
    (hatoms : AtomsSound env M₀ x q 0 0 atomsTop) :
    ∀ (ps : List SymTerm) (pa : List Nat),
      checkPeriodicNeedsMatch D tmapVals fuel atomsTop ps pa = true →
      ps.length = pa.length ∧
      ∀ (i : Nat) (tS : SymTerm) (nA : Nat),
        ps[i]? = some tS → pa[i]? = some nA →
        max 1 ((evalInt env M₀ tS).getD 1).toNat = max 1 nA
  | [], [], _ => ⟨rfl, fun _ _ _ h => by simp at h⟩
  | [], _ :: _, h => by simp [checkPeriodicNeedsMatch] at h
  | _ :: _, [], h => by simp [checkPeriodicNeedsMatch] at h
  | tS :: rs, nA :: ra, h => by
    unfold checkPeriodicNeedsMatch at h
    have ⟨hcur, hrec⟩ := Bool.and_eq_true_iff.mp h
    have ⟨hlen, hvals⟩ := checkPeriodicNeedsMatch_sound hD htid htmaps hatoms rs ra hrec
    refine ⟨by simp [hlen], fun i t0 n0 ht0 hn0 => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht0 hn0
      subst ht0; subst hn0
      cases hv : evalSymVal D tmapVals none atomsTop fuel tS with
      | none => rw [hv] at hcur; cases hcur
      | some v =>
        rw [hv] at hcur; dsimp only at hcur
        cases hc : v.asConst? with
        | none => rw [hc] at hcur; cases hcur
        | some z =>
          rw [hc] at hcur; dsimp only at hcur
          obtain ⟨zv, hEv, hM⟩ := evalSymVal_sound hD htid (by simp) htmaps hatoms fuel tS v hv
          have hzv := SymVal.asConst?_matches hc hM
          rw [hEv, Option.getD_some, hzv]; exact beq_iff_eq.mp hcur
    | succ i' =>
      simp only [List.getElem?_cons_succ] at ht0 hn0
      exact hvals i' t0 n0 ht0 hn0

private theorem checkObjectsMatchAff_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {fuel : Nat} {atomsTop : List (SymTerm × SymVal)}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : ℤ} {q : Nat}
    (hD : D.Holds x q 0)
    (htid : env .tid = some (.int 0))
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2))
    (hatoms : AtomsSound env M₀ x q 0 0 atomsTop) :
    ∀ (os : List SyncObjSummary) (oa : List AffObj),
      checkObjectsMatchAff D tmapVals fuel atomsTop os oa = true →
      os.map (·.objId) = oa.map (·.objId) ∧
      ∀ (k : Nat) (obS : SyncObjSummary) (obA : AffObj),
        os[k]? = some obS → oa[k]? = some obA →
        (∀ J : Nat, max 1 ((evalInt env M₀
          (if obS.periodicNeeds.isEmpty then (obS.roundNeeds.lookup J).getD obS.need
           else (obS.periodicNeeds[J % obS.periodicNeeds.length]?).getD obS.need)).getD 1).toNat = obA.needAt J) ∧
        ((evalInt env M₀ obS.phases).getD 0).toNat = (obA.phases.eval q 0).toNat
  | [], [], _ => ⟨rfl, fun _ _ _ h => by simp at h⟩
  | [], _ :: _, h => by simp [checkObjectsMatchAff] at h
  | _ :: _, [], h => by simp [checkObjectsMatchAff] at h
  | obS :: rs, obA :: ra, h => by
    unfold checkObjectsMatchAff at h
    have ⟨h1234, hrec⟩ := Bool.and_eq_true_iff.mp h
    have ⟨h123, hperOk⟩ := Bool.and_eq_true_iff.mp h1234
    have ⟨h12, hrnOk⟩ := Bool.and_eq_true_iff.mp h123
    have ⟨hid, hcur⟩ := Bool.and_eq_true_iff.mp h12
    have hidEq : obS.objId = obA.objId := beq_iff_eq.mp hid
    have ⟨hidsR, hvalsR⟩ := checkObjectsMatchAff_sound hD htid htmaps hatoms rs ra hrec
    refine ⟨by simp [hidEq, hidsR], fun k s0 a0 hs0 ha0 => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs0 ha0
      subst hs0; subst ha0
      cases hnd : evalSymVal D tmapVals none atomsTop fuel obS.need with
      | none => rw [hnd] at hcur; cases hcur
      | some vNd =>
        cases hph : evalSymVal D tmapVals none atomsTop fuel obS.phases with
        | none => rw [hnd, hph] at hcur; cases hcur
        | some vPh =>
          cases vPh with
          | aff ePh =>
            rw [hnd, hph] at hcur; dsimp only at hcur
            cases hc : vNd.asConst? with
            | none => rw [hc] at hcur; cases hcur
            | some ndZ =>
              rw [hc] at hcur; dsimp only at hcur; simp only [Bool.and_eq_true, beq_iff_eq] at hcur
              obtain ⟨znd, hndEv, hndM⟩ := evalSymVal_sound hD htid (by simp) htmaps hatoms fuel obS.need vNd hnd
              obtain ⟨zph, hphEv, hphM⟩ := evalSymVal_sound hD htid (by simp) htmaps hatoms fuel obS.phases (.aff ePh) hph
              have hznd := SymVal.asConst?_matches hc hndM
              have hzph : zph = obA.phases.eval q 0 := by rw [hphM]; exact aff3EqAff_sound hcur.2 x q 0
              have hdef : max 1 ((evalInt env M₀ obS.need).getD 1).toNat = max 1 obA.need := by
                rw [hndEv, Option.getD_some, hznd]; exact hcur.1
              have hrnSEmpty : obS.roundNeeds = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hrnOk).1
              have hrnEmpty : obA.roundNeeds = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hrnOk).2
              have ⟨hperLen, hperVals⟩ := checkPeriodicNeedsMatch_sound hD htid htmaps hatoms obS.periodicNeeds obA.periodicNeeds hperOk
              refine ⟨fun J => ?_, by rw [hphEv, Option.getD_some, hzph]⟩
              by_cases hpe : obS.periodicNeeds.isEmpty = true
              · have hpeS : obS.periodicNeeds = [] := List.isEmpty_iff.mp hpe
                have hpeA : obA.periodicNeeds = [] := List.eq_nil_of_length_eq_zero (by rw [← hperLen, hpeS]; rfl)
                simp [AffObj.needAt, hpeS, hpeA, hrnSEmpty, hrnEmpty, hdef]
              · have hpeSF : obS.periodicNeeds.isEmpty = false := by cases h : obS.periodicNeeds.isEmpty <;> simp_all
                have hlenPos : 0 < obS.periodicNeeds.length := by
                  cases h : obS.periodicNeeds with | nil => simp [h] at hpeSF | cons _ _ => simp
                have hpeAF : obA.periodicNeeds.isEmpty = false := by
                  cases h : obA.periodicNeeds with | nil => rw [h] at hperLen; simp only [List.length_nil] at hperLen; omega | cons _ _ => rfl
                unfold AffObj.needAt
                simp only [hpeSF, hpeAF, Bool.false_eq_true, ↓reduceIte, hperLen]
                have hlt : J % obA.periodicNeeds.length < obA.periodicNeeds.length := Nat.mod_lt J (by omega)
                have hltS : J % obA.periodicNeeds.length < obS.periodicNeeds.length := by omega
                rw [List.getElem?_eq_getElem hltS, List.getElem?_eq_getElem hlt, Option.getD_some, Option.getD_some]
                exact hperVals (J % obA.periodicNeeds.length) _ _ (List.getElem?_eq_getElem hltS) (List.getElem?_eq_getElem hlt)
          | _ => rw [hnd, hph] at hcur; cases hcur
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hs0 ha0
      exact hvalsR k' s0 a0 hs0 ha0

private theorem checkGroupMatchesAff_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {fuel : Nat}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm}
    {gS : SyncGroupSummary} {gA : AffGroup} {us : GroupUnrollSpec} {explicitWarp : Bool}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal} {x : ℤ} {q t : Nat}
    (hD0 : D.Holds x q 0)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hno1Loop : sharedLoop.all noIter1 = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atomsTop)
    (htMem : t ∈ gS.threads)
    (hchk : checkGroupMatchesAff D tmapVals fuel atomsTop sharedLoop gS gA us explicitWarp = true) :
    gS.threads = gA.threads ∧
    let (raw, copies) := DlfSummary.evalItemsOpt (if explicitWarp then some t else none) (cutThreadEnv cuts L cid t) M₀ [] gS.items
    (∀ p ∈ raw, p.2.2 = false) ∧
    raw.map (fun p => (p.1, p.2.1)) = (gA.evalThread t q).1 ∧
    copies = (gA.evalThread t q).2 := by
  unfold checkGroupMatchesAff at hchk
  set warpMode := groupWarpMode explicitWarp gS.threads
  set warpTid? : Option Nat := if explicitWarp then some t else none
  have hwarp : WarpModeMatches warpMode warpTid? t := groupWarpMode_matches explicitWarp gS.threads htMem
  have ⟨hthB, hbody⟩ := Bool.and_eq_true_iff.mp hchk
  have hthEq : gS.threads = gA.threads := beq_iff_eq.mp hthB
  refine ⟨hthEq, ?_⟩
  set env := cutThreadEnv cuts L cid t
  have htid : env .tid = some (.int (t : ℤ)) := rfl
  have htmapsT : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2) := fun p hp => htmaps p hp
  have hno1Top : atomsTop.all (fun p => noIter1 p.1) = true :=
    List.all_eq_true.mpr fun p hp => isCtaUniformAtom_noIter1 p.1 (Bool.and_eq_true_iff.mp (List.all_eq_true.mp huniTop p hp)).1
  have hatomsTopT : ∀ (j : Nat) (iters : List (Nat × Nat)),
      AtomsSound (iterListEnv env iters) M₀ x q j t atomsTop := fun j iters =>
    atomsSound_lift_ctaUniform huniTop hatomsTop0 t j iters
  have hatomsTopNil : AtomsSound env M₀ x q 0 t atomsTop := by
    simpa [iterListEnv_nil] using hatomsTopT 0 []
  cases hsp : splitGroupItems gS.items with
  | none => rw [hsp] at hbody; cases hbody
  | some triple =>
    rcases triple with ⟨preItems, lp?, postItems⟩
    rw [hsp] at hbody; dsimp only at hbody
    have hspS := splitGroupItems_sound gS.items preItems postItems lp? hsp
    cases lp? with
    | none =>
      obtain ⟨hitemsEq, _, _⟩ := hspS
      have ⟨hlpNone, hflat⟩ := Bool.and_eq_true_iff.mp hbody
      cases hglp : gA.loop? with
      | some _ => rw [hglp] at hlpNone; cases hlpNone
      | none =>
        cases hm : matchFlatItems D tmapVals none fuel atomsTop warpMode (preItems ++ postItems) (gA.pre ++ gA.post) with
        | none => rw [hm] at hflat; cases hflat
        | some r =>
          cases r with
          | cons _ _ => rw [hm] at hflat; cases hflat
          | nil =>
            obtain ⟨pfx, hpfxEq, hnf, hact, hcp⟩ :=
              matchFlatItems_sound hD0 htid hwarp (by simp) htmapsT hno1Top hatomsTopNil (preItems ++ postItems) (gA.pre ++ gA.post) [] hm
            rw [List.append_nil] at hpfxEq; subst hpfxEq
            rw [hitemsEq]
            refine ⟨hnf, ?_, ?_⟩
            · rw [hact]; unfold AffGroup.evalThread; rw [hglp]; simp [evalAffOps]
            · rw [hcp]; unfold AffGroup.evalThread; rw [hglp]; simp [evalAffOps]
    | some lpS =>
      rcases lpS with ⟨lGuard, lTrips, bodyItems⟩
      obtain ⟨siteL, placeL, thL, hitemsEq, hbodyOps, _⟩ := hspS
      simp only at hbody
      cases hmPre : matchFlatItems D tmapVals none fuel atomsTop warpMode preItems gA.pre with
      | none => rw [hmPre] at hbody; cases hbody
      | some remPre =>
        rw [hmPre] at hbody; dsimp only at hbody
        obtain ⟨pfxPre, hpfxPre, hnfPre, hactPre, hcpPre⟩ :=
          matchFlatItems_sound hD0 htid hwarp (by simp) htmapsT hno1Top hatomsTopNil preItems gA.pre remPre hmPre
        cases hvg : evalSymVal D tmapVals none atomsTop fuel lGuard with
        | none => rw [hvg] at hbody; cases hbody
        | some vg =>
          rw [hvg] at hbody; simp only at hbody
          obtain ⟨zg, hgEv, hgM⟩ := evalSymVal_sound hD0 htid (by simp) htmapsT hatomsTopNil fuel lGuard vg hvg
          cases hcg : vg.asConst? with
          | none => rw [hcg] at hbody; cases hbody
          | some cg =>
            rw [hcg] at hbody; have hzg := SymVal.asConst?_matches hcg hgM
            rw [hitemsEq, evalItemsOpt_append, evalItemsOpt_append]
            -- Analyze `cg = 0` vs `cg = 1`
            by_cases hcg0 : cg = 0
            · subst hcg0
              have ⟨h0a, hpostB⟩ := Bool.and_eq_true_iff.mp hbody
              have ⟨hremEmp, hlpNone⟩ := Bool.and_eq_true_iff.mp h0a
              have hremNil : remPre = [] := List.isEmpty_iff.mp hremEmp
              subst hremNil; rw [List.append_nil] at hpfxPre; subst hpfxPre
              cases hglp : gA.loop? with
              | some _ => rw [hglp] at hlpNone; cases hlpNone
              | none =>
                cases hmPost : matchFlatItems D tmapVals none fuel atomsTop warpMode postItems gA.post with
                | none => rw [hmPost] at hpostB; cases hpostB
                | some rPost =>
                  cases rPost with
                  | cons _ _ => rw [hmPost] at hpostB; cases hpostB
                  | nil =>
                    obtain ⟨pfxPost, hpfxPost, hnfPost, hactPost, hcpPost⟩ :=
                      matchFlatItems_sound hD0 htid hwarp (by simp) htmapsT hno1Top hatomsTopNil postItems gA.post [] hmPost
                    rw [List.append_nil] at hpfxPost; subst hpfxPost
                    have hlpEv : DlfSummary.evalItemsOpt warpTid? env M₀ [] [.loop 0 siteL placeL lGuard lTrips thL bodyItems] = ([], []) := by
                      simp [DlfSummary.evalItemsOpt, iterListEnv_nil, hgEv, hzg]
                    rw [hlpEv]
                    refine ⟨?_, ?_, ?_⟩
                    · intro p hp; simp only [List.append_nil] at hp
                      rcases List.mem_append.mp hp with h1 | h2
                      · exact hnfPre p h1
                      · exact hnfPost p h2
                    · simp only [List.append_nil, List.map_append, hactPre, hactPost]
                      unfold AffGroup.evalThread; rw [hglp]; simp
                    · simp only [List.append_nil, hcpPre, hcpPost]
                      unfold AffGroup.evalThread; rw [hglp]; simp
            · by_cases hcg1 : cg = 1
              · subst hcg1
                cases hvt : evalSymVal D tmapVals none atomsTop fuel lTrips with
                | none => rw [hvt] at hbody; cases hbody
                | some vt =>
                  cases vt with
                  | aff eTr =>
                    rw [hvt] at hbody; simp only at hbody
                    obtain ⟨ztr, htrEv, htrM⟩ := evalSymVal_sound hD0 htid (by simp) htmapsT hatomsTopNil fuel lTrips (.aff eTr) hvt
                    have hlpEv : DlfSummary.evalItemsOpt warpTid? env M₀ [] [.loop 0 siteL placeL lGuard lTrips thL bodyItems] =
                        (List.range ztr.toNat).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
                          let (bA, bC) := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, k)] bodyItems
                          (aAcc ++ bA, cAcc ++ bC) := by
                      simp [DlfSummary.evalItemsOpt, iterListEnv_nil, hgEv, hzg, htrEv]
                    rw [hlpEv]
                    cases hglp : gA.loop? with
                    | none =>
                      rw [hglp] at hbody
                      by_cases hc : (remPre.isEmpty && eTr.aX == 0 && eTr.aQ == 0 && eTr.aJ == 0 && 0 ≤ eTr.aC) = true
                      · rw [if_pos hc] at hbody
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                        have hremNil : remPre = [] := List.isEmpty_iff.mp hc.1.1.1.1
                        subst hremNil; rw [List.append_nil] at hpfxPre; subst hpfxPre
                        have hztrEq : ztr.toNat = eTr.aC.toNat := by
                          simp only [SymVal.Matches, Aff3.eval, hc.1.1.1.2, hc.1.1.2, hc.1.2, zero_mul, zero_add] at htrM
                          rw [htrM]
                        cases hmp : matchIterPasses D tmapVals fuel atomsTop sharedLoop bodyItems (Aff3.const 0) warpMode 0 eTr.aC.toNat gA.post with
                        | none => rw [hmp] at hbody; cases hbody
                        | some remPost =>
                          rw [hmp] at hbody; simp only at hbody
                          cases hmp2 : matchFlatItems D tmapVals none fuel atomsTop warpMode postItems remPost with
                          | none => rw [hmp2] at hbody; cases hbody
                          | some r2 =>
                            cases r2 with
                            | cons _ _ => rw [hmp2] at hbody; cases hbody
                            | nil =>
                              obtain ⟨pfxLp, hpostEq1, hnfLp, hactLp, hcpLp⟩ :=
                                matchIterPasses_sound hbodyOps hD0 (by simp [Aff3.eval, Aff3.const]) htid hwarp htmapsT hno1Top hno1Loop (fun k => hatomsTopT 0 [(0, k)]) 0 eTr.aC.toNat gA.post remPost hmp
                              obtain ⟨pfxPost, hremEq, hnfPost, hactPost, hcpPost⟩ :=
                                matchFlatItems_sound hD0 htid hwarp (by simp) htmapsT hno1Top hatomsTopNil postItems remPost [] hmp2
                              rw [List.append_nil] at hremEq; subst hremEq
                              rw [hztrEq]
                              have h0z : ((Aff3.const 0).eval x q 0).toNat + 0 = 0 := by simp [Aff3.eval, Aff3.const]
                              have hfn0 : (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (idx : Nat) =>
                                  let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, ((Aff3.const 0).eval x q 0).toNat + 0 + idx)] bodyItems
                                  (p.1 ++ r.1, p.2 ++ r.2)) =
                                (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (k : Nat) =>
                                  let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, k)] bodyItems
                                  (p.1 ++ r.1, p.2 ++ r.2)) := by
                                funext p k; rw [h0z, Nat.zero_add]
                              rw [hfn0] at hnfLp hactLp hcpLp
                              refine ⟨?_, ?_, ?_⟩
                              · intro p hp
                                rcases List.mem_append.mp hp with h12 | h3
                                · rcases List.mem_append.mp h12 with h1 | h2
                                  · exact hnfPre p h1
                                  · exact hnfLp p h2
                                · exact hnfPost p h3
                              · simp only [List.map_append, hactPre, hactLp, hactPost]
                                unfold AffGroup.evalThread; rw [hglp, hpostEq1]
                                simp [evalAffOps, List.append_assoc]
                              · dsimp only; rw [hcpPre, hcpLp, hcpPost]
                                unfold AffGroup.evalThread; rw [hglp, hpostEq1]
                                simp [evalAffOps, List.append_assoc]
                      · rw [if_neg hc] at hbody; cases hbody
                    | some lp =>
                      rw [hglp] at hbody
                      have ⟨hb0, hmatches⟩ := Bool.and_eq_true_iff.mp hbody
                      have ⟨hb1, hlpPos⟩ := Bool.and_eq_true_iff.mp hb0
                      have ⟨hb2, haCEq⟩ := Bool.and_eq_true_iff.mp hb1
                      have ⟨hb3, haQEq⟩ := Bool.and_eq_true_iff.mp hb2
                      have ⟨hb4, haJ0⟩ := Bool.and_eq_true_iff.mp hb3
                      have ⟨huPPos, haX0⟩ := Bool.and_eq_true_iff.mp hb4
                      have ⟨hheadBody, htailOk⟩ := Bool.and_eq_true_iff.mp hmatches
                      have ⟨hheadOk, hbodyOk⟩ := Bool.and_eq_true_iff.mp hheadBody
                      have hlp1 := Aff.leQ_sound hlpPos hD0.2.2.1
                      simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hlp1
                      set nOuter : Nat := ((lp.tQ : ℤ) * (q : ℤ) + lp.tC).toNat
                      have hnOuterZ : (nOuter : ℤ) = (lp.tQ : ℤ) * (q : ℤ) + lp.tC := Int.toNat_of_nonneg (by omega)
                      have hztrEq : ztr.toNat = us.headCount + us.unrollP * nOuter + us.tailCount := by
                        have h1 : eTr.aX = 0 := beq_iff_eq.mp haX0
                        have h2 : eTr.aJ = 0 := beq_iff_eq.mp haJ0
                        have h3 : eTr.aQ = (us.unrollP : ℤ) * (lp.tQ : ℤ) := beq_iff_eq.mp haQEq
                        have h4 : eTr.aC = (us.headCount : ℤ) + (us.unrollP : ℤ) * lp.tC + (us.tailCount : ℤ) := beq_iff_eq.mp haCEq
                        simp only [SymVal.Matches, Aff3.eval, h1, h2, h3, h4, zero_mul, zero_add] at htrM
                        have hmulZ : ((us.headCount + us.unrollP * nOuter + us.tailCount : Nat) : ℤ) = ztr := by
                          push_cast; rw [hnOuterZ, htrM]; ring
                        omega
                      -- Extract head match, body match, tail match
                      cases hmh : matchIterPasses D tmapVals fuel atomsTop sharedLoop bodyItems (Aff3.const 0) warpMode 0 us.headCount remPre with
                      | none => rw [hmh] at hheadOk; cases hheadOk
                      | some rh =>
                        cases rh with
                        | cons _ _ => rw [hmh] at hheadOk; cases hheadOk
                        | nil =>
                          cases hmb : matchIterPasses (D.withLoop lp.tQ lp.tC) tmapVals fuel atomsTop sharedLoop bodyItems ⟨0, 0, (us.unrollP : ℤ), (us.headCount : ℤ)⟩ warpMode 0 us.unrollP lp.body with
                          | none => rw [hmb] at hbodyOk; cases hbodyOk
                          | some rb =>
                            cases rb with
                            | cons _ _ => rw [hmb] at hbodyOk; cases hbodyOk
                            | nil =>
                              cases hmt : matchIterPasses D tmapVals fuel atomsTop sharedLoop bodyItems ⟨0, (us.unrollP : ℤ) * (lp.tQ : ℤ), 0, (us.headCount : ℤ) + (us.unrollP : ℤ) * lp.tC⟩ warpMode 0 us.tailCount gA.post with
                              | none => rw [hmt] at htailOk; cases htailOk
                              | some remPost =>
                                rw [hmt] at htailOk; simp only at htailOk
                                cases hmp2 : matchFlatItems D tmapVals none fuel atomsTop warpMode postItems remPost with
                                | none => rw [hmp2] at htailOk; cases htailOk
                                | some r2 =>
                                  cases r2 with
                                  | cons _ _ => rw [hmp2] at htailOk; cases htailOk
                                  | nil =>
                                    -- 0. Head peeled iterations `0 .. us.headCount - 1`
                                    obtain ⟨pfxHead, hremPreEq, hnfHead, hactHead, hcpHead⟩ :=
                                      matchIterPasses_sound hbodyOps hD0 (by simp [Aff3.eval, Aff3.const]) htid hwarp htmapsT hno1Top hno1Loop (fun k => hatomsTopT 0 [(0, k)]) 0 us.headCount remPre [] hmh
                                    rw [List.append_nil] at hremPreEq; subst hremPreEq
                                    have hh0 : ((Aff3.const 0).eval x q 0).toNat + 0 = 0 := by simp [Aff3.eval, Aff3.const]
                                    have hfnH : (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (idx : Nat) =>
                                        let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, ((Aff3.const 0).eval x q 0).toNat + 0 + idx)] bodyItems
                                        (p.1 ++ r.1, p.2 ++ r.2)) =
                                      (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (k : Nat) =>
                                        let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, k)] bodyItems
                                        (p.1 ++ r.1, p.2 ++ r.2)) := by
                                      funext p k; rw [hh0, Nat.zero_add]
                                    rw [hfnH] at hnfHead hactHead hcpHead
                                    -- 1. Main loop iterations `j < nOuter`
                                    have hperJ : ∀ j < nOuter,
                                        let evJ := (List.range us.unrollP).foldl (init := ([], [])) fun (a', c') d =>
                                          let rd := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, us.headCount + us.unrollP * j + d)] bodyItems
                                          (a' ++ rd.1, c' ++ rd.2)
                                        (∀ p ∈ evJ.1, p.2.2 = false) ∧
                                        evJ.1.map (fun p => (p.1, p.2.1)) = (evalAffOps t q j lp.body).1 ∧
                                        evJ.2 = (evalAffOps t q j lp.body).2 := by
                                      intro j hj
                                      have hDj : (D.withLoop lp.tQ lp.tC).Holds x q j := by
                                        unfold AffDom.Holds AffDom.withLoop; dsimp only; exact ⟨hD0.1, hD0.2.1, hD0.2.2.1, hD0.2.2.2.1, hD0.2.2.2.2.1, hD0.2.2.2.2.2.1, by omega⟩
                                      have hbaseNN : 0 ≤ (⟨0, 0, (us.unrollP : ℤ), (us.headCount : ℤ)⟩ : Aff3).eval x q j := by
                                        simp [Aff3.eval]; positivity
                                      obtain ⟨pfxB, hlpBEq, hnfB, hactB, hcpB⟩ :=
                                        matchIterPasses_sound hbodyOps hDj hbaseNN htid hwarp htmapsT hno1Top hno1Loop (fun k => hatomsTopT j [(0, k)]) 0 us.unrollP lp.body [] hmb
                                      rw [List.append_nil] at hlpBEq; subst hlpBEq
                                      have hbN : ((⟨0, 0, (us.unrollP : ℤ), (us.headCount : ℤ)⟩ : Aff3).eval x q j).toNat + 0 = us.headCount + us.unrollP * j := by
                                        simp only [Aff3.eval, zero_mul, zero_add, add_zero]
                                        have : ((us.headCount + us.unrollP * j : Nat) : ℤ) = (us.unrollP : ℤ) * (j : ℤ) + (us.headCount : ℤ) := by push_cast; ring
                                        omega
                                      have hfnB : (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (idx : Nat) =>
                                          let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, ((⟨0, 0, (us.unrollP : ℤ), (us.headCount : ℤ)⟩ : Aff3).eval x q j).toNat + 0 + idx)] bodyItems
                                          (p.1 ++ r.1, p.2 ++ r.2)) =
                                        (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (d : Nat) =>
                                          let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, us.headCount + us.unrollP * j + d)] bodyItems
                                          (p.1 ++ r.1, p.2 ++ r.2)) := by
                                        funext p d; rw [hbN]
                                      rw [hfnB] at hnfB hactB hcpB
                                      exact ⟨hnfB, hactB, hcpB⟩
                                    -- Fold over `List.range nOuter`
                                    have hmainFold : ∀ (m : Nat), m ≤ nOuter →
                                        let evM := (List.range m).foldl (init := ([], [])) fun (aa, cc) j =>
                                          let r := (List.range us.unrollP).foldl (init := ([], [])) fun (a', c') d =>
                                            let rd := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, us.headCount + us.unrollP * j + d)] bodyItems
                                            (a' ++ rd.1, c' ++ rd.2)
                                          (aa ++ r.1, cc ++ r.2)
                                        let afM := (List.range m).foldl (init := ([], [])) fun (aa, cc) j =>
                                          let r := evalAffOps t q j lp.body
                                          (aa ++ r.1, cc ++ r.2)
                                        (∀ p ∈ evM.1, p.2.2 = false) ∧
                                        evM.1.map (fun p => (p.1, p.2.1)) = afM.1 ∧
                                        evM.2 = afM.2 := by
                                      intro m; induction m with
                                      | zero => intro _; exact ⟨by simp, by simp, by simp⟩
                                      | succ m ihm =>
                                        intro hmLe
                                        obtain ⟨hnfM, hactM, hcpM⟩ := ihm (by omega)
                                        obtain ⟨hnfJ, hactJ, hcpJ⟩ := hperJ m (by omega)
                                        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                                        refine ⟨?_, ?_, ?_⟩
                                        · intro p hp
                                          rcases List.mem_append.mp hp with h1 | h2
                                          · exact hnfM p h1
                                          · exact hnfJ p h2
                                        · rw [List.map_append, hactM, hactJ]
                                        · rw [hcpM, hcpJ]
                                    obtain ⟨hnfMain, hactMain, hcpMain⟩ := hmainFold nOuter le_rfl
                                    -- 2. Tail iterations `0 .. us.tailCount - 1`
                                    have htailBaseNN : 0 ≤ (⟨0, (us.unrollP : ℤ) * (lp.tQ : ℤ), 0, (us.headCount : ℤ) + (us.unrollP : ℤ) * lp.tC⟩ : Aff3).eval x q 0 := by
                                      simp only [Aff3.eval, zero_mul, zero_add, add_zero]
                                      have : (us.unrollP : ℤ) * (lp.tQ : ℤ) * (q : ℤ) + ((us.headCount : ℤ) + (us.unrollP : ℤ) * lp.tC) =
                                          (us.headCount : ℤ) + (us.unrollP : ℤ) * ((lp.tQ : ℤ) * (q : ℤ) + lp.tC) := by ring
                                      rw [this]; nlinarith
                                    obtain ⟨pfxTail, hpostEq1, hnfTail, hactTail, hcpTail⟩ :=
                                      matchIterPasses_sound hbodyOps hD0 htailBaseNN htid hwarp htmapsT hno1Top hno1Loop (fun k => hatomsTopT 0 [(0, k)]) 0 us.tailCount gA.post remPost hmt
                                    have htN : ((⟨0, (us.unrollP : ℤ) * (lp.tQ : ℤ), 0, (us.headCount : ℤ) + (us.unrollP : ℤ) * lp.tC⟩ : Aff3).eval x q 0).toNat + 0 =
                                        us.headCount + us.unrollP * nOuter := by
                                      simp only [Aff3.eval, zero_mul, zero_add, add_zero]
                                      have : ((us.headCount + us.unrollP * nOuter : Nat) : ℤ) = (us.unrollP : ℤ) * (lp.tQ : ℤ) * (q : ℤ) + ((us.headCount : ℤ) + (us.unrollP : ℤ) * lp.tC) := by
                                        push_cast; rw [hnOuterZ]; ring
                                      omega
                                    have hfnT : (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (idx : Nat) =>
                                        let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, ((⟨0, (us.unrollP : ℤ) * (lp.tQ : ℤ), 0, (us.headCount : ℤ) + (us.unrollP : ℤ) * lp.tC⟩ : Aff3).eval x q 0).toNat + 0 + idx)] bodyItems
                                        (p.1 ++ r.1, p.2 ++ r.2)) =
                                      (fun (p : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (d : Nat) =>
                                        let r := DlfSummary.evalItemsOpt warpTid? env M₀ [(0, us.headCount + us.unrollP * nOuter + d)] bodyItems
                                        (p.1 ++ r.1, p.2 ++ r.2)) := by
                                      funext p d; rw [htN]
                                    rw [hfnT] at hnfTail hactTail hcpTail
                                    -- 3. Post items
                                    obtain ⟨pfxPost, hremEq, hnfPost, hactPost, hcpPost⟩ :=
                                      matchFlatItems_sound hD0 htid hwarp (by simp) htmapsT hno1Top hatomsTopNil postItems remPost [] hmp2
                                    rw [List.append_nil] at hremEq; subst hremEq
                                    -- Combine `(pre ++ head) ++ main ++ (tail ++ post)`!
                                    rw [hztrEq, foldl_range_head_mul_tail us.headCount us.unrollP nOuter us.tailCount (fun k => DlfSummary.evalItemsOpt warpTid? env M₀ [(0, k)] bodyItems)]
                                    refine ⟨?_, ?_, ?_⟩
                                    · intro p hp
                                      rcases List.mem_append.mp hp with h12 | h3
                                      · rcases List.mem_append.mp h12 with h1 | h2
                                        · exact hnfPre p h1
                                        · rcases List.mem_append.mp h2 with h2ab | h2c
                                          · rcases List.mem_append.mp h2ab with h2a | h2b
                                            · exact hnfHead p h2a
                                            · exact hnfMain p h2b
                                          · exact hnfTail p h2c
                                      · exact hnfPost p h3
                                    · simp only [List.map_append, hactPre, hactHead, hactMain, hactTail, hactPost]
                                      unfold AffGroup.evalThread; rw [hglp, hpfxPre, hpostEq1]
                                      simp only [evalAffOps, List.map_append, List.append_assoc]; rfl
                                    · simp only [hcpPre, hcpHead, hcpMain, hcpTail, hcpPost]
                                      unfold AffGroup.evalThread; rw [hglp, hpfxPre, hpostEq1]
                                      simp only [evalAffOps, List.filterMap_append, List.append_assoc]; rfl
                  | _ => rw [hvt] at hbody; cases hbody
              · cases cg with
                | ofNat n =>
                  cases n with
                  | zero => exact absurd rfl hcg0
                  | succ n =>
                    cases n with
                    | zero => exact absurd rfl hcg1
                    | succ _ => cases hbody
                | negSucc _ => cases hbody

/-- **Master Pipeline Bridge Theorem**:
If `AS.checkAll = true` and `checkDlfMatchesAffSpec S AS D tmapVals baseAtoms sharedTop sharedLoop unrollSpecs fuel = true`,
and at launch `(L, cid, M₀, cuts)` we have `D.Holds x q 0`, `tmapVals` matching `L.tmaps`, and
`baseAtoms` sound at `(t = 0, iters = [])`, then ALL SIX `SyncModel` conditions hold on
`S.syncModel L cid M₀ cuts` and `S.syncPlan L cid M₀ cuts`! -/
theorem DlfSummary.conditionsHold_of_pipeBridge {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DlfSummary} {AS : AffSpec} {D : AffDom}
    {tmapVals : List (Nat × ℤ)} {baseAtoms : List (SymTerm × SymVal)}
    {sharedTop sharedLoop : List SymTerm} {unrollSpecs : List GroupUnrollSpec} {fuel : Nat}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal} {x : ℤ} {q : Nat}
    (hchk : AS.checkAll = true)
    (hmatch : checkDlfMatchesAffSpec S AS D tmapVals baseAtoms sharedTop sharedLoop unrollSpecs fuel = true)
    (hD0 : D.Holds x q 0)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hatoms0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 baseAtoms) :
    let M := S.syncModel L cid M₀ cuts
    let P := S.syncPlan L cid M₀ cuts
    M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P := by
  unfold checkDlfMatchesAffSpec at hmatch
  have ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp hmatch
  have ⟨h0', hno1Loop⟩ := Bool.and_eq_true_iff.mp h0
  have ⟨h1, huniSh⟩ := Bool.and_eq_true_iff.mp h0'
  have ⟨h2, huniBase⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨h3, hunLen⟩ := Bool.and_eq_true_iff.mp h2
  have ⟨h4, hgrpLen⟩ := Bool.and_eq_true_iff.mp h3
  have ⟨h5, htC1⟩ := Bool.and_eq_true_iff.mp h4
  have ⟨h6, htQ0⟩ := Bool.and_eq_true_iff.mp h5
  have ⟨h7, hntid⟩ := Bool.and_eq_true_iff.mp h6
  have ⟨hdynB, hhasDyn⟩ := Bool.and_eq_true_iff.mp h7
  have ⟨hdynOnlyB, hextOnlyB⟩ := Bool.and_eq_true_iff.mp hdynB
  have hdyn : S.dynamicCopyWg = false := by cases h : S.dynamicCopyWg <;> simp_all
  have hextF : S.usesExtEval = false := by cases h : S.usesExtEval <;> simp_all
  have hntidEq : S.ntid = AS.ntid := beq_iff_eq.mp hntid
  have hgrpLenEq : S.groups.length = AS.groups.length := beq_iff_eq.mp hgrpLen
  have hunLenEq : unrollSpecs.length = AS.groups.length := beq_iff_eq.mp hunLen
  cases hext : extendAtoms D tmapVals none fuel baseAtoms sharedTop with
  | none => rw [hext] at hrest; cases hrest
  | some atomsTop =>
    rw [hext] at hrest
    have ⟨hrest1, hobjsOk⟩ := Bool.and_eq_true_iff.mp hrest
    have ⟨huniTop, hgrpsOk⟩ := Bool.and_eq_true_iff.mp hrest1
    have hq1 : 1 ≤ q := hD0.2.2.1
    have hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atomsTop :=
      extendAtoms_sound hD0 rfl (by simp) htmaps sharedTop baseAtoms atomsTop hatoms0 hext
    have ⟨hobjIds, hobjVals⟩ := checkObjectsMatchAff_sound hD0 rfl htmaps hatomsTop0 S.objects AS.objects hobjsOk
    -- Prove per-tid match `evalCtaThread` = `((gA.evalThread t q).1, []), (gA.evalThread t q).2`
    have hperGroup : ∀ (gi : Nat) (gS : SyncGroupSummary) (gA : AffGroup) (us : GroupUnrollSpec),
        S.groups[gi]? = some gS → AS.groups[gi]? = some gA → unrollSpecs[gi]? = some us →
        checkGroupMatchesAff D tmapVals fuel atomsTop sharedLoop gS gA us S.explicitWarpSync = true := by
      intro gi gS gA us hgS hgA hus
      have hzipMem : ∀ {α β : Type} (xs : List α) (ys : List β) (i : Nat) (a : α) (b : β),
          xs[i]? = some a → ys[i]? = some b → (a, b) ∈ xs.zip ys := by
        intro α β xs; induction xs with
        | nil => intro _ _ _ _ ha; simp at ha
        | cons x xs ih =>
          intro ys i a b ha hb
          cases ys with
          | nil => simp at hb
          | cons y ys =>
            cases i with
            | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb; subst ha; subst hb; exact List.mem_cons_self
            | succ i' => exact List.mem_cons_of_mem _ (ih ys i' a b ha hb)
      have hmem2 : (gA, us) ∈ AS.groups.zip unrollSpecs := hzipMem AS.groups unrollSpecs gi gA us hgA hus
      have hget2 : (AS.groups.zip unrollSpecs)[gi]? = some (gA, us) := by
        have hlt1 : gi < AS.groups.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hgA; cases hgA
        have hlt2 : gi < unrollSpecs.length := by omega
        have hltz : gi < (AS.groups.zip unrollSpecs).length := by simp [List.length_zip]; omega
        rw [List.getElem?_eq_getElem hltz, List.getElem_zip]
        have h1 : AS.groups[gi] = gA := by rw [List.getElem?_eq_getElem hlt1] at hgA; injection hgA
        have h2 : unrollSpecs[gi] = us := by rw [List.getElem?_eq_getElem hlt2] at hus; injection hus
        rw [h1, h2]
      have hmem : (gS, (gA, us)) ∈ S.groups.zip (AS.groups.zip unrollSpecs) :=
        hzipMem S.groups (AS.groups.zip unrollSpecs) gi gS (gA, us) hgS hget2
      exact List.all_eq_true.mp hgrpsOk (gS, (gA, us)) hmem
    have hfindMatch : ∀ (t : Nat),
        (S.groups.find? (fun g => g.threads.contains t) = none ∧
         AS.groups.find? (fun g => g.threads.contains t) = none) ∨
        ∃ (gi : Nat) (gS : SyncGroupSummary) (gA : AffGroup) (us : GroupUnrollSpec),
          S.groups[gi]? = some gS ∧ AS.groups[gi]? = some gA ∧ unrollSpecs[gi]? = some us ∧
          S.groups.find? (fun g => g.threads.contains t) = some gS ∧
          AS.groups.find? (fun g => g.threads.contains t) = some gA := by
      intro t
      have hgo : ∀ (k : Nat) (gs : List SyncGroupSummary) (ga : List AffGroup) (uss : List GroupUnrollSpec),
          gs.length = ga.length → uss.length = ga.length →
          (∀ (j : Nat) (gS : SyncGroupSummary) (gA : AffGroup) (us : GroupUnrollSpec), gs[j]? = some gS → ga[j]? = some gA → uss[j]? = some us → gS.threads = gA.threads) →
          (gs.find? (fun g => g.threads.contains t) = none ∧ ga.find? (fun g => g.threads.contains t) = none) ∨
          ∃ (j : Nat) (gS : SyncGroupSummary) (gA : AffGroup) (us : GroupUnrollSpec), gs[j]? = some gS ∧ ga[j]? = some gA ∧ uss[j]? = some us ∧
            gs.find? (fun g => g.threads.contains t) = some gS ∧ ga.find? (fun g => g.threads.contains t) = some gA := by
        intro k gs; induction gs with
        | nil =>
          intro ga uss h1 h2 _; cases ga with
          | nil => left; exact ⟨rfl, rfl⟩
          | cons _ _ => simp at h1
        | cons gS gs ih =>
          intro ga uss h1 h2 hth
          cases ga with
          | nil => simp at h1
          | cons gA ga =>
            cases uss with
            | nil => simp at h2
            | cons us uss =>
              have hth0 : gS.threads = gA.threads := hth 0 gS gA us rfl rfl rfl
              simp only [List.find?_cons, hth0]
              by_cases hc : gA.threads.contains t = true
              · rw [hc]; right; exact ⟨0, gS, gA, us, rfl, rfl, rfl, rfl, rfl⟩
              · have hcf : gA.threads.contains t = false := Bool.eq_false_iff.mpr hc
                rw [hcf]
                rcases ih ga uss (by simpa using h1) (by simpa using h2)
                    (fun j s0 a0 u0 hs ha hu => hth (j + 1) s0 a0 u0 hs ha hu) with ⟨hn1, hn2⟩ | ⟨j, s0, a0, u0, hs, ha, hu, hf1, hf2⟩
                · left; exact ⟨hn1, hn2⟩
                · right; exact ⟨j + 1, s0, a0, u0, hs, ha, hu, hf1, hf2⟩
      exact hgo 0 S.groups AS.groups unrollSpecs hgrpLenEq hunLenEq fun j gS gA us hs ha hu => by
        have hchkG := hperGroup j gS gA us hs ha hu
        unfold checkGroupMatchesAff at hchkG
        exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hchkG).1
    have hctaEq : ∀ (t : Nat),
        S.evalCtaThread L cid M₀ cuts t =
          match AS.groups.find? (fun g => g.threads.contains t) with
          | none => (([], []), [])
          | some gA => (((gA.evalThread t q).1, []), (gA.evalThread t q).2) := by
      intro t
      unfold DlfSummary.evalCtaThread; rw [if_neg (by simp [hdyn])]
      rcases hfindMatch t with ⟨hn1, hn2⟩ | ⟨gi, gS, gA, us, hs, ha, hu, hf1, hf2⟩
      · rw [hn1, hn2]
      · rw [hf1, hf2]
        have htMem : t ∈ gS.threads := by
          have hct := List.find?_some hf1
          simpa [List.contains_iff_mem] using hct
        have ⟨_, hnf, hact, hcp⟩ := checkGroupMatchesAff_sound (t := t) hD0 htmaps huniTop hno1Loop hatomsTop0 htMem (hperGroup gi gS gA us hs ha hu)
        by_cases hew : S.explicitWarpSync = true
        · simp only [hew, ↓reduceIte] at hnf hact hcp
          cases hev : DlfSummary.evalItemsOpt (some t) (cutThreadEnv cuts L cid t) M₀ [] gS.items with
          | mk raw copies =>
            rw [hev] at hnf hact hcp; dsimp only at hnf hact hcp
            dsimp only; rw [if_neg (by simp [hextF]), if_pos hew, hev, numberRawActs_of_all_false raw hnf, hact, hcp]
        · have hewF : S.explicitWarpSync = false := Bool.eq_false_iff.mpr hew
          simp only [hewF, Bool.false_eq_true, ↓reduceIte, DlfSummary.evalItemsOpt_none] at hnf hact hcp
          cases hev : DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [] gS.items with
          | mk raw copies =>
            rw [hev] at hnf hact hcp; dsimp only at hnf hact hcp
            dsimp only; rw [if_neg (by simp [hextF]), if_neg hew, hev, numberRawActs_of_all_false raw hnf, hact, hcp]
    have hnoSym0 : (S.evalCtaThread L cid M₀ cuts 0).1.2 = [] := by
      rw [hctaEq 0]; cases AS.groups.find? (fun g => g.threads.contains 0) <;> rfl
    have hths : S.allEvaluatedThreads L cid M₀ cuts = AS.evalAllThreads q := by
      unfold DlfSummary.allEvaluatedThreads AffSpec.evalAllThreads
      rw [hntidEq]; apply congrArg List.toArray; congr 1
      · simp only [List.map_map]; apply List.map_congr_left; intro t _
        dsimp only [Function.comp_apply]; rw [hctaEq t]
        cases AS.groups.find? (fun g => g.threads.contains t) <;> rfl
      · simp only [List.flatMap_map]; apply List.flatMap_congr; intro t _
        rw [hctaEq t]; cases AS.groups.find? (fun g => g.threads.contains t) <;> rfl
    exact DlfSummary.conditionsHold_of_affSpec_eq hq1 hchk hdyn hhasDyn hnoSym0 hths hobjIds hobjVals hextF

/-! ## 6. General Parameter & TMA Descriptor Helper Lemmas -/

/-- General lemma: `shr {basic:=.s, width:=.w32} x 6` always evaluates to an integer `z`
with `-2^25 ≤ toSigned .w32 z < 2^25`. -/
theorem shr_s32_6_range {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    let z := toSigned .w32 x / 2 ^ 6 % 2 ^ 32;
    -33554432 ≤ toSigned .w32 z ∧ toSigned .w32 z < 33554432 := by
  have hts : -2147483648 ≤ toSigned .w32 x ∧ toSigned .w32 x < 2147483648 := by
    unfold toSigned Width.bits; norm_num only; split_ifs <;> omega
  have hd : -33554432 ≤ toSigned .w32 x / 64 ∧ toSigned .w32 x / 64 < 33554432 := by omega
  have hpow6 : (2 : ℤ) ^ 6 = 64 := by norm_num
  dsimp only; rw [hpow6, toSigned_w32_mod (by omega) (by omega)]
  exact hd

/-- General lemma: `max s32 z 0` where `toSigned .w32 z ∈ [-2^25, 2^25)` evaluates to `0 ≤ r < 2^25`. -/
theorem max_s32_zero_range {z : ℤ} (hlo : -33554432 ≤ toSigned .w32 z) (hhi : toSigned .w32 z < 33554432) :
    let r := max (toSigned .w32 z) 0 % 2 ^ 32;
    0 ≤ r ∧ r < 33554432 := by
  have h1 : 0 ≤ max (toSigned .w32 z) 0 := le_max_right _ _
  have h2 : max (toSigned .w32 z) 0 < 33554432 := max_lt hhi (by omega)
  have hmod : max (toSigned .w32 z) 0 % 2 ^ 32 = max (toSigned .w32 z) 0 := Int.emod_eq_of_lt h1 (by omega)
  dsimp only; rw [hmod]; exact ⟨h1, h2⟩

/-- General lemma: compiler magic-constant division by 80 (`mulHi s32 (p + 79) 1717986919 >>s 5 + >>u 31`)
equals `(p + 79) / 80` for every `0 ≤ p ≤ 2^25`. -/
theorem magic_div80_eq {p : ℤ} (h0 : 0 ≤ p) (hhi : p ≤ 33554432) :
    let t7 := ((p + 79) * 1717986919 / 2 ^ 32) % 2 ^ 32;
    let t8 := (toSigned .w32 (toSigned .w32 t7 / 2 ^ 5 % 2 ^ 32) + toSigned .w32 (t7 % 2 ^ 32 / 2 ^ 31 % 2 ^ 32)) % 2 ^ 32;
    t8 = (p + 79) / 80 := by
  dsimp only
  have hpow32 : (2 : ℤ) ^ 32 = 4294967296 := by norm_num
  have hpow31 : (2 : ℤ) ^ 31 = 2147483648 := by norm_num
  have hpow5 : (2 : ℤ) ^ 5 = 32 := by norm_num
  rw [hpow32, hpow31, hpow5]
  have hprod0 : 0 ≤ (p + 79) * 1717986919 := by nlinarith
  have hq0 : 0 ≤ (p + 79) * 1717986919 / 4294967296 := Int.ediv_nonneg hprod0 (by norm_num)
  have hqhi : (p + 79) * 1717986919 / 4294967296 < 2147483648 := by omega
  have ht7 : (p + 79) * 1717986919 / 4294967296 % 4294967296 = (p + 79) * 1717986919 / 4294967296 :=
    Int.emod_eq_of_lt hq0 (by omega)
  simp only [ht7]
  have hts7 : toSigned .w32 ((p + 79) * 1717986919 / 4294967296) = (p + 79) * 1717986919 / 4294967296 :=
    toSigned_w32_of_range (by omega) hqhi
  rw [hts7]
  have hdiv31 : (p + 79) * 1717986919 / 4294967296 / 2147483648 = 0 := Int.ediv_eq_zero_of_lt hq0 hqhi
  rw [hdiv31]
  have hsh31 : (0 : ℤ) % 4294967296 = 0 := rfl
  rw [hsh31, toSigned_w32_of_range (z := 0) (by omega) (by omega), add_zero]
  have hsh5 : ((p + 79) * 1717986919 / 4294967296) / 32 = (p + 79) / 80 := by omega
  have hq80 : 0 ≤ (p + 79) / 80 ∧ (p + 79) / 80 < 2147483648 := by omega
  rw [hsh5, Int.emod_eq_of_lt hq80.1 (by omega), toSigned_w32_of_range (by omega) hq80.2,
      Int.emod_eq_of_lt hq80.1 (by omega)]

/-! ## 7. Total Symbolic Expression Evaluation (`isTotalExpr`) -/

private theorem evalVal_of_evalInt {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : evalInt env M₀ t = some z) :
    t.evalVal env M₀ = some (.int z) := by
  unfold evalInt at h
  cases hv : t.evalVal env M₀ with
  | none => rw [hv] at h; cases h
  | some u =>
    cases u with
    | int z' => rw [hv] at h; injection h with hz; subst hz; rfl
    | _ => rw [hv] at h; cases h

private theorem evalInt_const {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (z : ℤ) :
    evalInt env M₀ (.const z) = some z := by
  simp [evalInt, SymTerm.evalVal]

def isTotalExpr (paramOffs : List (Nat × Width)) : SymTerm → Bool
  | .const _ => true
  | .var (.param off w) => paramOffs.contains (off, w)
  | .var (.sreg s) => isCtaUniformSReg s
  | .app1 f a => isTotalFn1 f && isTotalExpr paramOffs a
  | .app2 f a b => isTotalFn2 f && isTotalExpr paramOffs a && isTotalExpr paramOffs b
  | .app3 .selp c a b | .app3 (.madLo _) c a b =>
    isTotalExpr paramOffs c && isTotalExpr paramOffs a && isTotalExpr paramOffs b
  | .app3 (.madWide ty) c a b =>
    (ty.width != .w64) && isTotalExpr paramOffs c && isTotalExpr paramOffs a && isTotalExpr paramOffs b
  | _ => false

theorem evalInt_of_isTotalExpr {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal} {block : Dim3}
    {paramOffs : List (Nat × Width)}
    (hntid : L.ntid = some block)
    (hParams : ∀ p ∈ paramOffs, ∃ z, MemRead.load L.param p.1 p.2 = some (.int z)) :
    ∀ t : SymTerm, isTotalExpr paramOffs t = true →
      ∃ z, evalInt (cutThreadEnv cuts L cid 0) M₀ t = some z
  | .const z, _ => ⟨z, by simp [evalInt, SymTerm.evalVal]⟩
  | .var v, ht => by
    cases v with
    | param off w =>
      simp only [isTotalExpr] at ht
      have hmem : (off, w) ∈ paramOffs := List.contains_iff_mem.mp ht
      obtain ⟨z, hz⟩ := hParams (off, w) hmem
      exact ⟨z, by simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, hz]⟩
    | sreg s =>
      simp only [isTotalExpr] at ht
      cases s <;> simp [isCtaUniformSReg] at ht <;>
        (simp only [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, Launch.sreg, hntid]; exact ⟨_, rfl⟩)
    | _ => simp [isTotalExpr] at ht
  | .app1 f a, ht => by
    simp only [isTotalExpr, Bool.and_eq_true] at ht
    obtain ⟨za, ha⟩ := evalInt_of_isTotalExpr hntid hParams a ht.2
    obtain ⟨zr, hr⟩ := isTotalFn1_eval ht.1 M₀ za
    unfold evalInt at ha ⊢
    cases hva : a.evalVal (cutThreadEnv cuts L cid 0) M₀ with
    | none => rw [hva] at ha; cases ha
    | some u =>
      cases u with
      | int z' => rw [hva] at ha; injection ha with hz; subst hz; exact ⟨zr, by simp [SymTerm.evalVal, hva, hr]⟩
      | _ => rw [hva] at ha; cases ha
  | .app2 f a b, ht => by
    simp only [isTotalExpr, Bool.and_eq_true] at ht
    obtain ⟨za, ha⟩ := evalInt_of_isTotalExpr hntid hParams a ht.1.2
    obtain ⟨zb, hb⟩ := evalInt_of_isTotalExpr hntid hParams b ht.2
    obtain ⟨zr, hr⟩ := isTotalFn2_eval ht.1.1 (cutThreadEnv cuts L cid 0) M₀ za zb
    exact ⟨zr, evalInt_app2_pure ha hb hr⟩
  | .app3 f c a b, ht => by
    cases f with
    | selp =>
      simp only [isTotalExpr, Bool.and_eq_true] at ht
      obtain ⟨zc, hc⟩ := evalInt_of_isTotalExpr hntid hParams c ht.1.1
      obtain ⟨za, ha⟩ := evalInt_of_isTotalExpr hntid hParams a ht.1.2
      obtain ⟨zb, hb⟩ := evalInt_of_isTotalExpr hntid hParams b ht.2
      rw [evalInt_selp hc]; split_ifs
      · exact ⟨za, ha⟩
      · exact ⟨zb, hb⟩
    | madLo ty =>
      simp only [isTotalExpr, Bool.and_eq_true] at ht
      obtain ⟨zc, hc⟩ := evalInt_of_isTotalExpr hntid hParams c ht.1.1
      obtain ⟨za, ha⟩ := evalInt_of_isTotalExpr hntid hParams a ht.1.2
      obtain ⟨zb, hb⟩ := evalInt_of_isTotalExpr hntid hParams b ht.2
      have hvc : c.evalVal (cutThreadEnv cuts L cid 0) M₀ = some (.int zc) := evalVal_of_evalInt hc
      have hva : a.evalVal (cutThreadEnv cuts L cid 0) M₀ = some (.int za) := evalVal_of_evalInt ha
      have hvb : b.evalVal (cutThreadEnv cuts L cid 0) M₀ = some (.int zb) := evalVal_of_evalInt hb
      simp only [evalInt, SymTerm.evalVal, hvc, hva, hvb, Option.bind_eq_bind, Option.bind_some,
        Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, Fn3.eval, Option.map_some]
      exact ⟨_, rfl⟩
    | madWide ty =>
      simp only [isTotalExpr, Bool.and_eq_true, bne_iff_ne] at ht
      obtain ⟨zc, hc⟩ := evalInt_of_isTotalExpr hntid hParams c ht.1.1.2
      obtain ⟨za, ha⟩ := evalInt_of_isTotalExpr hntid hParams a ht.1.2
      obtain ⟨zb, hb⟩ := evalInt_of_isTotalExpr hntid hParams b ht.2
      have hvc : c.evalVal (cutThreadEnv cuts L cid 0) M₀ = some (.int zc) := evalVal_of_evalInt hc
      have hva : a.evalVal (cutThreadEnv cuts L cid 0) M₀ = some (.int za) := evalVal_of_evalInt ha
      have hvb : b.evalVal (cutThreadEnv cuts L cid 0) M₀ = some (.int zb) := evalVal_of_evalInt hb
      simp only [evalInt, SymTerm.evalVal, hvc, hva, hvb, Option.bind_eq_bind, Option.bind_some,
        Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, Fn3.eval, ht.1.1.1, Option.map_some]
      exact ⟨_, rfl⟩
    | _ => simp [isTotalExpr] at ht
  | .unknown, ht => by simp [isTotalExpr] at ht

theorem evalInt_setp_bit {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {cmp : Cmp} {ty : ITy} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    ∃ z, evalInt env M₀ (.app2 (.setp cmp ty) a b) = some z ∧ (z = 0 ∨ z = 1) := by
  refine ⟨if cmp.eval (ty.read za) (ty.read zb) then 1 else 0,
    evalInt_app2_pure ha hb (by rcases ty with ⟨bs, w⟩; cases bs <;> simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read]), ?_⟩
  split_ifs <;> omega

theorem evalInt_shr_s32_6_bounds {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {za : ℤ}
    (ha : evalInt env M₀ a = some za) (h0 : 0 ≤ za) (hhi : za < 4294967296) :
    ∃ z, evalInt env M₀ (.app2 (.shr { basic := .s, width := .w32 }) a (.const 6)) = some z ∧
      0 ≤ z ∧ z < 4294967296 ∧ -33554432 ≤ toSigned .w32 z ∧ toSigned .w32 z < 33554432 := by
  have hb : evalInt env M₀ (.const 6) = some 6 := by simp [evalInt, SymTerm.evalVal]
  have hr := shr_s32_6_range h0 hhi
  have hmod0 : 0 ≤ toSigned .w32 za / 2 ^ 6 % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have hmod1 : toSigned .w32 za / 2 ^ 6 % 2 ^ 32 < 4294967296 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨toSigned .w32 za / 2 ^ 6 % 2 ^ 32, ?_, hmod0, hmod1, hr.1, hr.2⟩
  exact evalInt_app2_pure ha hb (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits])

theorem evalInt_max_s32_zero_bounds {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {za : ℤ}
    (ha : evalInt env M₀ a = some za)
    (hlo : -33554432 ≤ toSigned .w32 za) (hhi : toSigned .w32 za < 33554432) :
    ∃ z, evalInt env M₀ (.app2 (.ibin .max { basic := .s, width := .w32 }) a (.const 0)) = some z ∧
      0 ≤ z ∧ z < 33554432 := by
  have hb : evalInt env M₀ (.const 0) = some 0 := by simp [evalInt, SymTerm.evalVal]
  have hr := max_s32_zero_range hlo hhi
  refine ⟨max (toSigned .w32 za) 0 % 2 ^ 32, ?_, hr.1, hr.2⟩
  exact evalInt_app2_pure ha hb (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned_w32_of_range (z := 0) (by omega) (by omega)])

theorem evalInt_ibin_s32_fits {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {op : IBin} {ty : ITy} {a b : SymTerm} {za zb z : ℤ}
    (hw : ty.width = .w32)
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h : evalInt env M₀ (.app2 (.ibin op ty) a b) = some z) :
    0 ≤ z ∧ z < 4294967296 := by
  have hva := evalVal_of_evalInt ha
  have hvb := evalVal_of_evalInt hb
  unfold evalInt at h
  simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval] at h
  cases hev : op.eval ty (ty.read za) (ty.read zb) with
  | none => rw [hev] at h; simp at h
  | some r =>
    rw [hev, hw] at h; simp only [Option.map_some, Width.bits] at h
    injection h with hz; subst hz
    exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

/-! ## 8. Extracting Loaded Parameters & Bounds from `LoweredSpec.pre` -/

/-- Decidable check that `Spec.Lowering.eval binding params L M₀ e = some v` (with `v ≠ .int 0`
when `nz = true`) strictly evaluates `srcVar binding params L name`. -/
def exprStrictlyUses (binding : Binding) (name : String) (nz : Bool) : Layout.Expr → Bool
  | .var n => n == name
  | .lit _ => false
  | .get a i =>
    let s := (Layout.Expr.get a i).toString
    if (binding s).isSome then s == name else false
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .lt a b | .le a b | .eq a b | .ne a b | .pow a b =>
    exprStrictlyUses binding name false a || exprStrictlyUses binding name false b
  | .not a | .as _ a => exprStrictlyUses binding name false a
  | .and a b =>
    if nz then exprStrictlyUses binding name true a || exprStrictlyUses binding name true b
    else exprStrictlyUses binding name false a
  | .ite c a b =>
    match c with
    | .var cn =>
      match binding cn with
      | some (.compileTime v) =>
        if v != 0 then exprStrictlyUses binding name nz a else exprStrictlyUses binding name nz b
      | _ => exprStrictlyUses binding name nz a && exprStrictlyUses binding name nz b
    | _ => exprStrictlyUses binding name nz a && exprStrictlyUses binding name nz b
  | .or _ _ => false

theorem srcVar_isSome_of_eval {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} :
    ∀ (e : Layout.Expr) (nz : Bool) (v : SrcValue 𝕜),
      Spec.Lowering.eval binding params L M₀ e = some v →
      (nz = true → v ≠ .int 0) →
      exprStrictlyUses binding name nz e = true →
      (Spec.Lowering.srcVar binding params L name).isSome = true
  | .var n, _, _, he, _, hu => by
    simp only [exprStrictlyUses, beq_iff_eq] at hu; subst hu
    simp only [Spec.Lowering.eval] at he; rw [he]; rfl
  | .lit _, _, _, _, _, hu => by simp [exprStrictlyUses] at hu
  | .get a i, _, _, he, _, hu => by
    unfold exprStrictlyUses at hu; dsimp only at hu
    unfold Spec.Lowering.eval at he; dsimp only at he
    by_cases hs : (binding (Layout.Expr.get a i).toString).isSome = true
    · rw [if_pos hs] at hu he
      have hne : (Layout.Expr.get a i).toString = name := beq_iff_eq.mp hu
      rw [← hne, he]; rfl
    · rw [if_neg hs] at hu; cases hu
  | .add a b, _, _, he, _, hu => by
    simp only [exprStrictlyUses, Bool.or_eq_true] at hu
    unfold Spec.Lowering.eval at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va =>
      cases hb : Spec.Lowering.eval binding params L M₀ b with
      | none => rw [ha, hb] at he; simp at he
      | some vb =>
        rcases hu with h1 | h2
        · exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) h1
        · exact srcVar_isSome_of_eval b false vb hb (by intro h; cases h) h2
  | .sub a b, _, _, he, _, hu => by
    simp only [exprStrictlyUses, Bool.or_eq_true] at hu
    unfold Spec.Lowering.eval at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va =>
      cases hb : Spec.Lowering.eval binding params L M₀ b with
      | none => rw [ha, hb] at he; simp at he
      | some vb =>
        rcases hu with h1 | h2
        · exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) h1
        · exact srcVar_isSome_of_eval b false vb hb (by intro h; cases h) h2
  | .mul a b, _, _, he, _, hu => by
    simp only [exprStrictlyUses, Bool.or_eq_true] at hu
    unfold Spec.Lowering.eval at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va =>
      cases hb : Spec.Lowering.eval binding params L M₀ b with
      | none => rw [ha, hb] at he; simp at he
      | some vb =>
        rcases hu with h1 | h2
        · exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) h1
        · exact srcVar_isSome_of_eval b false vb hb (by intro h; cases h) h2
  | .div a b, _, _, he, _, hu => by
    simp only [exprStrictlyUses, Bool.or_eq_true] at hu
    unfold Spec.Lowering.eval at he
    by_cases h0 : (Spec.Lowering.eval binding params L M₀ b).bind SrcValue.toInt = some 0
    · rw [if_pos h0] at he; cases he
    · rw [if_neg h0] at he; unfold Spec.Lowering.intOp at he
      cases ha : Spec.Lowering.eval binding params L M₀ a with
      | none => rw [ha] at he; simp at he
      | some va =>
        cases hb : Spec.Lowering.eval binding params L M₀ b with
        | none => rw [ha, hb] at he; simp at he
        | some vb =>
          rcases hu with h1 | h2
          · exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) h1
          · exact srcVar_isSome_of_eval b false vb hb (by intro h; cases h) h2
  | .mod a b, _, _, he, _, hu => by
    simp only [exprStrictlyUses, Bool.or_eq_true] at hu
    unfold Spec.Lowering.eval at he
    by_cases h0 : (Spec.Lowering.eval binding params L M₀ b).bind SrcValue.toInt = some 0
    · rw [if_pos h0] at he; cases he
    · rw [if_neg h0] at he; unfold Spec.Lowering.intOp at he
      cases ha : Spec.Lowering.eval binding params L M₀ a with
      | none => rw [ha] at he; simp at he
      | some va =>
        cases hb : Spec.Lowering.eval binding params L M₀ b with
        | none => rw [ha, hb] at he; simp at he
        | some vb =>
          rcases hu with h1 | h2
          · exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) h1
          · exact srcVar_isSome_of_eval b false vb hb (by intro h; cases h) h2
  | .lt a b, _, _, he, _, hu => by
    simp only [exprStrictlyUses, Bool.or_eq_true] at hu
    unfold Spec.Lowering.eval Spec.Lowering.cmpOp Spec.Lowering.intOp at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va =>
      cases hb : Spec.Lowering.eval binding params L M₀ b with
      | none => rw [ha, hb] at he; simp at he
      | some vb =>
        rcases hu with h1 | h2
        · exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) h1
        · exact srcVar_isSome_of_eval b false vb hb (by intro h; cases h) h2
  | .le a b, _, _, he, _, hu => by
    simp only [exprStrictlyUses, Bool.or_eq_true] at hu
    unfold Spec.Lowering.eval Spec.Lowering.cmpOp Spec.Lowering.intOp at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va =>
      cases hb : Spec.Lowering.eval binding params L M₀ b with
      | none => rw [ha, hb] at he; simp at he
      | some vb =>
        rcases hu with h1 | h2
        · exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) h1
        · exact srcVar_isSome_of_eval b false vb hb (by intro h; cases h) h2
  | .eq a b, _, _, he, _, hu => by
    simp only [exprStrictlyUses, Bool.or_eq_true] at hu
    unfold Spec.Lowering.eval Spec.Lowering.intOp at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va =>
      cases hb : Spec.Lowering.eval binding params L M₀ b with
      | none => rw [ha, hb] at he; simp at he
      | some vb =>
        rcases hu with h1 | h2
        · exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) h1
        · exact srcVar_isSome_of_eval b false vb hb (by intro h; cases h) h2
  | .ne a b, _, _, he, _, hu => by
    simp only [exprStrictlyUses, Bool.or_eq_true] at hu
    unfold Spec.Lowering.eval Spec.Lowering.intOp at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va =>
      cases hb : Spec.Lowering.eval binding params L M₀ b with
      | none => rw [ha, hb] at he; simp at he
      | some vb =>
        rcases hu with h1 | h2
        · exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) h1
        · exact srcVar_isSome_of_eval b false vb hb (by intro h; cases h) h2
  | .pow a b, _, _, he, _, hu => by
    simp only [exprStrictlyUses, Bool.or_eq_true] at hu
    unfold Spec.Lowering.eval at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va =>
      cases hb : Spec.Lowering.eval binding params L M₀ b with
      | none => rw [ha, hb] at he; simp at he
      | some vb =>
        rcases hu with h1 | h2
        · exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) h1
        · exact srcVar_isSome_of_eval b false vb hb (by intro h; cases h) h2
  | .not a, _, _, he, _, hu => by
    unfold exprStrictlyUses at hu
    unfold Spec.Lowering.eval at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va => exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) hu
  | .as _ a, _, _, he, _, hu => by
    unfold exprStrictlyUses at hu
    unfold Spec.Lowering.eval at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va => exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) hu
  | .and a b, nz, v, he, hnz, hu => by
    unfold Spec.Lowering.eval at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va =>
      rw [ha] at he; simp only [Option.bind_eq_bind, Option.bind_some] at he
      cases nz with
      | false =>
        simp only [exprStrictlyUses, Bool.false_eq_true, ↓reduceIte] at hu
        exact srcVar_isSome_of_eval a false va ha (by intro h; cases h) hu
      | true =>
        have hv0 : v ≠ .int 0 := hnz rfl
        simp only [exprStrictlyUses, ↓reduceIte, Bool.or_eq_true] at hu
        cases hia : va.toInt with
        | none => rw [hia] at he; simp at he
        | some za =>
          rw [hia] at he; simp only [Option.bind_some] at he
          by_cases hza0 : za = 0
          · rw [if_pos hza0] at he; simp only [pure, Option.pure_def, Option.some.injEq] at he
            exact absurd he.symm hv0
          · rw [if_neg hza0] at he
            have hva0 : va ≠ .int 0 := by intro h; subst h; simp [SrcValue.toInt] at hia; exact hza0 hia.symm
            cases hb : Spec.Lowering.eval binding params L M₀ b with
            | none => rw [hb] at he; simp at he
            | some vb =>
              rw [hb] at he; simp only [Option.bind_some] at he
              cases hib : vb.toInt with
              | none => rw [hib] at he; simp at he
              | some zb =>
                rw [hib] at he; simp only [Option.bind_some, pure, Option.pure_def, Option.some.injEq] at he
                have hzb0 : zb ≠ 0 := by intro h; subst h; simp at he; exact hv0 he.symm
                have hvb0 : vb ≠ .int 0 := by intro h; subst h; simp [SrcValue.toInt] at hib; exact hzb0 hib.symm
                rcases hu with h1 | h2
                · exact srcVar_isSome_of_eval a true va ha (fun _ => hva0) h1
                · exact srcVar_isSome_of_eval b true vb hb (fun _ => hvb0) h2
  | .ite c a b, nz, v, he, hnz, hu => by
    have hgen : (exprStrictlyUses binding name nz a && exprStrictlyUses binding name nz b) = true →
        (Spec.Lowering.srcVar binding params L name).isSome = true := by
      intro hg
      have ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp hg
      unfold Spec.Lowering.eval at he
      cases hc : Spec.Lowering.eval binding params L M₀ c with
      | none =>
        rw [hc] at he; exact srcVar_isSome_of_eval b nz v he hnz h2b
      | some vc =>
        rw [hc] at he
        cases vc with
        | str s =>
          dsimp only at he; split_ifs at he
          · exact srcVar_isSome_of_eval b nz v he hnz h2b
          · exact srcVar_isSome_of_eval a nz v he hnz h2a
        | int zc =>
          simp only [SrcValue.toInt, Option.bind_eq_bind, Option.bind_some] at he
          split_ifs at he
          · exact srcVar_isSome_of_eval a nz v he hnz h2a
          · exact srcVar_isSome_of_eval b nz v he hnz h2b
        | pointer zc _ =>
          simp only [SrcValue.toInt, Option.bind_eq_bind, Option.bind_some] at he
          split_ifs at he
          · exact srcVar_isSome_of_eval a nz v he hnz h2a
          · exact srcVar_isSome_of_eval b nz v he hnz h2b
        | real _ =>
          simp [SrcValue.toInt] at he
    unfold exprStrictlyUses at hu
    cases c with
    | var cn =>
      dsimp only at hu
      cases hbc : binding cn with
      | some bval =>
        cases bval with
        | compileTime cv =>
          rw [hbc] at hu; dsimp only at hu
          have hec : Spec.Lowering.eval binding params L M₀ (.var cn) = some (.int cv) := by
            simp [Spec.Lowering.eval, Spec.Lowering.srcVar, hbc]
          unfold Spec.Lowering.eval at he; rw [hec] at he
          simp only [SrcValue.toInt, Option.bind_eq_bind, Option.bind_some] at he
          by_cases hcv : cv ≠ 0
          · have hcvB : (cv != 0) = true := by simp [hcv]
            rw [if_pos hcvB] at hu; rw [if_pos hcv] at he
            exact srcVar_isSome_of_eval a nz v he hnz hu
          · have hcv0 : cv = 0 := Classical.not_not.mp hcv
            have hcvB : (cv != 0) = false := by simp [hcv0]
            rw [if_neg (by simp [hcvB])] at hu; rw [if_neg hcv] at he
            exact srcVar_isSome_of_eval b nz v he hnz hu
        | _ => rw [hbc] at hu; exact hgen hu
      | none => rw [hbc] at hu; exact hgen hu
    | _ => exact hgen hu
  | .or _ _, _, _, _, _, hu => by simp [exprStrictlyUses] at hu

def strictlyUsedVars (binding : Binding) (nz : Bool) : Layout.Expr → List String
  | .var n => [n]
  | .lit _ => []
  | .get a i =>
    let s := (Layout.Expr.get a i).toString
    if (binding s).isSome then [s] else []
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .lt a b | .le a b | .eq a b | .ne a b | .pow a b =>
    strictlyUsedVars binding false a ++ strictlyUsedVars binding false b
  | .not a | .as _ a => strictlyUsedVars binding false a
  | .and a b =>
    if nz then strictlyUsedVars binding true a ++ strictlyUsedVars binding true b
    else strictlyUsedVars binding false a
  | .ite c a b =>
    match c with
    | .var cn =>
      match binding cn with
      | some (.compileTime v) =>
        if v != 0 then strictlyUsedVars binding nz a else strictlyUsedVars binding nz b
      | _ => (strictlyUsedVars binding nz a).filter (fun x => (strictlyUsedVars binding nz b).contains x)
    | _ => (strictlyUsedVars binding nz a).filter (fun x => (strictlyUsedVars binding nz b).contains x)
  | .or _ _ => []

theorem exprStrictlyUses_of_mem_strictlyUsedVars {binding : Binding} {nm : String} :
    ∀ (e : Layout.Expr) (nz : Bool), nm ∈ strictlyUsedVars binding nz e → exprStrictlyUses binding nm nz e = true
  | .var n, _, h => by
    simp only [strictlyUsedVars, List.mem_singleton] at h; subst h; simp [exprStrictlyUses]
  | .lit _, _, h => by simp [strictlyUsedVars] at h
  | .get a i, _, h => by
    unfold strictlyUsedVars at h; unfold exprStrictlyUses; dsimp only at h ⊢
    by_cases hs : (binding (Layout.Expr.get a i).toString).isSome = true
    · rw [if_pos hs] at h ⊢; simp only [List.mem_singleton] at h; subst h; simp
    · rw [if_neg hs] at h; cases h
  | .add a b, _, h | .sub a b, _, h | .mul a b, _, h | .div a b, _, h | .mod a b, _, h
  | .lt a b, _, h | .le a b, _, h | .eq a b, _, h | .ne a b, _, h | .pow a b, _, h => by
    simp only [strictlyUsedVars, List.mem_append] at h
    simp only [exprStrictlyUses, Bool.or_eq_true]
    rcases h with h1 | h2
    · left; exact exprStrictlyUses_of_mem_strictlyUsedVars a false h1
    · right; exact exprStrictlyUses_of_mem_strictlyUsedVars b false h2
  | .not a, _, h | .as _ a, _, h => exprStrictlyUses_of_mem_strictlyUsedVars a false h
  | .and a b, nz, h => by
    cases nz with
    | false =>
      simp only [strictlyUsedVars, Bool.false_eq_true, ↓reduceIte] at h
      simp only [exprStrictlyUses, Bool.false_eq_true, ↓reduceIte]
      exact exprStrictlyUses_of_mem_strictlyUsedVars a false h
    | true =>
      simp only [strictlyUsedVars, ↓reduceIte, List.mem_append] at h
      simp only [exprStrictlyUses, ↓reduceIte, Bool.or_eq_true]
      rcases h with h1 | h2
      · left; exact exprStrictlyUses_of_mem_strictlyUsedVars a true h1
      · right; exact exprStrictlyUses_of_mem_strictlyUsedVars b true h2
  | .ite c a b, nz, h => by
    have hflt : nm ∈ (strictlyUsedVars binding nz a).filter (fun x => (strictlyUsedVars binding nz b).contains x) →
        (exprStrictlyUses binding nm nz a && exprStrictlyUses binding nm nz b) = true := by
      intro hf
      rw [List.mem_filter] at hf
      rw [Bool.and_eq_true]
      exact ⟨exprStrictlyUses_of_mem_strictlyUsedVars a nz hf.1,
             exprStrictlyUses_of_mem_strictlyUsedVars b nz (List.contains_iff_mem.mp hf.2)⟩
    unfold strictlyUsedVars at h; unfold exprStrictlyUses
    cases c with
    | var cn =>
      dsimp only at h ⊢
      cases hbc : binding cn with
      | none => rw [hbc] at h; exact hflt h
      | some bval =>
        cases bval with
        | compileTime cv =>
          rw [hbc] at h; dsimp only at h ⊢
          split_ifs at h ⊢
          · exact exprStrictlyUses_of_mem_strictlyUsedVars a nz h
          · exact exprStrictlyUses_of_mem_strictlyUsedVars b nz h
        | _ => rw [hbc] at h; exact hflt h
    | _ => exact hflt h
  | .or _ _, _, h => by simp [strictlyUsedVars] at h

/-- Decidable check that `tmapVals` matches `tensorDescs` via `binding` and `params`. -/
def checkTmapValsLaid (params : List Param) (binding : Binding)
    (tensorDescs : List (String × TensorDesc)) (tmapVals : List (Nat × ℤ)) : Bool :=
  tmapVals.all fun (mo, byts) =>
    tensorDescs.any fun (name, desc) =>
      match binding name with
      | some (.tensorMap ptxName offset .base (.pointer target)) =>
        match target.ptxWidth with
        | some w =>
          params.any fun p =>
            p.name == ptxName && p.offset + offset == mo &&
            (((desc.box.foldl (· * ·) 1 * w.bytes : Nat) : ℤ) == byts)
        | none => false
      | _ => false

theorem htmaps_of_checkTmapValsLaid {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {params : List Param} {binding : Binding} {tensorDescs : List (String × TensorDesc)}
    {tmapVals : List (Nat × ℤ)} {L : Launch 𝕜} {cid : Dim3} {cuts : CutVal}
    (hDescs : DescsLaid params binding tensorDescs L)
    (hchk : checkTmapValsLaid params binding tensorDescs tmapVals = true) :
    ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2) := by
  intro ⟨mo, byts⟩ hp
  unfold checkTmapValsLaid at hchk
  have h1 := List.all_eq_true.mp hchk (mo, byts) hp
  obtain ⟨⟨name, desc⟩, hmemD, h2⟩ := List.any_eq_true.mp h1
  dsimp only at h2
  cases hbind : binding name with
  | none => rw [hbind] at h2; cases h2
  | some b =>
    rw [hbind] at h2
    cases b with
    | tensorMap ptxName offset field ty =>
      cases field with
      | base =>
        cases ty with
        | pointer target =>
          dsimp only at h2
          cases hw : target.ptxWidth with
          | none => rw [hw] at h2; cases h2
          | some w =>
            rw [hw] at h2
            obtain ⟨p, hmemP, h3⟩ := List.any_eq_true.mp h2
            simp only [Bool.and_eq_true, beq_iff_eq] at h3
            obtain ⟨⟨hpname, hmo⟩, hbyts⟩ := h3
            obtain ⟨m, hm, hbox⟩ := tmapBytes_of_descsLaid hDescs hmemD hbind hmemP hpname hw
            rw [hmo] at hm
            rw [← hbyts, ← hbox]
            simp [cutThreadEnv, withCutVal, threadEnv, hm]
        | _ => cases h2
      | _ => cases h2
    | _ => cases h2

def srcTypeIsIntLike : SrcType → Bool
  | .int _ _ | .bool | .pointer _ => true
  | .float _ => false

theorem memLoad_of_srcVar_param {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {params : List Param} {binding : Binding} {L : Launch 𝕜}
    {nm ptxName : String} {offset off : Nat} {ty : SrcType} {w : Width} {p : Param}
    (hbind : binding nm = some (.param ptxName offset ty))
    (hint : srcTypeIsIntLike ty = true)
    (hw : ty.ptxWidth = some w)
    (hfind : params.find? (·.name == ptxName) = some p)
    (hoff : p.offset + offset = off)
    (hsome : (Spec.Lowering.srcVar binding params L nm).isSome = true) :
    ∃ z, MemRead.load L.param off w = some (.int z) := by
  unfold Spec.Lowering.srcVar at hsome
  rw [hbind] at hsome
  simp only [Option.bind_eq_bind, hfind, Option.bind_some] at hsome
  unfold Spec.Lowering.read at hsome
  have hnn : ¬ (((p.offset : ℤ) + (offset : ℤ)) < 0) := by omega
  rw [if_neg hnn, hw] at hsome
  have htoNat : ((p.offset : ℤ) + (offset : ℤ)).toNat = off := by omega
  simp only [Option.bind_some] at hsome
  rw [htoNat] at hsome
  cases hl : MemRead.load L.param off w with
  | none => rw [hl] at hsome; cases hsome
  | some v =>
    rw [hl] at hsome
    cases ty with
    | float _ => simp [srcTypeIsIntLike] at hint
    | int _ sgn =>
      cases v with
      | int z => exact ⟨z, rfl⟩
      | num _ _ => cases sgn <;> simp [SrcType.decode] at hsome
      | pair _ _ => cases sgn <;> simp [SrcType.decode] at hsome
    | bool =>
      cases v with
      | int z => exact ⟨z, rfl⟩
      | _ => simp [SrcType.decode] at hsome
    | pointer _ =>
      cases v with
      | int z => exact ⟨z, rfl⟩
      | _ => simp [SrcType.decode] at hsome

def checkParamInExpr (params : List Param) (binding : Binding) (e : Layout.Expr) (off : Nat) (w : Width) : Bool :=
  (strictlyUsedVars binding true e).any fun nm =>
    match binding nm with
    | some (.param ptxName offset ty) =>
      srcTypeIsIntLike ty && (ty.ptxWidth == some w) &&
      match params.find? (·.name == ptxName) with
      | some p => p.offset + offset == off
      | none => false
    | _ => false

def checkParamsLoadedFromExprs (params : List Param) (binding : Binding)
    (exprs : List Layout.Expr) (paramOffs : List (Nat × Width)) : Bool :=
  paramOffs.all fun (off, w) => exprs.any fun e => checkParamInExpr params binding e off w

theorem paramsLoaded_of_holdsExprs {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {params : List Param} {binding : Binding} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {exprs : List Layout.Expr} {paramOffs : List (Nat × Width)}
    (heval : ∀ e ∈ exprs, ∃ val, Spec.Lowering.eval binding params L M₀ e = some val ∧ val ≠ .int 0)
    (hchk : checkParamsLoadedFromExprs params binding exprs paramOffs = true) :
    ∀ p ∈ paramOffs, ∃ z, MemRead.load L.param p.1 p.2 = some (.int z) := by
  intro ⟨off, w⟩ hp
  unfold checkParamsLoadedFromExprs at hchk
  have h1 := List.all_eq_true.mp hchk (off, w) hp
  obtain ⟨e, heMem, h2⟩ := List.any_eq_true.mp h1
  obtain ⟨val, hve, hvnz⟩ := heval e heMem
  unfold checkParamInExpr at h2
  obtain ⟨nm, hnmMem, h3⟩ := List.any_eq_true.mp h2
  cases hbind : binding nm with
  | none => rw [hbind] at h3; cases h3
  | some b =>
    rw [hbind] at h3
    cases b with
    | param ptxName offset ty =>
      dsimp only at h3
      have ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3
      have ⟨hint, hweq⟩ := Bool.and_eq_true_iff.mp h3a
      have hw : ty.ptxWidth = some w := beq_iff_eq.mp hweq
      cases hfind : params.find? (·.name == ptxName) with
      | none => rw [hfind] at h3b; cases h3b
      | some p =>
        rw [hfind] at h3b
        have hoff : p.offset + offset = off := beq_iff_eq.mp h3b
        have hstrict := exprStrictlyUses_of_mem_strictlyUsedVars e true hnmMem
        have hsome := srcVar_isSome_of_eval e true val hve (fun _ => hvnz) hstrict
        exact memLoad_of_srcVar_param hbind hint hw hfind hoff hsome
    | _ => cases h3

/-- Extract `eval ... e = some val ∧ val ≠ .int 0` from any `{ holds := e }` view at index `k` of `views`. -/
theorem eval_of_getElem?_holds {𝕜 T : Type} [Field 𝕜] [LinearOrder 𝕜]
    {views : List (TensorLayout T)} {binding : Binding} {values : T} {params : List Param}
    {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hlow : Spec.Lowering.lower ⟨views, binding⟩ values params L M₀)
    {k : Nat} {e : Layout.Expr}
    (hk : views[k]? = some (@TensorLayout.mk T Bool .scalar inferInstance (fun _ => true) e none none none none none none false none none)) :
    ∃ val, Spec.Lowering.eval binding params L M₀ e = some val ∧ val ≠ .int 0 := by
  have hmem : (@TensorLayout.mk T Bool .scalar inferInstance (fun _ => true) e none none none none none none false none none) ∈ views :=
    List.mem_of_getElem? hk
  have hv := hlow _ hmem
  dsimp only [Tolerance.Holds] at hv
  have h0 := hv ()
  change SrcValue.Same (if Spec.Lowering.absent (𝕜 := 𝕜) (true : Bool) = true then none else Spec.Lowering.eval binding params L M₀ e)
    (Spec.Lowering.srcValue (𝕜 := 𝕜) (true : Bool)) at h0
  have habs : Spec.Lowering.absent (𝕜 := 𝕜) (true : Bool) = false := by
    simp [Spec.Lowering.absent, HasSpecEntryType.specEntryType]
  have hsrc : (Spec.Lowering.srcValue (𝕜 := 𝕜) (true : Bool)) = some (.int 1) := by
    simp [Spec.Lowering.srcValue, HasSpecEntryType.specEntryType, SpecEntryType.lower]
    exact ⟨rfl, rfl⟩
  rw [habs, hsrc] at h0
  simp only [Bool.false_eq_true, ↓reduceIte] at h0
  cases he : Spec.Lowering.eval binding params L M₀ e with
  | none => rw [he] at h0; cases h0
  | some val =>
    rw [he] at h0
    cases val with
    | int z => simp [SrcValue.Same] at h0; subst h0; exact ⟨.int 1, rfl, by intro h; cases h⟩
    | real r => exact ⟨.real r, rfl, by intro h; cases h⟩
    | pointer _ _ => cases h0
    | str _ => cases h0

/-- Flatten top-level `.and` conjuncts of a `Layout.Expr`. -/
def extractConjs : Layout.Expr → List Layout.Expr
  | .and a b => extractConjs a ++ extractConjs b
  | e => [e]

theorem eval_mem_extractConjs {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜} :
    ∀ (e : Layout.Expr) (v : SrcValue 𝕜),
      Spec.Lowering.eval binding params L M₀ e = some v → v ≠ .int 0 →
      ∀ c ∈ extractConjs e, ∃ vc, Spec.Lowering.eval binding params L M₀ c = some vc ∧ vc ≠ .int 0
  | .and a b, v, he, hv0, c, hc => by
    simp only [extractConjs, List.mem_append] at hc
    unfold Spec.Lowering.eval at he
    cases ha : Spec.Lowering.eval binding params L M₀ a with
    | none => rw [ha] at he; simp at he
    | some va =>
      rw [ha] at he; simp only [Option.bind_eq_bind, Option.bind_some] at he
      cases hia : va.toInt with
      | none => rw [hia] at he; simp at he
      | some za =>
        rw [hia] at he; simp only [Option.bind_some] at he
        by_cases hza0 : za = 0
        · rw [if_pos hza0] at he; simp only [pure, Option.pure_def, Option.some.injEq] at he
          exact absurd he.symm hv0
        · rw [if_neg hza0] at he
          have hva0 : va ≠ .int 0 := by intro h; subst h; simp [SrcValue.toInt] at hia; exact hza0 hia.symm
          cases hb : Spec.Lowering.eval binding params L M₀ b with
          | none => rw [hb] at he; simp at he
          | some vb =>
            rw [hb] at he; simp only [Option.bind_some] at he
            cases hib : vb.toInt with
            | none => rw [hib] at he; simp at he
            | some zb =>
              rw [hib] at he; simp only [Option.bind_some, pure, Option.pure_def, Option.some.injEq] at he
              have hzb0 : zb ≠ 0 := by intro h; subst h; simp at he; exact hv0 he.symm
              have hvb0 : vb ≠ .int 0 := by intro h; subst h; simp [SrcValue.toInt] at hib; exact hzb0 hib.symm
              rcases hc with h1 | h2
              · exact eval_mem_extractConjs a va ha hva0 c h1
              · exact eval_mem_extractConjs b vb hb hvb0 c h2
  | .var _, v, he, hv0, c, hc | .lit _, v, he, hv0, c, hc | .get _ _, v, he, hv0, c, hc
  | .add _ _, v, he, hv0, c, hc | .sub _ _, v, he, hv0, c, hc | .mul _ _, v, he, hv0, c, hc
  | .div _ _, v, he, hv0, c, hc | .mod _ _, v, he, hv0, c, hc | .ite _ _ _, v, he, hv0, c, hc
  | .lt _ _, v, he, hv0, c, hc | .le _ _, v, he, hv0, c, hc | .eq _ _, v, he, hv0, c, hc
  | .ne _ _, v, he, hv0, c, hc | .or _ _, v, he, hv0, c, hc | .not _, v, he, hv0, c, hc
  | .pow _ _, v, he, hv0, c, hc | .as _ _, v, he, hv0, c, hc => by
    simp only [extractConjs, List.mem_singleton] at hc; subst hc; exact ⟨v, he, hv0⟩

private def exprVarName? (binding : Binding) : Layout.Expr → Option String
  | .var s => some s
  | .get a i =>
    let s := (Layout.Expr.get a i).toString
    if (binding s).isSome then some s else none
  | _ => none

private def exprCompileConst? (binding : Binding) (e : Layout.Expr) : Option ℤ :=
  (exprVarName? binding e).bind fun s =>
    match binding s with
    | some (.compileTime z) => some z
    | _ => none

private def exprSignedW32Param? (params : List Param) (binding : Binding) (e : Layout.Expr) : Option Nat :=
  (exprVarName? binding e).bind fun s =>
    match binding s with
    | some (.param ptxName offset (.int .w32 true)) =>
      (params.find? (·.name == ptxName)).map fun p => p.offset + offset
    | _ => none

private theorem eval_of_exprCompileConst? {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜} {e : Layout.Expr} {z : ℤ}
    (h : exprCompileConst? binding e = some z) :
    Spec.Lowering.eval binding params L M₀ e = some (.int z) := by
  unfold exprCompileConst? at h
  cases hvn : exprVarName? binding e with
  | none => rw [hvn] at h; cases h
  | some s =>
    rw [hvn] at h; simp only [Option.bind_some] at h
    cases hb : binding s with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h; cases b with
      | compileTime c =>
        injection h with hz; subst hz
        cases e with
        | var n => simp [exprVarName?] at hvn; subst hvn; simp [Spec.Lowering.eval, Spec.Lowering.srcVar, hb]
        | get a i =>
          unfold exprVarName? at hvn; dsimp only at hvn
          split_ifs at hvn with hs
          injection hvn with hse; subst hse
          unfold Spec.Lowering.eval; dsimp only; rw [if_pos hs]; simp [Spec.Lowering.srcVar, hb]
        | _ => simp [exprVarName?] at hvn
      | _ => cases h

private theorem eval_of_exprSignedW32Param? {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {params : List Param} {binding : Binding} {L : Launch 𝕜} {M₀ : Mem 𝕜} {e : Layout.Expr} {off : Nat} {v : SrcValue 𝕜}
    (hfit : MemIntFits L.param)
    (h : exprSignedW32Param? params binding e = some off)
    (hev : Spec.Lowering.eval binding params L M₀ e = some v) :
    ∃ bits, MemRead.load L.param off .w32 = some (.int bits) ∧
      0 ≤ bits ∧ bits < 4294967296 ∧
      v = .int (if bits < 2147483648 then bits else bits - 4294967296) := by
  unfold exprSignedW32Param? at h
  cases hvn : exprVarName? binding e with
  | none => rw [hvn] at h; cases h
  | some s =>
    rw [hvn] at h; simp only [Option.bind_some] at h
    cases hb : binding s with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h; cases b with
      | param ptxName offset ty =>
        cases ty with
        | int w sgn =>
          cases w with
          | w32 =>
            cases sgn with
            | true =>
              dsimp only at h
              cases hfp : params.find? (·.name == ptxName) with
              | none => rw [hfp] at h; cases h
              | some p =>
                rw [hfp] at h; simp only [Option.map_some, Option.some.injEq] at h
                have heqSrc : Spec.Lowering.eval binding params L M₀ e = Spec.Lowering.srcVar binding params L s := by
                  cases e with
                  | var n => simp [exprVarName?] at hvn; subst hvn; rfl
                  | get a i =>
                    unfold exprVarName? at hvn; dsimp only at hvn
                    split_ifs at hvn with hs
                    injection hvn with hse; subst hse; unfold Spec.Lowering.eval; dsimp only; rw [if_pos hs]
                  | _ => simp [exprVarName?] at hvn
                rw [heqSrc] at hev
                unfold Spec.Lowering.srcVar at hev
                rw [hb] at hev; simp only [Option.bind_eq_bind, hfp, Option.bind_some] at hev
                unfold Spec.Lowering.read at hev
                have hnn : ¬ (((p.offset : ℤ) + (offset : ℤ)) < 0) := by omega
                rw [if_neg hnn] at hev
                simp only [SrcType.ptxWidth, Option.bind_some] at hev
                have htoNat : ((p.offset : ℤ) + (offset : ℤ)).toNat = off := by omega
                rw [htoNat] at hev
                cases hl : MemRead.load L.param off .w32 with
                | none => rw [hl] at hev; cases hev
                | some vl =>
                  rw [hl] at hev; simp only [Option.bind_some] at hev
                  cases vl with
                  | int bits =>
                    have hfb := hfit off .w32 bits hl
                    simp only [Width.bits] at hfb
                    simp only [SrcType.decode, Width.bits, Nat.reduceSub, Int.reducePow, Option.some.injEq] at hev
                    exact ⟨bits, rfl, hfb.1, by omega, hev.symm⟩
                  | num _ _ => cases hev
                  | pair _ _ => cases hev
            | false => cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h

private theorem eval_of_exprVarName?_eq {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {params : List Param} {binding : Binding} {L : Launch 𝕜} {M₀ : Mem 𝕜} {e : Layout.Expr} {s : String}
    (h : exprVarName? binding e = some s) :
    Spec.Lowering.eval binding params L M₀ e = Spec.Lowering.srcVar binding params L s := by
  cases e with
  | var n => simp [exprVarName?] at h; subst h; rfl
  | get a i =>
    unfold exprVarName? at h; dsimp only at h
    split_ifs at h with hs
    injection h with hse; subst hse
    unfold Spec.Lowering.eval; dsimp only; rw [if_pos hs]
  | _ => simp [exprVarName?] at h

/-- Decidable check that `ePos` asserts `0 < q` and `eEq` asserts `lse = (q + kM - 1) / kM * kM`
and `acc = lse * kD` with `q` a signed w32 param at `off`, `acc` a signed w32 param, `kM > 0`, `kD ≥ 64`. -/
def checkRoundedMulBound (params : List Param) (binding : Binding)
    (ePos eEq : Layout.Expr) (off : Nat) : Bool :=
  let cPos := extractConjs ePos
  let cEq := extractConjs eEq
  cPos.any fun cp =>
    match cp with
    | .lt (.lit 0) qE =>
      match exprVarName? binding qE with
      | some qName =>
        (exprSignedW32Param? params binding qE == some off) &&
        cEq.any fun cl =>
          match cl with
          | .eq lseE (.mul (.div (.sub (.add qE' kM1) (.lit 1)) kM2) kM3) =>
            match exprVarName? binding lseE with
            | some lseName =>
              (exprVarName? binding qE' == some qName) &&
              match exprCompileConst? binding kM1, exprCompileConst? binding kM2, exprCompileConst? binding kM3 with
              | some kM, some kM', some kM'' =>
                decide (0 < kM) && (kM' == kM) && (kM'' == kM) &&
                cEq.any fun ca =>
                  match ca with
                  | .eq accE (.mul lseE' kDE) =>
                    (exprVarName? binding lseE' == some lseName) &&
                    (exprSignedW32Param? params binding accE).isSome &&
                    match exprCompileConst? binding kDE with
                    | some kD => decide (64 ≤ kD)
                    | none => false
                  | _ => false
              | _, _, _ => false
            | none => false
          | _ => false
      | none => false
    | _ => false

theorem param_w32_bounds_of_holds {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {params : List Param} {binding : Binding} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {ePos eEq : Layout.Expr} {off : Nat}
    (hfit : MemIntFits L.param)
    (hPos : ∃ v, Spec.Lowering.eval binding params L M₀ ePos = some v ∧ v ≠ .int 0)
    (hEq : ∃ v, Spec.Lowering.eval binding params L M₀ eEq = some v ∧ v ≠ .int 0)
    (hchk : checkRoundedMulBound params binding ePos eEq off = true) :
    ∃ p, MemRead.load L.param off .w32 = some (.int p) ∧ 1 ≤ p ∧ p ≤ 33554432 := by
  obtain ⟨vPos, hvPos, hvPosNz⟩ := hPos
  obtain ⟨vEq, hvEq, hvEqNz⟩ := hEq
  unfold checkRoundedMulBound at hchk
  obtain ⟨cp, hcpMem, h1⟩ := List.any_eq_true.mp hchk
  cases cp with
  | lt lhs qE =>
    cases lhs with
    | lit l0 =>
      cases l0 with
      | ofNat n0 =>
        cases n0 with
        | zero =>
          change (match exprVarName? binding qE with | some qName => _ | none => false) = true at h1
          cases hqn : exprVarName? binding qE with
          | none => rw [hqn] at h1; cases h1
          | some qName =>
            rw [hqn] at h1; dsimp only at h1
            have ⟨hqOffB, h2⟩ := Bool.and_eq_true_iff.mp h1
            have hqOff : exprSignedW32Param? params binding qE = some off := beq_iff_eq.mp hqOffB
            obtain ⟨vcp, hvcp, hvcpNz⟩ := eval_mem_extractConjs ePos vPos hvPos hvPosNz _ hcpMem
            unfold Spec.Lowering.eval Spec.Lowering.cmpOp Spec.Lowering.intOp at hvcp
            have hlit0 : Spec.Lowering.eval binding params L M₀ (.lit (Int.ofNat 0)) = some (.int 0) := rfl
            rw [hlit0] at hvcp
            cases hqEv : Spec.Lowering.eval binding params L M₀ qE with
            | none => simp [hqEv] at hvcp
            | some vq =>
              obtain ⟨bits, hload, hb0, hb1, hvqEq⟩ := eval_of_exprSignedW32Param? hfit hqOff hqEv
              rw [hqEv, hvqEq] at hvcp
              simp only [SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, pure,
                Option.some.injEq] at hvcp
              have hqPos : 0 < (if bits < 2147483648 then bits else bits - 4294967296) := by
                by_contra hle; rw [if_neg hle] at hvcp; exact hvcpNz hvcp.symm
              have hbitsPos : 1 ≤ bits ∧ bits < 2147483648 := by split_ifs at hqPos <;> omega
              have hvqInt : Spec.Lowering.eval binding params L M₀ qE = some (.int bits) := by
                rw [hqEv, hvqEq, if_pos hbitsPos.2]
              have hqSrc : Spec.Lowering.srcVar binding params L qName = some (.int bits) := by
                rw [← eval_of_exprVarName?_eq (M₀ := M₀) hqn, hvqInt]
              obtain ⟨cl, hclMem, h3⟩ := List.any_eq_true.mp h2
              cases cl with
              | eq lseE rhsLse =>
                cases rhsLse with
                | mul divE kM3 =>
                  cases divE with
                  | div subE kM2 =>
                    cases subE with
                    | sub addE oneE =>
                      cases addE with
                      | add qE' kM1 =>
                        cases oneE with
                        | lit l1 =>
                          cases l1 with
                          | ofNat n1 =>
                            cases n1 with
                            | succ m1 =>
                              cases m1 with
                              | zero =>
                                change (match exprVarName? binding lseE with | some lseName => _ | none => false) = true at h3
                                cases hln : exprVarName? binding lseE with
                                | none => rw [hln] at h3; cases h3
                                | some lseName =>
                                  rw [hln] at h3; dsimp only at h3
                                  have ⟨hqEqB, h4⟩ := Bool.and_eq_true_iff.mp h3
                                  have hq'n : exprVarName? binding qE' = some qName := beq_iff_eq.mp hqEqB
                                  have hvq'Int : Spec.Lowering.eval binding params L M₀ qE' = some (.int bits) := by
                                    rw [eval_of_exprVarName?_eq hq'n, hqSrc]
                                  cases hk1 : exprCompileConst? binding kM1 with
                                  | none => rw [hk1] at h4; cases h4
                                  | some kM =>
                                    cases hk2 : exprCompileConst? binding kM2 with
                                    | none => rw [hk1, hk2] at h4; cases h4
                                    | some kM' =>
                                      cases hk3 : exprCompileConst? binding kM3 with
                                      | none => rw [hk1, hk2, hk3] at h4; cases h4
                                      | some kM'' =>
                                        rw [hk1, hk2, hk3] at h4; dsimp only at h4
                                        have ⟨h4a, h5⟩ := Bool.and_eq_true_iff.mp h4
                                        have ⟨h4b, hkM''Eq⟩ := Bool.and_eq_true_iff.mp h4a
                                        have ⟨hkMPosB, hkM'Eq⟩ := Bool.and_eq_true_iff.mp h4b
                                        have hkMPos : 0 < kM := of_decide_eq_true hkMPosB
                                        have hkM' : kM' = kM := beq_iff_eq.mp hkM'Eq
                                        have hkM'' : kM'' = kM := beq_iff_eq.mp hkM''Eq
                                        rw [hkM'] at hk2; rw [hkM''] at hk3
                                        obtain ⟨vcl, hvcl, hvclNz⟩ := eval_mem_extractConjs eEq vEq hvEq hvEqNz _ hclMem
                                        have hek1 := eval_of_exprCompileConst? (params := params) (L := L) (M₀ := M₀) hk1
                                        have hek2 := eval_of_exprCompileConst? (params := params) (L := L) (M₀ := M₀) hk2
                                        have hek3 := eval_of_exprCompileConst? (params := params) (L := L) (M₀ := M₀) hk3
                                        have hkM0 : kM ≠ 0 := by omega
                                        have hrhsLse : Spec.Lowering.eval binding params L M₀
                                            (.mul (.div (.sub (.add qE' kM1) (.lit (Int.ofNat (0 + 1)))) kM2) kM3) =
                                            some (.int (Int.tdiv (bits + kM - 1) kM * kM)) := by
                                          simp [Spec.Lowering.eval, hvq'Int, hek1, hek2, hek3, hkM0,
                                            Spec.Lowering.intOp, SrcValue.add, SrcValue.sub, SrcValue.mul, SrcValue.toInt]
                                        unfold Spec.Lowering.eval Spec.Lowering.intOp at hvcl
                                        rw [hrhsLse] at hvcl
                                        cases hlseEv : Spec.Lowering.eval binding params L M₀ lseE with
                                        | none => simp [hlseEv] at hvcl
                                        | some vlse =>
                                          rw [hlseEv] at hvcl; simp only [Option.bind_eq_bind, Option.bind_some] at hvcl
                                          cases hilse : vlse.toInt with
                                          | none => simp [hilse] at hvcl
                                          | some zlse =>
                                            rw [hilse] at hvcl
                                            simp only [SrcValue.toInt, Option.bind_some,
                                              pure, Option.some.injEq] at hvcl
                                            have hzlseEq : zlse = Int.tdiv (bits + kM - 1) kM * kM := by
                                              by_contra hne; rw [if_neg hne] at hvcl; exact hvclNz hvcl.symm
                                            have hlseSrc : Spec.Lowering.srcVar binding params L lseName = some vlse := by
                                              rw [← eval_of_exprVarName?_eq (M₀ := M₀) hln, hlseEv]
                                            obtain ⟨ca, hcaMem, h6⟩ := List.any_eq_true.mp h5
                                            cases ca with
                                            | eq accE rhsAcc =>
                                              cases rhsAcc with
                                              | mul lseE' kDE =>
                                                have ⟨h6a, h6b⟩ := Bool.and_eq_true_iff.mp h6
                                                have ⟨hlseEqB, haccSome⟩ := Bool.and_eq_true_iff.mp h6a
                                                have hlse'n : exprVarName? binding lseE' = some lseName := beq_iff_eq.mp hlseEqB
                                                have hlse'Ev : Spec.Lowering.eval binding params L M₀ lseE' = some vlse := by
                                                  rw [eval_of_exprVarName?_eq hlse'n, hlseSrc]
                                                cases haccOff : exprSignedW32Param? params binding accE with
                                                | none => rw [haccOff] at haccSome; cases haccSome
                                                | some accOff =>
                                                  cases hkD : exprCompileConst? binding kDE with
                                                  | none => rw [hkD] at h6b; cases h6b
                                                  | some kD =>
                                                    rw [hkD] at h6b
                                                    have hkD64 : 64 ≤ kD := of_decide_eq_true h6b
                                                    obtain ⟨vca, hvca, hvcaNz⟩ := eval_mem_extractConjs eEq vEq hvEq hvEqNz _ hcaMem
                                                    have hekD := eval_of_exprCompileConst? (params := params) (L := L) (M₀ := M₀) hkD
                                                    unfold Spec.Lowering.eval Spec.Lowering.intOp at hvca
                                                    cases haccEv : Spec.Lowering.eval binding params L M₀ accE with
                                                    | none => simp [haccEv] at hvca
                                                    | some vacc =>
                                                      obtain ⟨accBits, _, hab0, hab1, hvaccEq⟩ := eval_of_exprSignedW32Param? hfit haccOff haccEv
                                                      rw [haccEv, hvaccEq] at hvca
                                                      have hmulRhs : Spec.Lowering.eval binding params L M₀ (.mul lseE' kDE) =
                                                          some (.int (zlse * kD)) ∨
                                                          (Spec.Lowering.eval binding params L M₀ (.mul lseE' kDE)).bind SrcValue.toInt = none := by
                                                        unfold Spec.Lowering.eval; rw [hlse'Ev, hekD]
                                                        cases vlse with
                                                        | int z => simp [SrcValue.toInt] at hilse; subst hilse; left; simp [SrcValue.mul]
                                                        | pointer p tg => right; simp [SrcValue.mul, SrcValue.toReal?]
                                                        | real _ => simp [SrcValue.toInt] at hilse
                                                        | str _ => simp [SrcValue.toInt] at hilse
                                                      rcases hmulRhs with hmulSome | hmulNone
                                                      · rw [hmulSome] at hvca
                                                        simp only [SrcValue.toInt, Option.bind_eq_bind, Option.bind_some,
                                                          pure, Option.some.injEq] at hvca
                                                        have haccEq : (if accBits < 2147483648 then accBits else accBits - 4294967296) = zlse * kD := by
                                                          by_contra hne; rw [if_neg hne] at hvca; exact hvcaNz hvca.symm
                                                        have haccLt : (if accBits < 2147483648 then accBits else accBits - 4294967296) < 2147483648 := by
                                                          split_ifs <;> omega
                                                        have htdiv : Int.tdiv (bits + kM - 1) kM = (bits + kM - 1) / kM :=
                                                          Int.tdiv_eq_ediv_of_nonneg (by omega)
                                                        have hroundGe : bits ≤ ((bits + kM - 1) / kM) * kM := by
                                                          have hmod := Int.emod_lt_of_pos (bits + kM - 1) hkMPos
                                                          have hdm := Int.mul_ediv_add_emod (bits + kM - 1) kM
                                                          nlinarith
                                                        have hzlseGe : bits ≤ zlse := by rw [hzlseEq, htdiv]; exact hroundGe
                                                        have hmulBound : bits * 64 ≤ zlse * kD := by nlinarith
                                                        exact ⟨bits, hload, hbitsPos.1, by omega⟩
                                                      · cases hm : Spec.Lowering.eval binding params L M₀ (.mul lseE' kDE) with
                                                        | none => simp [hm] at hvca
                                                        | some vm =>
                                                          rw [hm] at hmulNone hvca
                                                          simp only [SrcValue.toInt, Option.bind_eq_bind, Option.bind_some] at hmulNone hvca
                                                          rw [hmulNone] at hvca; simp at hvca
                                              | _ => simp at h6
                                            | _ => simp at h6
                              | succ _ => cases h3
                            | zero => cases h3
                          | negSucc _ => cases h3
                        | _ => simp at h3
                      | _ => simp at h3
                    | _ => simp at h3
                  | _ => simp at h3
                | _ => simp at h3
              | _ => simp at h3
        | succ _ => cases h1
      | negSucc _ => cases h1
    | _ => simp at h1
  | _ => simp at h1

/-! ## 9. Master Schedule-Family Theorems (`causalMaxShr`, `nonCausalMagicDiv80`) -/

/-- Decidable check that `t` evaluates to an unsigned 32-bit integer in `[0, 2^32)` under `MemIntFits L.param`. -/
def isW32BoundedExpr (paramOffs : List (Nat × Width)) : SymTerm → Bool
  | .const z => decide (0 ≤ z ∧ z < 4294967296)
  | .var (.param off .w32) => paramOffs.contains (off, .w32)
  | .var (.sreg .ctaidX) | .var (.sreg .ctaidY) | .var (.sreg .ctaidZ)
  | .var (.sreg .nctaidX) | .var (.sreg .nctaidY) | .var (.sreg .nctaidZ)
  | .var (.sreg .ntidX) | .var (.sreg .ntidY) | .var (.sreg .ntidZ) => true
  | .app2 (.ibin op ty) a b => isTotalFn2 (.ibin op ty) && (ty.width == .w32) && isTotalExpr paramOffs a && isTotalExpr paramOffs b
  | .app2 (.shr ty) a b => (ty.width == .w32) && isTotalExpr paramOffs a && isTotalExpr paramOffs b
  | .app2 (.shl ty) a b => (ty.width == .w32) && isTotalExpr paramOffs a && isTotalExpr paramOffs b
  | .app3 .selp c a b => isTotalExpr paramOffs c && isW32BoundedExpr paramOffs a && isW32BoundedExpr paramOffs b
  | _ => false

theorem evalInt_of_isW32BoundedExpr {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal} {block : Dim3}
    {paramOffs : List (Nat × Width)}
    (hntid : L.ntid = some block)
    (hfit : MemIntFits L.param)
    (hcx : cid.x < 2 ^ 31) (hcy : cid.y < 2 ^ 16) (hcz : cid.z < 2 ^ 16)
    (hnx : L.nctaid.x < 2 ^ 31) (hny : L.nctaid.y < 2 ^ 16) (hnz : L.nctaid.z < 2 ^ 16)
    (hbx : block.x < 2 ^ 31) (hby : block.y < 2 ^ 31) (hbz : block.z < 2 ^ 31)
    (hParams : ∀ p ∈ paramOffs, ∃ z, MemRead.load L.param p.1 p.2 = some (.int z)) :
    ∀ t : SymTerm, isW32BoundedExpr paramOffs t = true →
      ∃ z, evalInt (cutThreadEnv cuts L cid 0) M₀ t = some z ∧ 0 ≤ z ∧ z < 4294967296
  | .const z, ht => by
    simp only [isW32BoundedExpr, decide_eq_true_eq] at ht
    exact ⟨z, by simp [evalInt, SymTerm.evalVal], ht.1, ht.2⟩
  | .var v, ht => by
    cases v with
    | param off w =>
      cases w with
      | w32 =>
        simp only [isW32BoundedExpr] at ht
        obtain ⟨z, hz⟩ := hParams (off, .w32) (List.contains_iff_mem.mp ht)
        have hf := hfit off .w32 z hz; simp only [Width.bits] at hf
        exact ⟨z, by simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, hz], hf.1, by omega⟩
      | _ => simp [isW32BoundedExpr] at ht
    | sreg s =>
      cases s with
      | ctaidX => exact ⟨cid.x, by simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv], by omega, by omega⟩
      | ctaidY => exact ⟨cid.y, by simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv], by omega, by omega⟩
      | ctaidZ => exact ⟨cid.z, by simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv], by omega, by omega⟩
      | nctaidX => exact ⟨L.nctaid.x, by simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, Launch.sreg], by omega, by omega⟩
      | nctaidY => exact ⟨L.nctaid.y, by simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, Launch.sreg], by omega, by omega⟩
      | nctaidZ => exact ⟨L.nctaid.z, by simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, Launch.sreg], by omega, by omega⟩
      | ntidX => exact ⟨block.x, by simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, Launch.sreg, hntid], by omega, by omega⟩
      | ntidY => exact ⟨block.y, by simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, Launch.sreg, hntid], by omega, by omega⟩
      | ntidZ => exact ⟨block.z, by simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, Launch.sreg, hntid], by omega, by omega⟩
      | _ => simp [isW32BoundedExpr] at ht
    | _ => simp [isW32BoundedExpr] at ht
  | .app2 f a b, ht => by
    cases f with
    | ibin op ty =>
      simp only [isW32BoundedExpr, Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨⟨⟨htotF, hw⟩, haT⟩, hbT⟩ := ht
      obtain ⟨za, ha⟩ := evalInt_of_isTotalExpr hntid hParams a haT
      obtain ⟨zb, hb⟩ := evalInt_of_isTotalExpr hntid hParams b hbT
      have htot : isTotalExpr paramOffs (.app2 (.ibin op ty) a b) = true := by
        simp [isTotalExpr, htotF, haT, hbT]
      obtain ⟨z, hz⟩ := evalInt_of_isTotalExpr hntid hParams (.app2 (.ibin op ty) a b) htot
      obtain ⟨h0, h1⟩ := evalInt_ibin_s32_fits hw ha hb hz
      exact ⟨z, hz, h0, h1⟩
    | shr ty =>
      simp only [isW32BoundedExpr, Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨za, ha⟩ := evalInt_of_isTotalExpr hntid hParams a ht.1.2
      obtain ⟨zb, hb⟩ := evalInt_of_isTotalExpr hntid hParams b ht.2
      refine ⟨(ty.read za / 2 ^ min zb.toNat ty.width.bits) % 2 ^ ty.width.bits, ?_, ?_, ?_⟩
      · exact evalInt_app2_pure ha hb (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval])
      · exact Int.emod_nonneg _ (by rw [ht.1.1]; norm_num [Width.bits])
      · rw [ht.1.1]; exact Int.emod_lt_of_pos _ (by norm_num [Width.bits])
    | shl ty =>
      simp only [isW32BoundedExpr, Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨za, ha⟩ := evalInt_of_isTotalExpr hntid hParams a ht.1.2
      obtain ⟨zb, hb⟩ := evalInt_of_isTotalExpr hntid hParams b ht.2
      refine ⟨(za * 2 ^ min zb.toNat ty.width.bits) % 2 ^ ty.width.bits, ?_, ?_, ?_⟩
      · exact evalInt_app2_pure ha hb (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval])
      · exact Int.emod_nonneg _ (by rw [ht.1.1]; norm_num [Width.bits])
      · rw [ht.1.1]; exact Int.emod_lt_of_pos _ (by norm_num [Width.bits])
    | _ => simp [isW32BoundedExpr] at ht
  | .app3 f c a b, ht => by
    cases f with
    | selp =>
      simp only [isW32BoundedExpr, Bool.and_eq_true] at ht
      obtain ⟨zc, hc⟩ := evalInt_of_isTotalExpr hntid hParams c ht.1.1
      obtain ⟨za, ha, ha0, ha1⟩ := evalInt_of_isW32BoundedExpr hntid hfit hcx hcy hcz hnx hny hnz hbx hby hbz hParams a ht.1.2
      obtain ⟨zb, hb, hb0, hb1⟩ := evalInt_of_isW32BoundedExpr hntid hfit hcx hcy hcz hnx hny hnz hbx hby hbz hParams b ht.2
      rw [evalInt_selp hc]; split_ifs
      · exact ⟨za, ha, ha0, ha1⟩
      · exact ⟨zb, hb, hb0, hb1⟩
    | _ => simp [isW32BoundedExpr] at ht
  | .app1 _ _, ht | .unknown, ht => by simp [isW32BoundedExpr] at ht

/-- Master theorem for `causalMaxShr` schedule family (`tNeg`, `tAct = pnot tNeg`,
`tHi = shr s32 hiA 6`, `tLo = max s32 (shr s32 loA 6) 0`, `tLe = setp le s32 tHi tLo`). -/
theorem causalMaxShr_conditionsHold {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DlfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {tNeg tHi tLo : SymTerm}
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hNeg : ∃ z, evalInt (cutThreadEnv cuts L cid 0) M₀ tNeg = some z ∧ (z = 0 ∨ z = 1))
    (hHi : ∃ z, evalInt (cutThreadEnv cuts L cid 0) M₀ tHi = some z ∧
      0 ≤ z ∧ z < 4294967296 ∧ -33554432 ≤ toSigned .w32 z ∧ toSigned .w32 z < 33554432)
    (hLo : ∃ z, evalInt (cutThreadEnv cuts L cid 0) M₀ tLo = some z ∧ 0 ≤ z ∧ z < 33554432)
    {asNeg asEmp asN1 asN2 asN3 asEv asOd : AffSpec}
    {stNeg stEmp stN1 stN2 stN3 stEv stOd : List SymTerm}
    {slNeg slEmp slN1 slN2 slN3 slEv slOd : List SymTerm}
    {unNeg unEmp unN1 unN2 unN3 unEv unOd : List GroupUnrollSpec}
    {fuel : Nat}
    (hAllNeg : asNeg.checkAll = true)
    (hMatNeg : checkDlfMatchesAffSpec S asNeg { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      [(tNeg, .aff (Aff3.const 1)), (.app1 .pnot tNeg, .aff (Aff3.const 0)),
       (.app2 (.setp .le { basic := .s, width := .w32 }) tHi tLo, .anyInt), (tHi, .anyInt), (tLo, .anyInt)]
      stNeg slNeg unNeg fuel = true)
    (hAllEmp : asEmp.checkAll = true)
    (hMatEmp : checkDlfMatchesAffSpec S asEmp { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
       (.app2 (.setp .le { basic := .s, width := .w32 }) tHi tLo, .aff (Aff3.const 1)), (tHi, .anyInt), (tLo, .anyInt)]
      stEmp slEmp unEmp fuel = true)
    (hAllN1 : asN1.checkAll = true)
    (hMatN1 : checkDlfMatchesAffSpec S asN1 { xMax := 33554431, qMax := 1, nQ := 0, nC := 1, sumMax := 33554432 } tmapVals
      [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
       (tLo, .aff ⟨1, 0, 0, 0⟩), (tHi, .aff ⟨1, 0, 0, 1⟩)]
      stN1 slN1 unN1 fuel = true)
    (hAllN2 : asN2.checkAll = true)
    (hMatN2 : checkDlfMatchesAffSpec S asN2 { xMax := 33554430, qMax := 1, nQ := 0, nC := 2, sumMax := 33554432 } tmapVals
      [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
       (tLo, .aff ⟨1, 0, 0, 0⟩), (tHi, .aff ⟨1, 0, 0, 2⟩)]
      stN2 slN2 unN2 fuel = true)
    (hAllN3 : asN3.checkAll = true)
    (hMatN3 : checkDlfMatchesAffSpec S asN3 { xMax := 33554429, qMax := 1, nQ := 0, nC := 3, sumMax := 33554432 } tmapVals
      [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
       (tLo, .aff ⟨1, 0, 0, 0⟩), (tHi, .aff ⟨1, 0, 0, 3⟩)]
      stN3 slN3 unN3 fuel = true)
    (hAllEv : asEv.checkAll = true)
    (hMatEv : checkDlfMatchesAffSpec S asEv { xMax := 33554432, qMax := 16777215, nQ := 2, nC := 2, sumMax := 33554432 } tmapVals
      [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
       (tLo, .aff ⟨1, 0, 0, 0⟩), (tHi, .aff ⟨1, 2, 0, 2⟩)]
      stEv slEv unEv fuel = true)
    (hAllOd : asOd.checkAll = true)
    (hMatOd : checkDlfMatchesAffSpec S asOd { xMax := 33554432, qMax := 16777214, nQ := 2, nC := 3, sumMax := 33554432 } tmapVals
      [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
       (tLo, .aff ⟨1, 0, 0, 0⟩), (tHi, .aff ⟨1, 2, 0, 3⟩)]
      stOd slOd unOd fuel = true) :
    let M := S.syncModel L cid M₀ cuts
    let P := S.syncPlan L cid M₀ cuts
    M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P := by
  set env0 := cutThreadEnv cuts L cid 0
  obtain ⟨zNeg, hNegEv, hNegBit⟩ := hNeg
  obtain ⟨zHi, hHiEv, hHi0, hHi1, hHiSlo, hHiShi⟩ := hHi
  obtain ⟨zLo, hLoEv, hLo0, hLo1⟩ := hLo
  have htsLo : toSigned .w32 zLo = zLo := toSigned_w32_of_range (by omega) (by omega)
  have hLeEv : evalInt env0 M₀ (.app2 (.setp .le { basic := .s, width := .w32 }) tHi tLo) =
      some (if toSigned .w32 zHi ≤ zLo then 1 else 0) :=
    evalInt_app2_pure hHiEv hLoEv (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, ITy.read, htsLo])
  rcases hNegBit with hN0 | hN1
  · subst hN0
    have hActEv : evalInt env0 M₀ (.app1 .pnot tNeg) = some 1 := by
      have hv := evalVal_of_evalInt hNegEv
      simp [evalInt, SymTerm.evalVal, hv, Fn1.evalVal, Fn1.isData, Fn1.eval]
    by_cases hEmpty : toSigned .w32 zHi ≤ zLo
    · have hLe1 : evalInt env0 M₀ (.app2 (.setp .le { basic := .s, width := .w32 }) tHi tLo) = some 1 := by
        rw [hLeEv, if_pos hEmpty]
      refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllEmp hMatEmp
        (by simp [AffDom.Holds]) htmaps ?_
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨1, hLe1, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨zHi, hHiEv, trivial⟩
      · exact ⟨zLo, hLoEv, trivial⟩
    · have hHiGt : zLo < toSigned .w32 zHi := by omega
      have hzHiEq : zHi = toSigned .w32 zHi := by
        unfold toSigned Width.bits at hHiGt ⊢; norm_num only at hHiGt ⊢; split_ifs at hHiGt ⊢ <;> omega
      set N : Nat := (zHi - zLo).toNat
      have hNpos : 1 ≤ N := by omega
      have hHiSum : zHi = zLo + (N : ℤ) := by omega
      have hHiBound : zLo + (N : ℤ) ≤ 33554432 := by omega
      by_cases hN1c : N = 1
      · refine DlfSummary.conditionsHold_of_pipeBridge (x := zLo) (q := 1) hAllN1 hMatN1
          (by simp [AffDom.Holds]; omega) htmaps ?_
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨zLo, hLoEv, by simp [SymVal.Matches, Aff3.eval]⟩
        · exact ⟨zHi, hHiEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
      · by_cases hN2c : N = 2
        · refine DlfSummary.conditionsHold_of_pipeBridge (x := zLo) (q := 1) hAllN2 hMatN2
            (by simp [AffDom.Holds]; omega) htmaps ?_
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨zLo, hLoEv, by simp [SymVal.Matches, Aff3.eval]⟩
          · exact ⟨zHi, hHiEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
        · by_cases hN3c : N = 3
          · refine DlfSummary.conditionsHold_of_pipeBridge (x := zLo) (q := 1) hAllN3 hMatN3
              (by simp [AffDom.Holds]; omega) htmaps ?_
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨zLo, hLoEv, by simp [SymVal.Matches, Aff3.eval]⟩
            · exact ⟨zHi, hHiEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
          · by_cases hPar : N % 2 = 0
            · refine DlfSummary.conditionsHold_of_pipeBridge (x := zLo) (q := (N - 2) / 2) hAllEv hMatEv
                (by simp [AffDom.Holds]; omega) htmaps ?_
              intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl
              · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
              · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
              · exact ⟨zLo, hLoEv, by simp [SymVal.Matches, Aff3.eval]⟩
              · exact ⟨zHi, hHiEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
            · refine DlfSummary.conditionsHold_of_pipeBridge (x := zLo) (q := (N - 3) / 2) hAllOd hMatOd
                (by simp [AffDom.Holds]; omega) htmaps ?_
              intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl
              · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
              · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
              · exact ⟨zLo, hLoEv, by simp [SymVal.Matches, Aff3.eval]⟩
              · exact ⟨zHi, hHiEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
  · subst hN1
    have hActEv : evalInt env0 M₀ (.app1 .pnot tNeg) = some 0 := by
      have hv := evalVal_of_evalInt hNegEv
      simp [evalInt, SymTerm.evalVal, hv, Fn1.evalVal, Fn1.isData, Fn1.eval]
    refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllNeg hMatNeg
      (by simp [AffDom.Holds]) htmaps ?_
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨0, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨_, hLeEv, trivial⟩
    · exact ⟨zHi, hHiEv, trivial⟩
    · exact ⟨zLo, hLoEv, trivial⟩

private def nc_tNeg : SymTerm := .app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.sreg .ctaidZ)) (.const 0)
private def nc_tAct : SymTerm := .app1 .pnot nc_tNeg
private def nc_tLt1 : SymTerm := .app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 1)
private def nc_tLt81 : SymTerm := .app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 81)
private def nc_tLt161 : SymTerm := .app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 161)
private def nc_t7 : SymTerm := .app2 (.ibin .mulHi { basic := .s, width := .w32 })
  (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 79))
  (.const 1717986919)
private def nc_tN : SymTerm := .app2 (.ibin .add { basic := .s, width := .w32 })
  (.app2 (.shr { basic := .s, width := .w32 }) nc_t7 (.const 5))
  (.app2 (.shr { basic := .u, width := .w32 }) nc_t7 (.const 31))

/-- Master theorem for `nonCausalMagicDiv80` schedule family (`param 0 ∈ [1, 2^25]`, `N = (p + 79) / 80`). -/
theorem nonCausalMagicDiv80_conditionsHold {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DlfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)}
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hcidZ : cid.z < 2 ^ 16)
    (hParam0 : ∃ p, MemRead.load L.param 0 .w32 = some (.int p) ∧ 1 ≤ p ∧ p ≤ 33554432)
    {asN1 asN2 asN3 asEv asOd : AffSpec}
    {stN1 stN2 stN3 stEv stOd : List SymTerm}
    {slN1 slN2 slN3 slEv slOd : List SymTerm}
    {unN1 unN2 unN3 unEv unOd : List GroupUnrollSpec}
    {fuel : Nat}
    (hAllN1 : asN1.checkAll = true)
    (hMatN1 : checkDlfMatchesAffSpec S asN1 { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1 } tmapVals
      [(nc_tNeg, .aff (Aff3.const 0)), (nc_tAct, .aff (Aff3.const 1)), (nc_tLt1, .aff (Aff3.const 0)),
       (nc_tLt81, .aff (Aff3.const 1)), (nc_tLt161, .aff (Aff3.const 1)), (nc_tN, .aff (Aff3.const 1))]
      stN1 slN1 unN1 fuel = true)
    (hAllN2 : asN2.checkAll = true)
    (hMatN2 : checkDlfMatchesAffSpec S asN2 { xMax := 0, qMax := 1, nQ := 0, nC := 2, sumMax := 2 } tmapVals
      [(nc_tNeg, .aff (Aff3.const 0)), (nc_tAct, .aff (Aff3.const 1)), (nc_tLt1, .aff (Aff3.const 0)),
       (nc_tLt81, .aff (Aff3.const 0)), (nc_tLt161, .aff (Aff3.const 1)), (nc_tN, .aff (Aff3.const 2))]
      stN2 slN2 unN2 fuel = true)
    (hAllN3 : asN3.checkAll = true)
    (hMatN3 : checkDlfMatchesAffSpec S asN3 { xMax := 0, qMax := 1, nQ := 0, nC := 3, sumMax := 3 } tmapVals
      [(nc_tNeg, .aff (Aff3.const 0)), (nc_tAct, .aff (Aff3.const 1)), (nc_tLt1, .aff (Aff3.const 0)),
       (nc_tLt81, .aff (Aff3.const 0)), (nc_tLt161, .aff (Aff3.const 0)), (nc_tN, .aff (Aff3.const 3))]
      stN3 slN3 unN3 fuel = true)
    (hAllEv : asEv.checkAll = true)
    (hMatEv : checkDlfMatchesAffSpec S asEv { xMax := 0, qMax := 209715, nQ := 2, nC := 2, sumMax := 419432 } tmapVals
      [(nc_tNeg, .aff (Aff3.const 0)), (nc_tAct, .aff (Aff3.const 1)), (nc_tLt1, .aff (Aff3.const 0)),
       (nc_tLt81, .aff (Aff3.const 0)), (nc_tLt161, .aff (Aff3.const 0)), (nc_tN, .aff ⟨0, 2, 0, 2⟩)]
      stEv slEv unEv fuel = true)
    (hAllOd : asOd.checkAll = true)
    (hMatOd : checkDlfMatchesAffSpec S asOd { xMax := 0, qMax := 209714, nQ := 2, nC := 3, sumMax := 419432 } tmapVals
      [(nc_tNeg, .aff (Aff3.const 0)), (nc_tAct, .aff (Aff3.const 1)), (nc_tLt1, .aff (Aff3.const 0)),
       (nc_tLt81, .aff (Aff3.const 0)), (nc_tLt161, .aff (Aff3.const 0)), (nc_tN, .aff ⟨0, 2, 0, 3⟩)]
      stOd slOd unOd fuel = true) :
    let M := S.syncModel L cid M₀ cuts
    let P := S.syncPlan L cid M₀ cuts
    M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P := by
  set env0 := cutThreadEnv cuts L cid 0
  obtain ⟨p, hpLoad, hp1, hpHi⟩ := hParam0
  have hczEv : evalInt env0 M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [env0, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv]
  have hpEv : evalInt env0 M₀ (.var (.param 0 .w32)) = some p := by
    simp [env0, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, hpLoad]
  have htsZ : toSigned .w32 (cid.z : ℤ) = (cid.z : ℤ) := toSigned_w32_of_range (by omega) (by omega)
  have hts0 : toSigned .w32 0 = 0 := toSigned_w32_of_range (by omega) (by omega)
  have htsP : toSigned .w32 p = p := toSigned_w32_of_range (by omega) (by omega)
  have hts1 : toSigned .w32 1 = 1 := toSigned_w32_of_range (by omega) (by omega)
  have hts79 : toSigned .w32 79 = 79 := toSigned_w32_of_range (by omega) (by omega)
  have hts81 : toSigned .w32 81 = 81 := toSigned_w32_of_range (by omega) (by omega)
  have hts161 : toSigned .w32 161 = 161 := toSigned_w32_of_range (by omega) (by omega)
  have htsM : toSigned .w32 1717986919 = 1717986919 := toSigned_w32_of_range (by omega) (by omega)
  have hNegEv : evalInt env0 M₀ nc_tNeg = some 0 := by
    have hn : ¬ ((cid.z : ℤ) < 0) := by omega
    exact evalInt_app2_pure (f := .setp .lt { basic := .s, width := .w32 }) hczEv (evalInt_const (env := env0) (M₀ := M₀) 0)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsZ, hts0, hn])
  have hActEv : evalInt env0 M₀ nc_tAct = some 1 := by
    have hv := evalVal_of_evalInt hNegEv
    simp [nc_tAct, evalInt, SymTerm.evalVal, hv, Fn1.evalVal, Fn1.isData, Fn1.eval]
  have hLt1Ev : evalInt env0 M₀ nc_tLt1 = some 0 := by
    have hn : ¬ (p < 1) := by omega
    exact evalInt_app2_pure (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const (env := env0) (M₀ := M₀) 1)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts1, hn])
  have hLt81Ev : evalInt env0 M₀ nc_tLt81 = some (if p < 81 then 1 else 0) :=
    evalInt_app2_pure (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const (env := env0) (M₀ := M₀) 81)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts81])
  have hLt161Ev : evalInt env0 M₀ nc_tLt161 = some (if p < 161 then 1 else 0) :=
    evalInt_app2_pure (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const (env := env0) (M₀ := M₀) 161)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts161])
  have hp79Mod : (p + 79) % 2 ^ 32 = p + 79 := Int.emod_eq_of_lt (by omega) (by norm_num; omega)
  have htsP79 : toSigned .w32 (p + 79) = p + 79 := toSigned_w32_of_range (by omega) (by omega)
  have hAddEv : evalInt env0 M₀ (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 79)) =
      some (p + 79) :=
    evalInt_app2_pure (f := .ibin .add { basic := .s, width := .w32 }) hpEv (evalInt_const (env := env0) (M₀ := M₀) 79)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, htsP, hts79]; omega)
  set t7Val : ℤ := ((p + 79) * 1717986919 / 2 ^ 32) % 2 ^ 32
  have ht7Ev : evalInt env0 M₀ nc_t7 = some t7Val :=
    evalInt_app2_pure (f := .ibin .mulHi { basic := .s, width := .w32 }) hAddEv (evalInt_const (env := env0) (M₀ := M₀) 1717986919)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, htsP79, htsM, t7Val])
  have hsh5Ev : evalInt env0 M₀ (.app2 (.shr { basic := .s, width := .w32 }) nc_t7 (.const 5)) =
      some (toSigned .w32 t7Val / 2 ^ 5 % 2 ^ 32) :=
    evalInt_app2_pure (f := .shr { basic := .s, width := .w32 }) ht7Ev (evalInt_const (env := env0) (M₀ := M₀) 5)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits])
  have hsh31Ev : evalInt env0 M₀ (.app2 (.shr { basic := .u, width := .w32 }) nc_t7 (.const 31)) =
      some (t7Val / 2 ^ 31 % 2 ^ 32) :=
    evalInt_app2_pure (f := .shr { basic := .u, width := .w32 }) ht7Ev (evalInt_const (env := env0) (M₀ := M₀) 31)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits])
  have ht7Mod : t7Val % 2 ^ 32 = t7Val := Int.emod_eq_of_lt (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))
  have htNEv : evalInt env0 M₀ nc_tN = some ((p + 79) / 80) := by
    have hmag := magic_div80_eq (p := p) (by omega) hpHi
    dsimp only at hmag
    rw [ht7Mod] at hmag
    exact evalInt_app2_pure (f := .ibin .add { basic := .s, width := .w32 }) hsh5Ev hsh31Ev
      (by simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Width.bits,
            Option.map_some, Option.some.injEq, Val.int.injEq]; exact hmag)
  set N : Nat := ((p + 79) / 80).toNat
  have hNEq : (p + 79) / 80 = (N : ℤ) := by omega
  by_cases hp81 : p < 81
  · have hN1 : (p + 79) / 80 = 1 := by omega
    refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllN1 hMatN1
      (by simp [AffDom.Holds]) htmaps ?_
    intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨1, by rw [hLt81Ev, if_pos hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨1, by rw [hLt161Ev, if_pos (by omega)], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨1, by rw [htNEv, hN1], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
  · by_cases hp161 : p < 161
    · have hN2 : (p + 79) / 80 = 2 := by omega
      refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllN2 hMatN2
        (by simp [AffDom.Holds]) htmaps ?_
      intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨1, by rw [hLt161Ev, if_pos hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨2, by rw [htNEv, hN2], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · by_cases hp241 : p < 241
      · have hN3 : (p + 79) / 80 = 3 := by omega
        refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllN3 hMatN3
          (by simp [AffDom.Holds]) htmaps ?_
        intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨0, by rw [hLt161Ev, if_neg hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨3, by rw [htNEv, hN3], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · by_cases hPar : N % 2 = 0
        · refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := (N - 2) / 2) hAllEv hMatEv
            (by simp [AffDom.Holds]; omega) htmaps ?_
          intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, by rw [hLt161Ev, if_neg hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨(p + 79) / 80, htNEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
        · refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := (N - 3) / 2) hAllOd hMatOd
            (by simp [AffDom.Holds]; omega) htmaps ?_
          intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, by rw [hLt161Ev, if_neg hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨(p + 79) / 80, htNEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩

private def nc_tGt0 : SymTerm := .app2 (.setp .gt { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 0)

/-- Variant of `nonCausalMagicDiv80_conditionsHold` that additionally provides the atom
`param[0] > 0` (`nc_tGt0 = 1`) for non-GQA kernels whose MMA loop guards use `setp.gt.s32 p, 0`. -/
theorem nonCausalMagicDiv80_gt0_conditionsHold {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DlfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)}
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hcidZ : cid.z < 2 ^ 16)
    (hParam0 : ∃ p, MemRead.load L.param 0 .w32 = some (.int p) ∧ 1 ≤ p ∧ p ≤ 33554432)
    {asN1 asN2 asN3 asEv asOd : AffSpec}
    {stN1 stN2 stN3 stEv stOd : List SymTerm}
    {slN1 slN2 slN3 slEv slOd : List SymTerm}
    {unN1 unN2 unN3 unEv unOd : List GroupUnrollSpec}
    {fuel : Nat}
    (hAllN1 : asN1.checkAll = true)
    (hMatN1 : checkDlfMatchesAffSpec S asN1 { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1 } tmapVals
      [(nc_tNeg, .aff (Aff3.const 0)), (nc_tAct, .aff (Aff3.const 1)), (nc_tLt1, .aff (Aff3.const 0)),
       (nc_tGt0, .aff (Aff3.const 1)),
       (nc_tLt81, .aff (Aff3.const 1)), (nc_tLt161, .aff (Aff3.const 1)), (nc_tN, .aff (Aff3.const 1))]
      stN1 slN1 unN1 fuel = true)
    (hAllN2 : asN2.checkAll = true)
    (hMatN2 : checkDlfMatchesAffSpec S asN2 { xMax := 0, qMax := 1, nQ := 0, nC := 2, sumMax := 2 } tmapVals
      [(nc_tNeg, .aff (Aff3.const 0)), (nc_tAct, .aff (Aff3.const 1)), (nc_tLt1, .aff (Aff3.const 0)),
       (nc_tGt0, .aff (Aff3.const 1)),
       (nc_tLt81, .aff (Aff3.const 0)), (nc_tLt161, .aff (Aff3.const 1)), (nc_tN, .aff (Aff3.const 2))]
      stN2 slN2 unN2 fuel = true)
    (hAllN3 : asN3.checkAll = true)
    (hMatN3 : checkDlfMatchesAffSpec S asN3 { xMax := 0, qMax := 1, nQ := 0, nC := 3, sumMax := 3 } tmapVals
      [(nc_tNeg, .aff (Aff3.const 0)), (nc_tAct, .aff (Aff3.const 1)), (nc_tLt1, .aff (Aff3.const 0)),
       (nc_tGt0, .aff (Aff3.const 1)),
       (nc_tLt81, .aff (Aff3.const 0)), (nc_tLt161, .aff (Aff3.const 0)), (nc_tN, .aff (Aff3.const 3))]
      stN3 slN3 unN3 fuel = true)
    (hAllEv : asEv.checkAll = true)
    (hMatEv : checkDlfMatchesAffSpec S asEv { xMax := 0, qMax := 209715, nQ := 2, nC := 2, sumMax := 419432 } tmapVals
      [(nc_tNeg, .aff (Aff3.const 0)), (nc_tAct, .aff (Aff3.const 1)), (nc_tLt1, .aff (Aff3.const 0)),
       (nc_tGt0, .aff (Aff3.const 1)),
       (nc_tLt81, .aff (Aff3.const 0)), (nc_tLt161, .aff (Aff3.const 0)), (nc_tN, .aff ⟨0, 2, 0, 2⟩)]
      stEv slEv unEv fuel = true)
    (hAllOd : asOd.checkAll = true)
    (hMatOd : checkDlfMatchesAffSpec S asOd { xMax := 0, qMax := 209714, nQ := 2, nC := 3, sumMax := 419432 } tmapVals
      [(nc_tNeg, .aff (Aff3.const 0)), (nc_tAct, .aff (Aff3.const 1)), (nc_tLt1, .aff (Aff3.const 0)),
       (nc_tGt0, .aff (Aff3.const 1)),
       (nc_tLt81, .aff (Aff3.const 0)), (nc_tLt161, .aff (Aff3.const 0)), (nc_tN, .aff ⟨0, 2, 0, 3⟩)]
      stOd slOd unOd fuel = true) :
    let M := S.syncModel L cid M₀ cuts
    let P := S.syncPlan L cid M₀ cuts
    M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P := by
  set env0 := cutThreadEnv cuts L cid 0
  obtain ⟨p, hpLoad, hp1, hpHi⟩ := hParam0
  have hczEv : evalInt env0 M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [env0, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv]
  have hpEv : evalInt env0 M₀ (.var (.param 0 .w32)) = some p := by
    simp [env0, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, hpLoad]
  have htsZ : toSigned .w32 (cid.z : ℤ) = (cid.z : ℤ) := toSigned_w32_of_range (by omega) (by omega)
  have hts0 : toSigned .w32 0 = 0 := toSigned_w32_of_range (by omega) (by omega)
  have htsP : toSigned .w32 p = p := toSigned_w32_of_range (by omega) (by omega)
  have hts1 : toSigned .w32 1 = 1 := toSigned_w32_of_range (by omega) (by omega)
  have hts79 : toSigned .w32 79 = 79 := toSigned_w32_of_range (by omega) (by omega)
  have hts81 : toSigned .w32 81 = 81 := toSigned_w32_of_range (by omega) (by omega)
  have hts161 : toSigned .w32 161 = 161 := toSigned_w32_of_range (by omega) (by omega)
  have htsM : toSigned .w32 1717986919 = 1717986919 := toSigned_w32_of_range (by omega) (by omega)
  have hNegEv : evalInt env0 M₀ nc_tNeg = some 0 := by
    have hn : ¬ ((cid.z : ℤ) < 0) := by omega
    exact evalInt_app2_pure (f := .setp .lt { basic := .s, width := .w32 }) hczEv (evalInt_const (env := env0) (M₀ := M₀) 0)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsZ, hts0, hn])
  have hActEv : evalInt env0 M₀ nc_tAct = some 1 := by
    have hv := evalVal_of_evalInt hNegEv
    simp [nc_tAct, evalInt, SymTerm.evalVal, hv, Fn1.evalVal, Fn1.isData, Fn1.eval]
  have hLt1Ev : evalInt env0 M₀ nc_tLt1 = some 0 := by
    have hn : ¬ (p < 1) := by omega
    exact evalInt_app2_pure (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const (env := env0) (M₀ := M₀) 1)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts1, hn])
  have hGt0Ev : evalInt env0 M₀ nc_tGt0 = some 1 := by
    have hpPos : p > 0 := by omega
    exact evalInt_app2_pure (f := .setp .gt { basic := .s, width := .w32 }) hpEv (evalInt_const (env := env0) (M₀ := M₀) 0)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts0, hpPos])
  have hLt81Ev : evalInt env0 M₀ nc_tLt81 = some (if p < 81 then 1 else 0) :=
    evalInt_app2_pure (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const (env := env0) (M₀ := M₀) 81)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts81])
  have hLt161Ev : evalInt env0 M₀ nc_tLt161 = some (if p < 161 then 1 else 0) :=
    evalInt_app2_pure (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const (env := env0) (M₀ := M₀) 161)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts161])
  have htsP79 : toSigned .w32 (p + 79) = p + 79 := toSigned_w32_of_range (by omega) (by omega)
  have hAddEv : evalInt env0 M₀ (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 79)) =
      some (p + 79) :=
    evalInt_app2_pure (f := .ibin .add { basic := .s, width := .w32 }) hpEv (evalInt_const (env := env0) (M₀ := M₀) 79)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, htsP, hts79]; omega)
  set t7Val : ℤ := ((p + 79) * 1717986919 / 2 ^ 32) % 2 ^ 32
  have ht7Ev : evalInt env0 M₀ nc_t7 = some t7Val :=
    evalInt_app2_pure (f := .ibin .mulHi { basic := .s, width := .w32 }) hAddEv (evalInt_const (env := env0) (M₀ := M₀) 1717986919)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, htsP79, htsM, t7Val])
  have hsh5Ev : evalInt env0 M₀ (.app2 (.shr { basic := .s, width := .w32 }) nc_t7 (.const 5)) =
      some (toSigned .w32 t7Val / 2 ^ 5 % 2 ^ 32) :=
    evalInt_app2_pure (f := .shr { basic := .s, width := .w32 }) ht7Ev (evalInt_const (env := env0) (M₀ := M₀) 5)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits])
  have hsh31Ev : evalInt env0 M₀ (.app2 (.shr { basic := .u, width := .w32 }) nc_t7 (.const 31)) =
      some (t7Val / 2 ^ 31 % 2 ^ 32) :=
    evalInt_app2_pure (f := .shr { basic := .u, width := .w32 }) ht7Ev (evalInt_const (env := env0) (M₀ := M₀) 31)
      (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits])
  have ht7Mod : t7Val % 2 ^ 32 = t7Val := Int.emod_eq_of_lt (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))
  have htNEv : evalInt env0 M₀ nc_tN = some ((p + 79) / 80) := by
    have hmag := magic_div80_eq (p := p) (by omega) hpHi
    dsimp only at hmag
    rw [ht7Mod] at hmag
    exact evalInt_app2_pure (f := .ibin .add { basic := .s, width := .w32 }) hsh5Ev hsh31Ev
      (by simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Width.bits,
            Option.map_some, Option.some.injEq, Val.int.injEq]; exact hmag)
  set N : Nat := ((p + 79) / 80).toNat
  by_cases hp81 : p < 81
  · have hN1 : (p + 79) / 80 = 1 := by omega
    refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllN1 hMatN1
      (by simp [AffDom.Holds]) htmaps ?_
    intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨1, hGt0Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨1, by rw [hLt81Ev, if_pos hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨1, by rw [hLt161Ev, if_pos (by omega)], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · exact ⟨1, by rw [htNEv, hN1], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
  · by_cases hp161 : p < 161
    · have hN2 : (p + 79) / 80 = 2 := by omega
      refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllN2 hMatN2
        (by simp [AffDom.Holds]) htmaps ?_
      intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨1, hGt0Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨1, by rw [hLt161Ev, if_pos hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨2, by rw [htNEv, hN2], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
    · by_cases hp241 : p < 241
      · have hN3 : (p + 79) / 80 = 3 := by omega
        refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllN3 hMatN3
          (by simp [AffDom.Holds]) htmaps ?_
        intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨1, hGt0Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨0, by rw [hLt161Ev, if_neg hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · exact ⟨3, by rw [htNEv, hN3], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · by_cases hPar : N % 2 = 0
        · refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := (N - 2) / 2) hAllEv hMatEv
            (by simp [AffDom.Holds]; omega) htmaps ?_
          intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨1, hGt0Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, by rw [hLt161Ev, if_neg hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨(p + 79) / 80, htNEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
        · refine DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := (N - 3) / 2) hAllOd hMatOd
            (by simp [AffDom.Holds]; omega) htmaps ?_
          intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨1, hGt0Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, by rw [hLt161Ev, if_neg hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨(p + 79) / 80, htNEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩

/-! ## 10. DeepGEMM Persistent SM90 Schedule Family (`dgPersistent`) -/

/-- Convert `DlfSummary.TmaBytesFit tmapSpecs L` into `tmapVals` facts for `PipeBridge`. -/
theorem htmaps_of_tmaBytesFit {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {cid : Dim3} {cuts : CutVal} {tmapSpecs : List (Nat × Nat)}
    (hfit : DlfSummary.TmaBytesFit tmapSpecs L) :
    ∀ p ∈ tmapSpecs.map (fun x => (x.1, Int.ofNat x.2)),
      cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2) := by
  intro p hp
  obtain ⟨⟨mo, nb⟩, hmem, rfl⟩ := List.mem_map.mp hp
  obtain ⟨m, hm, hbytes⟩ := hfit (mo, nb) hmem
  simp only [cutThreadEnv, withCutVal, threadEnv, hm, Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.ofNat_eq_coe]; exact_mod_cast hbytes

/-- Check whether `obS.phases` evaluates to `none` whenever `tAct` evaluates to `none`
(specifically `selp tAct _ _` or `selp (pbin and tAct _) _ _`). -/
def isPhasesGatedByNone (tAct : SymTerm) : SymTerm → Bool
  | .app3 .selp c _ _ =>
    if symTermEq c tAct then true
    else match c with
      | .app2 (.pbin .and) c1 _ => symTermEq c1 tAct
      | _ => false
  | _ => false

private theorem evalInt_none_of_isPhasesGatedByNone {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {tAct t : SymTerm}
    (hActNone : tAct.evalVal env M₀ = none)
    (hg : isPhasesGatedByNone tAct t = true) :
    evalInt env M₀ t = none := by
  cases t with
  | app3 f c a b =>
    cases f with
    | selp =>
      unfold isPhasesGatedByNone at hg; dsimp only at hg
      by_cases h1 : symTermEq c tAct = true
      · have hcEq := (symTermEq_iff c tAct).mp h1; subst hcEq
        simp [evalInt, SymTerm.evalVal, hActNone]
      · rw [if_neg h1] at hg
        cases c with
        | app2 f2 c1 c2 =>
          cases f2 with
          | pbin op =>
            cases op with
            | and =>
              have hc1 := (symTermEq_iff c1 tAct).mp hg; subst hc1
              simp [evalInt, SymTerm.evalVal, hActNone]
            | _ => simp at hg
          | _ => simp at hg
        | _ => simp at hg
    | _ => simp [isPhasesGatedByNone] at hg
  | _ => simp [isPhasesGatedByNone] at hg

/-- Decidable check that `S` matches `AS` at `q = 1` whenever `tAct` evaluates to `none`
(i.e. a parameter read in `tAct` is absent / non-int). -/
def checkInactiveNoneMatchesAff (S : DlfSummary) (AS : AffSpec) (tAct : SymTerm)
    (tmapVals : List (Nat × ℤ)) (fuel : Nat := 64) : Bool :=
  let D0 : AffDom := { xMax := 0, qMax := 1, sumMax := 0 }
  (!S.dynamicCopyWg && !S.usesExtEval) &&
  S.hasDynamicObjects &&
  S.ntid == AS.ntid &&
  S.groups.length == AS.groups.length &&
  ((S.groups.zip AS.groups).all fun (gS, gA) =>
    let warpMode := groupWarpMode S.explicitWarpSync gS.threads
    gS.threads == gA.threads &&
    gA.loop?.isNone &&
    match splitGroupItems gS.items with
    | none => false
    | some (preItems, none, postItems) =>
      match matchFlatItems D0 tmapVals none fuel [] warpMode (preItems ++ postItems) (gA.pre ++ gA.post) with
      | some [] => true
      | _ => false
    | some (preItems, some (lGuard, _, _), postItems) =>
      symTermEq lGuard tAct &&
      (match matchFlatItems D0 tmapVals none fuel [] warpMode preItems gA.pre with
       | some [] => true | _ => false) &&
      (match matchFlatItems D0 tmapVals none fuel [] warpMode postItems gA.post with
       | some [] => true | _ => false)) &&
  (S.objects.length == AS.objects.length) &&
  ((S.objects.zip AS.objects).all fun (obS, obA) =>
    obS.objId == obA.objId &&
    obS.roundNeeds.isEmpty && obA.roundNeeds.isEmpty &&
    checkPeriodicNeedsMatch D0 tmapVals fuel [] obS.periodicNeeds obA.periodicNeeds &&
    (match evalSymVal D0 tmapVals none [] fuel obS.need with
     | some vNd =>
       match vNd.asConst? with
       | some ndZ => max 1 ndZ.toNat == max 1 obA.need
       | none => false
     | none => false) &&
    (if isPhasesGatedByNone tAct obS.phases then
       obA.phases == Aff.const 0
     else
       match evalSymVal D0 tmapVals none [] fuel obS.phases with
       | some (.aff ePh) => aff3EqAff ePh obA.phases
       | _ => false))

theorem DlfSummary.conditionsHold_of_inactiveNone {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DlfSummary} {AS : AffSpec} {tAct : SymTerm} {tmapVals : List (Nat × ℤ)} {fuel : Nat}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    (hchk : AS.checkAll = true)
    (hmat : checkInactiveNoneMatchesAff S AS tAct tmapVals fuel = true)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hActNone : ∀ t : Nat, tAct.evalVal (cutThreadEnv cuts L cid t) M₀ = none) :
    let M := S.syncModel L cid M₀ cuts
    let P := S.syncPlan L cid M₀ cuts
    M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P := by
  unfold checkInactiveNoneMatchesAff at hmat
  set D0 : AffDom := { xMax := 0, qMax := 1, sumMax := 0 }
  have hD0 : D0.Holds 0 1 0 := by simp [D0, AffDom.Holds]
  have ⟨h1, hobjsAll⟩ := Bool.and_eq_true_iff.mp hmat
  have ⟨h2, hobjLen⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨h3, hgrpsAll⟩ := Bool.and_eq_true_iff.mp h2
  have ⟨h4, hgrpLen⟩ := Bool.and_eq_true_iff.mp h3
  have ⟨h5, hntid⟩ := Bool.and_eq_true_iff.mp h4
  have ⟨hdynB, hhasDyn⟩ := Bool.and_eq_true_iff.mp h5
  have ⟨hdynOnlyB, hextOnlyB⟩ := Bool.and_eq_true_iff.mp hdynB
  have hdyn : S.dynamicCopyWg = false := by cases h : S.dynamicCopyWg <;> simp_all
  have hextF : S.usesExtEval = false := by cases h : S.usesExtEval <;> simp_all
  have hntidEq : S.ntid = AS.ntid := beq_iff_eq.mp hntid
  have hgrpLenEq : S.groups.length = AS.groups.length := beq_iff_eq.mp hgrpLen
  have hobjLenEq : S.objects.length = AS.objects.length := beq_iff_eq.mp hobjLen
  have hzipMem : ∀ {α β : Type} (xs : List α) (ys : List β) (i : Nat) (a : α) (b : β),
      xs[i]? = some a → ys[i]? = some b → (a, b) ∈ xs.zip ys := by
    intro α β xs; induction xs with
    | nil => intro _ _ _ _ ha; simp at ha
    | cons x xs ih =>
      intro ys i a b ha hb
      cases ys with
      | nil => simp at hb
      | cons y ys =>
        cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb; subst ha; subst hb; exact List.mem_cons_self
        | succ i' => exact List.mem_cons_of_mem _ (ih ys i' a b ha hb)
  have hobjIds : S.objects.map (·.objId) = AS.objects.map (·.objId) := by
    apply List.ext_getElem (by simp [hobjLenEq])
    intro k hk1 hk2
    have hkS : k < S.objects.length := by simpa using hk1
    have hkA : k < AS.objects.length := by simpa using hk2
    simp only [List.getElem_map]
    have hm := List.all_eq_true.mp hobjsAll (S.objects[k], AS.objects[k])
      (hzipMem S.objects AS.objects k _ _ (List.getElem?_eq_getElem hkS) (List.getElem?_eq_getElem hkA))
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hm).1).1).1).1).1
  have hobjVals : ∀ (k : Nat) (obS : SyncObjSummary) (obA : AffObj),
      S.objects[k]? = some obS → AS.objects[k]? = some obA →
      (∀ J : Nat, max 1 ((evalInt (cutThreadEnv cuts L cid 0) M₀
        (if obS.periodicNeeds.isEmpty then (obS.roundNeeds.lookup J).getD obS.need
         else (obS.periodicNeeds[J % obS.periodicNeeds.length]?).getD obS.need)).getD 1).toNat = obA.needAt J) ∧
      ((evalInt (cutThreadEnv cuts L cid 0) M₀ obS.phases).getD 0).toNat = (obA.phases.eval 1 0).toNat := by
    intro k obS obA hs ha
    have hm := List.all_eq_true.mp hobjsAll (obS, obA) (hzipMem S.objects AS.objects k obS obA hs ha)
    have ⟨hm1, hphB⟩ := Bool.and_eq_true_iff.mp hm
    have ⟨hm2, hndB⟩ := Bool.and_eq_true_iff.mp hm1
    have ⟨hm3, hperOk⟩ := Bool.and_eq_true_iff.mp hm2
    have ⟨hm4, hrnA⟩ := Bool.and_eq_true_iff.mp hm3
    have ⟨_, hrnSB⟩ := Bool.and_eq_true_iff.mp hm4
    have hneed : ∀ J : Nat, max 1 ((evalInt (cutThreadEnv cuts L cid 0) M₀
        (if obS.periodicNeeds.isEmpty then (obS.roundNeeds.lookup J).getD obS.need
         else (obS.periodicNeeds[J % obS.periodicNeeds.length]?).getD obS.need)).getD 1).toNat = obA.needAt J := by
      cases hvn : evalSymVal D0 tmapVals none [] fuel obS.need with
      | none => rw [hvn] at hndB; cases hndB
      | some vNd =>
        rw [hvn] at hndB; dsimp only at hndB
        cases hcn : vNd.asConst? with
        | none => rw [hcn] at hndB; cases hndB
        | some ndZ =>
          rw [hcn] at hndB; dsimp only at hndB
          obtain ⟨znd, hndEv, hndM⟩ := evalSymVal_sound hD0 rfl (by simp) htmaps (by intro _ h; cases h) fuel obS.need vNd hvn
          have hznd := SymVal.asConst?_matches hcn hndM
          have hdef : max 1 ((evalInt (cutThreadEnv cuts L cid 0) M₀ obS.need).getD 1).toNat = max 1 obA.need := by
            rw [hndEv, Option.getD_some, hznd]; exact beq_iff_eq.mp hndB
          have hrnSEmp : obS.roundNeeds = [] := List.isEmpty_iff.mp hrnSB
          have hrnEmp : obA.roundNeeds = [] := List.isEmpty_iff.mp hrnA
          have ⟨hperLen, hperVals⟩ := checkPeriodicNeedsMatch_sound (M₀ := M₀) hD0 rfl htmaps (by intro _ h; cases h) obS.periodicNeeds obA.periodicNeeds hperOk
          intro J
          by_cases hpe : obS.periodicNeeds.isEmpty = true
          · have hpeS : obS.periodicNeeds = [] := List.isEmpty_iff.mp hpe
            have hpeA : obA.periodicNeeds = [] := List.eq_nil_of_length_eq_zero (by rw [← hperLen, hpeS]; rfl)
            simp [AffObj.needAt, hpeS, hpeA, hrnSEmp, hrnEmp, hdef]
          · have hpeSF : obS.periodicNeeds.isEmpty = false := by cases h : obS.periodicNeeds.isEmpty <;> simp_all
            have hlenPos : 0 < obS.periodicNeeds.length := by
              cases h : obS.periodicNeeds with | nil => simp [h] at hpeSF | cons _ _ => simp
            have hpeAF : obA.periodicNeeds.isEmpty = false := by
              cases h : obA.periodicNeeds with | nil => rw [h] at hperLen; simp only [List.length_nil] at hperLen; omega | cons _ _ => rfl
            unfold AffObj.needAt
            simp only [hpeSF, hpeAF, Bool.false_eq_true, ↓reduceIte, hperLen]
            have hlt : J % obA.periodicNeeds.length < obA.periodicNeeds.length := Nat.mod_lt J (by omega)
            have hltS : J % obA.periodicNeeds.length < obS.periodicNeeds.length := by omega
            rw [List.getElem?_eq_getElem hltS, List.getElem?_eq_getElem hlt, Option.getD_some, Option.getD_some]
            exact hperVals (J % obA.periodicNeeds.length) _ _ (List.getElem?_eq_getElem hltS) (List.getElem?_eq_getElem hlt)
    have hph : ((evalInt (cutThreadEnv cuts L cid 0) M₀ obS.phases).getD 0).toNat = (obA.phases.eval 1 0).toNat := by
      by_cases hg : isPhasesGatedByNone tAct obS.phases = true
      · rw [if_pos hg] at hphB
        have hpeq : obA.phases = Aff.const 0 := beq_iff_eq.mp hphB
        have hnone := evalInt_none_of_isPhasesGatedByNone (hActNone 0) hg
        rw [hnone, hpeq]; rfl
      · rw [if_neg hg] at hphB
        cases hvp : evalSymVal D0 tmapVals none [] fuel obS.phases with
        | none => rw [hvp] at hphB; cases hphB
        | some vPh =>
          cases vPh with
          | aff ePh =>
            rw [hvp] at hphB; dsimp only at hphB
            obtain ⟨zph, hphEv, hphM⟩ := evalSymVal_sound hD0 rfl (by simp) htmaps (by intro _ h; cases h) fuel obS.phases (.aff ePh) hvp
            have hzph : zph = obA.phases.eval 1 0 := by rw [hphM]; exact aff3EqAff_sound hphB 0 1 0
            rw [hphEv, Option.getD_some, hzph]
          | _ => rw [hvp] at hphB; cases hphB
    exact ⟨hneed, hph⟩
  have hperGrp : ∀ (gi : Nat) (gS : SyncGroupSummary) (gA : AffGroup),
      S.groups[gi]? = some gS → AS.groups[gi]? = some gA →
      gS.threads = gA.threads ∧
      ∀ (t : Nat), t ∈ gS.threads →
        let (raw, copies) := DlfSummary.evalItemsOpt (if S.explicitWarpSync then some t else none) (cutThreadEnv cuts L cid t) M₀ [] gS.items
        (∀ p ∈ raw, p.2.2 = false) ∧
        raw.map (fun p => (p.1, p.2.1)) = (gA.evalThread t 1).1 ∧
        copies = (gA.evalThread t 1).2 := by
    intro gi gS gA hs ha
    have hm := List.all_eq_true.mp hgrpsAll (gS, gA) (hzipMem S.groups AS.groups gi gS gA hs ha)
    have ⟨hm1, hbody⟩ := Bool.and_eq_true_iff.mp hm
    have ⟨hthB, hlpNone⟩ := Bool.and_eq_true_iff.mp hm1
    refine ⟨beq_iff_eq.mp hthB, fun t htMem => ?_⟩
    set env := cutThreadEnv cuts L cid t
    set warpMode := groupWarpMode S.explicitWarpSync gS.threads
    set warpTid? : Option Nat := if S.explicitWarpSync then some t else none
    have hwarp : WarpModeMatches warpMode warpTid? t := groupWarpMode_matches S.explicitWarpSync gS.threads htMem
    have htid : env .tid = some (.int (t : ℤ)) := rfl
    have htmapsT : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2) := fun p hp => htmaps p hp
    cases hglp : gA.loop? with
    | some _ => rw [hglp] at hlpNone; cases hlpNone
    | none =>
      cases hsp : splitGroupItems gS.items with
      | none => rw [hsp] at hbody; cases hbody
      | some triple =>
        rcases triple with ⟨preItems, lp?, postItems⟩
        rw [hsp] at hbody
        have hspS := splitGroupItems_sound gS.items preItems postItems lp? hsp
        cases lp? with
        | none =>
          simp only at hbody
          obtain ⟨hitemsEq, _, _⟩ := hspS
          cases hmF : matchFlatItems D0 tmapVals none fuel [] warpMode (preItems ++ postItems) (gA.pre ++ gA.post) with
          | none => rw [hmF] at hbody; cases hbody
          | some r =>
            cases r with
            | cons _ _ => rw [hmF] at hbody; cases hbody
            | nil =>
              obtain ⟨pfx, hpfxEq, hnf, hact, hcp⟩ :=
                matchFlatItems_sound hD0 htid hwarp (by simp) htmapsT rfl (by intro _ h; cases h) (preItems ++ postItems) (gA.pre ++ gA.post) [] hmF
              rw [List.append_nil] at hpfxEq; subst hpfxEq; rw [hitemsEq]
              refine ⟨hnf, ?_, ?_⟩
              · rw [hact]; unfold AffGroup.evalThread; rw [hglp]; simp [evalAffOps]
              · rw [hcp]; unfold AffGroup.evalThread; rw [hglp]; simp [evalAffOps]
        | some lpS =>
          rcases lpS with ⟨lGuard, lTrips, bodyItems⟩
          simp only at hbody
          obtain ⟨siteL, placeL, thL, hitemsEq, _, _⟩ := hspS
          have ⟨hb1, hpostB⟩ := Bool.and_eq_true_iff.mp hbody
          have ⟨hgEqB, hpreB⟩ := Bool.and_eq_true_iff.mp hb1
          have hgEq : lGuard = tAct := (symTermEq_iff lGuard tAct).mp hgEqB
          subst hgEq
          cases hmPre : matchFlatItems D0 tmapVals none fuel [] warpMode preItems gA.pre with
          | none => rw [hmPre] at hpreB; cases hpreB
          | some rPre =>
            cases rPre with
            | cons _ _ => rw [hmPre] at hpreB; cases hpreB
            | nil =>
              cases hmPost : matchFlatItems D0 tmapVals none fuel [] warpMode postItems gA.post with
              | none => rw [hmPost] at hpostB; cases hpostB
              | some rPost =>
                cases rPost with
                | cons _ _ => rw [hmPost] at hpostB; cases hpostB
                | nil =>
                  obtain ⟨pfxPre, hpfxPre, hnfPre, hactPre, hcpPre⟩ :=
                    matchFlatItems_sound hD0 htid hwarp (by simp) htmapsT rfl (by intro _ h; cases h) preItems gA.pre [] hmPre
                  obtain ⟨pfxPost, hpfxPost, hnfPost, hactPost, hcpPost⟩ :=
                    matchFlatItems_sound hD0 htid hwarp (by simp) htmapsT rfl (by intro _ h; cases h) postItems gA.post [] hmPost
                  rw [List.append_nil] at hpfxPre hpfxPost; subst hpfxPre; subst hpfxPost
                  have hlpEv : DlfSummary.evalItemsOpt warpTid? env M₀ [] [.loop 0 siteL placeL lGuard lTrips thL bodyItems] = ([], []) := by
                    have hnone : evalInt env M₀ lGuard = none := by simp [evalInt, env, hActNone t]
                    simp [DlfSummary.evalItemsOpt, iterListEnv_nil, hnone]
                  rw [hitemsEq, evalItemsOpt_append, evalItemsOpt_append, hlpEv]
                  refine ⟨?_, ?_, ?_⟩
                  · intro p hp; simp only [List.append_nil] at hp
                    rcases List.mem_append.mp hp with h1 | h2
                    · exact hnfPre p h1
                    · exact hnfPost p h2
                  · simp only [List.append_nil, List.map_append, hactPre, hactPost]
                    unfold AffGroup.evalThread; rw [hglp]; simp
                  · simp only [List.append_nil, hcpPre, hcpPost]
                    unfold AffGroup.evalThread; rw [hglp]; simp
  have hfindMatch : ∀ (t : Nat),
      (S.groups.find? (fun g => g.threads.contains t) = none ∧
       AS.groups.find? (fun g => g.threads.contains t) = none) ∨
      ∃ (gi : Nat) (gS : SyncGroupSummary) (gA : AffGroup),
        S.groups[gi]? = some gS ∧ AS.groups[gi]? = some gA ∧
        S.groups.find? (fun g => g.threads.contains t) = some gS ∧
        AS.groups.find? (fun g => g.threads.contains t) = some gA := by
    intro t
    have hgo : ∀ (gs : List SyncGroupSummary) (ga : List AffGroup),
        gs.length = ga.length →
        (∀ (j : Nat) (gS : SyncGroupSummary) (gA : AffGroup), gs[j]? = some gS → ga[j]? = some gA → gS.threads = gA.threads) →
        (gs.find? (fun g => g.threads.contains t) = none ∧ ga.find? (fun g => g.threads.contains t) = none) ∨
        ∃ (j : Nat) (gS : SyncGroupSummary) (gA : AffGroup), gs[j]? = some gS ∧ ga[j]? = some gA ∧
          gs.find? (fun g => g.threads.contains t) = some gS ∧ ga.find? (fun g => g.threads.contains t) = some gA := by
      intro gs; induction gs with
      | nil => intro ga hlen _; cases ga with | nil => left; exact ⟨rfl, rfl⟩ | cons _ _ => simp at hlen
      | cons gS gs ih =>
        intro ga hlen hth
        cases ga with
        | nil => simp at hlen
        | cons gA ga =>
          have hth0 := hth 0 gS gA rfl rfl
          simp only [List.find?_cons, hth0]
          by_cases hc : gA.threads.contains t = true
          · rw [hc]; right; exact ⟨0, gS, gA, rfl, rfl, rfl, rfl⟩
          · have hcf : gA.threads.contains t = false := Bool.eq_false_iff.mpr hc
            rw [hcf]
            rcases ih ga (by simpa using hlen) (fun j s0 a0 hs ha => hth (j + 1) s0 a0 hs ha) with ⟨h1, h2⟩ | ⟨j, s0, a0, h1, h2, h3, h4⟩
            · left; exact ⟨h1, h2⟩
            · right; exact ⟨j + 1, s0, a0, h1, h2, h3, h4⟩
    exact hgo S.groups AS.groups hgrpLenEq fun j gS gA hs ha => (hperGrp j gS gA hs ha).1
  have hctaEq : ∀ (t : Nat),
      S.evalCtaThread L cid M₀ cuts t =
        match AS.groups.find? (fun g => g.threads.contains t) with
        | none => (([], []), [])
        | some gA => (((gA.evalThread t 1).1, []), (gA.evalThread t 1).2) := by
    intro t
    unfold DlfSummary.evalCtaThread; rw [if_neg (by simp [hdyn])]
    rcases hfindMatch t with ⟨hn1, hn2⟩ | ⟨gi, gS, gA, hs, ha, hf1, hf2⟩
    · rw [hn1, hn2]
    · rw [hf1, hf2]
      have htMem : t ∈ gS.threads := by
        have hct := List.find?_some hf1
        simpa [List.contains_iff_mem] using hct
      have ⟨hnf, hact, hcp⟩ := (hperGrp gi gS gA hs ha).2 t htMem
      by_cases hew : S.explicitWarpSync = true
      · simp only [hew, ↓reduceIte] at hnf hact hcp
        cases hev : DlfSummary.evalItemsOpt (some t) (cutThreadEnv cuts L cid t) M₀ [] gS.items with
        | mk raw copies =>
          rw [hev] at hnf hact hcp; dsimp only at hnf hact hcp
          dsimp only; rw [if_neg (by simp [hextF]), if_pos hew, hev, numberRawActs_of_all_false raw hnf, hact, hcp]
      · have hewF : S.explicitWarpSync = false := Bool.eq_false_iff.mpr hew
        simp only [hewF, Bool.false_eq_true, ↓reduceIte, DlfSummary.evalItemsOpt_none] at hnf hact hcp
        cases hev : DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [] gS.items with
        | mk raw copies =>
          rw [hev] at hnf hact hcp; dsimp only at hnf hact hcp
          dsimp only; rw [if_neg (by simp [hextF]), if_neg hew, hev, numberRawActs_of_all_false raw hnf, hact, hcp]
  have hnoSym0 : (S.evalCtaThread L cid M₀ cuts 0).1.2 = [] := by
    rw [hctaEq 0]; cases AS.groups.find? (fun g => g.threads.contains 0) <;> rfl
  have hths : S.allEvaluatedThreads L cid M₀ cuts = AS.evalAllThreads 1 := by
    unfold DlfSummary.allEvaluatedThreads AffSpec.evalAllThreads
    rw [hntidEq]; apply congrArg List.toArray; congr 1
    · simp only [List.map_map]; apply List.map_congr_left; intro t _
      dsimp only [Function.comp_apply]; rw [hctaEq t]
      cases AS.groups.find? (fun g => g.threads.contains t) <;> rfl
    · simp only [List.flatMap_map]; apply List.flatMap_congr; intro t _
      rw [hctaEq t]; cases AS.groups.find? (fun g => g.threads.contains t) <;> rfl
  exact DlfSummary.conditionsHold_of_affSpec_eq (q := 1) le_rfl hchk hdyn hhasDyn hnoSym0 hths hobjIds hobjVals hextF

/-- Bitwise identity: for any unsigned 32-bit `z ∈ [0, 2^32)`,
`((z / 4) &&& 0x3fffffe0) = (z / 128) * 32` (`1073741792 = 2^30 - 2^5`). -/
theorem shr2_and_mask_eq_shr7_shl5 {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z < 4294967296) :
    ((z / 4).toNat &&& 1073741792 : Nat) = ((z / 128) * 32).toNat := by
  set n : Nat := (z / 4).toNat
  have hnLt : n < 2 ^ 30 := by omega
  have hrhs : ((z / 128) * 32).toNat = (n / 32) * 32 := by omega
  rw [hrhs]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hmul : ((n / 32) * 32).testBit i = (decide (5 ≤ i) && n.testBit i) := by
    have h32 : (32 : Nat) = 2 ^ 5 := rfl
    rw [h32, ← Nat.shiftLeft_eq, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftLeft]
    by_cases h5 : 5 ≤ i
    · simp [h5, Nat.testBit_shiftRight, show 5 + (i - 5) = i by omega]
    · simp [h5]
  rw [hmul]
  by_cases h5 : i < 5
  · have hm : (1073741792 : Nat).testBit i = false := by interval_cases i <;> decide
    simp [hm, show ¬(5 ≤ i) by omega]
  · by_cases h30 : i < 30
    · have hm : (1073741792 : Nat).testBit i = true := by interval_cases i <;> decide
      simp [hm, show 5 ≤ i by omega]
    · have hn0 : n.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hnLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hn0]

def dgSumTerm (paramOff : Nat) : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param paramOff .w32)) (.const 127)

def dgLimTerm (paramOff : Nat) : SymTerm :=
  .app2 (.shl { basic := .b, width := .w32 })
    (.app2 (.shr { basic := .u, width := .w32 }) (dgSumTerm paramOff) (.const 7))
    (.const 5)

def dgLimAltTerm (paramOff : Nat) : SymTerm :=
  .app2 (.ibin .and { basic := .b, width := .w32 })
    (.app2 (.shr { basic := .u, width := .w32 }) (dgSumTerm paramOff) (.const 2))
    (.const 1073741792)

def dgActTerm (paramOff : Nat) : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge { basic := .u, width := .w32 }) (.var (.sreg .ctaidX)) (dgLimTerm paramOff))

def dgCtaTerm (numSMs : Nat) : SymTerm :=
  .app1 (.cvt false .w32 false .w64 .w64)
    (.app2 (.ibin .add { basic := .s, width := .w32 }) (.const (Int.ofNat numSMs)) (.var (.sreg .ctaidX)))

def dgNTermOf (numSMs : Nat) (limT : SymTerm) : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w64 })
    (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
      (.app2 (.ibin .div { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .sub { basic := .s, width := .w64 })
            (.app1 (.cvt false .w32 false .w64 .w64) limT)
            (dgCtaTerm numSMs))
          (.const (Int.ofNat (numSMs - 1))))
        (.const (Int.ofNat numSMs))))
    (.const 1)

def dgNTerm (paramOff numSMs : Nat) : SymTerm := dgNTermOf numSMs (dgLimTerm paramOff)
def dgNAltTerm (paramOff numSMs : Nat) : SymTerm := dgNTermOf numSMs (dgLimAltTerm paramOff)

def dgBaseAtoms (paramOff numSMs : Nat) (useAlt : Bool) (vAct vN : SymVal) : List (SymTerm × SymVal) :=
  let core := [(dgActTerm paramOff, vAct), (dgNTerm paramOff numSMs, vN)]
  if useAlt then core ++ [(dgNAltTerm paramOff numSMs, vN)] else core

private theorem toSigned_w64_mod {z : ℤ} (hlo : -9223372036854775808 ≤ z) (hhi : z < 9223372036854775808) :
    toSigned .w64 (z % 2 ^ 64) = z := by
  unfold toSigned Width.bits; norm_num only
  by_cases h0 : 0 ≤ z
  · have hm : z % (18446744073709551616 : ℤ) = z := Int.emod_eq_of_lt h0 (by omega)
    rw [hm, if_neg (by omega)]
  · have hm : z % (18446744073709551616 : ℤ) = z + 18446744073709551616 := by
      have : z + 18446744073709551616 ≥ 0 ∧ z + 18446744073709551616 < 18446744073709551616 := by omega
      rw [← Int.add_emod_right z 18446744073709551616, Int.emod_eq_of_lt this.1 this.2]
    rw [hm, if_pos (by omega)]; omega

private theorem tdiv_nonpos_of_nonpos_pos {a b : ℤ} (ha : a ≤ 0) (hb : 0 < b) :
    Int.tdiv a b ≤ 0 := by
  have hnn : 0 ≤ -a := by omega
  have h1 : 0 ≤ Int.tdiv (-a) b := by
    rw [Int.tdiv_eq_ediv_of_nonneg hnn]; exact Int.ediv_nonneg hnn (by omega)
  rw [Int.neg_tdiv] at h1; omega

private theorem mapM_option_none_of_mem {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), (∃ a ∈ xs, f a = none) → xs.mapM f = none
  | [], ⟨_, h, _⟩ => by cases h
  | x :: xs, ⟨a, ha, hfa⟩ => by
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp [List.mapM_cons, hfa]
    · simp only [List.mapM_cons, bind, Option.bind]
      cases f x with
      | none => rfl
      | some _ =>
        have hrec := mapM_option_none_of_mem f xs ⟨a, hmem, hfa⟩
        simp [hrec]

private theorem lanes_int_info {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] (g w : Width) (z : ℤ) (ms : List (Val 𝕜))
    (h : Val.lanes (𝕜 := 𝕜) g w (.int z) = some ms) :
    ms.length = w.bits / g.bits ∧ ∀ x ∈ ms, ∃ y : ℤ, x = .int y := by
  unfold Val.lanes at h
  by_cases hwg : w = g
  · rw [if_pos hwg] at h; injection h with hms; subst hms; subst hwg
    have hg : 0 < w.bits := by cases w <;> decide
    exact ⟨by simp [Nat.div_self hg], fun x hx => by simp at hx; exact ⟨z, hx⟩⟩
  · rw [if_neg hwg] at h; dsimp only at h
    by_cases hle : g.bits ≤ w.bits
    · rw [if_pos hle] at h; injection h with hms; subst hms
      exact ⟨by simp, fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨_, rfl⟩⟩
    · rw [if_neg hle] at h; cases h

private theorem lanes_nonInt_info {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] (g : Width) :
    ∀ (u : Val 𝕜) (w : Width) (ls : List (Val 𝕜)),
      Val.lanes g w u = some ls →
      g.bits ≤ w.bits ∧ ls.length = w.bits / g.bits ∧
      (u.floatWidth? ≠ none → ∃ i < ls.length, ∃ v', ls[i]? = some v' ∧ ∀ y : ℤ, v' ≠ .int y)
  | .int z, w, ls, h => by
    have ⟨hl, _⟩ := lanes_int_info g w z ls h
    have hle : g.bits ≤ w.bits := by
      unfold Val.lanes at h
      by_cases hwg : w = g
      · subst hwg; exact le_refl _
      · rw [if_neg hwg] at h; dsimp only at h
        by_cases h' : g.bits ≤ w.bits
        · exact h'
        · rw [if_neg h'] at h; cases h
    exact ⟨hle, hl, fun hf => absurd rfl hf⟩
  | .num f x, w, ls, h => by
    unfold Val.lanes at h
    by_cases hwg : w = g
    · rw [if_pos hwg] at h; injection h with hls; subst hls; subst hwg
      have hg : 0 < w.bits := by cases w <;> decide
      exact ⟨le_refl _, by simp [Nat.div_self hg], fun _ => ⟨0, by simp, .num f x, rfl, fun _ hc => by cases hc⟩⟩
    · rw [if_neg hwg] at h; cases h
  | .pair lo hi, w, ls, h => by
    unfold Val.lanes at h
    by_cases hwg : w = g
    · rw [if_pos hwg] at h; injection h with hls; subst hls; subst hwg
      have hg : 0 < w.bits := by cases w <;> decide
      exact ⟨le_refl _, by simp [Nat.div_self hg], fun _ => ⟨0, by simp, .pair lo hi, rfl, fun _ hc => by cases hc⟩⟩
    · rw [if_neg hwg] at h; dsimp only at h
      simp only [bind, Option.bind] at h
      cases hhf : w.half? with
      | none => rw [hhf] at h; cases h
      | some hw =>
        rw [hhf] at h; dsimp only at h
        cases h1 : Val.lanes g hw lo with
        | none => rw [h1] at h; cases h
        | some ls1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : Val.lanes g hw hi with
          | none => rw [h2] at h; cases h
          | some ls2 =>
            rw [h2] at h; injection h with hls; subst hls
            have ⟨hle1, hlen1, hni1⟩ := lanes_nonInt_info g lo hw ls1 h1
            have ⟨_, hlen2, hni2⟩ := lanes_nonInt_info g hi hw ls2 h2
            have hwHalf : w.bits / g.bits = hw.bits / g.bits + hw.bits / g.bits ∧ g.bits ≤ w.bits := by
              cases w <;> cases hw <;> simp [Width.half?] at hhf <;> cases g <;> simp [Width.bits] at hle1 ⊢
            refine ⟨hwHalf.2, by simp [hlen1, hlen2, hwHalf.1], fun hf => ?_⟩
            have hloOrHi : lo.floatWidth? ≠ none ∨ hi.floatWidth? ≠ none := by
              unfold Val.floatWidth? at hf
              cases hlo : lo.floatWidth? <;> cases hhi : hi.floatWidth? <;> simp_all
            rcases hloOrHi with hlo | hhi
            · obtain ⟨i, hiLt, v', hget, hne⟩ := hni1 hlo
              exact ⟨i, by simp; omega, v', by rw [List.getElem?_append_left hiLt]; exact hget, hne⟩
            · obtain ⟨i, hiLt, v', hget, hne⟩ := hni2 hhi
              refine ⟨ls1.length + i, by simp; omega, v', ?_, hne⟩
              rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hget

private theorem laneBin_add_int_none {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] (w : Width) (u : Val 𝕜) (z : ℤ) :
    laneBin .add w u (.int z) = none := by
  unfold laneBin
  simp only [bind, Option.bind]
  cases hg : laneWidth? u (.int z) with | none => rfl | some g =>
  dsimp only
  cases hl : u.lanes g w with | none => rfl | some ls =>
  dsimp only
  cases hm : (Val.int (𝕜 := 𝕜) z).lanes g w with | none => rfl | some ms =>
  dsimp only
  have huFloat : u.floatWidth? ≠ none := by
    unfold laneWidth? at hg
    cases huf : u.floatWidth? with
    | none => simp [huf, Val.floatWidth?] at hg
    | some _ => simp
  have ⟨_, hlenL, hni⟩ := lanes_nonInt_info g u w ls hl
  have ⟨hlenM, hallM⟩ := lanes_int_info g w z ms hm
  obtain ⟨i, hiLt, v', hv'get, hv'ne⟩ := hni huFloat
  have hiM : i < ms.length := by omega
  have hv'eq : ls[i] = v' := Option.some.inj (by rw [← List.getElem?_eq_getElem hiLt, hv'get])
  have hzipMem : (v', ms[i]) ∈ ls.zip ms := by
    rw [← hv'eq]
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  obtain ⟨y, hyEq⟩ := hallM ms[i] (List.getElem_mem hiM)
  have hllNone : laneLogic .add g v' ms[i] = none := by
    rw [hyEq]
    cases v' with
    | int a => exact absurd rfl (hv'ne a)
    | num f x => simp [laneLogic, floatMask]
    | pair a b => rfl
  rw [mapM_option_none_of_mem _ (ls.zip ms) ⟨(v', ms[i]), hzipMem, hllNone⟩]

private theorem scratch_ibin_add_w32_nonInt {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] (v : Val 𝕜) :
    let r := Scratch.run (.ibin .add { basic := .s, width := .w32 } ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits .w32) 0 [v, .int 127]
    r = none ∨ ∃ zSum : ℤ, 0 ≤ zSum ∧ zSum < 4294967296 ∧ r = some (.int zSum) := by
  dsimp only
  have hev1 : (Scratch.thread [v, .int 127]).eval (Scratch.r 1 : Operand (.bits .w32)) = v := rfl
  have hev2 : (Scratch.thread [v, .int 127]).eval (Scratch.r 2 : Operand (.bits .w32)) = .int 127 := rfl
  have hex : exec (Scratch.launch (𝕜 := 𝕜)) 0
      (.ibin .add { basic := .s, width := .w32 } ⟨0⟩ (Scratch.r 1) (Scratch.r 2))
      (Scratch.thread [v, .int 127]) Scratch.shared =
      match v.bits? .w32 with
      | none => .wrong "integer operand holds a float without exact bits"
      | some p => .next ((Scratch.thread [v, .int 127]).setInt (⟨0⟩ : Reg (.bits .w32))
          (toSigned .w32 p + toSigned .w32 127)).next Scratch.shared := by
    dsimp only [exec]
    simp only [hev1, hev2, laneBin_add_int_none, withSome, withIntOr]
    cases v with
    | int p =>
      dsimp only
      have h127 : (Val.int (𝕜 := 𝕜) 127).bits? .w32 = some 127 := rfl
      have hp : (Val.int (𝕜 := 𝕜) p).bits? .w32 = some p := rfl
      rw [hp, h127]; simp [IBin.eval, ITy.read, Width.bits]
    | num f x =>
      dsimp only; simp only [reduceCtorEq, ↓reduceIte]
      cases hb : (Val.num f x).bits? .w32 with
      | none => rfl
      | some p =>
        have h127 : (Val.int (𝕜 := 𝕜) 127).bits? .w32 = some 127 := rfl
        rw [h127]; simp [IBin.eval, ITy.read, Width.bits]
    | pair lo hi =>
      dsimp only; simp only [reduceCtorEq, ↓reduceIte]
      cases hb : (Val.pair lo hi).bits? .w32 with
      | none => rfl
      | some p =>
        have h127 : (Val.int (𝕜 := 𝕜) 127).bits? .w32 = some 127 := rfl
        rw [h127]; simp [IBin.eval, ITy.read, Width.bits]
  unfold Scratch.run
  rw [hex]
  cases hb : v.bits? .w32 with
  | none => left; rfl
  | some p =>
    right
    refine ⟨(toSigned .w32 p + toSigned .w32 127) % 2 ^ 32,
      Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), ?_⟩
    simp [Thread.setInt, Thread.set, Thread.next, RegFile.get, RegFile.set, upd, Width.bits]

theorem dgSumTerm_evalVal_cases {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal} {paramOff : Nat} :
    (∀ t : Nat, (dgSumTerm paramOff).evalVal (cutThreadEnv cuts L cid t) M₀ = none) ∨
    ∃ zSum : ℤ, 0 ≤ zSum ∧ zSum < 4294967296 ∧
      evalInt (cutThreadEnv cuts L cid 0) M₀ (dgSumTerm paramOff) = some zSum := by
  cases hl : MemRead.load L.param paramOff .w32 with
  | none =>
    left; intro t
    simp [dgSumTerm, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, hl]
  | some v =>
    cases v with
    | int p =>
      right
      refine ⟨(toSigned .w32 p + toSigned .w32 127) % 2 ^ 32,
        Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), ?_⟩
      simp [evalInt, dgSumTerm, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, hl,
        Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits]
    | num f x =>
      have hsc := scratch_ibin_add_w32_nonInt (Val.num f x)
      have hevT : ∀ t : Nat, (dgSumTerm paramOff).evalVal (cutThreadEnv cuts L cid t) M₀ =
          Scratch.run (.ibin .add { basic := .s, width := .w32 } ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits .w32) 0 [.num f x, .int 127] := by
        intro t
        simp only [dgSumTerm, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, hl,
          Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.instr]
      rcases hsc with hnone | ⟨zSum, hlo, hhi, hsome⟩
      · left; intro t; rw [hevT t, hnone]
      · right; exact ⟨zSum, hlo, hhi, by simp [evalInt, hevT 0, hsome]⟩
    | pair lo hi =>
      have hsc := scratch_ibin_add_w32_nonInt (Val.pair lo hi)
      have hevT : ∀ t : Nat, (dgSumTerm paramOff).evalVal (cutThreadEnv cuts L cid t) M₀ =
          Scratch.run (.ibin .add { basic := .s, width := .w32 } ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits .w32) 0 [.pair lo hi, .int 127] := by
        intro t
        simp only [dgSumTerm, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, hl,
          Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.instr]
      rcases hsc with hnone | ⟨zSum, hlo, hhi, hsome⟩
      · left; intro t; rw [hevT t, hnone]
      · right; exact ⟨zSum, hlo, hhi, by simp [evalInt, hevT 0, hsome]⟩

theorem dgPersistent_eval_of_zSum {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {paramOff numSMs : Nat} {zSum : ℤ}
    (hSM : 1 ≤ numSMs ∧ numSMs ≤ 1024)
    (hcx : cid.x < 2 ^ 31)
    (hzSumR : 0 ≤ zSum ∧ zSum < 4294967296)
    (hSumEv : evalInt (cutThreadEnv cuts L cid 0) M₀ (dgSumTerm paramOff) = some zSum) :
    let env0 := cutThreadEnv cuts L cid 0
    ∃ (bAct : ℤ) (N : Nat),
      (bAct = 0 ∨ bAct = 1) ∧
      1 ≤ N ∧ (N : ℤ) ≤ 1073741792 / (numSMs : ℤ) + 1 ∧
      evalInt env0 M₀ (dgActTerm paramOff) = some bAct ∧
      evalInt env0 M₀ (dgNTerm paramOff numSMs) = some (N : ℤ) ∧
      evalInt env0 M₀ (dgNAltTerm paramOff numSMs) = some (N : ℤ) := by
  set env0 := cutThreadEnv cuts L cid 0
  set zLim : ℤ := (zSum / 128) * 32
  have hzLimR : 0 ≤ zLim ∧ zLim ≤ 1073741792 := by omega
  have hShr7Ev : evalInt env0 M₀ (.app2 (.shr { basic := .u, width := .w32 }) (dgSumTerm paramOff) (.const 7)) =
      some (zSum / 128) := by
    have hmod : (zSum / 128) % 4294967296 = zSum / 128 := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure hSumEv (evalInt_const 7) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
        reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      have hmin : min (7 : ℤ).toNat 32 = 7 := by decide
      rw [hmin]; norm_num only; exact hmod)
  have hLimEv : evalInt env0 M₀ (dgLimTerm paramOff) = some zLim := by
    have hmod : ((zSum / 128) * 32) % 4294967296 = zLim := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure hShr7Ev (evalInt_const 5) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      have hmin : min (5 : ℤ).toNat 32 = 5 := by decide
      rw [hmin]; norm_num only; exact hmod)
  have hShr2Ev : evalInt env0 M₀ (.app2 (.shr { basic := .u, width := .w32 }) (dgSumTerm paramOff) (.const 2)) =
      some (zSum / 4) := by
    have hmod : (zSum / 4) % 4294967296 = zSum / 4 := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure hSumEv (evalInt_const 2) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
        reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      have hmin : min (2 : ℤ).toNat 32 = 2 := by decide
      rw [hmin]; norm_num only; exact hmod)
  have hLimAltEv : evalInt env0 M₀ (dgLimAltTerm paramOff) = some zLim := by
    have hbit := shr2_and_mask_eq_shr7_shl5 hzSumR.1 hzSumR.2
    have hmod1 : (zSum / 4) % 2 ^ 32 = zSum / 4 := Int.emod_eq_of_lt (by omega) (by omega)
    have hmod2 : (1073741792 : ℤ) % 2 ^ 32 = 1073741792 := rfl
    have hzLimNat : ((zLim.toNat : ℤ) % 2 ^ 32) = zLim := by
      have : (zLim.toNat : ℤ) = zLim := Int.toNat_of_nonneg hzLimR.1
      rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure hShr2Ev (evalInt_const 1073741792) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        reduceCtorEq, bitsOf, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [hmod1, hmod2]
      have hmNat : (1073741792 : ℤ).toNat = 1073741792 := rfl
      rw [hmNat, hbit]; exact hzLimNat)
  have hcxEv : evalInt env0 M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [env0, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv]
  set bGe : ℤ := if (cid.x : ℤ) ≥ zLim then 1 else 0
  have hGeEv : evalInt env0 M₀ (.app2 (.setp .ge { basic := .u, width := .w32 }) (.var (.sreg .ctaidX)) (dgLimTerm paramOff)) = some bGe :=
    evalInt_app2_pure hcxEv hLimEv (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, bGe])
  set bAct : ℤ := 1 - bGe
  have hActEv : evalInt env0 M₀ (dgActTerm paramOff) = some bAct :=
    evalInt_app1_pure hGeEv (by simp [Fn1.eval, bAct]) rfl
  -- Evaluate `dgCtaTerm numSMs` = `numSMs + cid.x`
  have hCtaAddEv : evalInt env0 M₀ (.app2 (.ibin .add { basic := .s, width := .w32 }) (.const (Int.ofNat numSMs)) (.var (.sreg .ctaidX))) =
      some ((numSMs : ℤ) + (cid.x : ℤ)) := by
    have hts1 : toSigned .w32 (numSMs : ℤ) = (numSMs : ℤ) := toSigned_w32_of_range (by omega) (by omega)
    have hts2 : toSigned .w32 (cid.x : ℤ) = (cid.x : ℤ) := toSigned_w32_of_range (by omega) (by omega)
    have hmod : ((numSMs : ℤ) + (cid.x : ℤ)) % 2 ^ 32 = (numSMs : ℤ) + (cid.x : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure (evalInt_const (Int.ofNat numSMs)) hcxEv (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      simpa [hts1, hts2] using hmod)
  have hCtaEv : evalInt env0 M₀ (dgCtaTerm numSMs) = some ((numSMs : ℤ) + (cid.x : ℤ)) := by
    have hmod1 : ((numSMs : ℤ) + (cid.x : ℤ)) % 2 ^ 32 = (numSMs : ℤ) + (cid.x : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have hmod2 : ((numSMs : ℤ) + (cid.x : ℤ)) % 2 ^ 64 = (numSMs : ℤ) + (cid.x : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app1_pure hCtaAddEv (by
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, false_and, Option.some.injEq]
      rw [hmod1, hmod2]; exact hmod2) rfl
  -- Evaluate `dgNTermOf numSMs limT` whenever `evalInt env0 M₀ limT = some zLim`
  set num : ℤ := zLim - ((numSMs : ℤ) + (cid.x : ℤ)) + ((numSMs - 1 : Nat) : ℤ)
  set qVal : ℤ := max 0 (Int.tdiv num (numSMs : ℤ))
  have hqValR : 0 ≤ qVal ∧ qVal ≤ 1073741792 / (numSMs : ℤ) := by
    have hposDiv : 0 ≤ 1073741792 / (numSMs : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    constructor
    · exact le_max_left _ _
    · apply max_le hposDiv
      by_cases hnum : 0 ≤ num
      · rw [Int.tdiv_eq_ediv_of_nonneg hnum]
        have hle : num ≤ 1073741792 := by omega
        exact Int.ediv_le_ediv (by omega) hle
      · have hle0 : Int.tdiv num (numSMs : ℤ) ≤ 0 := tdiv_nonpos_of_nonpos_pos (by omega) (by omega)
        omega
  have hNOf : ∀ limT : SymTerm, evalInt env0 M₀ limT = some zLim →
      evalInt env0 M₀ (dgNTermOf numSMs limT) = some (qVal + 1) := by
    intro limT hLEv
    have hCvtL : evalInt env0 M₀ (.app1 (.cvt false .w32 false .w64 .w64) limT) = some zLim := by
      have hm1 : zLim % 2 ^ 32 = zLim := Int.emod_eq_of_lt (by omega) (by omega)
      have hm2 : zLim % 2 ^ 64 = zLim := Int.emod_eq_of_lt (by omega) (by omega)
      exact evalInt_app1_pure hLEv (by
        simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, false_and, Option.some.injEq]
        rw [hm1, hm2]; exact hm2) rfl
    have hSubEv : evalInt env0 M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 }) (.app1 (.cvt false .w32 false .w64 .w64) limT) (dgCtaTerm numSMs)) =
        some ((zLim - ((numSMs : ℤ) + (cid.x : ℤ))) % 2 ^ 64) := by
      have htsL : toSigned .w64 zLim = zLim := toSigned_w64_of_range (by omega) (by omega)
      have htsC : toSigned .w64 ((numSMs : ℤ) + (cid.x : ℤ)) = (numSMs : ℤ) + (cid.x : ℤ) := toSigned_w64_of_range (by omega) (by omega)
      exact evalInt_app2_pure hCvtL hCtaEv (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, htsL, htsC])
    have htsSub : toSigned .w64 ((zLim - ((numSMs : ℤ) + (cid.x : ℤ))) % 2 ^ 64) = zLim - ((numSMs : ℤ) + (cid.x : ℤ)) :=
      toSigned_w64_mod (by omega) (by omega)
    have htsSm1 : toSigned .w64 ((numSMs - 1 : Nat) : ℤ) = ((numSMs - 1 : Nat) : ℤ) := toSigned_w64_of_range (by omega) (by omega)
    have hAddEv : evalInt env0 M₀ (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .sub { basic := .s, width := .w64 }) (.app1 (.cvt false .w32 false .w64 .w64) limT) (dgCtaTerm numSMs))
        (.const (Int.ofNat (numSMs - 1)))) = some (num % 2 ^ 64) :=
      evalInt_app2_pure hSubEv (evalInt_const _) (by
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
          Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
        rw [htsSub, show Int.ofNat (numSMs - 1) = ((numSMs - 1 : Nat) : ℤ) from rfl, htsSm1])
    have htsNum : toSigned .w64 (num % 2 ^ 64) = num := toSigned_w64_mod (by omega) (by omega)
    have htsSM : toSigned .w64 (numSMs : ℤ) = (numSMs : ℤ) := toSigned_w64_of_range (by omega) (by omega)
    have hDivEv : evalInt env0 M₀ (.app2 (.ibin .div { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .sub { basic := .s, width := .w64 }) (.app1 (.cvt false .w32 false .w64 .w64) limT) (dgCtaTerm numSMs))
          (.const (Int.ofNat (numSMs - 1))))
        (.const (Int.ofNat numSMs))) = some (Int.tdiv num (numSMs : ℤ) % 2 ^ 64) :=
      evalInt_app2_pure hAddEv (evalInt_const _) (by
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Width.bits]
        have hsmEq : Int.ofNat numSMs = (numSMs : ℤ) := rfl
        rw [htsNum, hsmEq, htsSM, if_neg (by omega)]
        rfl)
    have htdivRange : -4294967296 ≤ Int.tdiv num (numSMs : ℤ) ∧ Int.tdiv num (numSMs : ℤ) ≤ 4294967296 := by
      have hnumLo : -4294967296 ≤ num := by omega
      have hnumHi : num ≤ 4294967296 := by omega
      have hsmGe1 : (1 : ℤ) ≤ (numSMs : ℤ) := by omega
      constructor
      · by_cases hnn : 0 ≤ num
        · have := Int.tdiv_nonneg hnn (by omega : (0 : ℤ) ≤ numSMs); omega
        · have hneg : Int.tdiv (-num) (numSMs : ℤ) ≤ -num := by
            rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
            exact Int.ediv_le_self (numSMs : ℤ) (by omega : 0 ≤ -num)
          rw [Int.neg_tdiv] at hneg; omega
      · by_cases hnn : 0 ≤ num
        · rw [Int.tdiv_eq_ediv_of_nonneg hnn]
          have : num / (numSMs : ℤ) ≤ num := Int.ediv_le_self (numSMs : ℤ) hnn
          omega
        · have := tdiv_nonpos_of_nonpos_pos (by omega : num ≤ 0) (by omega : (0 : ℤ) < numSMs); omega
    have htsDiv : toSigned .w64 (Int.tdiv num (numSMs : ℤ) % 2 ^ 64) = Int.tdiv num (numSMs : ℤ) :=
      toSigned_w64_mod (by omega) (by omega)
    have hts0 : toSigned .w64 0 = 0 := toSigned_w64_of_range (by omega) (by omega)
    have hqBound : qVal ≤ 1073741792 :=
      le_trans hqValR.2 (Int.ediv_le_self (numSMs : ℤ) (by norm_num : (0 : ℤ) ≤ 1073741792))
    have hqMod : qVal % 2 ^ 64 = qVal := Int.emod_eq_of_lt (by omega) (by omega)
    have hMaxEv : evalInt env0 M₀ (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
        (.app2 (.ibin .div { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .sub { basic := .s, width := .w64 }) (.app1 (.cvt false .w32 false .w64 .w64) limT) (dgCtaTerm numSMs))
            (.const (Int.ofNat (numSMs - 1))))
          (.const (Int.ofNat numSMs)))) = some qVal :=
      evalInt_app2_pure (evalInt_const 0) hDivEv (by
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
          Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
        rw [hts0, htsDiv]; exact hqMod)
    have htsQ : toSigned .w64 qVal = qVal := toSigned_w64_of_range (by omega) (by omega)
    have hts1 : toSigned .w64 1 = 1 := toSigned_w64_of_range (by omega) (by omega)
    have hq1Mod : (qVal + 1) % 2 ^ 64 = qVal + 1 := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure hMaxEv (evalInt_const 1) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [htsQ, hts1]; exact hq1Mod)
  refine ⟨bAct, (qVal + 1).toNat, ?_, by omega, by omega, hActEv, ?_, ?_⟩
  · dsimp only [bAct, bGe]; split_ifs <;> [left; right] <;> omega
  · have hqZ : ((qVal + 1).toNat : ℤ) = qVal + 1 := Int.toNat_of_nonneg (by omega)
    rw [hqZ]; exact hNOf _ hLimEv
  · have hqZ : ((qVal + 1).toNat : ℤ) = qVal + 1 := Int.toNat_of_nonneg (by omega)
    rw [hqZ]; exact hNOf _ hLimAltEv

theorem dgActTerm_none_of_sum_none {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal} {paramOff t : Nat}
    (hsum : (dgSumTerm paramOff).evalVal (cutThreadEnv cuts L cid t) M₀ = none) :
    (dgActTerm paramOff).evalVal (cutThreadEnv cuts L cid t) M₀ = none := by
  simp [dgActTerm, dgLimTerm, SymTerm.evalVal, hsum]

theorem dgBaseAtoms_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {paramOff numSMs : Nat} {useAlt : Bool}
    {vAct vN : SymVal} {x zAct zN : ℤ} {q : Nat}
    (hActEv : evalInt env M₀ (dgActTerm paramOff) = some zAct)
    (hNEv : evalInt env M₀ (dgNTerm paramOff numSMs) = some zN)
    (hNAltEv : evalInt env M₀ (dgNAltTerm paramOff numSMs) = some zN)
    (hActM : vAct.Matches x q 0 0 zAct)
    (hNM : vN.Matches x q 0 0 zN) :
    AtomsSound env M₀ x q 0 0 (dgBaseAtoms paramOff numSMs useAlt vAct vN) := by
  intro p hp
  unfold dgBaseAtoms at hp
  cases useAlt with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨zAct, hActEv, hActM⟩
    · exact ⟨zN, hNEv, hNM⟩
  | true =>
    simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨zAct, hActEv, hActM⟩
    · exact ⟨zN, hNEv, hNM⟩
    · exact ⟨zN, hNAltEv, hNM⟩

/-- Master theorem for DeepGEMM persistent SM90 GEMM schedule with period `P = 1` (e.g. `sm90_fp8_gemm_1d1d`),
requiring zero `Pre` assumptions (only `L.nctaid.x < 2^31`, `MemIntFits L.param`, and `TmaBytesFit`). -/
theorem dgPersistent_p1_conditionsHold {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DlfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {paramOff numSMs : Nat} {useAlt : Bool}
    (hSM : 1 ≤ numSMs ∧ numSMs ≤ 1024)
    (hMaxN : 1073741792 / (numSMs : ℤ) + 1 ≤ 8134408)
    (hcx : cid.x < 2 ^ 31)
    (hfit : MemIntFits L.param)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    {asInact asN1 asGe2 : AffSpec}
    {stInact stN1 stGe2 : List SymTerm}
    {slInact slN1 slGe2 : List SymTerm}
    {unInact unN1 unGe2 : List GroupUnrollSpec}
    {fuel : Nat}
    (hAllInact : asInact.checkAll = true)
    (hMatInactNone : checkInactiveNoneMatchesAff S asInact (dgActTerm paramOff) tmapVals fuel = true)
    (hMatInact : checkDlfMatchesAffSpec S asInact { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 0)) .anyInt)
      stInact slInact unInact fuel = true)
    (hAllN1 : asN1.checkAll = true)
    (hMatN1 : checkDlfMatchesAffSpec S asN1 { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 1)))
      stN1 slN1 unN1 fuel = true)
    (hAllGe2 : asGe2.checkAll = true)
    (hMatGe2 : checkDlfMatchesAffSpec S asGe2 { xMax := 0, qMax := 8134407, nQ := 1, nC := 1, sumMax := 8134408 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 1, 0, 1⟩))
      stGe2 slGe2 unGe2 fuel = true) :
    let M := S.syncModel L cid M₀ cuts
    let P := S.syncPlan L cid M₀ cuts
    M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P := by
  rcases dgSumTerm_evalVal_cases (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) (paramOff := paramOff) with hNone | ⟨zSum, hzSumLo, hzSumHi, hSumEv⟩
  · exact DlfSummary.conditionsHold_of_inactiveNone hAllInact hMatInactNone htmaps
      (fun t => dgActTerm_none_of_sum_none (hNone t))
  · obtain ⟨bAct, N, hbBit, hN1, hNHi, hActEv, hNEv, hNAltEv⟩ :=
      dgPersistent_eval_of_zSum (cuts := cuts) (M₀ := M₀) hSM hcx ⟨hzSumLo, hzSumHi⟩ hSumEv
    rcases hbBit with rfl | rfl
    · exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllInact hMatInact
        (by simp [AffDom.Holds]) htmaps
        (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const]) trivial)
    · by_cases hEq1 : N = 1
      · exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllN1 hMatN1
          (by simp [AffDom.Holds]) htmaps
          (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
            (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq1]))
      · exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := N - 1) hAllGe2 hMatGe2
          (by simp [AffDom.Holds]; omega) htmaps
          (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
            (by simp [SymVal.Matches, Aff3.eval]; omega))

/-- Master theorem for DeepGEMM persistent SM90 GEMM schedule with period `P = 3` (e.g. `sm90_bf16_gemm`,
`sm90_fp8_gemm_1d2d`), covering `tAct = none/0`, `N ∈ {1, 2, 3}`, and `N = (1 + r) + 3 * q` (`q ≥ 1`). -/
theorem dgPersistent_p3_conditionsHold {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DlfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {paramOff numSMs : Nat} {useAlt : Bool}
    (hSM : 1 ≤ numSMs ∧ numSMs ≤ 1024)
    (hMaxN : 1073741792 / (numSMs : ℤ) + 1 ≤ 8134408)
    (hcx : cid.x < 2 ^ 31)
    (hfit : MemIntFits L.param)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    {asInact asN1 asN2 asN3 asM1 asM2 asM0 : AffSpec}
    {stInact stN1 stN2 stN3 stM1 stM2 stM0 : List SymTerm}
    {slInact slN1 slN2 slN3 slM1 slM2 slM0 : List SymTerm}
    {unInact unN1 unN2 unN3 unM1 unM2 unM0 : List GroupUnrollSpec}
    {fuel : Nat}
    (hAllInact : asInact.checkAll = true)
    (hMatInactNone : checkInactiveNoneMatchesAff S asInact (dgActTerm paramOff) tmapVals fuel = true)
    (hMatInact : checkDlfMatchesAffSpec S asInact { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 0)) .anyInt)
      stInact slInact unInact fuel = true)
    (hAllN1 : asN1.checkAll = true)
    (hMatN1 : checkDlfMatchesAffSpec S asN1 { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 1)))
      stN1 slN1 unN1 fuel = true)
    (hAllN2 : asN2.checkAll = true)
    (hMatN2 : checkDlfMatchesAffSpec S asN2 { xMax := 0, qMax := 1, nQ := 0, nC := 2, sumMax := 2 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 2)))
      stN2 slN2 unN2 fuel = true)
    (hAllN3 : asN3.checkAll = true)
    (hMatN3 : checkDlfMatchesAffSpec S asN3 { xMax := 0, qMax := 1, nQ := 0, nC := 3, sumMax := 3 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 3)))
      stN3 slN3 unN3 fuel = true)
    (hAllM1 : asM1.checkAll = true)
    (hMatM1 : checkDlfMatchesAffSpec S asM1 { xMax := 0, qMax := 2711469, nQ := 3, nC := 1, sumMax := 8134408 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 3, 0, 1⟩))
      stM1 slM1 unM1 fuel = true)
    (hAllM2 : asM2.checkAll = true)
    (hMatM2 : checkDlfMatchesAffSpec S asM2 { xMax := 0, qMax := 2711469, nQ := 3, nC := 2, sumMax := 8134409 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 3, 0, 2⟩))
      stM2 slM2 unM2 fuel = true)
    (hAllM0 : asM0.checkAll = true)
    (hMatM0 : checkDlfMatchesAffSpec S asM0 { xMax := 0, qMax := 2711469, nQ := 3, nC := 3, sumMax := 8134410 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 3, 0, 3⟩))
      stM0 slM0 unM0 fuel = true) :
    let M := S.syncModel L cid M₀ cuts
    let P := S.syncPlan L cid M₀ cuts
    M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P := by
  rcases dgSumTerm_evalVal_cases (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) (paramOff := paramOff) with hNone | ⟨zSum, hzSumLo, hzSumHi, hSumEv⟩
  · exact DlfSummary.conditionsHold_of_inactiveNone hAllInact hMatInactNone htmaps
      (fun t => dgActTerm_none_of_sum_none (hNone t))
  · obtain ⟨bAct, N, hbBit, hN1, hNHi, hActEv, hNEv, hNAltEv⟩ :=
      dgPersistent_eval_of_zSum (cuts := cuts) (M₀ := M₀) hSM hcx ⟨hzSumLo, hzSumHi⟩ hSumEv
    rcases hbBit with rfl | rfl
    · exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllInact hMatInact
        (by simp [AffDom.Holds]) htmaps
        (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const]) trivial)
    · by_cases hEq1 : N = 1
      · exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllN1 hMatN1
          (by simp [AffDom.Holds]) htmaps
          (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
            (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq1]))
      · by_cases hEq2 : N = 2
        · exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllN2 hMatN2
            (by simp [AffDom.Holds]) htmaps
            (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
              (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq2]))
        · by_cases hEq3 : N = 3
          · exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllN3 hMatN3
              (by simp [AffDom.Holds]) htmaps
              (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq3]))
          · by_cases hMod1 : N % 3 = 1
            · exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := (N - 1) / 3) hAllM1 hMatM1
                (by simp [AffDom.Holds]; omega) htmaps
                (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                  (by simp [SymVal.Matches, Aff3.eval]; omega))
            · by_cases hMod2 : N % 3 = 2
              · exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := (N - 2) / 3) hAllM2 hMatM2
                  (by simp [AffDom.Holds]; omega) htmaps
                  (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                    (by simp [SymVal.Matches, Aff3.eval]; omega))
              · exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := (N - 3) / 3) hAllM0 hMatM0
                  (by simp [AffDom.Holds]; omega) htmaps
                  (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                    (by simp [SymVal.Matches, Aff3.eval]; omega))

/-- General periodic case-split bundle for DeepGEMM persistent schedules of any period `P ≥ 1`
and minimum head-peel threshold `minHead ≥ 1`.
Covers `bAct = 0` (`inact`), exact small trip counts `N = 1 .. P + minHead - 1`, and periodic families
`N = P * q + (r + minHead)` (`1 ≤ q ≤ qMax`, `r : Fin P`). -/
theorem periodic_conditionsHold {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DlfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {P minHead maxN qMax : Nat} {bAct : ℤ} {N : Nat}
    {mkBase : SymVal → SymVal → List (SymTerm × SymVal)} {fuel : Nat}
    (hP : 1 ≤ P)
    (hHead : 1 ≤ minHead)
    (hQMax : maxN ≤ P * qMax + (P + minHead - 1))
    (hbBit : bAct = 0 ∨ bAct = 1)
    (hN : 1 ≤ N ∧ N ≤ maxN)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hBase : ∀ (vAct vN : SymVal) (q : Nat),
      vAct.Matches 0 q 0 0 bAct → vN.Matches 0 q 0 0 (N : ℤ) →
      AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 (mkBase vAct vN))
    {asInact : AffSpec} {stInact slInact : List SymTerm} {unInact : List GroupUnrollSpec}
    (hAllInact : asInact.checkAll = true)
    (hMatInact : checkDlfMatchesAffSpec S asInact { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (mkBase (.aff (Aff3.const 0)) .anyInt) stInact slInact unInact fuel = true)
    (asSmall : Fin (P + minHead - 1) → AffSpec) (stSmall slSmall : Fin (P + minHead - 1) → List SymTerm)
    (unSmall : Fin (P + minHead - 1) → List GroupUnrollSpec)
    (hAllSmall : ∀ r : Fin (P + minHead - 1), (asSmall r).checkAll = true)
    (hMatSmall : ∀ r : Fin (P + minHead - 1),
      checkDlfMatchesAffSpec S (asSmall r) { xMax := 0, qMax := 1, nQ := 0, nC := ((r.1 + 1 : Nat) : ℤ), sumMax := ((r.1 + 1 : Nat) : ℤ) } tmapVals
        (mkBase (.aff (Aff3.const 1)) (.aff (Aff3.const ((r.1 + 1 : Nat) : ℤ))))
        (stSmall r) (slSmall r) (unSmall r) fuel = true)
    (asMod : Fin P → AffSpec) (stMod slMod : Fin P → List SymTerm) (unMod : Fin P → List GroupUnrollSpec)
    (hAllMod : ∀ r : Fin P, (asMod r).checkAll = true)
    (hMatMod : ∀ r : Fin P,
      checkDlfMatchesAffSpec S (asMod r)
        { xMax := 0, qMax := (qMax : ℤ), nQ := (P : ℤ), nC := ((r.1 + minHead : Nat) : ℤ),
          sumMax := (P : ℤ) * (qMax : ℤ) + ((r.1 + minHead : Nat) : ℤ) } tmapVals
        (mkBase (.aff (Aff3.const 1)) (.aff ⟨0, (P : ℤ), 0, ((r.1 + minHead : Nat) : ℤ)⟩))
        (stMod r) (slMod r) (unMod r) fuel = true) :
    let M := S.syncModel L cid M₀ cuts
    let Pl := S.syncPlan L cid M₀ cuts
    M.Exact Pl ∧ M.Enough Pl ∧ M.NoEarlyArrival Pl ∧ M.NoLapping Pl ∧ M.NoCircularWait Pl ∧ M.WellNumbered Pl := by
  rcases hbBit with rfl | rfl
  · exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) hAllInact hMatInact
      (by simp [AffDom.Holds]) htmaps
      (hBase _ _ 1 (by simp [SymVal.Matches, Aff3.eval, Aff3.const]) trivial)
  · by_cases hLeP : N ≤ P + minHead - 1
    · let r : Fin (P + minHead - 1) := ⟨N - 1, by omega⟩
      exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := 1) (hAllSmall r) (hMatSmall r)
        (by simp [AffDom.Holds]; omega) htmaps
        (hBase _ _ 1 (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
          (by simp [SymVal.Matches, Aff3.eval, Aff3.const, r]; omega))
    · have hDiv := Nat.div_add_mod (N - minHead) P
      let q : Nat := (N - minHead) / P
      let r : Fin P := ⟨(N - minHead) % P, Nat.mod_lt _ (by omega)⟩
      have hqGe1 : 1 ≤ q := by
        dsimp only [q]
        exact Nat.div_pos (by omega) (by omega)
      have hqLe : q ≤ qMax := by
        dsimp only [q]
        exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
      have hNEq : (N : ℤ) = (P : ℤ) * (q : ℤ) + ((r.1 + minHead : Nat) : ℤ) := by
        dsimp only [q, r]; omega
      have hMulLe : (P : ℤ) * (q : ℤ) ≤ (P : ℤ) * (qMax : ℤ) :=
        Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hqLe) (Int.natCast_nonneg P)
      exact DlfSummary.conditionsHold_of_pipeBridge (x := 0) (q := q) (hAllMod r) (hMatMod r)
        (by simp [AffDom.Holds]; omega) htmaps
        (hBase _ _ q (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
          (by simp [SymVal.Matches, Aff3.eval]; omega))

/-- Master theorem for DeepGEMM persistent SM90 GEMM schedules of arbitrary period `P ≥ 1`
(e.g. `P = 3` for 6-stage `sm90_bf16_gemm`, `P = 5` for 5-stage `sm90_bf16_gemm`). -/
theorem dgPersistent_periodic_conditionsHold {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DlfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {paramOff numSMs P qMax : Nat} {useAlt : Bool} {fuel : Nat}
    (hP : 1 ≤ P)
    (hSM : 1 ≤ numSMs ∧ numSMs ≤ 1024)
    (hQMax : 1073741792 / (numSMs : ℤ) + 1 ≤ (P : ℤ) * (qMax : ℤ) + (P : ℤ))
    (hcx : cid.x < 2 ^ 31)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    {asInact : AffSpec} {stInact slInact : List SymTerm} {unInact : List GroupUnrollSpec}
    (hAllInact : asInact.checkAll = true)
    (hMatInactNone : checkInactiveNoneMatchesAff S asInact (dgActTerm paramOff) tmapVals fuel = true)
    (hMatInact : checkDlfMatchesAffSpec S asInact { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 0)) .anyInt) stInact slInact unInact fuel = true)
    (asSmall : Fin P → AffSpec) (stSmall slSmall : Fin P → List SymTerm) (unSmall : Fin P → List GroupUnrollSpec)
    (hAllSmall : ∀ r : Fin P, (asSmall r).checkAll = true)
    (hMatSmall : ∀ r : Fin P,
      checkDlfMatchesAffSpec S (asSmall r) { xMax := 0, qMax := 1, nQ := 0, nC := ((r.1 + 1 : Nat) : ℤ), sumMax := ((r.1 + 1 : Nat) : ℤ) } tmapVals
        (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const ((r.1 + 1 : Nat) : ℤ))))
        (stSmall r) (slSmall r) (unSmall r) fuel = true)
    (asMod : Fin P → AffSpec) (stMod slMod : Fin P → List SymTerm) (unMod : Fin P → List GroupUnrollSpec)
    (hAllMod : ∀ r : Fin P, (asMod r).checkAll = true)
    (hMatMod : ∀ r : Fin P,
      checkDlfMatchesAffSpec S (asMod r)
        { xMax := 0, qMax := (qMax : ℤ), nQ := (P : ℤ), nC := ((r.1 + 1 : Nat) : ℤ),
          sumMax := (P : ℤ) * (qMax : ℤ) + ((r.1 + 1 : Nat) : ℤ) } tmapVals
        (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, (P : ℤ), 0, ((r.1 + 1 : Nat) : ℤ)⟩))
        (stMod r) (slMod r) (unMod r) fuel = true) :
    let M := S.syncModel L cid M₀ cuts
    let Pl := S.syncPlan L cid M₀ cuts
    M.Exact Pl ∧ M.Enough Pl ∧ M.NoEarlyArrival Pl ∧ M.NoLapping Pl ∧ M.NoCircularWait Pl ∧ M.WellNumbered Pl := by
  rcases dgSumTerm_evalVal_cases (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) (paramOff := paramOff) with
      hNone | ⟨zSum, hzSumLo, hzSumHi, hSumEv⟩
  · exact DlfSummary.conditionsHold_of_inactiveNone hAllInact hMatInactNone htmaps
      (fun t => dgActTerm_none_of_sum_none (hNone t))
  · obtain ⟨bAct, N, hbBit, hN1, hNHi, hActEv, hNEv, hNAltEv⟩ :=
      dgPersistent_eval_of_zSum (cuts := cuts) (M₀ := M₀) hSM hcx ⟨hzSumLo, hzSumHi⟩ hSumEv
    exact periodic_conditionsHold (P := P) (minHead := 1) (maxN := P * qMax + P) (qMax := qMax)
      hP (le_refl _) (by omega) hbBit ⟨hN1, by omega⟩ htmaps
      (fun vAct vN q hA hNv => dgBaseAtoms_sound hActEv hNEv hNAltEv hA hNv)
      hAllInact hMatInact asSmall stSmall slSmall unSmall hAllSmall hMatSmall
      asMod stMod slMod unMod hAllMod hMatMod

/-- SM100 DeepGEMM persistent schedule terms (`sm100_fp8_fp4_gemm_1d1d_impl` with 148-SM magic division). -/
def dgSm100LimTerm (paramOff shlAmt : Nat) : SymTerm :=
  .app2 (.shl { basic := .b, width := .w32 })
    (.app2 (.shr { basic := .u, width := .w32 }) (dgSumTerm paramOff) (.const 7))
    (.const (Int.ofNat shlAmt))

def dgSm100ActTerm (paramOff shlAmt : Nat) : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge { basic := .u, width := .w32 }) (.var (.sreg .ctaidX)) (dgSm100LimTerm paramOff shlAmt))

def dgSm100QuotTerm (paramOff shlAmt : Nat) : SymTerm :=
  .app2 (.shr { basic := .u, width := .w32 })
    (.app2 (.ibin .mulHi { basic := .u, width := .w32 })
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 })
          (dgSm100LimTerm paramOff shlAmt)
          (.app1 (.iun .not { basic := .b, width := .w32 }) (.var (.sreg .ctaidX))))
        (.const 2))
      (.const 464320789))
    (.const 2)

def dgSm100NTerm (paramOff shlAmt : Nat) : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w64 })
    (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
      (.app1 (.cvt false .w32 false .w64 .w64) (dgSm100QuotTerm paramOff shlAmt)))
    (.const 1)

def dgSm100NAltTerm (paramOff shlAmt : Nat) : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w64 })
    (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
      (.app2 (.ibin .sub { basic := .s, width := .w64 }) (.const 1)
        (.app1 (.cvt true .w32 false .w64 .w64)
          (.app2 (.ibin .add { basic := .s, width := .w32 })
            (.app1 (.iun .neg { basic := .s, width := .w32 }) (dgSm100QuotTerm paramOff shlAmt))
            (.const 1)))))
    (.const 1)

def dgSm100BaseAtoms (paramOff shlAmt : Nat) (vAct vN : SymVal) : List (SymTerm × SymVal) :=
  [(dgSm100ActTerm paramOff shlAmt, vAct),
   (dgSm100NTerm paramOff shlAmt, vN),
   (dgSm100NAltTerm paramOff shlAmt, vN)]

theorem dgSm100ActTerm_none_of_sum_none {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal} {paramOff shlAmt t : Nat}
    (hsum : (dgSumTerm paramOff).evalVal (cutThreadEnv cuts L cid t) M₀ = none) :
    (dgSm100ActTerm paramOff shlAmt).evalVal (cutThreadEnv cuts L cid t) M₀ = none := by
  simp [dgSm100ActTerm, dgSm100LimTerm, SymTerm.evalVal, hsum]

theorem dgSm100Magic148_eval_of_zSum {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {paramOff shlAmt : Nat} {zSum : ℤ}
    (hShl : shlAmt ≤ 31)
    (hcx : cid.x < 2 ^ 31)
    (hzSumR : 0 ≤ zSum ∧ zSum < 4294967296)
    (hSumEv : evalInt (cutThreadEnv cuts L cid 0) M₀ (dgSumTerm paramOff) = some zSum) :
    let env0 := cutThreadEnv cuts L cid 0
    ∃ (bAct : ℤ) (N : Nat),
      (bAct = 0 ∨ bAct = 1) ∧
      1 ≤ N ∧ N ≤ 29020050 ∧
      evalInt env0 M₀ (dgSm100ActTerm paramOff shlAmt) = some bAct ∧
      evalInt env0 M₀ (dgSm100NTerm paramOff shlAmt) = some (N : ℤ) ∧
      evalInt env0 M₀ (dgSm100NAltTerm paramOff shlAmt) = some (N : ℤ) := by
  set env0 := cutThreadEnv cuts L cid 0
  have hShr7Ev : evalInt env0 M₀ (.app2 (.shr { basic := .u, width := .w32 }) (dgSumTerm paramOff) (.const 7)) =
      some (zSum / 128) := by
    have hmod : (zSum / 128) % 4294967296 = zSum / 128 := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure hSumEv (evalInt_const 7) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
        reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      have hmin : min (7 : ℤ).toNat 32 = 7 := by decide
      rw [hmin]; norm_num only; exact hmod)
  set zLim : ℤ := ((zSum / 128) * 2 ^ shlAmt) % 2 ^ 32
  have hzLimR : 0 ≤ zLim ∧ zLim < 4294967296 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hLimEv : evalInt env0 M₀ (dgSm100LimTerm paramOff shlAmt) = some zLim := by
    exact evalInt_app2_pure hShr7Ev (evalInt_const (Int.ofNat shlAmt)) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      have hmin : min (Int.ofNat shlAmt).toNat 32 = shlAmt := by
        change min shlAmt 32 = shlAmt; omega
      rw [hmin])
  have hcxEv : evalInt env0 M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [env0, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv]
  set bGe : ℤ := if (cid.x : ℤ) ≥ zLim then 1 else 0
  have hGeEv : evalInt env0 M₀ (.app2 (.setp .ge { basic := .u, width := .w32 }) (.var (.sreg .ctaidX)) (dgSm100LimTerm paramOff shlAmt)) = some bGe :=
    evalInt_app2_pure hcxEv hLimEv (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, bGe])
  set bAct : ℤ := 1 - bGe
  have hActEv : evalInt env0 M₀ (dgSm100ActTerm paramOff shlAmt) = some bAct :=
    evalInt_app1_pure hGeEv (by simp [Fn1.eval, bAct]) rfl
  set zNot : ℤ := (-(cid.x : ℤ) - 1) % 2 ^ 32
  have hNotEv : evalInt env0 M₀ (.app1 (.iun .not { basic := .b, width := .w32 }) (.var (.sreg .ctaidX))) = some zNot :=
    evalInt_app1_pure hcxEv (by simp [Fn1.eval, Width.bits, zNot]) rfl
  set zDiff : ℤ := (toSigned .w32 zLim + toSigned .w32 zNot) % 2 ^ 32
  have hzDiffR : 0 ≤ zDiff ∧ zDiff < 4294967296 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hDiffEv : evalInt env0 M₀ (.app2 (.ibin .add { basic := .s, width := .w32 }) (dgSm100LimTerm paramOff shlAmt)
      (.app1 (.iun .not { basic := .b, width := .w32 }) (.var (.sreg .ctaidX)))) = some zDiff :=
    evalInt_app2_pure hLimEv hNotEv (by
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, zDiff])
  set zShr2 : ℤ := zDiff / 4
  have hzShr2R : 0 ≤ zShr2 ∧ zShr2 < 1073741824 := by omega
  have hShr2Ev : evalInt env0 M₀ (.app2 (.shr { basic := .u, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) (dgSm100LimTerm paramOff shlAmt)
        (.app1 (.iun .not { basic := .b, width := .w32 }) (.var (.sreg .ctaidX)))) (.const 2)) = some zShr2 := by
    have hmod : zShr2 % 2 ^ 32 = zShr2 := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure hDiffEv (evalInt_const 2) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
        reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      have hmin : min (2 : ℤ).toNat 32 = 2 := by decide
      rw [hmin]; simpa [zShr2] using hmod)
  set zHi : ℤ := zShr2 * 464320789 / 2 ^ 32
  have hzHiR : 0 ≤ zHi ∧ zHi ≤ 116080197 := by omega
  have hHiEv : evalInt env0 M₀ (.app2 (.ibin .mulHi { basic := .u, width := .w32 })
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) (dgSm100LimTerm paramOff shlAmt)
          (.app1 (.iun .not { basic := .b, width := .w32 }) (.var (.sreg .ctaidX)))) (.const 2))
      (.const 464320789)) = some zHi := by
    have hmod : zHi % 2 ^ 32 = zHi := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure hShr2Ev (evalInt_const 464320789) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      exact hmod)
  set zQ : ℤ := zHi / 4
  have hzQR : 0 ≤ zQ ∧ zQ ≤ 29020049 := by omega
  have hQEv : evalInt env0 M₀ (dgSm100QuotTerm paramOff shlAmt) = some zQ := by
    have hmod : zQ % 2 ^ 32 = zQ := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure hHiEv (evalInt_const 2) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
        reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      have hmin : min (2 : ℤ).toNat 32 = 2 := by decide
      rw [hmin]; simpa [zQ] using hmod)
  -- Evaluate `dgSm100NTerm` = `zQ + 1`
  have hCvtQEv : evalInt env0 M₀ (.app1 (.cvt false .w32 false .w64 .w64) (dgSm100QuotTerm paramOff shlAmt)) = some zQ := by
    have hm1 : zQ % 2 ^ 32 = zQ := Int.emod_eq_of_lt (by omega) (by omega)
    have hm2 : zQ % 2 ^ 64 = zQ := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app1_pure hQEv (by
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, false_and, Option.some.injEq]
      rw [hm1, hm2]; exact hm2) rfl
  have hMax1Ev : evalInt env0 M₀ (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
      (.app1 (.cvt false .w32 false .w64 .w64) (dgSm100QuotTerm paramOff shlAmt))) = some zQ := by
    have hts0 : toSigned .w64 0 = 0 := toSigned_w64_of_range (by omega) (by omega)
    have htsQ : toSigned .w64 zQ = zQ := toSigned_w64_of_range (by omega) (by omega)
    have hmod : max (0 : ℤ) zQ % 2 ^ 64 = zQ := by rw [max_eq_right hzQR.1]; exact Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure (evalInt_const 0) hCvtQEv (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [hts0, htsQ]; exact hmod)
  have hNEv : evalInt env0 M₀ (dgSm100NTerm paramOff shlAmt) = some (zQ + 1) := by
    have htsQ : toSigned .w64 zQ = zQ := toSigned_w64_of_range (by omega) (by omega)
    have hts1 : toSigned .w64 1 = 1 := toSigned_w64_of_range (by omega) (by omega)
    have hmod : (zQ + 1) % 2 ^ 64 = zQ + 1 := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure hMax1Ev (evalInt_const 1) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [htsQ, hts1]; exact hmod)
  -- Evaluate `dgSm100NAltTerm` = `zQ + 1`
  have hNegQEv : evalInt env0 M₀ (.app1 (.iun .neg { basic := .s, width := .w32 }) (dgSm100QuotTerm paramOff shlAmt)) =
      some ((-zQ) % 2 ^ 32) :=
    evalInt_app1_pure hQEv (by simp [Fn1.eval, Width.bits]) rfl
  have htsNegQ : toSigned .w32 ((-zQ) % 2 ^ 32) = -zQ := by
    unfold toSigned Width.bits; norm_num only
    by_cases h0 : zQ = 0
    · rw [h0]; decide
    · have hm : (-zQ) % (4294967296 : ℤ) = 4294967296 - zQ := by
        have h1 : 0 ≤ 4294967296 - zQ ∧ 4294967296 - zQ < 4294967296 := by omega
        rw [show (-zQ) = (4294967296 - zQ) - 4294967296 by omega, Int.sub_emod_right, Int.emod_eq_of_lt h1.1 h1.2]
      rw [hm, if_pos (by omega)]; omega
  have hAdd1Ev : evalInt env0 M₀ (.app2 (.ibin .add { basic := .s, width := .w32 })
      (.app1 (.iun .neg { basic := .s, width := .w32 }) (dgSm100QuotTerm paramOff shlAmt)) (.const 1)) =
      some ((1 - zQ) % 2 ^ 32) := by
    have hts1 : toSigned .w32 1 = 1 := toSigned_w32_of_range (by omega) (by omega)
    exact evalInt_app2_pure hNegQEv (evalInt_const 1) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [htsNegQ, hts1]; ring_nf)
  have hts1SubQ : toSigned .w32 ((1 - zQ) % 2 ^ 32) = 1 - zQ := by
    unfold toSigned Width.bits; norm_num only
    by_cases h0 : 0 ≤ 1 - zQ
    · have hm : (1 - zQ) % (4294967296 : ℤ) = 1 - zQ := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm, if_neg (by omega)]
    · have hm : (1 - zQ) % (4294967296 : ℤ) = 4294967296 + (1 - zQ) := by
        have h1 : 0 ≤ 4294967296 + (1 - zQ) ∧ 4294967296 + (1 - zQ) < 4294967296 := by omega
        rw [← Int.add_emod_right (1 - zQ) 4294967296, Int.add_comm, Int.emod_eq_of_lt h1.1 h1.2]
      rw [hm, if_pos (by omega)]; omega
  have hCvtAltEv : evalInt env0 M₀ (.app1 (.cvt true .w32 false .w64 .w64)
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app1 (.iun .neg { basic := .s, width := .w32 }) (dgSm100QuotTerm paramOff shlAmt)) (.const 1))) =
      some ((1 - zQ) % 2 ^ 64) := by
    exact evalInt_app1_pure hAdd1Ev (by
      simp only [Fn1.eval, Width.bits, ↓reduceIte, Bool.false_eq_true, false_and, Option.some.injEq]
      rw [Int.emod_emod (1 - zQ) (2 ^ 32), hts1SubQ, Int.emod_emod]) rfl
  have hSubAltEv : evalInt env0 M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 }) (.const 1)
      (.app1 (.cvt true .w32 false .w64 .w64)
        (.app2 (.ibin .add { basic := .s, width := .w32 })
          (.app1 (.iun .neg { basic := .s, width := .w32 }) (dgSm100QuotTerm paramOff shlAmt)) (.const 1)))) = some zQ := by
    have hts1 : toSigned .w64 1 = 1 := toSigned_w64_of_range (by omega) (by omega)
    have htsAlt : toSigned .w64 ((1 - zQ) % 2 ^ 64) = 1 - zQ := toSigned_w64_mod (by omega) (by omega)
    have hmod : (1 - (1 - zQ)) % 2 ^ 64 = zQ := by
      have : 1 - (1 - zQ) = zQ := by omega
      rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure (evalInt_const 1) hCvtAltEv (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [hts1, htsAlt]; exact hmod)
  have hMaxAltEv : evalInt env0 M₀ (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
      (.app2 (.ibin .sub { basic := .s, width := .w64 }) (.const 1)
        (.app1 (.cvt true .w32 false .w64 .w64)
          (.app2 (.ibin .add { basic := .s, width := .w32 })
            (.app1 (.iun .neg { basic := .s, width := .w32 }) (dgSm100QuotTerm paramOff shlAmt)) (.const 1))))) = some zQ := by
    have hts0 : toSigned .w64 0 = 0 := toSigned_w64_of_range (by omega) (by omega)
    have htsQ : toSigned .w64 zQ = zQ := toSigned_w64_of_range (by omega) (by omega)
    have hmod : max (0 : ℤ) zQ % 2 ^ 64 = zQ := by rw [max_eq_right hzQR.1]; exact Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure (evalInt_const 0) hSubAltEv (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [hts0, htsQ]; exact hmod)
  have hNAltEv : evalInt env0 M₀ (dgSm100NAltTerm paramOff shlAmt) = some (zQ + 1) := by
    have htsQ : toSigned .w64 zQ = zQ := toSigned_w64_of_range (by omega) (by omega)
    have hts1 : toSigned .w64 1 = 1 := toSigned_w64_of_range (by omega) (by omega)
    have hmod : (zQ + 1) % 2 ^ 64 = zQ + 1 := Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_app2_pure hMaxAltEv (evalInt_const 1) (by
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [htsQ, hts1]; exact hmod)
  refine ⟨bAct, (zQ + 1).toNat, ?_, by omega, by omega, hActEv, ?_, ?_⟩
  · dsimp only [bAct, bGe]; split_ifs <;> [left; right] <;> omega
  · have hqZ : ((zQ + 1).toNat : ℤ) = zQ + 1 := Int.toNat_of_nonneg (by omega)
    rw [hqZ]; exact hNEv
  · have hqZ : ((zQ + 1).toNat : ℤ) = zQ + 1 := Int.toNat_of_nonneg (by omega)
    rw [hqZ]; exact hNAltEv

theorem dgSm100BaseAtoms_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {paramOff shlAmt : Nat}
    {vAct vN : SymVal} {x zAct zN : ℤ} {q : Nat}
    (hActEv : evalInt env M₀ (dgSm100ActTerm paramOff shlAmt) = some zAct)
    (hNEv : evalInt env M₀ (dgSm100NTerm paramOff shlAmt) = some zN)
    (hNAltEv : evalInt env M₀ (dgSm100NAltTerm paramOff shlAmt) = some zN)
    (hActM : vAct.Matches x q 0 0 zAct)
    (hNM : vN.Matches x q 0 0 zN) :
    AtomsSound env M₀ x q 0 0 (dgSm100BaseAtoms paramOff shlAmt vAct vN) := by
  intro p hp
  unfold dgSm100BaseAtoms at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨zAct, hActEv, hActM⟩
  · exact ⟨zN, hNEv, hNM⟩
  · exact ⟨zN, hNAltEv, hNM⟩

/-- Master theorem for SM100 DeepGEMM 148-SM persistent GEMM schedules of arbitrary period `P ≥ 1`
and minimum head-peel threshold `minHead ≥ 1` (e.g. `shlAmt = 4`/`6`, `P = 12`, `minHead = 2`). -/
theorem dgSm100Magic148_periodic_conditionsHold {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DlfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {paramOff shlAmt P minHead qMax : Nat} {fuel : Nat}
    (hP : 1 ≤ P)
    (hHead : 1 ≤ minHead)
    (hShl : shlAmt ≤ 31)
    (hQMax : 29020050 ≤ P * qMax + (P + minHead - 1))
    (hcx : cid.x < 2 ^ 31)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    {asInact : AffSpec} {stInact slInact : List SymTerm} {unInact : List GroupUnrollSpec}
    (hAllInact : asInact.checkAll = true)
    (hMatInactNone : checkInactiveNoneMatchesAff S asInact (dgSm100ActTerm paramOff shlAmt) tmapVals fuel = true)
    (hMatInact : checkDlfMatchesAffSpec S asInact { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (dgSm100BaseAtoms paramOff shlAmt (.aff (Aff3.const 0)) .anyInt) stInact slInact unInact fuel = true)
    (asSmall : Fin (P + minHead - 1) → AffSpec) (stSmall slSmall : Fin (P + minHead - 1) → List SymTerm)
    (unSmall : Fin (P + minHead - 1) → List GroupUnrollSpec)
    (hAllSmall : ∀ r : Fin (P + minHead - 1), (asSmall r).checkAll = true)
    (hMatSmall : ∀ r : Fin (P + minHead - 1),
      checkDlfMatchesAffSpec S (asSmall r) { xMax := 0, qMax := 1, nQ := 0, nC := ((r.1 + 1 : Nat) : ℤ), sumMax := ((r.1 + 1 : Nat) : ℤ) } tmapVals
        (dgSm100BaseAtoms paramOff shlAmt (.aff (Aff3.const 1)) (.aff (Aff3.const ((r.1 + 1 : Nat) : ℤ))))
        (stSmall r) (slSmall r) (unSmall r) fuel = true)
    (asMod : Fin P → AffSpec) (stMod slMod : Fin P → List SymTerm) (unMod : Fin P → List GroupUnrollSpec)
    (hAllMod : ∀ r : Fin P, (asMod r).checkAll = true)
    (hMatMod : ∀ r : Fin P,
      checkDlfMatchesAffSpec S (asMod r)
        { xMax := 0, qMax := (qMax : ℤ), nQ := (P : ℤ), nC := ((r.1 + minHead : Nat) : ℤ),
          sumMax := (P : ℤ) * (qMax : ℤ) + ((r.1 + minHead : Nat) : ℤ) } tmapVals
        (dgSm100BaseAtoms paramOff shlAmt (.aff (Aff3.const 1)) (.aff ⟨0, (P : ℤ), 0, ((r.1 + minHead : Nat) : ℤ)⟩))
        (stMod r) (slMod r) (unMod r) fuel = true) :
    let M := S.syncModel L cid M₀ cuts
    let Pl := S.syncPlan L cid M₀ cuts
    M.Exact Pl ∧ M.Enough Pl ∧ M.NoEarlyArrival Pl ∧ M.NoLapping Pl ∧ M.NoCircularWait Pl ∧ M.WellNumbered Pl := by
  rcases dgSumTerm_evalVal_cases (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) (paramOff := paramOff) with
      hNone | ⟨zSum, hzSumLo, hzSumHi, hSumEv⟩
  · exact DlfSummary.conditionsHold_of_inactiveNone hAllInact hMatInactNone htmaps
      (fun t => dgSm100ActTerm_none_of_sum_none (hNone t))
  · obtain ⟨bAct, N, hbBit, hN1, hNHi, hActEv, hNEv, hNAltEv⟩ :=
      dgSm100Magic148_eval_of_zSum (cuts := cuts) (M₀ := M₀) hShl hcx ⟨hzSumLo, hzSumHi⟩ hSumEv
    exact periodic_conditionsHold (P := P) (minHead := minHead) (maxN := 29020050) (qMax := qMax)
      hP hHead hQMax hbBit ⟨hN1, hNHi⟩ htmaps
      (fun vAct vN q hA hNv => dgSm100BaseAtoms_sound hActEv hNEv hNAltEv hA hNv)
      hAllInact hMatInact asSmall stSmall slSmall unSmall hAllSmall hMatSmall
      asMod stMod slMod unMod hAllMod hMatMod

end PipeBridgeCore
