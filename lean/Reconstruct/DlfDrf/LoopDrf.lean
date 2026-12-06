import Reconstruct.DlfDrf.PipeBridge
import Reconstruct.DlfDrf.TrackedDrf
import Reconstruct.DlfDrf.SimdVec

/-!
# General Loop-Level Proof-Tracked DRF Replay Kernel (`Reconstruct.DlfDrf.LoopDrf`)

Release-clean (`ProofCore`-only) general replay kernel for `DrfSummary.TrackedSharedDRF`
on multi-group pipelined kernels with loops, multi-stage buffers (`iter 0 % 2`), TMA loads,
`wgmma` async operations, `cp.async.bulk.reduce` / TMA stores, and named barriers / mbarriers.

Every shared-memory access pair `(i, j)` is discharged genuinely via either:
1. **Exact byte-interval / per-`(tid, part)` address disjointness** (`DisjointMod 4294967296`)
   certified by `evalAddrPar` (seeded from `PipeBridge`'s CTA-uniform `atomsTop` + `iter 0 % 2`
   parity abstraction, evaluating through arbitrary pure PTX arithmetic, `wgmma` descriptor
   bit-packing, and `Swizzle` XORs to exact integers);
2. **Same-thread program order** (`DrfSummary.syncBefore_of_progOrder`);
3. **Genuine 1-hop / 2-hop / k-hop `SyncModel.Before` chains** (`SyncModel.Before.of_one_hop`,
   `SyncModel.Before.of_prog`, and transitivity) directly over `S.sync.allEvaluatedThreadsTagged`
   using `S.sync.AllCtasConditionsHold` (`Exact`, `Enough`, `NoEarlyArrival`).

Zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`, zero per-kernel provers.
-/

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf.SimdVec

section LoopDrfCore
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Parity-Aware Exact Address Evaluator (`evalAddrPar`) -/

/-- Abstract value for parity-aware exact address evaluation:
either a concrete integer `exact z`, or a nonnegative integer with known parity `z % 2 = r` (`r < 2`). -/
inductive AddrVal where
  | exact (z : ℤ)
  | parity (r : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

def AddrVal.Holds : AddrVal → ℤ → Prop
  | .exact c, z => z = c
  | .parity r, z => 0 ≤ z ∧ r < 2 ∧ z % 2 = (r : ℤ)

/-- Structural check that `t` does not mention `Var.tid`, `Var.accessPart`, or `Var.iter`. -/
def isCtaConstAddrTerm : SymTerm → Bool
  | .const _ | .unknown => true
  | .var .tid | .var .accessPart | .var (.iter _) | .var (.srcIter _) | .var (.bound _) => false
  | .var (.sreg s) => isCtaUniformSReg s
  | .var _ => true
  | .app1 _ a => isCtaConstAddrTerm a
  | .app2 f a b => isCtaUniformFn2 f && isCtaConstAddrTerm a && isCtaConstAddrTerm b
  | .app3 f a b c => isCtaUniformFn3 f && isCtaConstAddrTerm a && isCtaConstAddrTerm b && isCtaConstAddrTerm c

/-- Structural check whether `t` mentions `Var.tid`. -/
def mentionsTid : SymTerm → Bool
  | .var .tid => true
  | .app1 _ a => mentionsTid a
  | .app2 _ a b => mentionsTid a || mentionsTid b
  | .app3 _ a b c => mentionsTid a || mentionsTid b || mentionsTid c
  | _ => false

/-- Structural check whether `t` mentions `Var.accessPart`. -/
def mentionsPart : SymTerm → Bool
  | .var .accessPart => true
  | .app1 _ a => mentionsPart a
  | .app2 _ a b => mentionsPart a || mentionsPart b
  | .app3 _ a b c => mentionsPart a || mentionsPart b || mentionsPart c
  | _ => false

/-- Structural check whether `t` mentions `Var.iter 0`. -/
def mentionsIter0 : SymTerm → Bool
  | .var (.iter 0) => true
  | .app1 _ a => mentionsIter0 a
  | .app2 _ a b => mentionsIter0 a || mentionsIter0 b
  | .app3 _ a b c => mentionsIter0 a || mentionsIter0 b || mentionsIter0 c
  | _ => false

private theorem accessValEnv_eq_cutThreadEnv_of_ctaConst {L : Launch 𝕜} {cid : Dim3} {cuts : CutVal}
    {tid part : Nat} {iters : List (Nat × Nat)} {v : Var} (h : isCtaConstAddrTerm (.var v) = true) :
    accessValEnv cuts L cid tid part iters v = cutThreadEnv cuts L cid 0 v := by
  cases v with
  | tid | accessPart | iter _ | srcIter _ | bound _ => simp [isCtaConstAddrTerm] at h
  | sreg s =>
    cases s <;> (try (simp [isCtaConstAddrTerm, isCtaUniformSReg] at h; done))
    all_goals rfl
  | _ => rfl

/-- If `isCtaConstAddrTerm t = true`, then `t` evaluates identically in `cutThreadEnv cuts L cid 0`
and `accessValEnv cuts L cid tid part iters`. -/
theorem evalVal_accessValEnv_of_ctaConst (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (tid part : Nat) (iters : List (Nat × Nat)) :
    ∀ (t : SymTerm), isCtaConstAddrTerm t = true →
      t.evalVal (accessValEnv cuts L cid tid part iters) M₀ =
      t.evalVal (cutThreadEnv cuts L cid 0) M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, h => by
    simp only [SymTerm.evalVal, accessValEnv_eq_cutThreadEnv_of_ctaConst h]
  | .app1 f a, h => by
    simp only [isCtaConstAddrTerm] at h
    simp [SymTerm.evalVal, evalVal_accessValEnv_of_ctaConst L cid M₀ cuts tid part iters a h]
  | .app2 f a b, h => by
    simp only [isCtaConstAddrTerm, Bool.and_eq_true] at h
    have ha := evalVal_accessValEnv_of_ctaConst L cid M₀ cuts tid part iters a h.1.2
    have hb := evalVal_accessValEnv_of_ctaConst L cid M₀ cuts tid part iters b h.2
    simp only [SymTerm.evalVal, ha, hb]
    cases a.evalVal (cutThreadEnv cuts L cid 0) M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal (cutThreadEnv cuts L cid 0) M₀ with
      | none => rfl
      | some vb =>
        cases f <;> (try (simp [isCtaUniformFn2] at h; done)) <;> cases va <;> cases vb <;> rfl
  | .app3 f a b c, h => by
    simp only [isCtaConstAddrTerm, Bool.and_eq_true] at h
    have ha := evalVal_accessValEnv_of_ctaConst L cid M₀ cuts tid part iters a h.1.1.2
    have hb := evalVal_accessValEnv_of_ctaConst L cid M₀ cuts tid part iters b h.1.2
    have hc := evalVal_accessValEnv_of_ctaConst L cid M₀ cuts tid part iters c h.2
    cases f <;> (try (simp [isCtaUniformFn3] at h; done)) <;> simp [SymTerm.evalVal, ha, hb, hc]

theorem evalInt_accessValEnv_of_ctaConst {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tid part : Nat} {iters : List (Nat × Nat)} {t : SymTerm} (h : isCtaConstAddrTerm t = true) :
    evalInt (accessValEnv cuts L cid tid part iters) M₀ t =
    evalInt (cutThreadEnv cuts L cid 0) M₀ t := by
  unfold evalInt; rw [evalVal_accessValEnv_of_ctaConst L cid M₀ cuts tid part iters t h]

/-- Parity-aware exact evaluator for shared-memory address & guard terms.
`constAtoms` is a table of CTA-uniform constant bindings `(term, val)` previously certified by `PipeBridge`. -/
def evalAddrPar (constAtoms : List (SymTerm × ℤ)) (tmapVals : List (Nat × ℤ))
    (tid part : Nat) (par? : Option Nat) : Nat → SymTerm → Option AddrVal
  | 0, _ => none
  | fuel + 1, t =>
    match constAtoms.find? (fun p => symTermEq p.1 t) with
    | some (_, c) => some (.exact c)
    | none =>
      match t with
      | .const c => some (.exact c)
      | .var .tid => some (.exact (tid : ℤ))
      | .var .accessPart => some (.exact (part : ℤ))
      | .var (.iter 0) =>
        match par? with
        | some r => if r < 2 then some (.parity r) else none
        | none => none
      | .var (.tmapBytes mo) => (tmapVals.lookup mo).map .exact
      | .var _ => none
      | .unknown => none
      | .app1 f a =>
        if isPureIntFn1 f then
          match evalAddrPar constAtoms tmapVals tid part par? fuel a with
          | some (.exact x) => (SymDag.fastFn1EvalIn (fun _ => none) f x).map .exact
          | _ => none
        else none
      | .app2 f a b =>
        if isPureIntFn2 f then
          match evalAddrPar constAtoms tmapVals tid part par? fuel a,
                evalAddrPar constAtoms tmapVals tid part par? fuel b with
          | some (.exact x), some (.exact y) => (SymDag.fastFn2Eval f x y).map .exact
          | some (.parity r), some (.exact 2) =>
            match f with
            | .ibin .rem { basic := .u, width := .w32 } => some (.exact (r : ℤ))
            | .zbin .emod _ => some (.exact (r : ℤ))
            | _ => none
          | some (.parity r), some (.exact 1) =>
            match f with
            | .ibin .and { width := .w32, .. } => some (.exact (r : ℤ))
            | _ => none
          | some (.exact 1), some (.parity r) =>
            match f with
            | .ibin .and { width := .w32, .. } => some (.exact (r : ℤ))
            | _ => none
          | _, _ => none
        else none
      | .app3 .selp c a b =>
        match evalAddrPar constAtoms tmapVals tid part par? fuel c with
        | some (.exact 1) => evalAddrPar constAtoms tmapVals tid part par? fuel a
        | some (.exact _) => evalAddrPar constAtoms tmapVals tid part par? fuel b
        | _ => none
      | .app3 f a b c =>
        if isPureIntFn3 f then
          match evalAddrPar constAtoms tmapVals tid part par? fuel a,
                evalAddrPar constAtoms tmapVals tid part par? fuel b,
                evalAddrPar constAtoms tmapVals tid part par? fuel c with
          | some (.exact x), some (.exact y), some (.exact z) =>
            (SymDag.fastFn3Eval f x y z).map .exact
          | _, _, _ => none
        else none

/-- Soundness of `constAtoms` in `env`. -/
def ConstAtomsSound (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (constAtoms : List (SymTerm × ℤ)) : Prop :=
  ∀ p ∈ constAtoms, evalInt env M₀ p.1 = some p.2

private theorem fn1_evalVal_pure_ld (M₀ : Mem 𝕜) {f : Fn1} (hf : isPureIntFn1 f = true) (x : ℤ) :
    f.evalVal M₀ (.int x) = (f.eval x).map .int := by
  cases f <;> simp [isPureIntFn1, Fn1.evalVal, Fn1.isData] at hf ⊢

private theorem fn2_evalVal_pure_ld (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    {f : Fn2} (hf : isPureIntFn2 f = true) (x y : ℤ) :
    f.evalVal env M₀ (.int x) (.int y) = (f.eval x y).map .int := by
  cases f <;> simp [isPureIntFn2, Fn2.evalVal, Fn2.eval, Fn2.isData] at hf ⊢

private theorem fn3_evalVal_pure_ld {f : Fn3} (hf : isPureIntFn3 f = true) (x y z : ℤ) :
    f.evalVal (𝕜 := 𝕜) (.int x) (.int y) (.int z) = (f.eval x y z).map .int := by
  cases f <;> simp [isPureIntFn3, Fn3.evalVal, Fn3.isData] at hf ⊢

private theorem u32_rem2_of_parity {x : ℤ} {r : Nat} (hx0 : 0 ≤ x) (hr : r < 2) (hmod : x % 2 = (r : ℤ)) :
    (x % 2 ^ 32) % 2 = (r : ℤ) := by
  have hdvd : (2 : ℤ) ∣ 2 ^ 32 := by decide
  rw [Int.emod_emod_of_dvd x hdvd, hmod]

private theorem bitsOf_w32_read (bas : Basic) (x : ℤ) :
    bitsOf .w32 (ITy.read { basic := bas, width := .w32 } x) = (x % 4294967296).toNat := by
  have hm : ∀ z : ℤ, bitsOf .w32 z = (z % 4294967296).toNat := fun z => by
    unfold bitsOf Width.bits; norm_num
  rw [hm]
  cases bas with
  | u | b | f => simp [ITy.read]
  | s =>
    simp only [ITy.read, toSigned, Width.bits, ↓reduceIte]
    norm_num only
    split_ifs
    · congr 1; exact Int.sub_emod_right x 4294967296
    · rfl

private theorem u32_and1_of_parity {x : ℤ} {r : Nat} (hx0 : 0 ≤ x) (hr : r < 2) (hmod : x % 2 = (r : ℤ)) :
    (((x % 4294967296).toNat &&& (1 : ℤ).toNat : Nat) : ℤ) % 4294967296 = (r : ℤ) := by
  have hxMod : (x % 4294967296) % 2 = (r : ℤ) := by
    have hdvd : (2 : ℤ) ∣ 4294967296 := by decide
    rw [Int.emod_emod_of_dvd x hdvd, hmod]
  have hnn : 0 ≤ x % 4294967296 := Int.emod_nonneg x (by norm_num)
  set n : Nat := (x % 4294967296).toNat
  have hnZ : (n : ℤ) = x % 4294967296 := Int.toNat_of_nonneg hnn
  have h1 : (n : ℤ) % 2 = (r : ℤ) := by rw [hnZ]; exact hxMod
  have hnMod : n % 2 = r := by
    have h2 : ((n % 2 : Nat) : ℤ) = (r : ℤ) := by rw [Int.natCast_emod]; exact h1
    exact Int.ofNat.inj h2
  have hand : n &&& 1 = n % 2 := Nat.and_one_is_mod n
  change (((n &&& 1 : Nat) : ℤ) % 4294967296) = (r : ℤ)
  rw [hand, hnMod]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem mem_of_lookup_some_ld {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by cases h
  | (a, b) :: rest, k, v, h => by
    unfold List.lookup at h
    by_cases hka : (k == a) = true
    · rw [hka] at h; injection h with hbv; subst hbv
      have hkeq : k = a := beq_iff_eq.mp hka; subst hkeq; exact List.mem_cons_self
    · have hkf : (k == a) = false := Bool.eq_false_iff.mpr hka
      rw [hkf] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_some_ld h)

private theorem asConst?_matches_ld {v : SymVal} {c : ℤ} {x : ℤ} {q j tid : Nat} {z : ℤ}
    (hc : v.asConst? = some c) (hm : v.Matches x q j tid z) : z = c := by
  cases v with
  | aff e =>
    unfold SymVal.asConst? at hc; dsimp only at hc
    by_cases h0 : (e.aX == 0 && e.aQ == 0 && e.aJ == 0) = true
    · rw [if_pos h0] at hc; injection hc with heq; subst heq
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      simp only [SymVal.Matches, Aff3.eval, h0.1.1, h0.1.2, h0.2, zero_mul, zero_add] at hm
      exact hm
    · rw [if_neg h0] at hc; cases hc
  | _ => simp [SymVal.asConst?] at hc

/-- Core soundness of `evalAddrPar`: if `evalAddrPar ... e = some av`, then `evalInt env M₀ e = some z`
for some `z` satisfying `av.Holds z`. -/
theorem evalAddrPar_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {constAtoms : List (SymTerm × ℤ)} {tmapVals : List (Nat × ℤ)}
    {tid part : Nat} {par? : Option Nat}
    (hatoms : ConstAtomsSound env M₀ constAtoms)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hpart : env .accessPart = some (.int (part : ℤ)))
    (hiter : ∀ r, par? = some r → ∃ k : Nat, env (.iter 0) = some (.int (k : ℤ)) ∧ k % 2 = r)
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2)) :
    ∀ (fuel : Nat) (e : SymTerm) (av : AddrVal),
      evalAddrPar constAtoms tmapVals tid part par? fuel e = some av →
      ∃ z, evalInt env M₀ e = some z ∧ av.Holds z
  | 0, _, _, h => by simp [evalAddrPar] at h
  | fuel + 1, e, av, h => by
    unfold evalAddrPar at h
    cases hfind : constAtoms.find? (fun p => symTermEq p.1 e) with
    | some p =>
      rw [hfind] at h; dsimp only at h; injection h with hav; subst hav
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : symTermEq p.1 e = true :=
        List.find?_some (p := fun p : SymTerm × ℤ => symTermEq p.1 e) hfind
      have heq := (symTermEq_iff p.1 e).mp hpred
      exact ⟨p.2, by rw [← heq]; exact hatoms p hmem, rfl⟩
    | none =>
      rw [hfind] at h; dsimp only at h
      cases e with
      | const c =>
        simp only at h; injection h with hav; subst hav
        exact ⟨c, rfl, rfl⟩
      | unknown => simp only at h; cases h
      | var v =>
        cases v with
        | tid =>
          simp only at h; injection h with hav; subst hav
          exact ⟨(tid : ℤ), by simp [evalInt, SymTerm.evalVal, htid], rfl⟩
        | accessPart =>
          simp only at h; injection h with hav; subst hav
          exact ⟨(part : ℤ), by simp [evalInt, SymTerm.evalVal, hpart], rfl⟩
        | iter d =>
          cases d with
          | zero =>
            simp only at h
            cases hpar : par? with
            | none => rw [hpar] at h; cases h
            | some r =>
              rw [hpar] at h; dsimp only at h
              split_ifs at h with hr
              injection h with hav; subst hav
              obtain ⟨k, hk, hkm⟩ := hiter r hpar
              exact ⟨(k : ℤ), by simp [evalInt, SymTerm.evalVal, hk], ⟨by omega, hr, by omega⟩⟩
          | succ _ => simp only at h; cases h
        | tmapBytes mo =>
          simp only at h
          cases hlu : tmapVals.lookup mo with
          | none => rw [hlu] at h; cases h
          | some bv =>
            rw [hlu] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            have hmem : (mo, bv) ∈ tmapVals := mem_of_lookup_some_ld hlu
            exact ⟨bv, by simp [evalInt, SymTerm.evalVal, htmaps (mo, bv) hmem], rfl⟩
        | _ => simp only at h; cases h
      | app1 f a =>
        simp only at h
        split_ifs at h with hf
        cases ha : evalAddrPar constAtoms tmapVals tid part par? fuel a with
        | none => rw [ha] at h; cases h
        | some va =>
          rw [ha] at h
          cases va with
          | parity _ => cases h
          | exact x =>
            obtain ⟨zx, hzx, hxEq⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel a (.exact x) ha
            rw [AddrVal.Holds] at hxEq; subst hxEq
            dsimp only at h
            cases hres : SymDag.fastFn1EvalIn (fun _ => none) f zx with
            | none => rw [hres] at h; cases h
            | some zr =>
              rw [hres] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
              rw [SymDag.fastFn1EvalIn_eq] at hres
              have hni : ∀ w, f ≠ .initCell w := by intro w rfl; cases hf
              rw [Fn1.evalIn_of_ne _ hni] at hres
              unfold evalInt at hzx ⊢
              cases hva : a.evalVal env M₀ with
              | none => rw [hva] at hzx; cases hzx
              | some v =>
                cases v with
                | int vx =>
                  rw [hva] at hzx; injection hzx with hvx; subst hvx
                  refine ⟨zr, ?_, rfl⟩
                  simp [SymTerm.evalVal, hva, fn1_evalVal_pure_ld M₀ hf vx, hres]
                | _ => rw [hva] at hzx; cases hzx
      | app2 f a b =>
        simp only at h
        split_ifs at h with hf
        cases ha : evalAddrPar constAtoms tmapVals tid part par? fuel a with
        | none => rw [ha] at h; simp at h
        | some va =>
          rw [ha] at h
          cases hb : evalAddrPar constAtoms tmapVals tid part par? fuel b with
          | none => rw [hb] at h; simp at h
          | some vb =>
            rw [hb] at h
            obtain ⟨zx, hzx, hax⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel a va ha
            obtain ⟨zy, hzy, hby⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel b vb hb
            have liftApp2 : ∀ {zr : ℤ}, f.eval zx zy = some zr →
                evalInt env M₀ (.app2 f a b) = some zr := by
              intro zr hfev
              unfold evalInt at hzx hzy ⊢
              cases hva : a.evalVal env M₀ with
              | none => rw [hva] at hzx; cases hzx
              | some vx =>
                cases vx with
                | int ix =>
                  rw [hva] at hzx; injection hzx with hix; subst hix
                  cases hvb : b.evalVal env M₀ with
                  | none => rw [hvb] at hzy; cases hzy
                  | some vy =>
                    cases vy with
                    | int iy =>
                      rw [hvb] at hzy; injection hzy with hiy; subst hiy
                      simp [SymTerm.evalVal, hva, hvb, fn2_evalVal_pure_ld env M₀ hf ix iy, hfev]
                    | _ => rw [hvb] at hzy; cases hzy
                | _ => rw [hva] at hzx; cases hzx
            cases va with
            | exact x =>
              cases vb with
              | exact y =>
                rw [AddrVal.Holds] at hax hby; subst hax hby
                dsimp only at h
                cases hres : SymDag.fastFn2Eval f zx zy with
                | none => rw [hres] at h; cases h
                | some zr =>
                  rw [hres] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                  rw [SymDag.fastFn2Eval_eq] at hres
                  exact ⟨zr, liftApp2 hres, rfl⟩
              | parity r =>
                rw [AddrVal.Holds] at hax; subst hax
                obtain ⟨hy0, hr, hym⟩ := hby
                by_cases hx1 : zx = 1
                · subst hx1
                  cases f with
                  | ibin op ty =>
                    cases op with
                    | and =>
                      cases ty with
                      | mk bas wid =>
                        cases wid with
                        | w32 =>
                          injection h with hav; subst hav
                          refine ⟨(r : ℤ), liftApp2 ?_, rfl⟩
                          have h1 := u32_and1_of_parity hy0 hr hym
                          simp only [Fn2.eval, IBin.eval, Width.bits, bitsOf_w32_read, Option.map_some, Option.some.injEq]
                          have hcomm : (1 % 4294967296 : ℤ).toNat &&& (zy % 4294967296).toNat =
                              (zy % 4294967296).toNat &&& (1 : ℤ).toNat := by
                            rw [Nat.and_comm]; rfl
                          rw [hcomm]; simpa using h1
                        | _ => cases h
                    | _ => cases h
                  | _ => cases h
                · cases zx with
                  | ofNat n =>
                    cases n with
                    | zero => cases h
                    | succ m =>
                      cases m with
                      | zero => exact absurd rfl hx1
                      | succ _ => cases h
                  | negSucc _ => cases h
            | parity r =>
              cases vb with
              | parity _ => cases h
              | exact y =>
                rw [AddrVal.Holds] at hby; subst hby
                obtain ⟨hx0, hr, hxm⟩ := hax
                by_cases hy2 : zy = 2
                · subst hy2
                  cases f with
                  | ibin op ty =>
                    cases op with
                    | rem =>
                      cases ty with
                      | mk bas wid =>
                        cases bas with
                        | u =>
                          cases wid with
                          | w32 =>
                            injection h with hav; subst hav
                            refine ⟨(r : ℤ), liftApp2 ?_, rfl⟩
                            have htm : Int.tmod zx 2 = zx % 2 := Int.tmod_eq_emod_of_nonneg hx0
                            simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, htm, hxm]
                            exact Int.emod_eq_of_lt (by omega) (by omega)
                          | _ => cases h
                        | _ => cases h
                    | _ => cases h
                  | zbin op zty =>
                    cases op with
                    | emod =>
                      injection h with hav; subst hav
                      refine ⟨(r : ℤ), liftApp2 ?_, rfl⟩
                      simp only [Fn2.eval, ZBin.evalInt]
                      cases zty with
                      | int => simp [ZTy.holds, hxm]
                      | nat => simp [ZTy.holds, hx0, hxm]
                    | _ => cases h
                  | _ => cases h
                · by_cases hy1 : zy = 1
                  · subst hy1
                    cases f with
                    | ibin op ty =>
                      cases op with
                      | and =>
                        cases ty with
                        | mk bas wid =>
                          cases wid with
                          | w32 =>
                            injection h with hav; subst hav
                            refine ⟨(r : ℤ), liftApp2 ?_, rfl⟩
                            have h1 := u32_and1_of_parity hx0 hr hxm
                            simp only [Fn2.eval, IBin.eval, Width.bits, bitsOf_w32_read, Option.map_some, Option.some.injEq]
                            simpa using h1
                          | _ => cases h
                      | _ => cases h
                    | _ => cases h
                  · cases zy with
                    | ofNat n =>
                      cases n with
                      | zero => cases h
                      | succ m =>
                        cases m with
                        | zero => exact absurd rfl hy1
                        | succ k =>
                          cases k with
                          | zero => exact absurd rfl hy2
                          | succ _ => cases h
                    | negSucc _ => cases h
      | app3 f a b c =>
        by_cases hsel : f = .selp
        · subst hsel
          simp only at h
          cases hc : evalAddrPar constAtoms tmapVals tid part par? fuel a with
          | none => rw [hc] at h; cases h
          | some vc =>
            rw [hc] at h
            cases vc with
            | parity _ => cases h
            | exact cv =>
              obtain ⟨zcv, hzcv, hcvEq⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel a (.exact cv) hc
              rw [AddrVal.Holds] at hcvEq; subst hcvEq
              unfold evalInt at hzcv
              cases hva : a.evalVal env M₀ with
              | none => rw [hva] at hzcv; cases hzcv
              | some v =>
                cases v with
                | int iv =>
                  rw [hva] at hzcv; injection hzcv with hiv; subst hiv
                  by_cases h1 : iv = 1
                  · subst h1
                    obtain ⟨zr, hzr, hhr⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel b av h
                    exact ⟨zr, by unfold evalInt at hzr ⊢; simpa [SymTerm.evalVal, hva] using hzr, hhr⟩
                  · have hbody : evalAddrPar constAtoms tmapVals tid part par? fuel c = some av := by
                      cases iv with
                      | ofNat n =>
                        cases n with
                        | zero => exact h
                        | succ m =>
                          cases m with
                          | zero => exact absurd rfl h1
                          | succ _ => exact h
                      | negSucc _ => exact h
                    obtain ⟨zr, hzr, hhr⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel c av hbody
                    exact ⟨zr, by unfold evalInt at hzr ⊢; simp [SymTerm.evalVal, hva, h1, hzr], hhr⟩
                | _ => rw [hva] at hzcv; cases hzcv
        · have hfn3 : isPureIntFn3 f = true ∧
              (match evalAddrPar constAtoms tmapVals tid part par? fuel a,
                     evalAddrPar constAtoms tmapVals tid part par? fuel b,
                     evalAddrPar constAtoms tmapVals tid part par? fuel c with
               | some (.exact x), some (.exact y), some (.exact z) =>
                 (SymDag.fastFn3Eval f x y z).map .exact
               | _, _, _ => none) = some av := by
            cases f with
            | selp => exact absurd rfl hsel
            | _ =>
              simp only at h
              split_ifs at h with hf
              exact ⟨hf, h⟩
          obtain ⟨hf, h⟩ := hfn3
          cases ha : evalAddrPar constAtoms tmapVals tid part par? fuel a with
          | none => rw [ha] at h; simp at h
          | some va =>
            rw [ha] at h
            cases hb : evalAddrPar constAtoms tmapVals tid part par? fuel b with
            | none => rw [hb] at h; simp at h
            | some vb =>
              rw [hb] at h
              cases hc : evalAddrPar constAtoms tmapVals tid part par? fuel c with
              | none => rw [hc] at h; simp at h
              | some vc =>
                rw [hc] at h
                cases va with | parity _ => cases h | exact x =>
                cases vb with | parity _ => cases h | exact y =>
                cases vc with | parity _ => cases h | exact w =>
                obtain ⟨zx, hzx, hax⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel a (.exact x) ha
                obtain ⟨zy, hzy, hby⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel b (.exact y) hb
                obtain ⟨zw, hzw, hcw⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel c (.exact w) hc
                rw [AddrVal.Holds] at hax hby hcw; subst hax hby hcw
                dsimp only at h
                cases hres : SymDag.fastFn3Eval f zx zy zw with
                | none => rw [hres] at h; cases h
                | some zr =>
                  rw [hres] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                  rw [SymDag.fastFn3Eval_eq] at hres
                  unfold evalInt at hzx hzy hzw ⊢
                  cases hva : a.evalVal env M₀ with
                  | none => rw [hva] at hzx; cases hzx
                  | some v1 =>
                    cases v1 with | num _ _ | pair _ _ => rw [hva] at hzx; cases hzx | int i1 =>
                    rw [hva] at hzx; injection hzx with hi1; subst hi1
                    cases hvb : b.evalVal env M₀ with
                    | none => rw [hvb] at hzy; cases hzy
                    | some v2 =>
                      cases v2 with | num _ _ | pair _ _ => rw [hvb] at hzy; cases hzy | int i2 =>
                      rw [hvb] at hzy; injection hzy with hi2; subst hi2
                      cases hvc : c.evalVal env M₀ with
                      | none => rw [hvc] at hzw; cases hzw
                      | some v3 =>
                        cases v3 with | num _ _ | pair _ _ => rw [hvc] at hzw; cases hzw | int i3 =>
                        rw [hvc] at hzw; injection hzw with hi3; subst hi3
                        refine ⟨zr, ?_, rfl⟩
                        have hfn := fn3_evalVal_pure_ld (𝕜 := 𝕜) hf i1 i2 i3
                        cases f <;> simp [isPureIntFn3] at hf
                        all_goals simp [SymTerm.evalVal, hva, hvb, hvc, hfn, hres]

/-- Extract CTA-uniform constant atoms from a `PipeBridge` atom list `atoms`. -/
def extractConstAtoms (atoms : List (SymTerm × SymVal)) : List (SymTerm × ℤ) :=
  atoms.filterMap fun (t, v) =>
    if isCtaConstAddrTerm t then v.asConst?.map (fun c => (t, c)) else none

theorem constAtomsSound_of_atomsSound {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {x : ℤ} {q tid part : Nat} {iters : List (Nat × Nat)} {atoms : List (SymTerm × SymVal)}
    (hatoms : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atoms) :
    ConstAtomsSound (accessValEnv cuts L cid tid part iters) M₀ (extractConstAtoms atoms) := by
  intro p hp
  unfold extractConstAtoms at hp
  obtain ⟨⟨t, v⟩, hmem, hfm⟩ := List.mem_filterMap.mp hp
  dsimp only at hfm
  split_ifs at hfm with hcta
  cases hc : v.asConst? with
  | none => rw [hc] at hfm; cases hfm
  | some c =>
    rw [hc] at hfm; simp only [Option.map_some, Option.some.injEq] at hfm
    subst hfm
    obtain ⟨z, hz, hm⟩ := hatoms (t, v) hmem
    have hzeq := asConst?_matches_ld hc hm
    rw [evalInt_accessValEnv_of_ctaConst hcta, hz, hzeq]

/-! ## 2. Per-Access Exact Address Tables & Bounding Boxes -/

/-- Incremental 64-bit-shift pure-`Nat` min/max over `tids` of a SIMD word `v0` (zero list allocation). -/
private def simdMinMaxGo (v0 v cur lo hi : Nat) : List Nat → Nat × Nat
  | [] => (lo, hi)
  | t :: ts =>
    if Nat.ble cur t then
      let v' := Nat.shiftRight v (Nat.mul 64 (Nat.sub t cur))
      forceNatK v' fun v'' =>
        let lane := Nat.land v'' 4294967295
        let lo' := if Nat.blt lane lo then lane else lo
        let hi' := if Nat.blt hi lane then lane else hi
        simdMinMaxGo v0 v'' t lo' hi' ts
    else
      let lane := simdLaneFast v0 t
      let lo' := if Nat.blt lane lo then lane else lo
      let hi' := if Nat.blt hi lane then lane else hi
      simdMinMaxGo v0 v cur lo' hi' ts

private theorem simdMinMaxGo_sound (v0 : Nat) :
    ∀ (tids : List Nat) (cur lo hi : Nat),
      let r := simdMinMaxGo v0 (v0 >>> (64 * cur)) cur lo hi tids
      r.1 ≤ lo ∧ hi ≤ r.2 ∧ ∀ t ∈ tids, r.1 ≤ simdLane v0 t ∧ simdLane v0 t ≤ r.2
  | [], _, lo, hi => ⟨le_refl _, le_refl _, fun _ h => by cases h⟩
  | t0 :: ts, cur, lo, hi => by
    unfold simdMinMaxGo
    by_cases hle : Nat.ble cur t0 = true
    · rw [if_pos hle, forceNatK_eq]
      have hct : cur ≤ t0 := Nat.le_of_ble_eq_true hle
      have hsh : Nat.shiftRight (v0 >>> (64 * cur)) (Nat.mul 64 (Nat.sub t0 cur)) = v0 >>> (64 * t0) := by
        change (v0 >>> (64 * cur)) >>> (64 * (t0 - cur)) = v0 >>> (64 * t0)
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 1; congr 1; omega
      have hlane : Nat.land (v0 >>> (64 * t0)) 4294967295 = simdLane v0 t0 := by
        have h429 : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
        change (v0 >>> (64 * t0)) &&& 4294967295 = (v0 >>> (64 * t0)) % 2 ^ 32
        rw [h429]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
      rw [hsh, hlane]
      set lane := simdLane v0 t0
      set lo' := if Nat.blt lane lo then lane else lo
      set hi' := if Nat.blt hi lane then lane else hi
      have hlo' : lo' ≤ lo ∧ lo' ≤ lane := by
        dsimp only [lo']; split_ifs with h
        · have := Nat.blt_eq.mp h; omega
        · have : ¬ lane < lo := fun hlt => h (Nat.blt_eq.mpr hlt); omega
      have hhi' : hi ≤ hi' ∧ lane ≤ hi' := by
        dsimp only [hi']; split_ifs with h
        · have := Nat.blt_eq.mp h; omega
        · have : ¬ hi < lane := fun hlt => h (Nat.blt_eq.mpr hlt); omega
      have ih := simdMinMaxGo_sound v0 ts t0 lo' hi'
      refine ⟨le_trans ih.1 hlo'.1, le_trans hhi'.1 ih.2.1, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact ⟨le_trans ih.1 hlo'.2, le_trans hhi'.2 ih.2.1⟩
      · exact ih.2.2 t hmem
    · rw [if_neg hle, simdLaneFast_eq]
      set lane := simdLane v0 t0
      set lo' := if Nat.blt lane lo then lane else lo
      set hi' := if Nat.blt hi lane then lane else hi
      have hlo' : lo' ≤ lo ∧ lo' ≤ lane := by
        dsimp only [lo']; split_ifs with h
        · have := Nat.blt_eq.mp h; omega
        · have : ¬ lane < lo := fun hlt => h (Nat.blt_eq.mpr hlt); omega
      have hhi' : hi ≤ hi' ∧ lane ≤ hi' := by
        dsimp only [hi']; split_ifs with h
        · have := Nat.blt_eq.mp h; omega
        · have : ¬ hi < lane := fun hlt => h (Nat.blt_eq.mpr hlt); omega
      have ih := simdMinMaxGo_sound v0 ts cur lo' hi'
      refine ⟨le_trans ih.1 hlo'.1, le_trans hhi'.1 ih.2.1, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact ⟨le_trans ih.1 hlo'.2, le_trans hhi'.2 ih.2.1⟩
      · exact ih.2.2 t hmem

private def simdPartsMinMaxGo (tids : List Nat) (lo hi : Nat) : List Nat → Nat × Nat
  | [] => (lo, hi)
  | v :: vs =>
    let r := simdMinMaxGo v v 0 lo hi tids
    simdPartsMinMaxGo tids r.1 r.2 vs

private theorem simdPartsMinMaxGo_sound (tids : List Nat) :
    ∀ (vs : List Nat) (lo hi : Nat),
      let r := simdPartsMinMaxGo tids lo hi vs
      r.1 ≤ lo ∧ hi ≤ r.2 ∧ ∀ v ∈ vs, ∀ t ∈ tids, r.1 ≤ simdLane v t ∧ simdLane v t ≤ r.2
  | [], lo, hi => ⟨le_refl _, le_refl _, fun _ h => by cases h⟩
  | v0 :: vs, lo, hi => by
    unfold simdPartsMinMaxGo
    have h1 := simdMinMaxGo_sound v0 tids 0 lo hi
    simp only [Nat.mul_zero, Nat.shiftRight_zero] at h1
    set r1 := simdMinMaxGo v0 v0 0 lo hi tids
    have ih := simdPartsMinMaxGo_sound tids vs r1.1 r1.2
    refine ⟨le_trans ih.1 h1.1, le_trans h1.2.1 ih.2.1, fun v hv t ht => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv'
    · have := h1.2.2 t ht
      exact ⟨le_trans ih.1 this.1, le_trans this.2 ih.2.1⟩
    · exact ih.2.2 v hv' t ht

private def simdPartsMinMax (vs tids : List Nat) : Option (Nat × Nat) :=
  match vs, tids with
  | [], _ | _, [] => none
  | v0 :: vsRest, t0 :: tsRest =>
    let first := simdLaneFast v0 t0
    let r0 := simdMinMaxGo v0 v0 0 first first (t0 :: tsRest)
    some (simdPartsMinMaxGo (t0 :: tsRest) r0.1 r0.2 vsRest)

private theorem simdPartsMinMax_sound {vs tids : List Nat} {lo hi : Nat}
    (h : simdPartsMinMax vs tids = some (lo, hi)) :
    ∀ v ∈ vs, ∀ t ∈ tids, lo ≤ simdLane v t ∧ simdLane v t ≤ hi := by
  unfold simdPartsMinMax at h
  cases vs with
  | nil => cases h
  | cons v0 vsRest =>
    cases tids with
    | nil => cases h
    | cons t0 tsRest =>
      simp only [Option.some.injEq] at h
      have h0 := simdMinMaxGo_sound v0 (t0 :: tsRest) 0 (simdLaneFast v0 t0) (simdLaneFast v0 t0)
      simp only [Nat.mul_zero, Nat.shiftRight_zero] at h0
      set r0 := simdMinMaxGo v0 v0 0 (simdLaneFast v0 t0) (simdLaneFast v0 t0) (t0 :: tsRest)
      have h1 := simdPartsMinMaxGo_sound (t0 :: tsRest) vsRest r0.1 r0.2
      rw [h] at h1
      intro v hv t ht
      rcases List.mem_cons.mp hv with rfl | hv'
      · have := h0.2.2 t ht
        exact ⟨le_trans h1.1 this.1, le_trans this.2 h1.2.1⟩
      · exact h1.2.2 v hv' t ht

private def simdPartsEntriesGo (tids : List Nat) (isSingle : Bool) :
    Nat → List Nat → List (Option Nat × Option Nat × ℤ)
  | _, [] => []
  | p, v :: vs =>
    let chunk := if isSingle then
      (extractTidsSimd v tids).map fun (t, z) => (some t, none, z)
    else
      (extractTidPartSimd p v tids).map fun (t, pt, z) => (some t, some pt, z)
    chunk ++ simdPartsEntriesGo tids isSingle (p + 1) vs

private theorem simdPartsEntriesGo_mem (tids : List Nat) (isSingle : Bool) :
    ∀ (vs : List Nat) (p0 p t : Nat) (v : Nat),
      p0 ≤ p → vs[p - p0]? = some v → t ∈ tids →
      (some t, if isSingle then none else some p, (simdLane v t : ℤ)) ∈
        simdPartsEntriesGo tids isSingle p0 vs
  | [], _, _, _, _, _, hget, _ => by cases hget
  | v0 :: vs, p0, p, t, v, hle, hget, ht => by
    unfold simdPartsEntriesGo
    by_cases hEq : p = p0
    · subst hEq
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      apply List.mem_append_left
      cases isSingle with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map.mpr ⟨(t, p, (simdLane v0 t : ℤ)), extractTidPartSimd_mem p v0 ht, rfl⟩
      | true =>
        simp only [↓reduceIte]
        exact List.mem_map.mpr ⟨(t, (simdLane v0 t : ℤ)), extractTidsSimd_mem v0 ht, rfl⟩
    · apply List.mem_append_right
      have hgt : p0 < p := by omega
      have hsub : p - p0 = (p - (p0 + 1)) + 1 := by omega
      rw [hsub] at hget
      exact simdPartsEntriesGo_mem tids isSingle vs (p0 + 1) p t v (by omega) (by simpa using hget) ht

/-- Exact evaluated address profile for one shared access at one parity `r ∈ {0, 1}`:
- `constAddr z`: every `(t, p)` accesses the exact same address `z`
- `byTid tbl`: depends on `t` only (`tbl` maps `t ↦ z`)
- `byTidPart tbl`: depends on `(t, p)` (`tbl` maps `(t, p) ↦ z`)
- `simdParts vs tids isSingle`: compact packed SIMD words `vs` (1 word per part), unpacked lazily only for exact checks. -/
inductive AddrProfile where
  | constAddr (z : ℤ)
  | byTid (tbl : List (Nat × ℤ))
  | byTidPart (tbl : List (Nat × Nat × ℤ))
  | simdParts (vs : List Nat) (tids : List Nat) (isSingle : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Compute an `AddrProfile` for `a` over `tids` at parity `par?`. -/
def buildAddrProfile (constAtoms : List (SymTerm × ℤ)) (tmapVals : List (Nat × ℤ))
    (tids : List Nat) (a : SharedAccessSummary) (par? : Option Nat) (fuel : Nat) :
    Option AddrProfile :=
  if !mentionsTid a.addr && !mentionsPart a.addr then
    match evalAddrPar constAtoms tmapVals 0 0 par? fuel a.addr with
    | some (.exact z) => some (.constAddr z)
    | _ => none
  else if !mentionsPart a.addr then
    let rec goT : List Nat → Option (List (Nat × ℤ))
      | [] => some []
      | t :: rest =>
        match evalAddrPar constAtoms tmapVals t 0 par? fuel a.addr, goT rest with
        | some (.exact z), some rs => some ((t, z) :: rs)
        | _, _ => none
    (goT tids).map .byTid
  else
    let rec goTP : List Nat → Option (List (Nat × Nat × ℤ))
      | [] => some []
      | t :: rest =>
        let rec goP : List Nat → Option (List (Nat × Nat × ℤ))
          | [] => some []
          | p :: ps =>
            match evalAddrPar constAtoms tmapVals t p par? fuel a.addr, goP ps with
            | some (.exact z), some rs => some ((t, p, z) :: rs)
            | _, _ => none
        match goP (List.range a.parts), goTP rest with
        | some r1, some r2 => some (r1 ++ r2)
        | _, _ => none
    (goTP tids).map .byTidPart

def AddrProfile.addrs : AddrProfile → List ℤ
  | .constAddr z => [z]
  | .byTid tbl => tbl.map (·.2)
  | .byTidPart tbl => tbl.map (·.2.2)
  | .simdParts vs tids isSingle => (simdPartsEntriesGo tids isSingle 0 vs).map (·.2.2)

/-- Minimum and maximum base address `(lo, hi)` of an `AddrProfile` (O(n) pure-`Nat` for `.simdParts`). -/
def AddrProfile.minMax : AddrProfile → Option (ℤ × ℤ)
  | .constAddr z => some (z, z)
  | .simdParts vs tids _ => (simdPartsMinMax vs tids).map fun (lo, hi) => ((lo : ℤ), (hi : ℤ))
  | .byTid tbl =>
    match tbl.map (·.2) with
    | [] => none
    | z0 :: rest => some (rest.foldl min z0, rest.foldl max z0)
  | .byTidPart tbl =>
    match tbl.map (·.2.2) with
    | [] => none
    | z0 :: rest => some (rest.foldl min z0, rest.foldl max z0)

/-- Bounding interval `(lo, hi)` (`[lo, hi)` in bytes) of an `AddrProfile` with access width `bytes > 0`. -/
def AddrProfile.bbox (prof : AddrProfile) (bytes : Nat) : Option (ℤ × ℤ) :=
  if bytes == 0 then none
  else
    match prof.minMax with
    | none => none
    | some (lo, hi) =>
      let hiEnd := hi + (bytes : ℤ)
      if 0 ≤ lo && hiEnd ≤ 4294967296 then some (lo, hiEnd) else none

private theorem evalAddrPar_indep_tid (constAtoms : List (SymTerm × ℤ)) (tmapVals : List (Nat × ℤ))
    {t₁ t₂ part : Nat} {par? : Option Nat} :
    ∀ (fuel : Nat) (e : SymTerm), mentionsTid e = false →
      evalAddrPar constAtoms tmapVals t₁ part par? fuel e =
      evalAddrPar constAtoms tmapVals t₂ part par? fuel e
  | 0, _, _ => rfl
  | fuel + 1, e, hm => by
    unfold evalAddrPar
    rcases hfind : constAtoms.find? (fun p => symTermEq p.1 e) with _ | ⟨k, v⟩
    · simp only [hfind]
      cases e with
      | const _ | unknown => rfl
      | var v =>
        cases v with
        | tid => simp [mentionsTid] at hm
        | iter d => cases d <;> rfl
        | _ => rfl
      | app1 f a =>
        simp only [mentionsTid] at hm
        have ha := evalAddrPar_indep_tid constAtoms tmapVals (t₁ := t₁) (t₂ := t₂) (part := part) (par? := par?) fuel a hm
        simp only [ha]
      | app2 f a b =>
        simp only [mentionsTid, Bool.or_eq_false_iff] at hm
        have ha := evalAddrPar_indep_tid constAtoms tmapVals (t₁ := t₁) (t₂ := t₂) (part := part) (par? := par?) fuel a hm.1
        have hb := evalAddrPar_indep_tid constAtoms tmapVals (t₁ := t₁) (t₂ := t₂) (part := part) (par? := par?) fuel b hm.2
        simp only [ha, hb]
      | app3 f a b c =>
        simp only [mentionsTid, Bool.or_eq_false_iff] at hm
        have ha := evalAddrPar_indep_tid constAtoms tmapVals (t₁ := t₁) (t₂ := t₂) (part := part) (par? := par?) fuel a hm.1.1
        have hb := evalAddrPar_indep_tid constAtoms tmapVals (t₁ := t₁) (t₂ := t₂) (part := part) (par? := par?) fuel b hm.1.2
        have hc := evalAddrPar_indep_tid constAtoms tmapVals (t₁ := t₁) (t₂ := t₂) (part := part) (par? := par?) fuel c hm.2
        cases f <;> simp only [ha, hb, hc]
    · simp only [hfind]

private theorem evalAddrPar_indep_part (constAtoms : List (SymTerm × ℤ)) (tmapVals : List (Nat × ℤ))
    {t p₁ p₂ : Nat} {par? : Option Nat} :
    ∀ (fuel : Nat) (e : SymTerm), mentionsPart e = false →
      evalAddrPar constAtoms tmapVals t p₁ par? fuel e =
      evalAddrPar constAtoms tmapVals t p₂ par? fuel e
  | 0, _, _ => rfl
  | fuel + 1, e, hm => by
    unfold evalAddrPar
    rcases hfind : constAtoms.find? (fun p => symTermEq p.1 e) with _ | ⟨k, v⟩
    · simp only [hfind]
      cases e with
      | const _ | unknown => rfl
      | var v =>
        cases v with
        | accessPart => simp [mentionsPart] at hm
        | iter d => cases d <;> rfl
        | _ => rfl
      | app1 f a =>
        simp only [mentionsPart] at hm
        have ha := evalAddrPar_indep_part constAtoms tmapVals (t := t) (p₁ := p₁) (p₂ := p₂) (par? := par?) fuel a hm
        simp only [ha]
      | app2 f a b =>
        simp only [mentionsPart, Bool.or_eq_false_iff] at hm
        have ha := evalAddrPar_indep_part constAtoms tmapVals (t := t) (p₁ := p₁) (p₂ := p₂) (par? := par?) fuel a hm.1
        have hb := evalAddrPar_indep_part constAtoms tmapVals (t := t) (p₁ := p₁) (p₂ := p₂) (par? := par?) fuel b hm.2
        simp only [ha, hb]
      | app3 f a b c =>
        simp only [mentionsPart, Bool.or_eq_false_iff] at hm
        have ha := evalAddrPar_indep_part constAtoms tmapVals (t := t) (p₁ := p₁) (p₂ := p₂) (par? := par?) fuel a hm.1.1
        have hb := evalAddrPar_indep_part constAtoms tmapVals (t := t) (p₁ := p₁) (p₂ := p₂) (par? := par?) fuel b hm.1.2
        have hc := evalAddrPar_indep_part constAtoms tmapVals (t := t) (p₁ := p₁) (p₂ := p₂) (par? := par?) fuel c hm.2
        cases f <;> simp only [ha, hb, hc]
    · simp only [hfind]

/-- Soundness of `buildAddrProfile`: for any active `(t, p)` with `t ∈ tids` and `p < a.parts`,
the evaluated address `z` matches `prof` at `(t, p)`. -/
def AddrProfile.Contains (prof : AddrProfile) (t p : Nat) (z : ℤ) : Prop :=
  match prof with
  | .constAddr c => z = c
  | .byTid tbl => (t, z) ∈ tbl
  | .byTidPart tbl => (t, p, z) ∈ tbl
  | .simdParts vs tids isSingle =>
    ∃ v, (if isSingle then vs[0]? else vs[p]?) = some v ∧ t ∈ tids ∧ z = (simdLane v t : ℤ)

theorem buildAddrProfile_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {constAtoms : List (SymTerm × ℤ)} {tmapVals : List (Nat × ℤ)}
    {tids : List Nat} {a : SharedAccessSummary} {par? : Option Nat} {fuel : Nat} {prof : AddrProfile}
    {t p : Nat} {addr : ℤ}
    (hbuild : buildAddrProfile constAtoms tmapVals tids a par? fuel = some prof)
    (htMem : t ∈ tids) (hpLt : p < a.parts)
    (hatoms : ConstAtomsSound env M₀ constAtoms)
    (htid : env .tid = some (.int (t : ℤ)))
    (hpart : env .accessPart = some (.int (p : ℤ)))
    (hiter : ∀ r, par? = some r → ∃ k : Nat, env (.iter 0) = some (.int (k : ℤ)) ∧ k % 2 = r)
    (htmaps : ∀ q ∈ tmapVals, env (.tmapBytes q.1) = some (.int q.2))
    (hev : evalInt env M₀ a.addr = some addr) :
    prof.Contains t p addr := by
  unfold buildAddrProfile at hbuild
  by_cases h1 : (!mentionsTid a.addr && !mentionsPart a.addr) = true
  · rw [if_pos h1] at hbuild
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    cases he : evalAddrPar constAtoms tmapVals 0 0 par? fuel a.addr with
    | none => rw [he] at hbuild; cases hbuild
    | some av =>
      rw [he] at hbuild
      cases av with
      | parity _ => cases hbuild
      | exact c =>
        injection hbuild with hprof; subst hprof
        have he' : evalAddrPar constAtoms tmapVals t p par? fuel a.addr = some (.exact c) := by
          rw [evalAddrPar_indep_tid constAtoms tmapVals (t₂ := 0) fuel a.addr h1.1,
              evalAddrPar_indep_part constAtoms tmapVals (p₂ := 0) fuel a.addr h1.2, he]
        obtain ⟨z, hz, hzEq⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel a.addr (.exact c) he'
        rw [hev, Option.some.injEq] at hz
        rw [AddrVal.Holds] at hzEq
        exact hz.trans hzEq
  · rw [if_neg h1] at hbuild
    by_cases h2 : (!mentionsPart a.addr) = true
    · rw [if_pos h2] at hbuild
      simp only [Bool.not_eq_true'] at h2
      cases hgo : buildAddrProfile.goT constAtoms tmapVals a par? fuel tids with
      | none => rw [hgo] at hbuild; cases hbuild
      | some tbl =>
        rw [hgo] at hbuild; simp only [Option.map_some, Option.some.injEq] at hbuild; subst hbuild
        have hmemGo : ∀ (ts : List Nat) (res : List (Nat × ℤ)),
            buildAddrProfile.goT constAtoms tmapVals a par? fuel ts = some res →
            t ∈ ts → ∃ c, evalAddrPar constAtoms tmapVals t 0 par? fuel a.addr = some (.exact c) ∧ (t, c) ∈ res := by
          intro ts
          induction ts with
          | nil => intro _ _ ht; cases ht
          | cons hd tl ih =>
            intro res hres ht
            unfold buildAddrProfile.goT at hres
            cases he : evalAddrPar constAtoms tmapVals hd 0 par? fuel a.addr with
            | none => rw [he] at hres; cases hres
            | some av =>
              cases av with
              | parity _ => rw [he] at hres; cases hres
              | exact c =>
                cases hr : buildAddrProfile.goT constAtoms tmapVals a par? fuel tl with
                | none => rw [he, hr] at hres; cases hres
                | some rs =>
                  rw [he, hr] at hres; injection hres with hres'; subst hres'
                  rcases List.mem_cons.mp ht with rfl | htl
                  · exact ⟨c, he, List.mem_cons_self⟩
                  · obtain ⟨c', he', hm'⟩ := ih rs hr htl
                    exact ⟨c', he', List.mem_cons_of_mem _ hm'⟩
        obtain ⟨c, he, hmem⟩ := hmemGo tids tbl hgo htMem
        have he' : evalAddrPar constAtoms tmapVals t p par? fuel a.addr = some (.exact c) := by
          rw [evalAddrPar_indep_part constAtoms tmapVals (p₂ := 0) fuel a.addr h2, he]
        obtain ⟨z, hz, hzEq⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel a.addr (.exact c) he'
        rw [hev, Option.some.injEq] at hz
        rw [AddrVal.Holds] at hzEq
        have hac : addr = c := hz.trans hzEq
        rw [hac]; exact hmem
    · rw [if_neg h2] at hbuild
      cases hgo : buildAddrProfile.goTP constAtoms tmapVals a par? fuel tids with
      | none => rw [hgo] at hbuild; cases hbuild
      | some tbl =>
        rw [hgo] at hbuild; simp only [Option.map_some, Option.some.injEq] at hbuild; subst hbuild
        have hmemP : ∀ (t0 : Nat) (ps : List Nat) (res : List (Nat × Nat × ℤ)),
            buildAddrProfile.goTP.goP constAtoms tmapVals a par? fuel t0 ps = some res →
            p ∈ ps → ∃ c, evalAddrPar constAtoms tmapVals t0 p par? fuel a.addr = some (.exact c) ∧ (t0, p, c) ∈ res := by
          intro t0 ps
          induction ps with
          | nil => intro _ _ hp; cases hp
          | cons hd tl ih =>
            intro res hres hp
            unfold buildAddrProfile.goTP.goP at hres
            cases he : evalAddrPar constAtoms tmapVals t0 hd par? fuel a.addr with
            | none => rw [he] at hres; cases hres
            | some av =>
              cases av with
              | parity _ => rw [he] at hres; cases hres
              | exact c =>
                cases hr : buildAddrProfile.goTP.goP constAtoms tmapVals a par? fuel t0 tl with
                | none => rw [he, hr] at hres; cases hres
                | some rs =>
                  rw [he, hr] at hres; injection hres with hres'; subst hres'
                  rcases List.mem_cons.mp hp with rfl | htl
                  · exact ⟨c, he, List.mem_cons_self⟩
                  · obtain ⟨c', he', hm'⟩ := ih rs hr htl
                    exact ⟨c', he', List.mem_cons_of_mem _ hm'⟩
        have hmemTP : ∀ (ts : List Nat) (res : List (Nat × Nat × ℤ)),
            buildAddrProfile.goTP constAtoms tmapVals a par? fuel ts = some res →
            t ∈ ts → ∃ c, evalAddrPar constAtoms tmapVals t p par? fuel a.addr = some (.exact c) ∧ (t, p, c) ∈ res := by
          intro ts
          induction ts with
          | nil => intro _ _ ht; cases ht
          | cons hd tl ih =>
            intro res hres ht
            unfold buildAddrProfile.goTP at hres
            cases hr1 : buildAddrProfile.goTP.goP constAtoms tmapVals a par? fuel hd (List.range a.parts) with
            | none => rw [hr1] at hres; cases hres
            | some r1 =>
              cases hr2 : buildAddrProfile.goTP constAtoms tmapVals a par? fuel tl with
              | none => rw [hr1, hr2] at hres; cases hres
              | some r2 =>
                rw [hr1, hr2] at hres; injection hres with hres'; subst hres'
                rcases List.mem_cons.mp ht with rfl | htl
                · obtain ⟨c, he, hm⟩ := hmemP t (List.range a.parts) r1 hr1 (List.mem_range.mpr hpLt)
                  exact ⟨c, he, List.mem_append_left _ hm⟩
                · obtain ⟨c, he, hm⟩ := ih r2 hr2 htl
                  exact ⟨c, he, List.mem_append_right _ hm⟩
        obtain ⟨c, he, hmem⟩ := hmemTP tids tbl hgo htMem
        obtain ⟨z, hz, hzEq⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel a.addr (.exact c) he
        rw [hev, Option.some.injEq] at hz
        rw [AddrVal.Holds] at hzEq
        have hac : addr = c := hz.trans hzEq
        rw [hac]; exact hmem

private theorem foldl_min_le : ∀ (xs : List ℤ) (acc : ℤ),
    xs.foldl min acc ≤ acc ∧ ∀ z ∈ xs, xs.foldl min acc ≤ z
  | [], acc => ⟨le_refl _, fun _ h => by cases h⟩
  | x :: xs, acc => by
    have ⟨h1, h2⟩ := foldl_min_le xs (min acc x)
    refine ⟨le_trans h1 (min_le_left _ _), fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | htl
    · exact le_trans h1 (min_le_right _ _)
    · exact h2 z htl

private theorem le_foldl_max : ∀ (xs : List ℤ) (acc : ℤ),
    acc ≤ xs.foldl max acc ∧ ∀ z ∈ xs, z ≤ xs.foldl max acc
  | [], acc => ⟨le_refl _, fun _ h => by cases h⟩
  | x :: xs, acc => by
    have ⟨h1, h2⟩ := le_foldl_max xs (max acc x)
    refine ⟨le_trans (le_max_left _ _) h1, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | htl
    · exact le_trans (le_max_right _ _) h1
    · exact h2 z htl

theorem AddrProfile.minMax_sound {prof : AddrProfile} {lo hi z : ℤ} {t p : Nat}
    (hm : prof.minMax = some (lo, hi)) (hc : prof.Contains t p z) :
    lo ≤ z ∧ z ≤ hi := by
  cases prof with
  | constAddr c =>
    simp only [AddrProfile.minMax, Option.some.injEq, Prod.mk.injEq] at hm
    simp only [AddrProfile.Contains] at hc
    obtain ⟨rfl, rfl⟩ := hm; subst hc; exact ⟨le_refl _, le_refl _⟩
  | simdParts vs tids isSingle =>
    simp only [AddrProfile.minMax, Option.map_eq_some_iff] at hm
    obtain ⟨⟨loN, hiN⟩, hsm, hpair⟩ := hm
    injection hpair with hlo hhi; subst hlo hhi
    obtain ⟨v, hvGet, htMem, rfl⟩ := hc
    have hvMem : v ∈ vs := by
      split_ifs at hvGet with hs
      · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hvGet
        rw [← heq]; exact List.getElem_mem hlt
      · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hvGet
        rw [← heq]; exact List.getElem_mem hlt
    have ⟨h1, h2⟩ := simdPartsMinMax_sound hsm v hvMem t htMem
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  | byTid tbl =>
    unfold AddrProfile.minMax at hm; dsimp only at hm
    have hmemZ : z ∈ tbl.map (·.2) := List.mem_map.mpr ⟨(t, z), hc, rfl⟩
    cases hzs : tbl.map (·.2) with
    | nil => rw [hzs] at hmemZ; cases hmemZ
    | cons z0 rest =>
      rw [hzs] at hm hmemZ; injection hm with hp; injection hp with hlo hhi; subst hlo hhi
      have ⟨hmin0, hminR⟩ := foldl_min_le rest z0
      have ⟨hmax0, hmaxR⟩ := le_foldl_max rest z0
      rcases List.mem_cons.mp hmemZ with rfl | htl
      · exact ⟨hmin0, hmax0⟩
      · exact ⟨hminR z htl, hmaxR z htl⟩
  | byTidPart tbl =>
    unfold AddrProfile.minMax at hm; dsimp only at hm
    have hmemZ : z ∈ tbl.map (·.2.2) := List.mem_map.mpr ⟨(t, p, z), hc, rfl⟩
    cases hzs : tbl.map (·.2.2) with
    | nil => rw [hzs] at hmemZ; cases hmemZ
    | cons z0 rest =>
      rw [hzs] at hm hmemZ; injection hm with hp; injection hp with hlo hhi; subst hlo hhi
      have ⟨hmin0, hminR⟩ := foldl_min_le rest z0
      have ⟨hmax0, hmaxR⟩ := le_foldl_max rest z0
      rcases List.mem_cons.mp hmemZ with rfl | htl
      · exact ⟨hmin0, hmax0⟩
      · exact ⟨hminR z htl, hmaxR z htl⟩

theorem AddrProfile.bbox_sound {prof : AddrProfile} {bytes : Nat} {lo hi z : ℤ} {t p : Nat}
    (hb : prof.bbox bytes = some (lo, hi)) (hc : prof.Contains t p z) :
    0 ≤ lo ∧ lo ≤ z ∧ z + (bytes : ℤ) ≤ hi ∧ hi ≤ 4294967296 := by
  unfold AddrProfile.bbox at hb
  by_cases hb0 : (bytes == 0) = true
  · rw [if_pos hb0] at hb; cases hb
  · rw [if_neg hb0] at hb
    cases hm : prof.minMax with
    | none => rw [hm] at hb; cases hb
    | some mm =>
      rcases mm with ⟨lo0, hi0⟩
      rw [hm] at hb; dsimp only at hb
      split_ifs at hb with hrng
      injection hb with hp; injection hp with hlo hhi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
      have ⟨h1, h2⟩ := AddrProfile.minMax_sound hm hc
      refine ⟨hlo ▸ hrng.1, hlo ▸ h1, ?_, hhi ▸ hrng.2⟩; omega

/-- Decidable check that two bounding boxes `[lo₁, hi₁)` and `[lo₂, hi₂)` are disjoint. -/
def checkBboxDisjoint (b₁ b₂ : ℤ × ℤ) : Bool :=
  decide (b₁.2 ≤ b₂.1 ∨ b₂.2 ≤ b₁.1)

private theorem disjointMod_of_intervals_ld {a₁ a₂ : ℤ} {b₁ b₂ : Nat}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h0₁ : 0 ≤ a₁) (htop₁ : a₁ + (b₁ : ℤ) ≤ 4294967296)
    (h0₂ : 0 ≤ a₂) (htop₂ : a₂ + (b₂ : ℤ) ≤ 4294967296)
    (hsep : a₁ + (b₁ : ℤ) ≤ a₂ ∨ a₂ + (b₂ : ℤ) ≤ a₁) :
    DisjointMod 4294967296 a₁ b₁ a₂ b₂ :=
  disjointMod_of_spanRange (lo₁ := a₁) (hi₁ := a₁ + b₁ - 1)
    (lo₂ := a₂) (hi₂ := a₂ + b₂ - 1) h0₁ (by omega) ⟨le_refl _, le_refl _⟩ (by omega)
    h0₂ (by omega) ⟨le_refl _, le_refl _⟩ (by omega) (by omega)

/-- Bounding-box validity predicate for an `AddrProfile` (decidable in O(1) via SWAR `simdInRangeTids`). -/
def AddrProfile.BboxValid (prof : AddrProfile) (bytes : Nat) (bb : ℤ × ℤ) : Prop :=
  0 < bytes ∧ 0 ≤ bb.1 ∧ bb.2 ≤ 4294967296 ∧
  ∀ t p z, prof.Contains t p z → bb.1 ≤ z ∧ z + (bytes : ℤ) ≤ bb.2

/-- O(1) SWAR-accelerated bounding-box check for `AddrProfile` (zero thread loop for `.simdParts`). -/
def AddrProfile.checkBboxFast (sc : SimdConsts) (prof : AddrProfile) (bytes : Nat) (bb : ℤ × ℤ) : Bool :=
  if bytes == 0 then false
  else
    match prof with
    | .constAddr z =>
      decide (0 ≤ z ∧ z + (bytes : ℤ) ≤ 4294967296) && z == bb.1 && z + (bytes : ℤ) == bb.2
    | .simdParts vs tids _ =>
      let hiBase := bb.2 - (bytes : ℤ)
      match bb.1, hiBase with
      | .ofNat loN, .ofNat hiN =>
        decide (loN ≤ hiN ∧ bb.2 ≤ 4294967296) &&
        vs.all (fun v => simdInRangeTids sc v tids loN hiN)
      | _, _ => false
    | _ => prof.bbox bytes == some bb

theorem AddrProfile.checkBboxFast_sound {ntid : Nat} {prof : AddrProfile} {bytes : Nat} {bb : ℤ × ℤ}
    (h : prof.checkBboxFast (mkSimdConsts ntid) bytes bb = true) :
    prof.BboxValid bytes bb := by
  unfold AddrProfile.checkBboxFast at h
  by_cases hb0 : (bytes == 0) = true
  · rw [if_pos hb0] at h; cases h
  · rw [if_neg hb0] at h
    have hpos : 0 < bytes := by
      have : bytes ≠ 0 := fun h0 => hb0 (beq_iff_eq.mpr h0); omega
    cases prof with
    | constAddr z =>
      dsimp only at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨h0, htop⟩, h1⟩, h2⟩ := h
      refine ⟨hpos, h1 ▸ h0, h2 ▸ htop, fun _ _ w hw => ?_⟩
      simp only [AddrProfile.Contains] at hw; subst hw; omega
    | simdParts vs tids isSingle =>
      dsimp only at h
      cases hlo : bb.1 with
      | negSucc _ => rw [hlo] at h; cases h
      | ofNat loN =>
        cases hhi : bb.2 - (bytes : ℤ) with
        | negSucc _ => rw [hlo, hhi] at h; cases h
        | ofNat hiN =>
          rw [hlo, hhi] at h; dsimp only at h
          have hlo' : bb.1 = (loN : ℤ) := hlo
          have hhi' : bb.2 - (bytes : ℤ) = (hiN : ℤ) := hhi
          obtain ⟨hrngB, hall⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨hleN, htop⟩ := decide_eq_true_eq.mp hrngB
          refine ⟨hpos, by omega, htop, fun t p z hc => ?_⟩
          obtain ⟨v, hvGet, htMem, rfl⟩ := hc
          have hvMem : v ∈ vs := by
            split_ifs at hvGet
            · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hvGet; rw [← heq]; exact List.getElem_mem hlt
            · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hvGet; rw [← heq]; exact List.getElem_mem hlt
          have hvOk := List.all_eq_true.mp hall v hvMem
          have ⟨h1, h2⟩ := simdInRangeTids_sound hvOk t htMem
          omega
    | byTid tbl =>
      have hb : (AddrProfile.byTid tbl).bbox bytes = some bb := beq_iff_eq.mp h
      have h0 : 0 ≤ bb.1 ∧ bb.2 ≤ 4294967296 := by
        unfold AddrProfile.bbox at hb; rw [if_neg hb0] at hb
        cases hm : (AddrProfile.byTid tbl).minMax with
        | none => rw [hm] at hb; cases hb
        | some mm =>
          rw [hm] at hb; dsimp only at hb; split_ifs at hb with hrng
          injection hb with hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
          rw [← hp]; exact hrng
      refine ⟨hpos, h0.1, h0.2, fun t p z hc => ?_⟩
      have hs := AddrProfile.bbox_sound hb hc; exact ⟨hs.2.1, hs.2.2.1⟩
    | byTidPart tbl =>
      have hb : (AddrProfile.byTidPart tbl).bbox bytes = some bb := beq_iff_eq.mp h
      have h0 : 0 ≤ bb.1 ∧ bb.2 ≤ 4294967296 := by
        unfold AddrProfile.bbox at hb; rw [if_neg hb0] at hb
        cases hm : (AddrProfile.byTidPart tbl).minMax with
        | none => rw [hm] at hb; cases hb
        | some mm =>
          rw [hm] at hb; dsimp only at hb; split_ifs at hb with hrng
          injection hb with hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
          rw [← hp]; exact hrng
      refine ⟨hpos, h0.1, h0.2, fun t p z hc => ?_⟩
      have hs := AddrProfile.bbox_sound hb hc; exact ⟨hs.2.1, hs.2.2.1⟩

theorem disjointMod_of_bboxValid {prof₁ prof₂ : AddrProfile} {bytes₁ bytes₂ : Nat}
    {b₁ b₂ : ℤ × ℤ} {t₁ p₁ t₂ p₂ : Nat} {a₁ a₂ : ℤ}
    (hb₁ : prof₁.BboxValid bytes₁ b₁) (hb₂ : prof₂.BboxValid bytes₂ b₂)
    (hc₁ : prof₁.Contains t₁ p₁ a₁) (hc₂ : prof₂.Contains t₂ p₂ a₂)
    (hdisj : checkBboxDisjoint b₁ b₂ = true) :
    DisjointMod 4294967296 a₁ bytes₁ a₂ bytes₂ := by
  obtain ⟨hp1, h01, ht1, hall1⟩ := hb₁
  obtain ⟨hp2, h02, ht2, hall2⟩ := hb₂
  have ⟨hlo₁, hhi₁⟩ := hall1 t₁ p₁ a₁ hc₁
  have ⟨hlo₂, hhi₂⟩ := hall2 t₂ p₂ a₂ hc₂
  have hd : b₁.2 ≤ b₂.1 ∨ b₂.2 ≤ b₁.1 := decide_eq_true_eq.mp hdisj
  exact disjointMod_of_intervals_ld hp1 hp2 (by omega) (by omega) (by omega) (by omega) (by omega)

theorem disjointMod_of_bbox {prof₁ prof₂ : AddrProfile} {bytes₁ bytes₂ : Nat}
    {b₁ b₂ : ℤ × ℤ} {t₁ p₁ t₂ p₂ : Nat} {a₁ a₂ : ℤ}
    (hb₁ : prof₁.bbox bytes₁ = some b₁) (hb₂ : prof₂.bbox bytes₂ = some b₂)
    (hc₁ : prof₁.Contains t₁ p₁ a₁) (hc₂ : prof₂.Contains t₂ p₂ a₂)
    (hdisj : checkBboxDisjoint b₁ b₂ = true) :
    DisjointMod 4294967296 a₁ bytes₁ a₂ bytes₂ := by
  have hpos₁ : 0 < bytes₁ := by
    unfold AddrProfile.bbox at hb₁; by_cases h0 : bytes₁ = 0 <;> simp_all; omega
  have hpos₂ : 0 < bytes₂ := by
    unfold AddrProfile.bbox at hb₂; by_cases h0 : bytes₂ = 0 <;> simp_all; omega
  have ⟨h0₁, hlo₁, hhi₁, htop₁⟩ := AddrProfile.bbox_sound hb₁ hc₁
  have ⟨h0₂, hlo₂, hhi₂, htop₂⟩ := AddrProfile.bbox_sound hb₂ hc₂
  have hd : b₁.2 ≤ b₂.1 ∨ b₂.2 ≤ b₁.1 := decide_eq_true_eq.mp hdisj
  exact disjointMod_of_intervals_ld hpos₁ hpos₂ (by omega) (by omega) (by omega) (by omega) (by omega)

def AddrProfile.entries : AddrProfile → List (Option Nat × Option Nat × ℤ)
  | .constAddr z => [(none, none, z)]
  | .byTid tbl => tbl.map fun (t, z) => (some t, none, z)
  | .byTidPart tbl => tbl.map fun (t, pt, z) => (some t, some pt, z)
  | .simdParts vs tids isSingle => simdPartsEntriesGo tids isSingle 0 vs

def optNatEq : Option Nat → Option Nat → Bool
  | some a, some b => a == b
  | _, _ => false

/-- Quadratic exact fallback for `checkProfilesDisjoint`. -/
def checkProfilesDisjointQuad (prof₁ prof₂ : AddrProfile) (bytes₁ bytes₂ : Nat)
    (skipSameTid skipSameTP : Bool) : Bool :=
  prof₁.entries.all fun (t₁?, p₁?, z₁) =>
    prof₂.entries.all fun (t₂?, p₂?, z₂) =>
      let sameT := optNatEq t₁? t₂?
      let sameP := optNatEq p₁? p₂?
      if (skipSameTid && sameT) || (skipSameTP && sameT && sameP) then true
      else decide (0 ≤ z₁ ∧ z₁ + (bytes₁ : ℤ) ≤ 4294967296 ∧
                   0 ≤ z₂ ∧ z₂ + (bytes₂ : ℤ) ≤ 4294967296 ∧
                   (z₁ + (bytes₁ : ℤ) ≤ z₂ ∨ z₂ + (bytes₂ : ℤ) ≤ z₁))

private abbrev TaggedEntry := Option Nat × Option Nat × ℤ × Nat

private def mergeTaggedAux : Nat → List TaggedEntry → List TaggedEntry → List TaggedEntry
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x.2.2.1 ≤ y.2.2.1 then x :: mergeTaggedAux fuel xs (y :: ys)
    else y :: mergeTaggedAux fuel (x :: xs) ys

private def splitHalfAux {α : Type} : List α → List α → List α → List α × List α
  | [], l, r => (l, r)
  | [x], l, r => (x :: l, r)
  | x :: y :: rest, l, r => splitHalfAux rest (x :: l) (y :: r)

private def sortTaggedAux : Nat → List TaggedEntry → List TaggedEntry
  | 0, xs => xs
  | _, [] => []
  | _, [x] => [x]
  | fuel + 1, xs =>
    match splitHalfAux xs [] [] with
    | (a, b) => mergeTaggedAux 100000 (sortTaggedAux fuel a) (sortTaggedAux fuel b)

private def revTaggedK {β : Type} : List TaggedEntry → List TaggedEntry → (List TaggedEntry → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => revTaggedK xs (x :: acc) k

private theorem revTaggedK_eq {β : Type} : ∀ (xs acc : List TaggedEntry) (k : List TaggedEntry → β),
    revTaggedK xs acc k = k (xs.reverse ++ acc)
  | [], acc, k => by simp [revTaggedK]
  | x :: xs, acc, k => by
    unfold revTaggedK; rw [revTaggedK_eq xs (x :: acc) k]; simp [List.reverse_cons, List.append_assoc]

private def forceTaggedK {β : Type} : List TaggedEntry → List TaggedEntry → (List TaggedEntry → β) → β
  | [], acc, k => revTaggedK acc [] k
  | (t?, p?, z, b) :: xs, acc, k =>
    match z with
    | .ofNat n => forceNatK n fun n' => forceTaggedK xs ((t?, p?, .ofNat n', b) :: acc) k
    | .negSucc n => forceNatK n fun n' => forceTaggedK xs ((t?, p?, .negSucc n', b) :: acc) k

private theorem forceTaggedK_eq {β : Type} : ∀ (xs acc : List TaggedEntry) (k : List TaggedEntry → β),
    forceTaggedK xs acc k = k (acc.reverse ++ xs)
  | [], acc, k => by simp [forceTaggedK, revTaggedK_eq]
  | (t?, p?, z, b) :: xs, acc, k => by
    unfold forceTaggedK
    cases z with
    | ofNat n =>
      dsimp only; rw [forceNatK_eq, forceTaggedK_eq]; simp [List.reverse_cons, List.append_assoc]
    | negSucc n =>
      dsimp only; rw [forceNatK_eq, forceTaggedK_eq]; simp [List.reverse_cons, List.append_assoc]

private def sortTagged (xs : List TaggedEntry) : List TaggedEntry :=
  sortTaggedAux 16 xs

private theorem mem_mergeTaggedAux {x : TaggedEntry} : ∀ (fuel : Nat) (xs ys : List TaggedEntry),
    x ∈ xs ∨ x ∈ ys → x ∈ mergeTaggedAux fuel xs ys
  | 0, _, _, h => List.mem_append.mpr h
  | _ + 1, [], ys, h => by
    simp only [mergeTaggedAux]
    rcases h with h | h
    · cases h
    · exact h
  | _ + 1, a :: as, [], h => by
    simp only [mergeTaggedAux]
    rcases h with h | h
    · exact h
    · cases h
  | fuel + 1, a :: as, b :: bs, h => by
    unfold mergeTaggedAux
    split_ifs
    · rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergeTaggedAux fuel as (b :: bs) (Or.inl h1))
      · exact List.mem_cons_of_mem _ (mem_mergeTaggedAux fuel as (b :: bs) (Or.inr h))
    · rcases h with h | h
      · exact List.mem_cons_of_mem _ (mem_mergeTaggedAux fuel (a :: as) bs (Or.inl h))
      · rcases List.mem_cons.mp h with rfl | h1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergeTaggedAux fuel (a :: as) bs (Or.inr h1))

private theorem mem_splitHalfAux {α : Type} {x : α} :
    ∀ (xs l r : List α),
      (x ∈ xs ∨ x ∈ l ∨ x ∈ r) →
      x ∈ (splitHalfAux xs l r).1 ∨ x ∈ (splitHalfAux xs l r).2
  | [], l, r, h => by
    unfold splitHalfAux
    rcases h with hx | hl | hr
    · cases hx
    · exact Or.inl hl
    · exact Or.inr hr
  | [a], l, r, h => by
    unfold splitHalfAux
    rcases h with hx | hl | hr
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl List.mem_cons_self
      · cases hx'
    · exact Or.inl (List.mem_cons_of_mem _ hl)
    · exact Or.inr hr
  | a :: b :: rest, l, r, h => by
    unfold splitHalfAux
    apply mem_splitHalfAux rest (a :: l) (b :: r)
    rcases h with hx | hl | hr
    · rcases List.mem_cons.mp hx with rfl | h1
      · exact Or.inr (Or.inl List.mem_cons_self)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact Or.inl h2
    · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hl))
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hr))

private theorem mem_sortTaggedAux {x : TaggedEntry} : ∀ (fuel : Nat) (xs : List TaggedEntry),
    x ∈ xs → x ∈ sortTaggedAux fuel xs
  | 0, _, h => h
  | _ + 1, [], h => h
  | _ + 1, [_], h => h
  | fuel + 1, a :: b :: rest, h => by
    unfold sortTaggedAux
    have hsp := mem_splitHalfAux (a :: b :: rest) [] [] (Or.inl h)
    cases hpair : splitHalfAux (a :: b :: rest) [] [] with
    | mk l r =>
      rw [hpair] at hsp
      dsimp only
      apply mem_mergeTaggedAux
      rcases hsp with hL | hR
      · exact Or.inl (mem_sortTaggedAux fuel l hL)
      · exact Or.inr (mem_sortTaggedAux fuel r hR)

private def checkSortedStep (skipSameTid skipSameTP : Bool) (x y : TaggedEntry) : Bool :=
  let (t₁?, p₁?, z₁, b₁) := x
  let (t₂?, p₂?, z₂, b₂) := y
  decide (z₁ + (b₁ : ℤ) ≤ z₂) ||
  (decide (z₁ = z₂ ∧ b₁ = b₂) &&
    ((skipSameTid && optNatEq t₁? t₂?) || (skipSameTP && optNatEq t₁? t₂? && optNatEq p₁? p₂?)))

private def checkSortedChain (skipSameTid skipSameTP : Bool) : List TaggedEntry → Bool
  | [] => true
  | [(_, _, z₁, b₁)] => decide (0 ≤ z₁ ∧ z₁ + (b₁ : ℤ) ≤ 4294967296)
  | x :: y :: rest =>
    decide (0 ≤ x.2.2.1 ∧ x.2.2.1 + (x.2.2.2 : ℤ) ≤ 4294967296) &&
    checkSortedStep skipSameTid skipSameTP x y &&
    checkSortedChain skipSameTid skipSameTP (y :: rest)

private theorem optNatEq_trans {a b c : Option Nat}
    (h1 : optNatEq a b = true) (h2 : optNatEq b c = true) : optNatEq a c = true := by
  cases a <;> cases b <;> cases c <;> simp [optNatEq] at h1 h2 ⊢
  omega

private theorem checkSortedChain_head_all {skipSameTid skipSameTP : Bool} :
    ∀ (x : TaggedEntry) (xs : List TaggedEntry),
      checkSortedChain skipSameTid skipSameTP (x :: xs) = true →
      (0 ≤ x.2.2.1 ∧ x.2.2.1 + (x.2.2.2 : ℤ) ≤ 4294967296) ∧
      ∀ y ∈ xs,
        (0 ≤ y.2.2.1 ∧ y.2.2.1 + (y.2.2.2 : ℤ) ≤ 4294967296) ∧
        checkSortedStep skipSameTid skipSameTP x y = true := by
  intro x xs
  induction xs generalizing x with
  | nil =>
    intro h; unfold checkSortedChain at h
    exact ⟨decide_eq_true_eq.mp h, fun _ hm => by cases hm⟩
  | cons z rest ih =>
    intro h
    unfold checkSortedChain at h
    obtain ⟨h1, hrec⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hxB, hxz⟩ := Bool.and_eq_true_iff.mp h1
    have hxRng := decide_eq_true_eq.mp hxB
    have ⟨hzRng, hall⟩ := ih z hrec
    refine ⟨hxRng, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨hzRng, hxz⟩
    · have ⟨hyRng, hzy⟩ := hall y hy'
      refine ⟨hyRng, ?_⟩
      rcases x with ⟨tx, px, zx, bx⟩
      rcases z with ⟨tz, pz, zz, bz⟩
      rcases y with ⟨ty, py, zy, by_⟩
      dsimp only [checkSortedStep] at hxz hzy ⊢
      rcases Bool.or_eq_true_iff.mp hxz with hlt1 | heq1
      · have hlt1' : zx + (bx : ℤ) ≤ zz := decide_eq_true_eq.mp hlt1
        have h2 : zz ≤ zy := by
          rcases Bool.or_eq_true_iff.mp hzy with hlt2 | heq2
          · have hlt2' : zz + (bz : ℤ) ≤ zy := decide_eq_true_eq.mp hlt2; omega
          · have heq2' : zz = zy ∧ bz = by_ := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp heq2).1; omega
        exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true_eq.mpr (by omega)))
      · obtain ⟨heq1zb, hsame1⟩ := Bool.and_eq_true_iff.mp heq1
        obtain ⟨hz1, hb1⟩ := decide_eq_true_eq.mp heq1zb
        rcases Bool.or_eq_true_iff.mp hzy with hlt2 | heq2
        · have hlt2' : zz + (bz : ℤ) ≤ zy := decide_eq_true_eq.mp hlt2
          exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true_eq.mpr (by omega)))
        · obtain ⟨heq2zb, hsame2⟩ := Bool.and_eq_true_iff.mp heq2
          obtain ⟨hz2, hb2⟩ := decide_eq_true_eq.mp heq2zb
          apply Bool.or_eq_true_iff.mpr; right
          apply Bool.and_eq_true_iff.mpr; refine ⟨decide_eq_true_eq.mpr ⟨hz1.trans hz2, hb1.trans hb2⟩, ?_⟩
          rcases Bool.or_eq_true_iff.mp hsame1 with hs1 | hsp1
          · obtain ⟨hst, hte1⟩ := Bool.and_eq_true_iff.mp hs1
            have hte2 : optNatEq tz ty = true := by
              rcases Bool.or_eq_true_iff.mp hsame2 with hs2 | hsp2
              · exact (Bool.and_eq_true_iff.mp hs2).2
              · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hsp2).1).2
            exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr ⟨hst, optNatEq_trans hte1 hte2⟩))
          · rcases Bool.or_eq_true_iff.mp hsame2 with hs2 | hsp2
            · obtain ⟨hst, hte2⟩ := Bool.and_eq_true_iff.mp hs2
              have hte1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hsp1).1).2
              exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr ⟨hst, optNatEq_trans hte1 hte2⟩))
            · obtain ⟨hsp1a, hpe1⟩ := Bool.and_eq_true_iff.mp hsp1
              obtain ⟨hsp, hte1⟩ := Bool.and_eq_true_iff.mp hsp1a
              obtain ⟨hsp2a, hpe2⟩ := Bool.and_eq_true_iff.mp hsp2
              obtain ⟨_, hte2⟩ := Bool.and_eq_true_iff.mp hsp2a
              exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
                ⟨Bool.and_eq_true_iff.mpr ⟨hsp, optNatEq_trans hte1 hte2⟩, optNatEq_trans hpe1 hpe2⟩))

private theorem checkSortedChain_pair {skipSameTid skipSameTP : Bool} :
    ∀ {xs : List TaggedEntry} {x y : TaggedEntry},
      checkSortedChain skipSameTid skipSameTP xs = true →
      x ∈ xs → y ∈ xs →
      (0 ≤ x.2.2.1 ∧ x.2.2.1 + (x.2.2.2 : ℤ) ≤ 4294967296) ∧
      (0 ≤ y.2.2.1 ∧ y.2.2.1 + (y.2.2.2 : ℤ) ≤ 4294967296) ∧
      (x = y ∨ checkSortedStep skipSameTid skipSameTP x y = true ∨ checkSortedStep skipSameTid skipSameTP y x = true) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hx; cases hx
  | cons hd tl ih =>
    intro x y hchk hx hy
    have ⟨hhd, hall⟩ := checkSortedChain_head_all hd tl hchk
    have htl : checkSortedChain skipSameTid skipSameTP tl = true := by
      cases tl with
      | nil => rfl
      | cons z rest =>
        unfold checkSortedChain at hchk; exact (Bool.and_eq_true_iff.mp hchk).2
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨hhd, hhd, Or.inl rfl⟩
      · have ⟨hyR, hstep⟩ := hall y hy'
        exact ⟨hhd, hyR, Or.inr (Or.inl hstep)⟩
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have ⟨hxR, hstep⟩ := hall x hx'
        exact ⟨hxR, hhd, Or.inr (Or.inr hstep)⟩
      · exact ih htl hx' hy'

/-- O(N) zero-allocation GMP bitmask disjointness fast-path for SIMD address profiles. -/
def checkProfilesDisjointSimd (base : Nat) (prof₁ prof₂ : AddrProfile) (bytes₁ bytes₂ : Nat)
    (skipSameTid skipSameTP : Bool) : Bool :=
  if Nat.beq bytes₁ 0 || !Nat.beq bytes₁ bytes₂ then false
  else
    match prof₁, prof₂ with
    | .simdParts vs₁ tids₁ isSingle₁, .simdParts vs₂ tids₂ isSingle₂ =>
      if (skipSameTid || (skipSameTP && !isSingle₁)) &&
         vs₁ == vs₂ && tids₁ == tids₂ && isSingle₁ == isSingle₂ then
        (simdPartsMaskGo base bytes₁ 8192 true tids₁ 0 vs₁).isSome
      else
        match simdPartsMaskGo base bytes₁ 8192 false tids₁ 0 vs₁ with
        | none => false
        | some m₁ =>
          match simdPartsMaskGo base bytes₁ 8192 false tids₂ 0 vs₂ with
          | none => false
          | some m₂ => Nat.beq (Nat.land m₁ m₂) 0
    | _, _ => false

private def simdDefaultBase (prof₁ prof₂ : AddrProfile) : Nat :=
  match prof₁, prof₂ with
  | .simdParts (v₁ :: _) (t₁ :: _) _, .simdParts (v₂ :: _) (t₂ :: _) _ =>
    let z₁ := simdLaneFast v₁ t₁
    let z₂ := simdLaneFast v₂ t₂
    let z := if Nat.ble z₁ z₂ then z₁ else z₂
    let b := Nat.sub z (Nat.mod z 4096)
    if Nat.ble 4096 b then Nat.sub b 4096 else 0
  | _, _ => 0

private theorem disjointMod_of_aligned_slots {base bytes z₁ z₂ : Nat}
    (hb : 0 < bytes)
    (hlo₁ : base ≤ z₁) (htop₁ : z₁ + bytes ≤ 4294967296) (hmod₁ : (z₁ - base) % bytes = 0)
    (hlo₂ : base ≤ z₂) (htop₂ : z₂ + bytes ≤ 4294967296) (hmod₂ : (z₂ - base) % bytes = 0)
    (hne : (z₁ - base) / bytes ≠ (z₂ - base) / bytes) :
    DisjointMod 4294967296 (z₁ : ℤ) bytes (z₂ : ℤ) bytes := by
  have heq₁ : z₁ = base + ((z₁ - base) / bytes) * bytes := by
    have hdm := Nat.div_add_mod (z₁ - base) bytes
    rw [hmod₁, Nat.add_zero, Nat.mul_comm] at hdm; omega
  have heq₂ : z₂ = base + ((z₂ - base) / bytes) * bytes := by
    have hdm := Nat.div_add_mod (z₂ - base) bytes
    rw [hmod₂, Nat.add_zero, Nat.mul_comm] at hdm; omega
  have hsep : (z₁ : ℤ) + (bytes : ℤ) ≤ (z₂ : ℤ) ∨ (z₂ : ℤ) + (bytes : ℤ) ≤ (z₁ : ℤ) := by
    set q₁ := (z₁ - base) / bytes
    set q₂ := (z₂ - base) / bytes
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left
      have h1 : (q₁ + 1) * bytes ≤ q₂ * bytes := Nat.mul_le_mul_right bytes hlt
      have : z₁ + bytes ≤ z₂ := by rw [heq₁, heq₂]; nlinarith
      omega
    · right
      have h1 : (q₂ + 1) * bytes ≤ q₁ * bytes := Nat.mul_le_mul_right bytes hgt
      have : z₂ + bytes ≤ z₁ := by rw [heq₁, heq₂]; nlinarith
      omega
  exact disjointMod_of_intervals_ld hb hb (by omega) (by omega) (by omega) (by omega) hsep

theorem disjointMod_of_checkProfilesDisjointSimd {base : Nat} {prof₁ prof₂ : AddrProfile}
    {bytes₁ bytes₂ : Nat} {skipSameTid skipSameTP : Bool} {t₁ p₁ t₂ p₂ : Nat} {a₁ a₂ : ℤ}
    (hchk : checkProfilesDisjointSimd base prof₁ prof₂ bytes₁ bytes₂ skipSameTid skipSameTP = true)
    (hc₁ : prof₁.Contains t₁ p₁ a₁) (hc₂ : prof₂.Contains t₂ p₂ a₂)
    (hneT : skipSameTid = true → t₁ ≠ t₂)
    (hneTP : skipSameTP = true → (t₁, p₁) ≠ (t₂, p₂)) :
    DisjointMod 4294967296 a₁ bytes₁ a₂ bytes₂ := by
  unfold checkProfilesDisjointSimd at hchk
  by_cases hbad : (Nat.beq bytes₁ 0 || !Nat.beq bytes₁ bytes₂) = true
  · rw [if_pos hbad] at hchk; cases hchk
  · rw [if_neg hbad] at hchk
    have hnb0 : Nat.beq bytes₁ 0 = false := by
      cases h : Nat.beq bytes₁ 0 with | false => rfl | true => exfalso; apply hbad; simp [h]
    have hbeqb : Nat.beq bytes₁ bytes₂ = true := by
      cases h : Nat.beq bytes₁ bytes₂ with | true => rfl | false => exfalso; apply hbad; simp [h]
    have hpos : 0 < bytes₁ := by
      have : bytes₁ ≠ 0 := fun h0 => by subst h0; cases hnb0
      omega
    have hbeq : bytes₁ = bytes₂ := Nat.eq_of_beq_eq_true hbeqb
    subst hbeq
    cases prof₁ with
    | constAddr _ | byTid _ | byTidPart _ => cases hchk
    | simdParts vs₁ tids₁ isSingle₁ =>
      cases prof₂ with
      | constAddr _ | byTid _ | byTidPart _ => cases hchk
      | simdParts vs₂ tids₂ isSingle₂ =>
        dsimp only at hchk
        obtain ⟨v₁, hv₁, ht₁, rfl⟩ := hc₁
        obtain ⟨v₂, hv₂, ht₂, rfl⟩ := hc₂
        have hv₁' : vs₁[if isSingle₁ = true then 0 else p₁]? = some v₁ := by
          cases isSingle₁ <;> simpa using hv₁
        have hv₂' : vs₂[if isSingle₂ = true then 0 else p₂]? = some v₂ := by
          cases isSingle₂ <;> simpa using hv₂
        by_cases hself : ((skipSameTid || (skipSameTP && !isSingle₁)) &&
            vs₁ == vs₂ && tids₁ == tids₂ && isSingle₁ == isSingle₂) = true
        · rw [if_pos hself] at hchk
          simp only [Bool.and_eq_true, beq_iff_eq] at hself
          obtain ⟨⟨⟨hskip, rfl⟩, rfl⟩, rfl⟩ := hself
          cases hm : simdPartsMaskGo base bytes₁ 8192 true tids₁ 0 vs₁ with
          | none => rw [hm] at hchk; cases hchk
          | some accOut =>
            have s := simdPartsMaskGo_sound vs₁ 0 accOut hm
            have h1 := s.2.1 _ v₁ hv₁' t₁ ht₁
            have h2 := s.2.1 _ v₂ hv₂' t₂ ht₂
            have hneIdx : t₁ ≠ t₂ ∨ (if isSingle₁ = true then 0 else p₁) ≠ (if isSingle₁ = true then 0 else p₂) := by
              rcases Bool.or_eq_true_iff.mp hskip with hst | hstp
              · exact Or.inl (hneT hst)
              · obtain ⟨hsp, hns⟩ := Bool.and_eq_true_iff.mp hstp
                have hisF : isSingle₁ = false := by cases isSingle₁ <;> simp_all
                simp only [hisF, Bool.false_eq_true, ↓reduceIte]
                have hnePair := hneTP hsp
                by_cases hteq : t₁ = t₂
                · right; intro hpeq; exact hnePair (by subst hteq hpeq; rfl)
                · exact Or.inl hteq
            have hslotNe := (s.2.2 rfl).2 _ v₁ _ v₂ t₁ t₂ hv₁' hv₂' ht₁ ht₂ hneIdx
            exact disjointMod_of_aligned_slots hpos h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 hslotNe
        · rw [if_neg hself] at hchk
          cases hm₁ : simdPartsMaskGo base bytes₁ 8192 false tids₁ 0 vs₁ with
          | none => rw [hm₁] at hchk; cases hchk
          | some m₁ =>
            rw [hm₁] at hchk; dsimp only at hchk
            cases hm₂ : simdPartsMaskGo base bytes₁ 8192 false tids₂ 0 vs₂ with
            | none => rw [hm₂] at hchk; cases hchk
            | some m₂ =>
              rw [hm₂] at hchk; dsimp only at hchk
              have hland0 : Nat.land m₁ m₂ = 0 := Nat.eq_of_beq_eq_true hchk
              have s₁ := simdPartsMaskGo_sound vs₁ 0 m₁ hm₁
              have s₂ := simdPartsMaskGo_sound vs₂ 0 m₂ hm₂
              have h1 := s₁.2.1 _ v₁ hv₁' t₁ ht₁
              have h2 := s₂.2.1 _ v₂ hv₂' t₂ ht₂
              have hslotNe : (simdLane v₁ t₁ - base) / bytes₁ ≠ (simdLane v₂ t₂ - base) / bytes₁ := by
                intro heq
                have hb1 := h1.2.2.2
                have hb2 := h2.2.2.2
                rw [← heq] at hb2
                have hzero : (m₁ &&& m₂).testBit ((simdLane v₁ t₁ - base) / bytes₁) = false := by
                  have : m₁ &&& m₂ = 0 := hland0
                  rw [this]; simp
                rw [Nat.testBit_and, hb1, hb2] at hzero; cases hzero
              exact disjointMod_of_aligned_slots hpos h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 hslotNe

/-- O(N) GMP bitmask fast-path + O(n log n) sort-and-sweep disjointness check with exact quadratic fallback. -/
def checkProfilesDisjoint (prof₁ prof₂ : AddrProfile) (bytes₁ bytes₂ : Nat)
    (skipSameTid skipSameTP : Bool) : Bool :=
  checkProfilesDisjointSimd (simdDefaultBase prof₁ prof₂) prof₁ prof₂ bytes₁ bytes₂ skipSameTid skipSameTP ||
  (decide (0 < bytes₁ ∧ 0 < bytes₂) &&
    (let es₁ := prof₁.entries.map fun (t?, p?, z) => (t?, p?, z, bytes₁)
     let es₂ := prof₂.entries.map fun (t?, p?, z) => (t?, p?, z, bytes₂)
     forceTaggedK (es₁ ++ es₂) [] (fun es =>
       forceTaggedK (sortTagged es) [] fun sorted =>
         checkSortedChain skipSameTid skipSameTP sorted) ||
     checkProfilesDisjointQuad prof₁ prof₂ bytes₁ bytes₂ skipSameTid skipSameTP))

private theorem mem_entries_of_contains (prof : AddrProfile) (t p : Nat) (z : ℤ)
    (hc : prof.Contains t p z) :
    ∃ (t? p? : Option Nat), (t?, p?, z) ∈ prof.entries ∧
      (∀ x, t? = some x → x = t) ∧ (∀ y, p? = some y → y = p) := by
  cases prof with
  | constAddr c =>
    simp only [AddrProfile.Contains] at hc; subst hc
    exact ⟨none, none, List.mem_cons_self, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | byTid tbl =>
    exact ⟨some t, none, List.mem_map.mpr ⟨(t, z), hc, rfl⟩,
      (fun _ h => (Option.some.inj h).symm), (fun _ h => by cases h)⟩
  | byTidPart tbl =>
    exact ⟨some t, some p, List.mem_map.mpr ⟨(t, p, z), hc, rfl⟩,
      (fun _ h => (Option.some.inj h).symm), (fun _ h => (Option.some.inj h).symm)⟩
  | simdParts vs tids isSingle =>
    obtain ⟨v, hvGet, htMem, rfl⟩ := hc
    cases isSingle with
    | true =>
      simp only [↓reduceIte] at hvGet
      exact ⟨some t, none,
        by simpa [AddrProfile.entries] using simdPartsEntriesGo_mem tids true vs 0 0 t v (Nat.zero_le 0) (by simpa using hvGet) htMem,
        (fun _ h => (Option.some.inj h).symm), (fun _ h => by cases h)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hvGet
      exact ⟨some t, some p,
        by simpa [AddrProfile.entries] using simdPartsEntriesGo_mem tids false vs 0 p t v (Nat.zero_le p) (by simpa using hvGet) htMem,
        (fun _ h => (Option.some.inj h).symm), (fun _ h => (Option.some.inj h).symm)⟩

private theorem count_splitHalfAux (u : TaggedEntry) : ∀ (xs l r : List TaggedEntry),
    (splitHalfAux xs l r).1.count u + (splitHalfAux xs l r).2.count u =
      xs.count u + l.count u + r.count u
  | [], l, r => by simp [splitHalfAux]
  | [a], l, r => by simp [splitHalfAux, List.count_cons]; omega
  | a :: b :: rest, l, r => by
    unfold splitHalfAux
    rw [count_splitHalfAux u rest (a :: l) (b :: r)]
    simp only [List.count_cons]
    omega

theorem disjointMod_of_checkProfilesDisjoint {prof₁ prof₂ : AddrProfile} {bytes₁ bytes₂ : Nat}
    {skipSameTid skipSameTP : Bool} {t₁ p₁ t₂ p₂ : Nat} {a₁ a₂ : ℤ}
    (hchk : checkProfilesDisjoint prof₁ prof₂ bytes₁ bytes₂ skipSameTid skipSameTP = true)
    (hc₁ : prof₁.Contains t₁ p₁ a₁) (hc₂ : prof₂.Contains t₂ p₂ a₂)
    (hneT : skipSameTid = true → t₁ ≠ t₂)
    (hneTP : skipSameTP = true → (t₁, p₁) ≠ (t₂, p₂)) :
    DisjointMod 4294967296 a₁ bytes₁ a₂ bytes₂ := by
  unfold checkProfilesDisjoint at hchk
  rcases Bool.or_eq_true_iff.mp hchk with hsimd | hchk
  · exact disjointMod_of_checkProfilesDisjointSimd hsimd hc₁ hc₂ hneT hneTP
  obtain ⟨hposB, hfastOrQuad⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨hpos₁, hpos₂⟩ := decide_eq_true_eq.mp hposB
  obtain ⟨t₁?, p₁?, hm₁, ht₁, hp₁⟩ := mem_entries_of_contains prof₁ t₁ p₁ a₁ hc₁
  obtain ⟨t₂?, p₂?, hm₂, ht₂, hp₂⟩ := mem_entries_of_contains prof₂ t₂ p₂ a₂ hc₂
  have hnotSkip : ((skipSameTid && optNatEq t₁? t₂?) ||
      (skipSameTP && optNatEq t₁? t₂? && optNatEq p₁? p₂?)) = false := by
    have hstF : skipSameTid = true → optNatEq t₁? t₂? = false := by
      intro hs
      cases ht1 : t₁? with | none => rfl | some x₁ =>
      cases ht2 : t₂? with | none => rfl | some x₂ =>
      have hx1 := ht₁ x₁ ht1; have hx2 := ht₂ x₂ ht2; have hne := hneT hs
      simp [optNatEq, beq_eq_false_iff_ne.mpr (show x₁ ≠ x₂ by omega)]
    have hstpF : skipSameTP = true → (optNatEq t₁? t₂? && optNatEq p₁? p₂?) = false := by
      intro hs
      cases ht1 : t₁? with | none => rfl | some x₁ =>
      cases ht2 : t₂? with | none => rfl | some x₂ =>
      cases hp1 : p₁? with | none => simp [optNatEq] | some y₁ =>
      cases hp2 : p₂? with | none => simp [optNatEq] | some y₂ =>
      have hx1 := ht₁ x₁ ht1; have hx2 := ht₂ x₂ ht2
      have hy1 := hp₁ y₁ hp1; have hy2 := hp₂ y₂ hp2
      have hne := hneTP hs
      by_cases hxe : x₁ = x₂
      · subst hxe
        have hye : y₁ ≠ y₂ := fun h => hne (by subst hx1 hx2 hy1 hy2 h; rfl)
        simp [optNatEq, beq_eq_false_iff_ne.mpr hye]
      · simp [optNatEq, beq_eq_false_iff_ne.mpr hxe]
    cases hs1 : skipSameTid <;> cases hs2 : skipSameTP
    · rfl
    · simp [hstpF hs2]
    · simp [hstF hs1]
    · simp [hstF hs1]
  have hnotSkipSym : ((skipSameTid && optNatEq t₂? t₁?) ||
      (skipSameTP && optNatEq t₂? t₁? && optNatEq p₂? p₁?)) = false := by
    have hsymT : optNatEq t₂? t₁? = optNatEq t₁? t₂? := by cases t₁? <;> cases t₂? <;> simp [optNatEq, eq_comm]
    have hsymP : optNatEq p₂? p₁? = optNatEq p₁? p₂? := by cases p₁? <;> cases p₂? <;> simp [optNatEq, eq_comm]
    rw [hsymT, hsymP]; exact hnotSkip
  rcases Bool.or_eq_true_iff.mp hfastOrQuad with hfast | hquad
  · simp only [forceTaggedK_eq, List.reverse_nil, List.nil_append] at hfast
    set es₁ := prof₁.entries.map fun (t?, p?, z) => (t?, p?, z, bytes₁)
    set es₂ := prof₂.entries.map fun (t?, p?, z) => (t?, p?, z, bytes₂)
    set e₁ : TaggedEntry := (t₁?, p₁?, a₁, bytes₁)
    set e₂ : TaggedEntry := (t₂?, p₂?, a₂, bytes₂)
    have hme₁ : e₁ ∈ sortTagged (es₁ ++ es₂) :=
      mem_sortTaggedAux _ _ (List.mem_append_left _ (List.mem_map.mpr ⟨(t₁?, p₁?, a₁), hm₁, rfl⟩))
    have hme₂ : e₂ ∈ sortTagged (es₁ ++ es₂) :=
      mem_sortTaggedAux _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨(t₂?, p₂?, a₂), hm₂, rfl⟩))
    have hstepDisj : checkSortedStep skipSameTid skipSameTP e₁ e₂ = true ∨ checkSortedStep skipSameTid skipSameTP e₂ e₁ = true := by
      have hgo : ∀ (l : List TaggedEntry) (u v : TaggedEntry),
          checkSortedChain skipSameTid skipSameTP l = true →
          (∃ pfx mid sfx, l = pfx ++ u :: mid ++ v :: sfx) →
          checkSortedStep skipSameTid skipSameTP u v = true := by
        intro l u v hcl ⟨pfx, mid, sfx, hlEq⟩
        subst hlEq
        induction pfx with
        | nil =>
          simp only [List.nil_append, List.cons_append] at hcl
          exact ((checkSortedChain_head_all u (mid ++ v :: sfx) hcl).2 v (List.mem_append_right _ List.mem_cons_self)).2
        | cons hd tl ih =>
          simp only [List.cons_append] at hcl
          have htl : checkSortedChain skipSameTid skipSameTP (tl ++ u :: mid ++ v :: sfx) = true := by
            cases hrest : tl ++ u :: mid ++ v :: sfx with
            | nil => rfl
            | cons _ _ =>
              rw [hrest] at hcl; unfold checkSortedChain at hcl; exact (Bool.and_eq_true_iff.mp hcl).2
          exact ih htl
      by_cases heq : e₁ = e₂
      · have hcnt_mergeAux : ∀ (u : TaggedEntry) (f : Nat) (xs ys : List TaggedEntry),
            (mergeTaggedAux f xs ys).count u = xs.count u + ys.count u := by
          intro u f
          induction f with
          | zero => intro xs ys; simp [mergeTaggedAux]
          | succ f ih =>
            intro xs ys
            match xs, ys with
            | [], ys => simp [mergeTaggedAux]
            | a :: as, [] => simp [mergeTaggedAux]
            | a :: as, b :: bs =>
              unfold mergeTaggedAux; split_ifs
              · simp only [List.count_cons, ih as (b :: bs)]; omega
              · simp only [List.count_cons, ih (a :: as) bs]; omega
        have hcnt_sort : ∀ (u : TaggedEntry) (f : Nat) (xs : List TaggedEntry),
            (sortTaggedAux f xs).count u = xs.count u := by
          intro u f
          induction f with
          | zero => intro xs; rfl
          | succ f ih =>
            intro xs
            match xs with
            | [] => rfl
            | [a] => rfl
            | a :: b :: rest =>
              unfold sortTaggedAux
              have hsp := count_splitHalfAux u (a :: b :: rest) [] []
              cases hpair : splitHalfAux (a :: b :: rest) [] [] with
              | mk l r =>
                rw [hpair] at hsp
                dsimp only at hsp ⊢
                rw [hcnt_mergeAux, ih, ih]
                simp only [List.count_nil, Nat.add_zero] at hsp
                exact hsp
        have hcnt2 : 2 ≤ (sortTagged (es₁ ++ es₂)).count e₁ := by
          unfold sortTagged; rw [hcnt_sort, List.count_append]
          have h1 : 1 ≤ es₁.count e₁ := List.count_pos_iff.mpr (List.mem_map.mpr ⟨(t₁?, p₁?, a₁), hm₁, rfl⟩)
          have h2 : 1 ≤ es₂.count e₁ := List.count_pos_iff.mpr (heq ▸ List.mem_map.mpr ⟨(t₂?, p₂?, a₂), hm₂, rfl⟩)
          omega
        have hex2 : ∀ (l : List TaggedEntry) (u : TaggedEntry), 2 ≤ l.count u →
            ∃ pfx mid sfx, l = pfx ++ u :: mid ++ u :: sfx := by
          intro l u
          induction l with
          | nil => intro h; simp at h
          | cons hd tl ih =>
            intro h
            by_cases hu : hd = u
            · subst hu
              simp only [List.count_cons_self] at h
              have hm : hd ∈ tl := List.count_pos_iff.mp (by omega)
              obtain ⟨mid, sfx, htl⟩ := List.append_of_mem hm
              exact ⟨[], mid, sfx, by simp [htl]⟩
            · have hbe : (hd == u) = false := beq_eq_false_iff_ne.mpr hu
              simp only [List.count_cons, hbe, ↓reduceIte, Nat.add_zero] at h
              obtain ⟨pfx, mid, sfx, htl⟩ := ih h
              exact ⟨hd :: pfx, mid, sfx, by simp [htl]⟩
        obtain ⟨pfx, mid, sfx, hsp⟩ := hex2 _ e₁ hcnt2
        rw [← heq]
        exact Or.inl (hgo _ e₁ e₁ hfast ⟨pfx, mid, sfx, hsp⟩)
      · have ⟨_, _, hres⟩ := checkSortedChain_pair hfast hme₁ hme₂
        rcases hres with h | h
        · exact absurd h heq
        · exact h
    have ⟨hRng1, hRng2, _⟩ := checkSortedChain_pair hfast hme₁ hme₂
    rcases hstepDisj with hs1 | hs2
    · unfold checkSortedStep at hs1
      rcases Bool.or_eq_true_iff.mp hs1 with hlt | heq
      · exact disjointMod_of_intervals_ld hpos₁ hpos₂ hRng1.1 hRng1.2 hRng2.1 hRng2.2 (Or.inl (decide_eq_true_eq.mp hlt))
      · rw [hnotSkip] at heq; simp at heq
    · unfold checkSortedStep at hs2
      rcases Bool.or_eq_true_iff.mp hs2 with hlt | heq
      · exact disjointMod_of_intervals_ld hpos₁ hpos₂ hRng1.1 hRng1.2 hRng2.1 hRng2.2 (Or.inr (decide_eq_true_eq.mp hlt))
      · rw [hnotSkipSym] at heq; simp at heq
  · unfold checkProfilesDisjointQuad at hquad
    have hall := List.all_eq_true.mp (List.all_eq_true.mp hquad (t₁?, p₁?, a₁) hm₁) (t₂?, p₂?, a₂) hm₂
    dsimp only at hall
    rw [hnotSkip] at hall
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hall
    obtain ⟨h0₁, htop₁, h0₂, htop₂, hsep⟩ := hall
    exact disjointMod_of_intervals_ld hpos₁ hpos₂ h0₁ htop₁ h0₂ htop₂ hsep

/-! ## 3. Three-Variable Affine Domain `LinDom3` for Parametric Sync-Chain Verification -/

/-- Three-variable integer domain `(q, v₁, v₂)`:
- `1 ≤ q ≤ qMax`
- `lo1Q * q + lo1C ≤ v₁ ≤ hi1Q * q + hi1C`
- `lo2Q * q + lo2V1 * v₁ + lo2C ≤ v₂ ≤ hi2Q * q + hi2V1 * v₁ + hi2C`. -/
structure LinDom3 where
  qMax  : ℤ := 1
  lo1Q  : ℤ := 0
  lo1C  : ℤ := 0
  hi1Q  : ℤ := 0
  hi1C  : ℤ := 0
  lo2Q  : ℤ := 0
  lo2V1 : ℤ := 0
  lo2C  : ℤ := 0
  hi2Q  : ℤ := 0
  hi2V1 : ℤ := 0
  hi2C  : ℤ := 0
  deriving BEq, DecidableEq, Repr, Inhabited

def LinDom3.Holds (D : LinDom3) (q : Nat) (v₁ v₂ : ℤ) : Prop :=
  1 ≤ q ∧ (q : ℤ) ≤ D.qMax ∧
  D.lo1Q * (q : ℤ) + D.lo1C ≤ v₁ ∧ v₁ ≤ D.hi1Q * (q : ℤ) + D.hi1C ∧
  D.lo2Q * (q : ℤ) + D.lo2V1 * v₁ + D.lo2C ≤ v₂ ∧
  v₂ ≤ D.hi2Q * (q : ℤ) + D.hi2V1 * v₁ + D.hi2C

/-- Linear expression `cQ * q + c1 * v₁ + c2 * v₂ + c0`. -/
structure LinExpr3 where
  cQ : ℤ := 0
  c1 : ℤ := 0
  c2 : ℤ := 0
  c0 : ℤ := 0
  deriving BEq, DecidableEq, Repr, Inhabited

@[inline] def LinExpr3.eval (e : LinExpr3) (q : Nat) (v₁ v₂ : ℤ) : ℤ :=
  e.cQ * (q : ℤ) + e.c1 * v₁ + e.c2 * v₂ + e.c0

@[inline] def LinExpr3.sub (a b : LinExpr3) : LinExpr3 :=
  ⟨a.cQ - b.cQ, a.c1 - b.c1, a.c2 - b.c2, a.c0 - b.c0⟩

@[inline] def LinExpr3.add (a b : LinExpr3) : LinExpr3 :=
  ⟨a.cQ + b.cQ, a.c1 + b.c1, a.c2 + b.c2, a.c0 + b.c0⟩

@[inline] def LinExpr3.const (c : ℤ) : LinExpr3 := ⟨0, 0, 0, c⟩

@[inline] def LinExpr3.mulC (k : ℤ) (e : LinExpr3) : LinExpr3 :=
  ⟨k * e.cQ, k * e.c1, k * e.c2, k * e.c0⟩

/-- Exact lower bound on `LinExpr3` over `LinDom3` by Fourier-Motzkin elimination `v₂ → v₁ → q`. -/
def LinExpr3.lowerBound (e : LinExpr3) (D : LinDom3) : ℤ :=
  let (q1, v1_1, c1) :=
    if e.c2 ≥ 0 then
      (e.cQ + e.c2 * D.lo2Q, e.c1 + e.c2 * D.lo2V1, e.c0 + e.c2 * D.lo2C)
    else
      (e.cQ + e.c2 * D.hi2Q, e.c1 + e.c2 * D.hi2V1, e.c0 + e.c2 * D.hi2C)
  let (q2, c2) :=
    if v1_1 ≥ 0 then
      (q1 + v1_1 * D.lo1Q, c1 + v1_1 * D.lo1C)
    else
      (q1 + v1_1 * D.hi1Q, c1 + v1_1 * D.hi1C)
  let qLo := if q2 ≥ 0 then q2 else q2 * D.qMax
  qLo + c2

def LinExpr3.nonnegOn (e : LinExpr3) (D : LinDom3) : Bool :=
  decide (0 ≤ e.lowerBound D)

def LinExpr3.leOn (a b : LinExpr3) (D : LinDom3) : Bool :=
  (b.sub a).nonnegOn D

def LinExpr3.ltOn (a b : LinExpr3) (D : LinDom3) : Bool :=
  (b.sub (a.add (LinExpr3.const 1))).nonnegOn D

theorem LinExpr3.lowerBound_le {e : LinExpr3} {D : LinDom3} {q : Nat} {v₁ v₂ : ℤ}
    (hD : D.Holds q v₁ v₂) :
    e.lowerBound D ≤ e.eval q v₁ v₂ := by
  obtain ⟨hq1, hqM, hlo1, hhi1, hlo2, hhi2⟩ := hD
  have hqZ : (1 : ℤ) ≤ (q : ℤ) := by omega
  unfold LinExpr3.lowerBound LinExpr3.eval
  by_cases hc2 : e.c2 ≥ 0
  · simp only [hc2, ↓reduceIte]
    have hstep2 : (e.cQ + e.c2 * D.lo2Q) * (q : ℤ) + (e.c1 + e.c2 * D.lo2V1) * v₁ + (e.c0 + e.c2 * D.lo2C) ≤
        e.cQ * (q : ℤ) + e.c1 * v₁ + e.c2 * v₂ + e.c0 := by nlinarith
    by_cases hv1 : e.c1 + e.c2 * D.lo2V1 ≥ 0
    · simp only [hv1, ↓reduceIte]
      have hstep1 : (e.cQ + e.c2 * D.lo2Q + (e.c1 + e.c2 * D.lo2V1) * D.lo1Q) * (q : ℤ) +
          (e.c0 + e.c2 * D.lo2C + (e.c1 + e.c2 * D.lo2V1) * D.lo1C) ≤
          (e.cQ + e.c2 * D.lo2Q) * (q : ℤ) + (e.c1 + e.c2 * D.lo2V1) * v₁ + (e.c0 + e.c2 * D.lo2C) := by nlinarith
      split_ifs <;> nlinarith
    · simp only [hv1, ↓reduceIte]
      have hstep1 : (e.cQ + e.c2 * D.lo2Q + (e.c1 + e.c2 * D.lo2V1) * D.hi1Q) * (q : ℤ) +
          (e.c0 + e.c2 * D.lo2C + (e.c1 + e.c2 * D.lo2V1) * D.hi1C) ≤
          (e.cQ + e.c2 * D.lo2Q) * (q : ℤ) + (e.c1 + e.c2 * D.lo2V1) * v₁ + (e.c0 + e.c2 * D.lo2C) := by nlinarith
      split_ifs <;> nlinarith
  · simp only [hc2, ↓reduceIte]
    have hstep2 : (e.cQ + e.c2 * D.hi2Q) * (q : ℤ) + (e.c1 + e.c2 * D.hi2V1) * v₁ + (e.c0 + e.c2 * D.hi2C) ≤
        e.cQ * (q : ℤ) + e.c1 * v₁ + e.c2 * v₂ + e.c0 := by nlinarith
    by_cases hv1 : e.c1 + e.c2 * D.hi2V1 ≥ 0
    · simp only [hv1, ↓reduceIte]
      have hstep1 : (e.cQ + e.c2 * D.hi2Q + (e.c1 + e.c2 * D.hi2V1) * D.lo1Q) * (q : ℤ) +
          (e.c0 + e.c2 * D.hi2C + (e.c1 + e.c2 * D.hi2V1) * D.lo1C) ≤
          (e.cQ + e.c2 * D.hi2Q) * (q : ℤ) + (e.c1 + e.c2 * D.hi2V1) * v₁ + (e.c0 + e.c2 * D.hi2C) := by nlinarith
      split_ifs <;> nlinarith
    · simp only [hv1, ↓reduceIte]
      have hstep1 : (e.cQ + e.c2 * D.hi2Q + (e.c1 + e.c2 * D.hi2V1) * D.hi1Q) * (q : ℤ) +
          (e.c0 + e.c2 * D.hi2C + (e.c1 + e.c2 * D.hi2V1) * D.hi1C) ≤
          (e.cQ + e.c2 * D.hi2Q) * (q : ℤ) + (e.c1 + e.c2 * D.hi2V1) * v₁ + (e.c0 + e.c2 * D.hi2C) := by nlinarith
      split_ifs <;> nlinarith

theorem LinExpr3.nonnegOn_sound {e : LinExpr3} {D : LinDom3} (h : e.nonnegOn D = true)
    {q : Nat} {v₁ v₂ : ℤ} (hD : D.Holds q v₁ v₂) : 0 ≤ e.eval q v₁ v₂ := by
  unfold LinExpr3.nonnegOn at h
  exact le_trans (decide_eq_true_eq.mp h) (e.lowerBound_le hD)

theorem LinExpr3.leOn_sound {a b : LinExpr3} {D : LinDom3} (h : a.leOn b D = true)
    {q : Nat} {v₁ v₂ : ℤ} (hD : D.Holds q v₁ v₂) : a.eval q v₁ v₂ ≤ b.eval q v₁ v₂ := by
  have hnn := LinExpr3.nonnegOn_sound h hD
  simp only [LinExpr3.eval, LinExpr3.sub] at hnn ⊢
  linarith

theorem LinExpr3.ltOn_sound {a b : LinExpr3} {D : LinDom3} (h : a.ltOn b D = true)
    {q : Nat} {v₁ v₂ : ℤ} (hD : D.Holds q v₁ v₂) : a.eval q v₁ v₂ < b.eval q v₁ v₂ := by
  have hnn := LinExpr3.nonnegOn_sound h hD
  simp only [LinExpr3.eval, LinExpr3.sub, LinExpr3.add, LinExpr3.const] at hnn ⊢
  linarith

/-- Reference to a super-iteration index `j` as a linear expression in `(q, v₁, v₂)`. -/
inductive JRef where
  | zero
  | v1 (off : ℤ)
  | v2 (off : ℤ)
  | qLin (cQ cC : ℤ)
  | lin (e : LinExpr3)
  deriving BEq, DecidableEq, Repr, Inhabited

def JRef.toLinExpr3 : JRef → LinExpr3
  | .zero => ⟨0, 0, 0, 0⟩
  | .v1 off => ⟨0, 1, 0, off⟩
  | .v2 off => ⟨0, 0, 1, off⟩
  | .qLin cQ cC => ⟨cQ, 0, 0, cC⟩
  | .lin e => e

def JRef.eval (jr : JRef) (q : Nat) (v₁ v₂ : ℤ) : ℤ :=
  jr.toLinExpr3.eval q v₁ v₂

/-- Compose an `Aff3` (with `aX = 0`, representing `aQ * q + aJ * j + aC`) with `j := jr`. -/
def aff3AtJRef (e : Aff3) (jr : JRef) : LinExpr3 :=
  let je := jr.toLinExpr3
  ⟨e.aQ + e.aJ * je.cQ, e.aJ * je.c1, e.aJ * je.c2, e.aC + e.aJ * je.c0⟩

theorem aff3AtJRef_eval {e : Aff3} (hX : e.aX = 0) (jr : JRef) (x : ℤ) (q : Nat) (v₁ v₂ : ℤ) (j : Nat)
    (hj : (j : ℤ) = jr.eval q v₁ v₂) :
    (aff3AtJRef e jr).eval q v₁ v₂ = e.eval x q j := by
  simp only [aff3AtJRef, JRef.eval, LinExpr3.eval, Aff3.eval] at hj ⊢
  rw [hX, zero_mul, zero_add, hj]
  ring

/-! ## 4. Tagged Sync-Event Extraction & Monotonic Position Order on `allEvaluatedThreadsTagged` -/

/-- Split `g.items` into `(preItems, loop?, postItems)`, recording the loop's `placeL`. -/
def splitGroupItemsWithPlace : List SyncItemSummary →
    Option (List SyncItemSummary × Option (Nat × SymTerm × SymTerm × List SyncItemSummary) × List SyncItemSummary)
  | [] => some ([], none, [])
  | .loop 0 _ placeL gd tr _ body :: rest =>
    if rest.all (fun | .op .. => true | _ => false) && body.all (fun | .op .. => true | _ => false) then
      some ([], some (placeL, gd, tr, body), rest)
    else none
  | .loop _ .. :: _ => none
  | it@(.op ..) :: rest =>
    match splitGroupItemsWithPlace rest with
    | none => none
    | some (pre, lp?, post) => some (it :: pre, lp?, post)

private theorem splitGroupItemsWithPlace_sound :
    ∀ (items pre post : List SyncItemSummary) (lp? : Option (Nat × SymTerm × SymTerm × List SyncItemSummary)),
      splitGroupItemsWithPlace items = some (pre, lp?, post) →
      pre.all (fun | .op .. => true | _ => false) = true ∧
      match lp? with
      | none => items = pre ++ post ∧ post = []
      | some (placeL, gd, tr, body) =>
        ∃ s th, items = pre ++ [.loop 0 s placeL gd tr th body] ++ post ∧
          body.all (fun | .op .. => true | _ => false) = true ∧
          post.all (fun | .op .. => true | _ => false) = true
  | [], pre, post, lp?, h => by
    unfold splitGroupItemsWithPlace at h
    injection h with h1; injection h1 with hpre h2; injection h2 with hlp hpost
    subst hpre; subst hlp; subst hpost; exact ⟨rfl, rfl, rfl⟩
  | .loop d s placeL gd tr th body :: rest, pre, post, lp?, h => by
    cases d with
    | zero =>
      simp only [splitGroupItemsWithPlace] at h
      by_cases hc : (rest.all (fun | .op .. => true | _ => false) && body.all (fun | .op .. => true | _ => false)) = true
      · simp only [hc, ↓reduceIte] at h
        injection h with h1; injection h1 with hpre h2; injection h2 with hlp hpost
        subst hpre; subst hlp; subst hpost
        simp only [Bool.and_eq_true] at hc
        exact ⟨rfl, s, th, rfl, hc.2, hc.1⟩
      · simp only [hc, ↓reduceIte] at h; cases h
    | succ _ => simp [splitGroupItemsWithPlace] at h
  | .op s p g o n :: rest, pre, post, lp?, h => by
    unfold splitGroupItemsWithPlace at h
    cases hs : splitGroupItemsWithPlace rest with
    | none => rw [hs] at h; cases h
    | some t =>
      rcases t with ⟨pre', lp', post'⟩
      rw [hs] at h; injection h with h1; injection h1 with hpre h2; injection h2 with hlp hpost
      subst hpre; subst hlp; subst hpost
      have ⟨hpreAll, ih⟩ := splitGroupItemsWithPlace_sound rest pre' post' lp' hs
      refine ⟨by simp [hpreAll], ?_⟩
      cases lp' with
      | none => obtain ⟨heq, hp0⟩ := ih; exact ⟨by simp [heq], hp0⟩
      | some l =>
        rcases l with ⟨pL, gd, tr, body⟩
        obtain ⟨s', th', heq, hb, hp⟩ := ih
        exact ⟨s', th', by simp [heq], hb, hp⟩

/-- Structural check that `items` contains no `.barSync` (pure non-mutual recursion on `d`, zero `WellFounded.fix`). -/
def itemsNoBarSyncLdDepth : Nat → List SyncItemSummary → Bool
  | 0, _ => false
  | d + 1, items =>
    items.all fun it =>
      match it with
      | .op _ _ _ (.barSync _ _) _ => false
      | .op _ _ _ _ _ => true
      | .loop _ _ _ _ _ _ body => itemsNoBarSyncLdDepth d body

def itemsNoBarSyncLd (items : List SyncItemSummary) : Bool :=
  itemsNoBarSyncLdDepth 8 items

def checkNoSymGroups (S : DlfSummary) : Bool :=
  (!S.dynamicCopyWg && !S.usesExtEval) && S.groups.all (fun g => itemsNoBarSyncLd g.items)

/-- Structural check that all groups have threads `< ntid` and pairwise disjoint thread lists. -/
def checkGroupsDisjointGo (ntid : Nat) : List SyncGroupSummary → List Nat → Bool
  | [], _ => true
  | g :: rest, seen =>
    g.threads.all (fun t => decide (t < ntid) && !seen.contains t) &&
    checkGroupsDisjointGo ntid rest (g.threads ++ seen)

def checkGroupsDisjoint (S : DlfSummary) : Bool :=
  checkGroupsDisjointGo S.ntid S.groups []

private theorem of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases h

private theorem groups_find_of_disjoint_go {ntid : Nat} :
    ∀ (gs : List SyncGroupSummary) (seen : List Nat) (gi : Nat) (g : SyncGroupSummary) (t : Nat),
      checkGroupsDisjointGo ntid gs seen = true →
      gs[gi]? = some g → t ∈ g.threads →
      t < ntid ∧ seen.contains t = false ∧ gs.find? (fun g' => g'.threads.contains t) = some g
  | [], _, _, _, _, _, hget, _ => by simp at hget
  | g0 :: rest, seen, gi, g, t, hchk, hget, ht => by
    unfold checkGroupsDisjointGo at hchk
    obtain ⟨h0, hrec⟩ := Bool.and_eq_true_iff.mp hchk
    cases gi with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hmem := List.all_eq_true.mp h0 t ht
      obtain ⟨hlt, hns⟩ := Bool.and_eq_true_iff.mp hmem
      refine ⟨decide_eq_true_eq.mp hlt, of_not_true hns, ?_⟩
      change (match g0.threads.contains t with | true => some g0 | false => rest.find? (fun g' => g'.threads.contains t)) = some g0
      rw [List.contains_iff_mem.mpr ht]
    | succ gi' =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨hlt, hns, hfind⟩ := groups_find_of_disjoint_go rest (g0.threads ++ seen) gi' g t hrec hget ht
      have hnotIn : t ∉ g0.threads ∧ t ∉ seen := by
        have hnm : t ∉ g0.threads ++ seen := by intro hm; rw [List.contains_iff_mem.mpr hm] at hns; cases hns
        exact ⟨fun h1 => hnm (List.mem_append_left _ h1), fun h2 => hnm (List.mem_append_right _ h2)⟩
      have hg0F : g0.threads.contains t = false := by
        cases h : g0.threads.contains t
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hnotIn.1
      have hseenF : seen.contains t = false := by
        cases h : seen.contains t
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hnotIn.2
      refine ⟨hlt, hseenF, ?_⟩
      change (match g0.threads.contains t with | true => some g0 | false => rest.find? (fun g' => g'.threads.contains t)) = some g
      rw [hg0F]; exact hfind

theorem groups_find_of_disjoint {S : DlfSummary} (h : checkGroupsDisjoint S = true)
    {gi : Nat} {g : SyncGroupSummary} {t : Nat} (hget : S.groups[gi]? = some g) (ht : t ∈ g.threads) :
    t < S.ntid ∧ S.groups.find? (fun g' => g'.threads.contains t) = some g := by
  have ⟨hlt, _, hf⟩ := groups_find_of_disjoint_go S.groups [] gi g t h hget ht
  exact ⟨hlt, hf⟩

private theorem numberRawActsTagged_foldl_false
    (raw : List (SyncActTag × SyncAct × ℤ × Bool))
    (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat))
    (hfalse : ∀ p ∈ raw, p.2.2.2 = false) :
    raw.foldl (init := (acc, cnts)) (fun (ac, cn) (tag, act, fixedNum, isSym) =>
      if !isSym then (ac ++ [(tag, act, fixedNum)], cn)
      else match act with
        | .contrib o a =>
          let r := (cn.lookup o).getD 0
          let cn' := (o, r + 1) :: cn.filter (·.1 != o)
          (ac ++ [(tag, .contrib o a, (r : ℤ)), (tag, .waitRound o, (r : ℤ))], cn')
        | _ => (ac, cn)) =
    (acc ++ raw.map (fun p => (p.1, p.2.1, p.2.2.1)), cnts) := by
  induction raw generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨tag, act, num, isSym⟩
    have hp : isSym = false := hfalse _ List.mem_cons_self
    subst hp
    have hrest : ∀ q ∈ rest, q.2.2.2 = false := fun q hq => hfalse q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons, Bool.not_false, ↓reduceIte, List.map_cons]
    rw [ih (acc ++ [(tag, act, num)]) hrest]
    simp [List.append_assoc]

theorem numberRawActsTagged_of_all_false (raw : List (SyncActTag × SyncAct × ℤ × Bool))
    (hfalse : ∀ p ∈ raw, p.2.2.2 = false) :
    (DlfSummary.numberRawActsTagged raw).1 = raw.map (fun p => (p.1, p.2.1, p.2.2.1)) := by
  unfold DlfSummary.numberRawActsTagged
  have h := numberRawActsTagged_foldl_false raw [] [] hfalse
  simp only [List.nil_append] at h
  exact congrArg Prod.fst h

private theorem evalItemsTagged_all_false_depth :
    ∀ (d : Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
      (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary),
      itemsNoBarSyncLdDepth d items = true →
      ∀ p ∈ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters items).1, p.2.2.2 = false := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ _ hno _ _; unfold itemsNoBarSyncLdDepth at hno; cases hno
  | succ d ihd =>
    intro t env M₀ pathPfx iters items hno
    unfold itemsNoBarSyncLdDepth at hno
    have hgo : ∀ (xs : List SyncItemSummary),
        (xs.all fun it => match it with | .op _ _ _ (.barSync _ _) _ => false | .op _ _ _ _ _ => true | .loop _ _ _ _ _ _ body => itemsNoBarSyncLdDepth d body) = true →
        ∀ p ∈ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters xs).1, p.2.2.2 = false := by
      intro xs
      induction xs with
      | nil => intro _ p hp; simp [DlfSummary.evalItemsTagged] at hp
      | cons item rest ih =>
        intro hxs
        simp only [List.all_cons, Bool.and_eq_true] at hxs
        have hrest := ih hxs.2
        cases item with
        | op site place guard op numTerm =>
          cases op with
          | barSync _ _ => simp at hxs
          | _ =>
            intro p hp
            simp only [DlfSummary.evalItemsTagged] at hp
            rcases List.mem_append.mp hp with h1 | h2
            · split_ifs at h1 with hg
              · simp at h1
              · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h1
                rcases h1 with ⟨_, hmem, rfl⟩
                rcases hmem with rfl | rfl <;> rfl
            · exact hrest p h2
        | loop depth site place guard trips tripsHold body =>
          have hbody : itemsNoBarSyncLdDepth d body = true := hxs.1
          intro p hp
          simp only [DlfSummary.evalItemsTagged] at hp
          rcases List.mem_append.mp hp with h1 | h2
          · split_ifs at h1 with hg
            · simp at h1
            · have hfold : ∀ (ks : List Nat) (a0 : List (SyncActTag × SyncAct × ℤ × Bool))
                  (c0 : List (List (SyncActTag × SyncAct × ℤ))),
                  (∀ q ∈ a0, q.2.2.2 = false) →
                  ∀ q ∈ (ks.foldl (init := (a0, c0)) fun (aAcc, cAcc) k =>
                    let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
                    (aAcc ++ bA, cAcc ++ bC)).1, q.2.2.2 = false := by
                intro ks; induction ks with
                | nil => intro a0 c0 ha0; exact ha0
                | cons k ks ihk =>
                  intro a0 c0 ha0
                  simp only [List.foldl_cons]
                  apply ihk
                  intro q hq
                  rcases List.mem_append.mp hq with hq1 | hq2
                  · exact ha0 q hq1
                  · exact ihd t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body hbody q hq2
              exact hfold _ [] [] (by simp) p h1
          · exact hrest p h2
    exact hgo items hno

private theorem evalItemsTagged_all_false (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    (hno : itemsNoBarSyncLd items = true) :
    ∀ p ∈ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters items).1, p.2.2.2 = false :=
  evalItemsTagged_all_false_depth 8 t env M₀ pathPfx iters items hno

private theorem evalItemsTagged_append (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (xs ys : List SyncItemSummary) :
    DlfSummary.evalItemsTagged t env M₀ pathPfx iters (xs ++ ys) =
      let r1 := DlfSummary.evalItemsTagged t env M₀ pathPfx iters xs
      let r2 := DlfSummary.evalItemsTagged t env M₀ pathPfx iters ys
      (r1.1 ++ r2.1, r1.2 ++ r2.2) := by
  induction xs with
  | nil => simp [DlfSummary.evalItemsTagged]
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append, DlfSummary.evalItemsTagged, ih, List.append_assoc]

private theorem list_split_at_getElem? {α : Type} :
    ∀ (xs : List α) (idx : Nat) (x : α), xs[idx]? = some x →
      xs = xs.take idx ++ [x] ++ xs.drop (idx + 1)
  | [], _, _, h => by simp at h
  | hd :: tl, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp
  | hd :: tl, idx + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := list_split_at_getElem? tl idx x h
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (hd :: ·) ih

private theorem list_take_split_at {α : Type} :
    ∀ (xs : List α) (i j : Nat) (x : α), i < j → xs[i]? = some x →
      xs.take j = xs.take i ++ [x] ++ (xs.drop (i + 1)).take (j - (i + 1))
  | [], _, _, _, _, h => by simp at h
  | hd :: tl, 0, j, x, hij, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    cases j with | zero => omega | succ j' => simp
  | hd :: tl, i + 1, j, x, hij, h => by
    simp only [List.getElem?_cons_succ] at h
    cases j with
    | zero => omega
    | succ j' =>
      have ih := list_take_split_at tl i j' x (by omega) h
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_sub_succ_eq_sub]
      exact congrArg (hd :: ·) ih

/-- Exact offset of item `idx` inside `evalItemsTagged` for a flat (loop-free) list `items`. -/
def flatItemOffset (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary) (idx : Nat) : Nat :=
  (DlfSummary.evalItemsTagged t env M₀ pathPfx iters (items.take idx)).1.length

private theorem flatItemOffset_mono (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    {i j : Nat} {it : SyncItemSummary} (hij : i < j) (hget : items[i]? = some it) :
    flatItemOffset t env M₀ pathPfx iters items i +
      (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [it]).1.length ≤
    flatItemOffset t env M₀ pathPfx iters items j := by
  have hsplit := list_take_split_at items i j it hij hget
  unfold flatItemOffset
  rw [hsplit, evalItemsTagged_append, evalItemsTagged_append]
  simp only [List.length_append]
  omega

private theorem getElem?_append_mid {α : Type} (A B C : List α) (sub : Nat) {e : α}
    (h : B[sub]? = some e) : ((A ++ B) ++ C)[A.length + sub]? = some e := by
  have hlt : sub < B.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_right (Nat.le_add_right _ _)]
  simpa [Nat.add_sub_cancel_left] using h

private theorem getElem?_of_item_in_list (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    {idx sub : Nat} {it : SyncItemSummary} {e : SyncActTag × SyncAct × ℤ × Bool}
    (hget : items[idx]? = some it)
    (hsub : (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [it]).1[sub]? = some e) :
    (DlfSummary.evalItemsTagged t env M₀ pathPfx iters items).1[
      flatItemOffset t env M₀ pathPfx iters items idx + sub]? = some e := by
  have hsplit := list_split_at_getElem? items idx it hget
  unfold flatItemOffset
  have hitems := congrArg (fun xs => (DlfSummary.evalItemsTagged t env M₀ pathPfx iters xs).1) hsplit
  rw [evalItemsTagged_append, evalItemsTagged_append] at hitems
  rw [hitems]
  exact getElem?_append_mid _ _ _ sub hsub

private theorem copy_mem_of_item_in_list (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    {idx : Nat} {it : SyncItemSummary} {cp : List (SyncActTag × SyncAct × ℤ)}
    (hget : items[idx]? = some it)
    (hcp : cp ∈ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [it]).2) :
    cp ∈ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters items).2 := by
  have hsplit := list_split_at_getElem? items idx it hget
  rw [hsplit, evalItemsTagged_append, evalItemsTagged_append]
  exact List.mem_append_left _ (List.mem_append_right _ hcp)

private theorem foldl_tagged_range_split (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (body : List SyncItemSummary) (n k : Nat) (hk : k < n) :
    let step (acc : List (SyncActTag × SyncAct × ℤ × Bool) × List (List (SyncActTag × SyncAct × ℤ))) (i : Nat) :=
      let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ pathPfx [(0, i)] body
      (acc.1 ++ bA, acc.2 ++ bC)
    let full := (List.range n).foldl (init := ([], [])) step
    let pref := (List.range k).foldl (init := ([], [])) step
    let cur := DlfSummary.evalItemsTagged t env M₀ pathPfx [(0, k)] body
    let suff := ((List.range (n - (k + 1))).map (fun d => k + 1 + d)).foldl (init := ([], [])) step
    full.1 = pref.1 ++ cur.1 ++ suff.1 ∧ full.2 = pref.2 ++ cur.2 ++ suff.2 := by
  have hfold_init : ∀ (ks : List Nat) (a0 : List (SyncActTag × SyncAct × ℤ × Bool))
      (c0 : List (List (SyncActTag × SyncAct × ℤ))),
      let step (acc : List (SyncActTag × SyncAct × ℤ × Bool) × List (List (SyncActTag × SyncAct × ℤ))) (i : Nat) :=
        let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ pathPfx [(0, i)] body
        (acc.1 ++ bA, acc.2 ++ bC)
      ks.foldl (init := (a0, c0)) step =
        let r := ks.foldl (init := ([], [])) step
        (a0 ++ r.1, c0 ++ r.2) := by
    intro ks; induction ks with
    | nil => intro _ _; simp
    | cons x xs ih =>
      intro a0 c0
      simp only [List.foldl_cons, List.nil_append]
      rw [ih (a0 ++ (DlfSummary.evalItemsTagged t env M₀ pathPfx [(0, x)] body).1)
             (c0 ++ (DlfSummary.evalItemsTagged t env M₀ pathPfx [(0, x)] body).2),
          ih (DlfSummary.evalItemsTagged t env M₀ pathPfx [(0, x)] body).1
             (DlfSummary.evalItemsTagged t env M₀ pathPfx [(0, x)] body).2]
      simp [List.append_assoc]
  have hrange : List.range n = List.range k ++ [k] ++ (List.range (n - (k + 1))).map (fun d => k + 1 + d) := by
    have h1 : n = (k + 1) + (n - (k + 1)) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_succ]
  dsimp only
  rw [hrange, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hfold_init]
  exact ⟨rfl, rfl⟩

private theorem iterListEnv_nil_ld (env : Var → Option (Val 𝕜)) : iterListEnv env [] = env := by
  funext v; cases v <;> rfl

/-- Canonical CTA event position inside a group's `(pre, loop, post)` structure:
monotone with respect to the lexicographic order `(sec, k, itemIdx, actSub)`. -/
def groupCtaPos (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pre : List SyncItemSummary) (lp? : Option (Nat × SymTerm × SymTerm × List SyncItemSummary))
    (post : List SyncItemSummary) (sec k itemIdx actSub : Nat) : Nat :=
  let preLen := (DlfSummary.evalItemsTagged t env M₀ [] [] pre).1.length
  match sec with
  | 0 => flatItemOffset t env M₀ [] [] pre itemIdx + actSub
  | 1 =>
    match lp? with
    | none => preLen
    | some (placeL, _, _, body) =>
      let iterPrefLen := ((List.range k).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
        let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, i)] body
        (aAcc ++ bA, cAcc ++ bC)).1.length
      preLen + iterPrefLen + flatItemOffset t env M₀ [placeL] [(0, k)] body itemIdx + actSub
  | _ =>
    let lpLen := match lp? with
      | none => 0
      | some (placeL, gd, tr, body) =>
        (DlfSummary.evalItemsTagged t env M₀ [] [] [.loop 0 0 placeL gd tr (.const 1) body]).1.length
    preLen + lpLen + flatItemOffset t env M₀ [] [] post itemIdx + actSub

private theorem iterPrefLen_mono (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (body : List SyncItemSummary) {k₁ k₂ : Nat} (hlt : k₁ < k₂) :
    let pref (m : Nat) := ((List.range m).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
      let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ pathPfx [(0, i)] body
      (aAcc ++ bA, cAcc ++ bC)).1.length
    pref k₁ + (DlfSummary.evalItemsTagged t env M₀ pathPfx [(0, k₁)] body).1.length ≤ pref k₂ := by
  have hs := foldl_tagged_range_split t env M₀ pathPfx body k₂ k₁ hlt
  dsimp only at hs ⊢
  rw [hs.1]; simp only [List.length_append]; omega

/-- Lexicographic order on `(sec, k, itemIdx, actSub)` strictly respects `groupCtaPos`! -/
theorem groupCtaPos_le_of_slot {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {pre post : List SyncItemSummary} {lp? : Option (Nat × SymTerm × SymTerm × List SyncItemSummary)}
    {sec₁ k₁ idx₁ sub₁ sec₂ k₂ idx₂ sub₂ : Nat}
    (h1 : match sec₁ with
      | 0 => ∃ it, pre[idx₁]? = some it ∧ sub₁ < (DlfSummary.evalItemsTagged t env M₀ [] [] [it]).1.length
      | 1 => ∃ placeL gd tr body it, lp? = some (placeL, gd, tr, body) ∧
          evalInt env M₀ gd = some 1 ∧ k₁ < ((evalInt env M₀ tr).getD 0).toNat ∧
          body[idx₁]? = some it ∧ sub₁ < (DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k₁)] [it]).1.length
      | _ => ∃ it, post[idx₁]? = some it ∧ sub₁ < (DlfSummary.evalItemsTagged t env M₀ [] [] [it]).1.length)
    (hsec₁ : sec₁ ≤ 2) (hsec₂ : sec₂ ≤ 2)
    (hlex : sec₁ < sec₂ ∨ (sec₁ = sec₂ ∧
      ((sec₁ = 1 ∧ k₁ < k₂) ∨ ((sec₁ ≠ 1 ∨ k₁ = k₂) ∧ (idx₁ < idx₂ ∨ (idx₁ = idx₂ ∧ sub₁ ≤ sub₂)))))) :
    groupCtaPos t env M₀ pre lp? post sec₁ k₁ idx₁ sub₁ ≤
    groupCtaPos t env M₀ pre lp? post sec₂ k₂ idx₂ sub₂ := by
  have hflatLe : ∀ (pfx : List Nat) (its : List (Nat × Nat)) (xs : List SyncItemSummary) (i s : Nat) (it : SyncItemSummary),
      xs[i]? = some it → s < (DlfSummary.evalItemsTagged t env M₀ pfx its [it]).1.length →
      flatItemOffset t env M₀ pfx its xs i + s < (DlfSummary.evalItemsTagged t env M₀ pfx its xs).1.length := by
    intro pfx its xs i s it hget hs
    have hsp := list_split_at_getElem? xs i it hget
    conv_rhs => rw [hsp, evalItemsTagged_append, evalItemsTagged_append]
    unfold flatItemOffset; simp only [List.length_append]; omega
  have hsameFlat : ∀ (pfx : List Nat) (its : List (Nat × Nat)) (xs : List SyncItemSummary)
      (i₁ s₁ i₂ s₂ : Nat) (it₁ : SyncItemSummary),
      xs[i₁]? = some it₁ → s₁ < (DlfSummary.evalItemsTagged t env M₀ pfx its [it₁]).1.length →
      (i₁ < i₂ ∨ (i₁ = i₂ ∧ s₁ ≤ s₂)) →
      flatItemOffset t env M₀ pfx its xs i₁ + s₁ ≤ flatItemOffset t env M₀ pfx its xs i₂ + s₂ := by
    intro pfx its xs i₁ s₁ i₂ s₂ it₁ hget hs hord
    rcases hord with hlt | ⟨rfl, hle⟩
    · have hm := flatItemOffset_mono t env M₀ pfx its xs hlt hget
      omega
    · omega
  unfold groupCtaPos
  cases sec₁ with
  | zero =>
    obtain ⟨it₁, hget₁, hs₁⟩ := h1
    have hbound1 := hflatLe [] [] pre idx₁ sub₁ it₁ hget₁ hs₁
    cases sec₂ with
    | zero =>
      rcases hlex with hlt | ⟨_, hrest⟩
      · omega
      · rcases hrest with ⟨h0, _⟩ | ⟨_, hord⟩
        · omega
        · exact hsameFlat [] [] pre idx₁ sub₁ idx₂ sub₂ it₁ hget₁ hs₁ hord
    | succ s2 =>
      have hlePre : flatItemOffset t env M₀ [] [] pre idx₁ + sub₁ ≤
          (DlfSummary.evalItemsTagged t env M₀ [] [] pre).1.length := Nat.le_of_lt hbound1
      cases s2 with
      | zero =>
        cases lp? with
        | none => exact hlePre
        | some l => rcases l with ⟨pL, gd, tr, body⟩; dsimp only; simp only [Nat.add_assoc]; exact Nat.le_trans hlePre (Nat.le_add_right _ _)
      | succ s2' =>
        cases lp? with
        | none => dsimp only; simp only [Nat.add_assoc]; exact Nat.le_trans hlePre (Nat.le_add_right _ _)
        | some l => rcases l with ⟨pL, gd, tr, body⟩; dsimp only; simp only [Nat.add_assoc]; exact Nat.le_trans hlePre (Nat.le_add_right _ _)
  | succ s1 =>
    cases s1 with
    | zero =>
      obtain ⟨placeL, gd, tr, body, it₁, hlpEq, hgd1, hk1Lt, hget₁, hs₁⟩ := h1
      rw [hlpEq]
      have hbound1 := hflatLe [placeL] [(0, k₁)] body idx₁ sub₁ it₁ hget₁ hs₁
      cases sec₂ with
      | zero => rcases hlex with hlt | ⟨heq, _⟩ <;> omega
      | succ s2 =>
        cases s2 with
        | zero =>
          dsimp only
          rcases hlex with hlt | ⟨_, hrest⟩
          · omega
          · rcases hrest with ⟨_, hkLt⟩ | ⟨hkEq, hord⟩
            · have hm := iterPrefLen_mono t env M₀ [placeL] body hkLt
              dsimp only at hm; simp only [Nat.add_assoc] at hbound1 hm ⊢; omega
            · have hkE : k₁ = k₂ := by rcases hkEq with hne | h; exact absurd rfl hne; exact h
              subst hkE
              have hm := hsameFlat [placeL] [(0, k₁)] body idx₁ sub₁ idx₂ sub₂ it₁ hget₁ hs₁ hord
              simp only [Nat.add_assoc] at hm ⊢; omega
        | succ _ =>
          dsimp only
          have hlpLen :
              (DlfSummary.evalItemsTagged t env M₀ [] [] [.loop 0 0 placeL gd tr (.const 1) body]).1.length =
              ((List.range ((evalInt env M₀ tr).getD 0).toNat).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, i)] body
                (aAcc ++ bA, cAcc ++ bC)).1.length := by
            simp [DlfSummary.evalItemsTagged, iterListEnv_nil_ld, hgd1]
          rw [hlpLen]
          have hsp := foldl_tagged_range_split t env M₀ [placeL] body ((evalInt env M₀ tr).getD 0).toNat k₁ hk1Lt
          dsimp only at hsp
          rw [hsp.1]; simp only [List.length_append, Nat.add_assoc] at hbound1 ⊢; omega
    | succ s1' =>
      have hs1z : s1' = 0 := by omega
      subst hs1z
      obtain ⟨it₁, hget₁, hs₁⟩ := h1
      cases sec₂ with
      | zero => rcases hlex with hlt | ⟨heq, _⟩ <;> omega
      | succ s2 =>
        cases s2 with
        | zero => rcases hlex with hlt | ⟨heq, _⟩ <;> omega
        | succ s2' =>
          have hs2z : s2' = 0 := by omega
          subst hs2z
          dsimp only
          rcases hlex with hlt | ⟨_, hrest⟩
          · omega
          · rcases hrest with ⟨h1eq, _⟩ | ⟨_, hord⟩
            · omega
            · have hm := hsameFlat [] [] post idx₁ sub₁ idx₂ sub₂ it₁ hget₁ hs₁ hord
              simp only [Nat.add_assoc] at hm ⊢; omega

/-! ## 5. Pre-Verified Anchor Pool & General k-Hop `SyncModel.Before` Chain Verifier -/

/-- Specification of one synchronization anchor inside `S.sync.groups[grpIdx]`, verified once per case
using `PipeBridge.evalSymVal`. -/
structure LoopAnchorSpec where
  grpIdx  : Nat
  sec     : Nat      -- 0 = pre, 1 = loop body, 2 = post
  itemIdx : Nat
  isCopy  : Bool     -- false = CTA act at actSub, true = spawned copy act [1]
  actSub  : Nat := 0 -- 0 or 1 (1 only for waitRound of barSyncAt/barSyncNum)
  phase   : Nat := 0 -- when sec = 1: k = unrollP * j + phase
  objId   : Nat
  isWait  : Bool
  numAff  : Aff3     -- aX = 0; evaluated at (q, j)
  path    : List Nat -- [place] or [placeL, place]
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Per-group loop metadata extracted once per `PipeBridge` case for `LoopDrf`. -/
structure GroupLoopMeta where
  placeL     : Nat := 0
  hasLoop    : Bool := false
  unrollP    : Nat := 1
  tripsQ     : ℤ := 0
  tripsC     : ℤ := 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Check that `a : LoopAnchorSpec` genuinely corresponds to the evaluated sync op at `(grpIdx, sec, itemIdx)`
under `PipeBridge` domain `D` (with loop domain `Dlp` when `sec = 1`). -/
def checkSingleSyncOpMatch (D : AffDom) (tmapVals : List (Nat × ℤ)) (iterBind? : Option Aff3)
    (atoms : List (SymTerm × SymVal)) (fuel : Nat)
    (pathPfx : List Nat) (it : SyncItemSummary) (a : LoopAnchorSpec) : Bool :=
  match it with
  | .op _ place guard op numTerm =>
    a.path == pathPfx ++ [place] &&
    a.numAff.aX == 0 &&
    (match evalSymVal D tmapVals iterBind? atoms fuel guard with
     | some vg => vg.asConst? == some 1
     | none => false) &&
    match a.isCopy with
    | false =>
      match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
      | some (.aff eN) =>
        eN == a.numAff &&
        match op with
        | .barArrive id _ => !a.isWait && a.actSub == 0 && a.objId == barObjId id
        | .mbarArrive b _ _ rel => rel && !a.isWait && a.actSub == 0 && a.objId == mbarObjId b
        | .mbarWaitParity b _ => a.isWait && a.actSub == 0 && a.objId == mbarObjId b
        | .barSyncAt id _ | .barSyncNum id _ =>
          a.objId == barObjId id &&
          ((!a.isWait && a.actSub == 0) || (a.isWait && a.actSub == 1))
        | .mbarArriveDyn mTerm _ _ rel =>
          rel && !a.isWait && a.actSub == 0 &&
          match evalSymVal D tmapVals iterBind? atoms fuel mTerm with
          | some vm => match vm.asConst? with | some b => 0 ≤ b && a.objId == mbarObjId b.toNat | none => false
          | none => false
        | .mbarWaitParityDyn mTerm _ =>
          a.isWait && a.actSub == 0 &&
          match evalSymVal D tmapVals iterBind? atoms fuel mTerm with
          | some vm => match vm.asConst? with | some b => 0 ≤ b && a.objId == mbarObjId b.toNat | none => false
          | none => false
        | _ => false
      | _ => false
    | true =>
      !a.isWait && a.actSub == 1 &&
      match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
      | some (.aff eN) =>
        eN == a.numAff &&
        match op with
        | .tmaLoad b _ | .tmaLoadAt b _ _ => a.objId == mbarObjId b
        | .tmaLoadDyn mTerm _ _ =>
          match evalSymVal D tmapVals iterBind? atoms fuel mTerm with
          | some vm => match vm.asConst? with | some b => 0 ≤ b && a.objId == mbarObjId b.toNat | none => false
          | none => false
        | _ => false
      | _ => false
  | .loop .. => false

private theorem atomsSound_lift_ctaUniform_ld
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
      cases s <;> (try (simp [isCtaUniformSReg] at hv; done)) <;> rfl
    | _ => rfl
  have hevVal : ∀ (e : SymTerm), isCtaUniformAtom e = true →
      e.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ = e.evalVal (cutThreadEnv cuts L cid 0) M₀ := by
    intro e; induction e with
    | const _ | unknown => intro _; rfl
    | var v => intro hv; simp only [SymTerm.evalVal, henvEq v hv]
    | app1 f a ih => intro ha; simp only [isCtaUniformAtom] at ha; simp only [SymTerm.evalVal, ih ha]
    | app2 f a b iha ihb =>
      intro h; simp only [isCtaUniformAtom, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, iha h.1.2, ihb h.2]
      cases a.evalVal (cutThreadEnv cuts L cid 0) M₀ with
      | none => rfl
      | some u =>
        cases b.evalVal (cutThreadEnv cuts L cid 0) M₀ with
        | none => rfl
        | some v => cases f <;> (try (simp [isCtaUniformFn2] at h; done)) <;> cases u <;> cases v <;> rfl
    | app3 f c a b ihc iha ihb =>
      intro h; simp only [isCtaUniformAtom, Bool.and_eq_true] at h
      cases f <;> (try (simp [isCtaUniformFn3] at h; done)) <;> simp [SymTerm.evalVal, ihc h.1.1.2, iha h.1.2, ihb h.2]
  have hev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ p.1 = some z := by
    unfold evalInt at hz0 ⊢; rw [hevVal p.1 hpu.1]; exact hz0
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
    have hpair : o.aJ = 0 ∧ e.aJ = 0 := by
      simpa [isCtaUniformSymVal, Bool.and_eq_true, beq_iff_eq] using hpu.2
    simpa [SymVal.Matches, Aff3.eval, hpair.1, hpair.2] using hm0
  | mod4 e =>
    rw [hv] at hpu hm0; have haJ : e.aJ = 0 := beq_iff_eq.mp hpu.2
    simpa [SymVal.Matches, Aff3.eval, haJ] using hm0

private theorem checkSingleSyncOpMatch_sound
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {iterBind? : Option Aff3}
    {atoms : List (SymTerm × SymVal)} {fuel : Nat}
    {pathPfx : List Nat} {it : SyncItemSummary} {a : LoopAnchorSpec}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : ℤ} {q j t : Nat} {iters : List (Nat × Nat)}
    (hchk : checkSingleSyncOpMatch D tmapVals iterBind? atoms fuel pathPfx it a = true)
    (hD : D.Holds x q j)
    (htid : (iterListEnv env iters) .tid = some (.int (t : ℤ)))
    (hiter : ∀ eI, iterBind? = some eI → (iterListEnv env iters) (.iter 0) = some (.int (eI.eval x q j)))
    (htmaps : ∀ p ∈ tmapVals, (iterListEnv env iters) (.tmapBytes p.1) = some (.int p.2))
    (hatoms : AtomsSound (iterListEnv env iters) M₀ x q j t atoms) :
    let tag : SyncActTag := { issuerTid := t, path := a.path, iters, isCopy := a.isCopy }
    if a.isCopy = false then
      ∃ act,
        (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [it]).1[a.actSub]? =
          some (tag, act, a.numAff.eval x q j, false) ∧
        (if a.isWait then (∃ p, act = .waitParity a.objId p) ∨ (a.objId % 5 = 1 ∧ act = .waitRound a.objId)
         else ∃ amt, act = .contrib a.objId amt)
    else
      ∃ cp amt,
        cp ∈ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [it]).2 ∧
        cp[1]? = some (tag, .contrib a.objId amt, a.numAff.eval x q j) := by
  unfold checkSingleSyncOpMatch at hchk
  cases it with
  | loop _ _ _ _ _ _ _ => simp at hchk
  | op site place guard op numTerm =>
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hpathB, haXB⟩, hgdB⟩, hopB⟩ := hchk
    have hpathEq : a.path = pathPfx ++ [place] := beq_iff_eq.mp hpathB
    cases hvg : evalSymVal D tmapVals iterBind? atoms fuel guard with
    | none => rw [hvg] at hgdB; cases hgdB
    | some vg =>
      rw [hvg] at hgdB; dsimp only at hgdB
      cases hcg : vg.asConst? with
      | none => rw [hcg] at hgdB; cases hgdB
      | some cg =>
        rw [hcg] at hgdB
        have hcg1 : cg = 1 := beq_iff_eq.mp hgdB
        subst hcg1
        obtain ⟨zg, hgEv, hgM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel guard vg hvg
        have hzg1 : zg = 1 := asConst?_matches_ld hcg hgM
        subst hzg1
        cases hic : a.isCopy with
        | false =>
          rw [hic] at hopB; dsimp only at hopB ⊢
          cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
          | none => rw [hvn] at hopB; cases hopB
          | some vn =>
            cases vn with
            | aff eN =>
              rw [hvn] at hopB
              obtain ⟨heNEqB, hopB2⟩ := Bool.and_eq_true_iff.mp hopB
              have heNEq : eN = a.numAff := beq_iff_eq.mp heNEqB
              subst heNEq
              obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff a.numAff) hvn
              have hzn : zn = a.numAff.eval x q j := hnM
              subst hzn
              cases op with
              | barArrive id _ =>
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hopB2
                obtain ⟨⟨hwF, hsub0⟩, hoEq⟩ := hopB2
                refine ⟨.contrib (barObjId id) 1, ?_, ?_⟩
                · simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub0]
                · simp [hwF, hoEq]
              | mbarArrive b c _ rel =>
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hopB2
                obtain ⟨⟨⟨hrel, hwF⟩, hsub0⟩, hoEq⟩ := hopB2
                refine ⟨.contrib (mbarObjId b) (max 1 ((evalInt (iterListEnv env iters) M₀ c).getD 1).toNat), ?_, ?_⟩
                · simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hrel, hgEv, hnEv, hpathEq, hic, hsub0]
                · simp [hwF, hoEq]
              | mbarWaitParity b par =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hopB2
                obtain ⟨⟨hwT, hsub0⟩, hoEq⟩ := hopB2
                refine ⟨.waitParity (mbarObjId b) ((((evalInt (iterListEnv env iters) M₀ par).getD 0) % 2).toNat), ?_, ?_⟩
                · simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub0]
                · simp [hwT, hoEq]
              | barSyncAt id _ =>
                simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hopB2
                obtain ⟨hoEq, ⟨hwF, hsub0⟩ | ⟨hwT, hsub1⟩⟩ := hopB2
                · refine ⟨.contrib (barObjId id) 1, ?_, ?_⟩
                  · simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub0]
                  · simp [hwF, hoEq]
                · refine ⟨.waitRound (barObjId id), ?_, ?_⟩
                  · simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub1]
                  · simp [hwT, hoEq, barObjId]
              | barSyncNum id _ =>
                simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hopB2
                obtain ⟨hoEq, ⟨hwF, hsub0⟩ | ⟨hwT, hsub1⟩⟩ := hopB2
                · refine ⟨.contrib (barObjId id) 1, ?_, ?_⟩
                  · simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub0]
                  · simp [hwF, hoEq]
                · refine ⟨.waitRound (barObjId id), ?_, ?_⟩
                  · simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub1]
                  · simp [hwT, hoEq, barObjId]
              | mbarArriveDyn mTerm c _ rel =>
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hopB2
                obtain ⟨⟨⟨hrel, hwF⟩, hsub0⟩, hmB⟩ := hopB2
                cases hvm : evalSymVal D tmapVals iterBind? atoms fuel mTerm with
                | none => rw [hvm] at hmB; cases hmB
                | some vm =>
                  rw [hvm] at hmB; dsimp only at hmB
                  cases hcm : vm.asConst? with
                  | none => rw [hcm] at hmB; cases hmB
                  | some b =>
                    rw [hcm] at hmB; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmB
                    obtain ⟨zm, hmEv, hmM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel mTerm vm hvm
                    have hzm : zm = b := asConst?_matches_ld hcm hmM
                    subst hzm
                    refine ⟨.contrib (mbarObjId zm.toNat) (max 1 ((evalInt (iterListEnv env iters) M₀ c).getD 1).toNat), ?_, ?_⟩
                    · simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hrel, hgEv, hnEv, hmEv, hpathEq, hic, hsub0]
                    · simp [hwF, hmB.2]
              | mbarWaitParityDyn mTerm par =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hopB2
                obtain ⟨⟨hwT, hsub0⟩, hmB⟩ := hopB2
                cases hvm : evalSymVal D tmapVals iterBind? atoms fuel mTerm with
                | none => rw [hvm] at hmB; cases hmB
                | some vm =>
                  rw [hvm] at hmB; dsimp only at hmB
                  cases hcm : vm.asConst? with
                  | none => rw [hcm] at hmB; cases hmB
                  | some b =>
                    rw [hcm] at hmB; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmB
                    obtain ⟨zm, hmEv, hmM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel mTerm vm hvm
                    have hzm : zm = b := asConst?_matches_ld hcm hmM
                    subst hzm
                    refine ⟨.waitParity (mbarObjId zm.toNat) ((((evalInt (iterListEnv env iters) M₀ par).getD 0) % 2).toNat), ?_, ?_⟩
                    · simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgEv, hnEv, hmEv, hpathEq, hic, hsub0]
                    · simp [hwT, hmB.2]
              | _ => simp at hopB2
            | _ => rw [hvn] at hopB; cases hopB
        | true =>
          rw [hic] at hopB; dsimp only at hopB ⊢
          obtain ⟨hws, hopB1⟩ := Bool.and_eq_true_iff.mp hopB
          cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
          | none => rw [hvn] at hopB1; cases hopB1
          | some vn =>
            cases vn with
            | aff eN =>
              rw [hvn] at hopB1
              obtain ⟨heNEqB, hopB2⟩ := Bool.and_eq_true_iff.mp hopB1
              have heNEq : eN = a.numAff := beq_iff_eq.mp heNEqB
              subst heNEq
              obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff a.numAff) hvn
              have hzn : zn = a.numAff.eval x q j := hnM
              subst hzn
              cases op with
              | tmaLoad b bytesTerm =>
                have hoEq : a.objId = mbarObjId b := beq_iff_eq.mp hopB2
                let bytes := max 1 ((evalInt (iterListEnv env iters) M₀ bytesTerm).getD 1).toNat
                let ctag : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := true }
                refine ⟨[(ctag, .waitParity (copyObjId site) 0, 0), (ctag, .contrib (mbarObjId b) bytes, a.numAff.eval x q j)], bytes, ?_, ?_⟩
                · simp [DlfSummary.evalItemsTagged, hgEv, hnEv, ctag, bytes]
                · simp [ctag, hpathEq, hic, hoEq]
              | tmaLoadAt b slotTerm bytesTerm =>
                have hoEq : a.objId = mbarObjId b := beq_iff_eq.mp hopB2
                let sl := ((evalInt (iterListEnv env iters) M₀ slotTerm).getD 0).toNat
                let bytes := max 1 ((evalInt (iterListEnv env iters) M₀ bytesTerm).getD 1).toNat
                let ctag : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := true }
                refine ⟨[(ctag, .waitParity (copyObjId (2 * sl)) 0, 0), (ctag, .contrib (mbarObjId b) bytes, a.numAff.eval x q j)], bytes, ?_, ?_⟩
                · simp [DlfSummary.evalItemsTagged, hgEv, hnEv, ctag, sl, bytes]
                · simp [ctag, hpathEq, hic, hoEq]
              | tmaLoadDyn mTerm slotTerm bytesTerm =>
                dsimp only at hopB2
                cases hvm : evalSymVal D tmapVals iterBind? atoms fuel mTerm with
                | none => rw [hvm] at hopB2; cases hopB2
                | some vm =>
                  rw [hvm] at hopB2; dsimp only at hopB2
                  cases hcm : vm.asConst? with
                  | none => rw [hcm] at hopB2; cases hopB2
                  | some b =>
                    rw [hcm] at hopB2; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hopB2
                    obtain ⟨zm, hmEv, hmM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel mTerm vm hvm
                    have hzm : zm = b := asConst?_matches_ld hcm hmM
                    subst hzm
                    let sl := ((evalInt (iterListEnv env iters) M₀ slotTerm).getD 0).toNat
                    let bytes := max 1 ((evalInt (iterListEnv env iters) M₀ bytesTerm).getD 1).toNat
                    let ctag : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := true }
                    refine ⟨[(ctag, .waitParity (copyObjId (2 * sl)) 0, 0), (ctag, .contrib (mbarObjId zm.toNat) bytes, a.numAff.eval x q j)], bytes, ?_, ?_⟩
                    · simp [DlfSummary.evalItemsTagged, hgEv, hnEv, hmEv, ctag, sl, bytes]
                    · simp [ctag, hpathEq, hic, hopB2.2]
              | _ => simp at hopB2
            | _ => rw [hvn] at hopB1; cases hopB1

/-- Check one group's loop metadata `GroupLoopMeta` against `S.groups[gi]` under `atomsTop`. -/
def checkGroupLoopMeta (D : AffDom) (tmapVals : List (Nat × ℤ)) (atomsTop : List (SymTerm × SymVal))
    (fuel : Nat) (g : SyncGroupSummary) (gm : GroupLoopMeta) : Bool :=
  match splitGroupItemsWithPlace g.items with
  | none => false
  | some (_, none, _) => !gm.hasLoop
  | some (_, some (placeL, gd, tr, _), _) =>
    match evalSymVal D tmapVals none atomsTop fuel gd with
    | some vg =>
      match vg.asConst? with
      | some 0 => !gm.hasLoop
      | some 1 =>
        gm.hasLoop && gm.placeL == placeL && gm.unrollP ≥ 1 &&
        match evalSymVal D tmapVals none atomsTop fuel tr with
        | some (.aff eTr) =>
          eTr.aX == 0 && eTr.aJ == 0 && eTr.aQ == gm.tripsQ && eTr.aC == gm.tripsC
        | _ => false
      | _ => false
    | none => false

/-- Check an anchor `a : LoopAnchorSpec` against `S.groups[a.grpIdx]`, `gm`, and `atomsTop` / `sharedLoop`. -/
def checkAnchorSpec (S : DlfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (fuel : Nat)
    (gMetas : List GroupLoopMeta) (a : LoopAnchorSpec) : Bool :=
  match S.groups[a.grpIdx]?, gMetas[a.grpIdx]? with
  | some g, some gm =>
    match splitGroupItemsWithPlace g.items with
    | none => false
    | some (pre, lp?, post) =>
      match a.sec with
      | 0 =>
        a.numAff.aJ == 0 &&
        match pre[a.itemIdx]? with
        | some it => checkSingleSyncOpMatch D tmapVals none atomsTop fuel [] it a
        | none => false
      | 1 =>
        match lp? with
        | some (placeL, _, _, body) =>
          gm.hasLoop && a.phase < gm.unrollP &&
          match body[a.itemIdx]? with
          | some it =>
            let tQ : Nat := gm.tripsQ.toNat
            let tC : ℤ := max 1 gm.tripsC
            let Dlp := D.withLoop tQ tC
            let ib := some (⟨0, 0, (gm.unrollP : ℤ), (a.phase : ℤ)⟩ : Aff3)
            match extendAtoms Dlp tmapVals ib fuel atomsTop sharedLoop with
            | some atomsLp =>
              checkSingleSyncOpMatch Dlp tmapVals ib atomsLp fuel [placeL] it a
            | none => false
          | none => false
        | none => false
      | 2 =>
        a.numAff.aJ == 0 &&
        match post[a.itemIdx]? with
        | some it => checkSingleSyncOpMatch D tmapVals none atomsTop fuel [] it a
        | none => false
      | _ => false
  | _, _ => false

private theorem mem_allEvaluatedThreadsTagged_copy {S : DlfSummary}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {g : SyncGroupSummary} {t : Nat} {cp : List (SyncActTag × SyncAct × ℤ)}
    (hdyn : S.dynamicCopyWg = false ∧ S.usesExtEval = false ∧ S.explicitWarpSync = false)
    (htLt : t < S.ntid)
    (hfind : S.groups.find? (fun g' => g'.threads.contains t) = some g)
    (hcp : cp ∈ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).2) :
    ∃ tidCopy : Nat, (S.allEvaluatedThreadsTagged L cid M₀ cuts)[tidCopy]? = some cp := by
  unfold DlfSummary.allEvaluatedThreadsTagged
  simp only [hdyn.1, hdyn.2.1, hdyn.2.2, Bool.false_eq_true, ↓reduceIte]
  set perTid := (List.range S.ntid).map fun u =>
    match S.groups.find? (fun g' => g'.threads.contains u) with
    | none => (([], []), [])
    | some g' =>
      let (raw, copies) := DlfSummary.evalItemsTagged u (cutThreadEnv cuts L cid u) M₀ [] [] g'.items
      (DlfSummary.numberRawActsTagged raw, copies)
  have hmemPer : cp ∈ perTid.flatMap (·.2) := by
    refine List.mem_flatMap.mpr ⟨((DlfSummary.numberRawActsTagged (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).1),
        (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).2), ?_, hcp⟩
    refine List.mem_map.mpr ⟨t, List.mem_range.mpr htLt, ?_⟩
    simp only [hfind]
  have hmemAll : cp ∈ perTid.map (·.1.1) ++ perTid.flatMap (·.2) :=
    List.mem_append_right _ hmemPer
  obtain ⟨idx, hlt, heq⟩ := List.getElem_of_mem hmemAll
  refine ⟨idx, ?_⟩
  change (perTid.map (·.1.1) ++ perTid.flatMap (·.2)).toArray[idx]? = some cp
  rw [List.getElem?_toArray, List.getElem?_eq_getElem hlt, heq]

private theorem cta_thread_allEvaluatedThreadsTagged {S : DlfSummary}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {g : SyncGroupSummary} {t : Nat}
    (hdyn : S.dynamicCopyWg = false ∧ S.usesExtEval = false ∧ S.explicitWarpSync = false)
    (hnoSym : itemsNoBarSyncLd g.items = true)
    (htLt : t < S.ntid)
    (hfind : S.groups.find? (fun g' => g'.threads.contains t) = some g) :
    (S.allEvaluatedThreadsTagged L cid M₀ cuts)[t]? =
      some ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).1.map
        (fun p => (p.1, p.2.1, p.2.2.1))) := by
  unfold DlfSummary.allEvaluatedThreadsTagged
  simp only [hdyn.1, hdyn.2.1, hdyn.2.2, Bool.false_eq_true, ↓reduceIte, List.getElem?_toArray]
  set perTid := (List.range S.ntid).map fun u =>
    match S.groups.find? (fun g' => g'.threads.contains u) with
    | none => (([], []), [])
    | some g' =>
      let (raw, copies) := DlfSummary.evalItemsTagged u (cutThreadEnv cuts L cid u) M₀ [] [] g'.items
      (DlfSummary.numberRawActsTagged raw, copies)
  have hlen : (perTid.map (·.1.1)).length = S.ntid := by simp [perTid]
  change (perTid.map (·.1.1) ++ perTid.flatMap (·.2))[t]? = _
  rw [List.getElem?_append_left (by rw [hlen]; exact htLt)]
  simp only [perTid, List.getElem?_map, List.getElem?_range htLt, Option.map_some, hfind]
  congr 1
  exact numberRawActsTagged_of_all_false _ (evalItemsTagged_all_false t _ M₀ [] [] g.items hnoSym)

/-- Extract a concrete `SyncEv` (with exact `groupCtaPos` when `isCopy = false`) from a checked `LoopAnchorSpec`! -/
theorem exists_syncEv_of_anchorSpec
    {S : DlfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta} {a : LoopAnchorSpec}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {x : ℤ} {q j t : Nat} {g : SyncGroupSummary} {gm : GroupLoopMeta}
    (hnoSym : checkNoSymGroups S = true)
    (hew : S.explicitWarpSync = false)
    (hdisj : checkGroupsDisjoint S = true)
    (hD0 : D.Holds x q 0)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atomsTop)
    (hgGet : S.groups[a.grpIdx]? = some g)
    (hgmGet : gMetas[a.grpIdx]? = some gm)
    (hgmChk : checkGroupLoopMeta D tmapVals atomsTop fuel g gm = true)
    (haChk : checkAnchorSpec S D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (htMem : t ∈ g.threads)
    (hjBound : a.sec = 1 → (gm.unrollP * j + a.phase : ℤ) < gm.tripsQ * (q : ℤ) + gm.tripsC) :
    let iters : List (Nat × Nat) := if a.sec = 1 then [(0, gm.unrollP * j + a.phase)] else []
    let tag : SyncActTag := { issuerTid := t, path := a.path, iters, isCopy := a.isCopy }
    ∃ (e : SyncEv (S.numSyncThreads L cid M₀ cuts)),
      S.eventTag? L cid M₀ cuts e = some tag ∧
      (S.syncPlan L cid M₀ cuts).num e = a.numAff.eval x q j ∧
      (if a.isWait then
         a.isCopy = false ∧
         ((∃ p, (S.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitParity a.objId p)) ∨
          (a.objId % 5 = 1 ∧ (S.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitRound a.objId)))
       else (S.syncModel L cid M₀ cuts).contribObj? e = some a.objId) ∧
      (a.isCopy = false → e.1.1 = t ∧
        ∃ pre lp? post, splitGroupItemsWithPlace g.items = some (pre, lp?, post) ∧
          e.2 = groupCtaPos t (cutThreadEnv cuts L cid t) M₀ pre lp? post a.sec (gm.unrollP * j + a.phase) a.itemIdx a.actSub ∧
          (match a.sec with
           | 0 => ∃ it, pre[a.itemIdx]? = some it ∧ a.actSub < (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] [it]).1.length
           | 1 => ∃ placeL gd tr body it, lp? = some (placeL, gd, tr, body) ∧
               evalInt (cutThreadEnv cuts L cid t) M₀ gd = some 1 ∧
               gm.unrollP * j + a.phase < ((evalInt (cutThreadEnv cuts L cid t) M₀ tr).getD 0).toNat ∧
               body[a.itemIdx]? = some it ∧
               a.actSub < (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [placeL] [(0, gm.unrollP * j + a.phase)] [it]).1.length
           | _ => ∃ it, post[a.itemIdx]? = some it ∧ a.actSub < (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] [it]).1.length)) := by
  unfold checkNoSymGroups at hnoSym
  obtain ⟨hdynB, hallNoSym⟩ := Bool.and_eq_true_iff.mp hnoSym
  have hdyn : S.dynamicCopyWg = false ∧ S.usesExtEval = false ∧ S.explicitWarpSync = false := by
    cases h1 : S.dynamicCopyWg <;> cases h2 : S.usesExtEval <;> simp_all
  have hgNoSym : itemsNoBarSyncLd g.items = true := List.all_eq_true.mp hallNoSym g (List.mem_of_getElem? hgGet)
  obtain ⟨htLt, hfind⟩ := groups_find_of_disjoint hdisj hgGet htMem
  set env := cutThreadEnv cuts L cid t
  have htid : env .tid = some (.int (t : ℤ)) := rfl
  have htmapsT : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2) := fun p hp => htmaps p hp
  have hatomsTopT : ∀ (jj : Nat) (its : List (Nat × Nat)),
      AtomsSound (iterListEnv env its) M₀ x q jj t atomsTop := fun jj its =>
    atomsSound_lift_ctaUniform_ld huniTop hatomsTop0 t jj its
  unfold checkAnchorSpec at haChk
  rw [hgGet, hgmGet] at haChk
  dsimp only at haChk
  unfold checkGroupLoopMeta at hgmChk
  cases hsp : splitGroupItemsWithPlace g.items with
  | none => rw [hsp] at haChk; cases haChk
  | some triple =>
    rcases triple with ⟨pre, lp?, post⟩
    rw [hsp] at haChk hgmChk
    dsimp only at haChk hgmChk
    have ⟨_, hspS⟩ := splitGroupItemsWithPlace_sound g.items pre post lp? hsp
    have hctaTh := cta_thread_allEvaluatedThreadsTagged (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) hdyn hgNoSym htLt hfind
    -- Helper to finish CTA event once we have `xs[pos]? = some (tag, act, n, false)`
    have mkCtaEv : ∀ {pos : Nat} {tag : SyncActTag} {act : SyncAct} {n : ℤ},
        a.isCopy = false →
        (DlfSummary.evalItemsTagged t env M₀ [] [] g.items).1[pos]? = some (tag, act, n, false) →
        (if a.isWait then (∃ p, act = .waitParity a.objId p) ∨ (a.objId % 5 = 1 ∧ act = .waitRound a.objId)
         else ∃ amt, act = .contrib a.objId amt) →
        ∃ (e : SyncEv (S.numSyncThreads L cid M₀ cuts)),
          e.1.1 = t ∧ e.2 = pos ∧
          S.eventTag? L cid M₀ cuts e = some tag ∧
          (S.syncPlan L cid M₀ cuts).num e = n ∧
          (if a.isWait then
             a.isCopy = false ∧
             ((∃ p, (S.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitParity a.objId p)) ∨
              (a.objId % 5 = 1 ∧ (S.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitRound a.objId)))
           else (S.syncModel L cid M₀ cuts).contribObj? e = some a.objId) := by
      intro pos tag act n hic hpos hactKind
      have hposM : ((DlfSummary.evalItemsTagged t env M₀ [] [] g.items).1.map (fun p => (p.1, p.2.1, p.2.2.1)))[pos]? =
          some (tag, act, n) := by simp [List.getElem?_map, hpos]
      obtain ⟨htLt', hev, hact, hnum⟩ := S.eventTag?_act_num L cid M₀ cuts hctaTh hposM
      refine ⟨(⟨t, htLt'⟩, pos), rfl, rfl, hev, hnum, ?_⟩
      cases hw : a.isWait
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hactKind ⊢
        obtain ⟨amt, rfl⟩ := hactKind
        simp [SyncModel.contribObj?, SyncModel.actAt, hact]
      · simp only [hw, ↓reduceIte] at hactKind ⊢
        refine ⟨hic, ?_⟩
        rcases hactKind with ⟨p, rfl⟩ | ⟨hm5, rfl⟩
        · exact Or.inl ⟨p, hact⟩
        · exact Or.inr ⟨hm5, hact⟩
    -- Helper to finish Copy event once we have `cp ∈ (...).2` and `cp[1]? = some (tag, .contrib a.objId amt, n)`
    have mkCopyEv : ∀ {cp : List (SyncActTag × SyncAct × ℤ)} {tag : SyncActTag} {amt : Nat} {n : ℤ},
        a.isCopy = true → a.isWait = false →
        cp ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] g.items).2 →
        cp[1]? = some (tag, .contrib a.objId amt, n) →
        ∃ (e : SyncEv (S.numSyncThreads L cid M₀ cuts)),
          S.eventTag? L cid M₀ cuts e = some tag ∧
          (S.syncPlan L cid M₀ cuts).num e = n ∧
          (if a.isWait then
             a.isCopy = false ∧
             ((∃ p, (S.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitParity a.objId p)) ∨
              (a.objId % 5 = 1 ∧ (S.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitRound a.objId)))
           else (S.syncModel L cid M₀ cuts).contribObj? e = some a.objId) ∧
          (a.isCopy = false → False) := by
      intro cp tag amt n hic hiw hcp hcp1
      obtain ⟨tidCopy, hthCopy⟩ := mem_allEvaluatedThreadsTagged_copy (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) hdyn htLt hfind hcp
      obtain ⟨htLt', hev, hact, hnum⟩ := S.eventTag?_act_num L cid M₀ cuts hthCopy hcp1
      refine ⟨(⟨tidCopy, htLt'⟩, 1), hev, hnum, ?_, by simp [hic]⟩
      simp [hiw, SyncModel.contribObj?, SyncModel.actAt, hact]
    -- Split by `a.sec ∈ {0, 1, 2}`
    cases hsec : a.sec with
    | zero =>
      rw [hsec] at haChk; dsimp only at haChk ⊢
      obtain ⟨haJ0B, haChk⟩ := Bool.and_eq_true_iff.mp haChk
      have haJ0 : a.numAff.aJ = 0 := beq_iff_eq.mp haJ0B
      have hnumEq : a.numAff.eval x q 0 = a.numAff.eval x q j := by simp [Aff3.eval, haJ0]
      cases hit : pre[a.itemIdx]? with
      | none => rw [hit] at haChk; cases haChk
      | some it =>
        rw [hit] at haChk
        have hsound := checkSingleSyncOpMatch_sound (env := env) (M₀ := M₀) (x := x) (q := q) (j := 0) (t := t) (iters := [])
          haChk hD0 (by simp [iterListEnv, htid]) (by simp) (fun p hp => by simp [iterListEnv, htmapsT p hp]) (hatomsTopT 0 [])
        dsimp only at hsound
        have hitemsEq : ∃ tailItems, g.items = pre ++ tailItems := by
          cases lp? with
          | none => exact ⟨post, hspS.1⟩
          | some l => rcases l with ⟨pL, gd, tr, body⟩; obtain ⟨s, th, heq, _, _⟩ := hspS; exact ⟨[.loop 0 s pL gd tr th body] ++ post, by simpa [List.append_assoc] using heq⟩
        obtain ⟨tailItems, hitemsEq⟩ := hitemsEq
        cases hic : a.isCopy with
        | false =>
          rw [hic] at hsound; simp only [↓reduceIte] at hsound
          obtain ⟨act, hsub, hactKind⟩ := hsound
          have hsubLt : a.actSub < (DlfSummary.evalItemsTagged t env M₀ [] [] [it]).1.length :=
            (List.getElem?_eq_some_iff.mp hsub).1
          have hpreGet := getElem?_of_item_in_list t env M₀ [] [] pre hit hsub
          have hpreLt : flatItemOffset t env M₀ [] [] pre a.itemIdx + a.actSub <
              (DlfSummary.evalItemsTagged t env M₀ [] [] pre).1.length :=
            (List.getElem?_eq_some_iff.mp hpreGet).1
          have hgGetPos : (DlfSummary.evalItemsTagged t env M₀ [] [] g.items).1[
              flatItemOffset t env M₀ [] [] pre a.itemIdx + a.actSub]? =
              some ({ issuerTid := t, path := a.path, iters := [], isCopy := false }, act, a.numAff.eval x q j, false) := by
            rw [hitemsEq, evalItemsTagged_append, List.getElem?_append_left hpreLt, ← hnumEq]
            simpa [hic] using hpreGet
          obtain ⟨e, he1, he2, hev, hnum, hobj⟩ := mkCtaEv hic hgGetPos hactKind
          refine ⟨e, by simpa [hic] using hev, hnum, by simpa [hic] using hobj, fun _ => ?_⟩
          refine ⟨he1, pre, lp?, post, rfl, ?_, it, hit, hsubLt⟩
          rw [he2]; rfl
        | true =>
          rw [hic] at hsound; simp only [Bool.true_eq_false, ↓reduceIte] at hsound
          obtain ⟨cp, amt, hcpMem, hcp1⟩ := hsound
          have hwiF : a.isWait = false := by
            unfold checkSingleSyncOpMatch at haChk
            cases it with
            | loop _ _ _ _ _ _ _ => simp at haChk
            | op _ _ _ _ _ =>
              rw [hic] at haChk; simp only [Bool.and_eq_true, Bool.not_eq_true'] at haChk
              exact haChk.2.1.1
          have hcpPre := copy_mem_of_item_in_list t env M₀ [] [] pre hit hcpMem
          have hcpG : cp ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] g.items).2 := by
            rw [hitemsEq, evalItemsTagged_append]; exact List.mem_append_left _ hcpPre
          obtain ⟨e, hev, hnum, hobj, _⟩ := mkCopyEv hic hwiF hcpG (by simpa [hnumEq, hic] using hcp1)
          exact ⟨e, by simpa [hic] using hev, hnum, by simpa [hic] using hobj, fun h => by cases h⟩
    | succ s' =>
      cases s' with
      | zero =>
        -- sec = 1 (loop body)
        rw [hsec] at haChk; dsimp only at haChk ⊢
        cases lp? with
        | none => simp at haChk
        | some l =>
          rcases l with ⟨placeL, gd, tr, body⟩
          obtain ⟨sL, thL, hitemsEq, hbodyOps, _⟩ := hspS
          dsimp only at haChk hgmChk
          -- Extract loop guard = 1 and trips = gm.tripsQ * q + gm.tripsC from hgmChk
          cases hvg : evalSymVal D tmapVals none atomsTop fuel gd with
          | none => rw [hvg] at hgmChk; cases hgmChk
          | some vg =>
            rw [hvg] at hgmChk; dsimp only at hgmChk
            cases hcg : vg.asConst? with
            | none => rw [hcg] at hgmChk; cases hgmChk
            | some cg =>
              rw [hcg] at hgmChk
              have hcg1 : cg = 1 := by
                cases cg with
                | ofNat n =>
                  cases n with
                  | zero =>
                    have hhl : gm.hasLoop = true := by
                      simp only [Bool.and_eq_true] at haChk; exact haChk.1.1
                    simp [hhl] at hgmChk
                  | succ m =>
                    cases m with
                    | zero => rfl
                    | succ _ => cases hgmChk
                | negSucc _ => cases hgmChk
              subst hcg1
              obtain ⟨hgm1, htrChk⟩ := Bool.and_eq_true_iff.mp hgmChk
              obtain ⟨hgm2, huPPos⟩ := Bool.and_eq_true_iff.mp hgm1
              obtain ⟨hhasLp, hplEqB⟩ := Bool.and_eq_true_iff.mp hgm2
              have huP1 : 1 ≤ gm.unrollP := decide_eq_true_eq.mp huPPos
              cases hvt : evalSymVal D tmapVals none atomsTop fuel tr with
              | none => rw [hvt] at htrChk; cases htrChk
              | some vt =>
                cases vt with
                | aff eTr =>
                  rw [hvt] at htrChk
                  simp only [Bool.and_eq_true, beq_iff_eq] at htrChk
                  obtain ⟨⟨⟨heTrX, heTrJ⟩, heTrQ⟩, heTrC⟩ := htrChk
                  obtain ⟨zg, hgdEv, hgdM⟩ := evalSymVal_sound hD0 htid (by simp) htmapsT (by simpa [iterListEnv_nil_ld] using hatomsTopT 0 []) fuel gd vg hvg
                  have hzg1 : zg = 1 := asConst?_matches_ld hcg hgdM; subst hzg1
                  obtain ⟨ztr, htrEv, htrM⟩ := evalSymVal_sound hD0 htid (by simp) htmapsT (by simpa [iterListEnv_nil_ld] using hatomsTopT 0 []) fuel tr (.aff eTr) hvt
                  have hztrEq : ztr = gm.tripsQ * (q : ℤ) + gm.tripsC := by
                    simpa [SymVal.Matches, Aff3.eval, heTrX, heTrJ, heTrQ, heTrC] using htrM
                  have hkBound := hjBound hsec
                  set k : Nat := gm.unrollP * j + a.phase
                  have hkLtTrips : k < ((evalInt env M₀ tr).getD 0).toNat := by
                    rw [htrEv, Option.getD_some, hztrEq]; dsimp only [k]; omega
                  -- Extract body item & atomsLp
                  obtain ⟨h1, hbodyChk⟩ := Bool.and_eq_true_iff.mp haChk
                  obtain ⟨_, hphLtB⟩ := Bool.and_eq_true_iff.mp h1
                  cases hit : body[a.itemIdx]? with
                  | none => rw [hit] at hbodyChk; cases hbodyChk
                  | some it =>
                    rw [hit] at hbodyChk; dsimp only at hbodyChk
                    set tQ : Nat := gm.tripsQ.toNat
                    set tC : ℤ := max 1 gm.tripsC
                    set Dlp := D.withLoop tQ tC
                    set ib := some (⟨0, 0, (gm.unrollP : ℤ), (a.phase : ℤ)⟩ : Aff3)
                    cases hext : extendAtoms Dlp tmapVals ib fuel atomsTop sharedLoop with
                    | none => rw [hext] at hbodyChk; cases hbodyChk
                    | some atomsLp =>
                      rw [hext] at hbodyChk
                      have hDlp : Dlp.Holds x q j := by
                        refine ⟨hD0.1, hD0.2.1, hD0.2.2.1, hD0.2.2.2.1, hD0.2.2.2.2.1, hD0.2.2.2.2.2.1, ?_⟩
                        have hq1 : 1 ≤ q := hD0.2.2.1
                        have htrQnn : 0 ≤ gm.tripsQ * (q : ℤ) + gm.tripsC := by omega
                        have : (j : ℤ) ≤ (gm.unrollP : ℤ) * (j : ℤ) := by nlinarith
                        have hqT : gm.tripsQ ≤ (tQ : ℤ) := by dsimp only [tQ]; omega
                        have : gm.tripsQ * (q : ℤ) ≤ (tQ : ℤ) * (q : ℤ) := by nlinarith
                        have : gm.tripsC ≤ tC := le_max_right _ _
                        dsimp only [Dlp, AffDom.withLoop]; omega
                      have htidK : (iterListEnv env [(0, k)]) .tid = some (.int (t : ℤ)) := by simp [iterListEnv, htid]
                      have hiterK : ∀ eI, ib = some eI → (iterListEnv env [(0, k)]) (.iter 0) = some (.int (eI.eval x q j)) := by
                        intro eI heI; injection heI with heI'; subst heI'
                        simp only [iterListEnv, List.lookup, BEq.rfl, Aff3.eval, zero_mul, zero_add, k]
                        push_cast; rfl
                      have htmapsK : ∀ p ∈ tmapVals, (iterListEnv env [(0, k)]) (.tmapBytes p.1) = some (.int p.2) :=
                        fun p hp => by simp [iterListEnv, htmapsT p hp]
                      have hatomsLp := extendAtoms_sound hDlp htidK hiterK htmapsK sharedLoop atomsTop atomsLp (hatomsTopT j [(0, k)]) hext
                      have hsound := checkSingleSyncOpMatch_sound (env := env) (M₀ := M₀) (x := x) (q := q) (j := j) (t := t) (iters := [(0, k)])
                        hbodyChk hDlp htidK hiterK htmapsK hatomsLp
                      dsimp only at hsound
                      -- Connect `[.loop ...]` evaluation with `foldl_tagged_range_split`
                      have hlpEv : DlfSummary.evalItemsTagged t env M₀ [] [] [.loop 0 sL placeL gd tr thL body] =
                          (List.range ((evalInt env M₀ tr).getD 0).toNat).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                            let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, i)] body
                            (aAcc ++ bA, cAcc ++ bC) := by
                        simp [DlfSummary.evalItemsTagged, iterListEnv_nil_ld, hgdEv]
                      have hsplitK := foldl_tagged_range_split t env M₀ [placeL] body ((evalInt env M₀ tr).getD 0).toNat k hkLtTrips
                      cases hic : a.isCopy with
                      | false =>
                        rw [hic] at hsound; simp only [↓reduceIte] at hsound
                        obtain ⟨act, hsub, hactKind⟩ := hsound
                        have hsubLt : a.actSub < (DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k)] [it]).1.length :=
                          (List.getElem?_eq_some_iff.mp hsub).1
                        have hbodyGet := getElem?_of_item_in_list t env M₀ [placeL] [(0, k)] body hit hsub
                        have hbodyLt : flatItemOffset t env M₀ [placeL] [(0, k)] body a.itemIdx + a.actSub <
                            (DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k)] body).1.length :=
                          (List.getElem?_eq_some_iff.mp hbodyGet).1
                        set preLen := (DlfSummary.evalItemsTagged t env M₀ [] [] pre).1.length
                        set iterPref := ((List.range k).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                          let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, i)] body
                          (aAcc ++ bA, cAcc ++ bC)).1
                        have hgGetPos : (DlfSummary.evalItemsTagged t env M₀ [] [] g.items).1[
                            preLen + iterPref.length + flatItemOffset t env M₀ [placeL] [(0, k)] body a.itemIdx + a.actSub]? =
                            some ({ issuerTid := t, path := a.path, iters := [(0, k)], isCopy := false }, act, a.numAff.eval x q j, false) := by
                          rw [hitemsEq, evalItemsTagged_append, evalItemsTagged_append, hlpEv]
                          dsimp only
                          rw [hsplitK.1]
                          have hmid1 := getElem?_append_mid iterPref (DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k)] body).1
                            (((List.range (((evalInt env M₀ tr).getD 0).toNat - (k + 1))).foldl (init := ([], [])) fun (aAcc, cAcc) d =>
                              let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k + 1 + d)] body
                              (aAcc ++ bA, cAcc ++ bC)).1)
                            (flatItemOffset t env M₀ [placeL] [(0, k)] body a.itemIdx + a.actSub)
                            (by simpa [hic] using hbodyGet)
                          have hmid2 := getElem?_append_mid (DlfSummary.evalItemsTagged t env M₀ [] [] pre).1 _
                            (DlfSummary.evalItemsTagged t env M₀ [] [] post).1
                            (iterPref.length + (flatItemOffset t env M₀ [placeL] [(0, k)] body a.itemIdx + a.actSub))
                            hmid1
                          have hidxEq : preLen + iterPref.length + flatItemOffset t env M₀ [placeL] [(0, k)] body a.itemIdx + a.actSub =
                              (DlfSummary.evalItemsTagged t env M₀ [] [] pre).1.length +
                              (iterPref.length + (flatItemOffset t env M₀ [placeL] [(0, k)] body a.itemIdx + a.actSub)) := by
                            dsimp only [preLen]; omega
                          rw [hidxEq]
                          simpa [iterPref, List.append_assoc, List.foldl_map] using hmid2
                        obtain ⟨e, he1, he2, hev, hnum, hobj⟩ := mkCtaEv hic hgGetPos hactKind
                        refine ⟨e, by simpa [hic, k] using hev, hnum, by simpa [hic] using hobj, fun _ => ?_⟩
                        refine ⟨he1, pre, some (placeL, gd, tr, body), post, rfl, ?_, placeL, gd, tr, body, it, rfl, hgdEv, hkLtTrips, hit, hsubLt⟩
                        rw [he2]; rfl
                      | true =>
                        rw [hic] at hsound; simp only [Bool.true_eq_false, ↓reduceIte] at hsound
                        obtain ⟨cp, amt, hcpMem, hcp1⟩ := hsound
                        have hwiF : a.isWait = false := by
                          unfold checkSingleSyncOpMatch at hbodyChk
                          cases it with
                          | loop _ _ _ _ _ _ _ => simp at hbodyChk
                          | op _ _ _ _ _ =>
                            rw [hic] at hbodyChk; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbodyChk
                            exact hbodyChk.2.1.1
                        have hcpBody := copy_mem_of_item_in_list t env M₀ [placeL] [(0, k)] body hit hcpMem
                        have hcpG : cp ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] g.items).2 := by
                          rw [hitemsEq, evalItemsTagged_append, evalItemsTagged_append, hlpEv]
                          dsimp only; rw [hsplitK.2]
                          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hcpBody)))
                        obtain ⟨e, hev, hnum, hobj, _⟩ := mkCopyEv hic hwiF hcpG (by simpa [hic, k] using hcp1)
                        exact ⟨e, by simpa [hic, k] using hev, hnum, by simpa [hic] using hobj, fun h => by cases h⟩
                | _ => rw [hvt] at htrChk; cases htrChk
      | succ s'' =>
        cases s'' with
        | zero =>
          -- sec = 2 (postItems)
          rw [hsec] at haChk; dsimp only at haChk ⊢
          obtain ⟨haJ0B, haChk⟩ := Bool.and_eq_true_iff.mp haChk
          have haJ0 : a.numAff.aJ = 0 := beq_iff_eq.mp haJ0B
          have hnumEq : a.numAff.eval x q 0 = a.numAff.eval x q j := by simp [Aff3.eval, haJ0]
          cases hit : post[a.itemIdx]? with
          | none => rw [hit] at haChk; cases haChk
          | some it =>
            rw [hit] at haChk
            have hsound := checkSingleSyncOpMatch_sound (env := env) (M₀ := M₀) (x := x) (q := q) (j := 0) (t := t) (iters := [])
              haChk hD0 (by simp [iterListEnv, htid]) (by simp) (fun p hp => by simp [iterListEnv, htmapsT p hp]) (hatomsTopT 0 [])
            dsimp only at hsound
            -- Relate `g.items` to `pre ++ lpList ++ post` and match `lpLen` in `groupCtaPos`
            let lpLenTarget (l? : Option (Nat × SymTerm × SymTerm × List SyncItemSummary)) : Nat :=
              match l? with
              | none => 0
              | some (placeL, gd, tr, body) =>
                (DlfSummary.evalItemsTagged t env M₀ [] [] [.loop 0 0 placeL gd tr (.const 1) body]).1.length
            have hitemsSplit : ∃ lpList : List SyncItemSummary,
                g.items = pre ++ lpList ++ post ∧
                (DlfSummary.evalItemsTagged t env M₀ [] [] lpList).1.length = lpLenTarget lp? := by
              cases hlpC : lp? with
              | none =>
                rw [hlpC] at hspS
                exact ⟨[], by simp [hspS.1], by simp [DlfSummary.evalItemsTagged, lpLenTarget]⟩
              | some l =>
                rw [hlpC] at hspS
                rcases l with ⟨placeL, gd, tr, body⟩
                obtain ⟨sL, thL, heq, _, _⟩ := hspS
                refine ⟨[.loop 0 sL placeL gd tr thL body], heq, ?_⟩
                simp [DlfSummary.evalItemsTagged, lpLenTarget]
            obtain ⟨lpList, hitemsEq, hlpLenEq⟩ := hitemsSplit
            cases hic : a.isCopy with
            | false =>
              rw [hic] at hsound; simp only [↓reduceIte] at hsound
              obtain ⟨act, hsub, hactKind⟩ := hsound
              have hsubLt : a.actSub < (DlfSummary.evalItemsTagged t env M₀ [] [] [it]).1.length :=
                (List.getElem?_eq_some_iff.mp hsub).1
              have hpostGet := getElem?_of_item_in_list t env M₀ [] [] post hit hsub
              set preLen := (DlfSummary.evalItemsTagged t env M₀ [] [] pre).1.length
              set lpLen := (DlfSummary.evalItemsTagged t env M₀ [] [] lpList).1.length
              have hgGetPos : (DlfSummary.evalItemsTagged t env M₀ [] [] g.items).1[
                  preLen + lpLen + flatItemOffset t env M₀ [] [] post a.itemIdx + a.actSub]? =
                  some ({ issuerTid := t, path := a.path, iters := [], isCopy := false }, act, a.numAff.eval x q j, false) := by
                rw [hitemsEq, evalItemsTagged_append, evalItemsTagged_append]
                dsimp only
                rw [List.getElem?_append_right (by simp only [List.length_append]; omega)]
                have hsubIdx : preLen + lpLen + flatItemOffset t env M₀ [] [] post a.itemIdx + a.actSub -
                    ((DlfSummary.evalItemsTagged t env M₀ [] [] pre).1 ++ (DlfSummary.evalItemsTagged t env M₀ [] [] lpList).1).length =
                    flatItemOffset t env M₀ [] [] post a.itemIdx + a.actSub := by
                  simp only [List.length_append, preLen, lpLen]; omega
                rw [hsubIdx, ← hnumEq]
                simpa [hic] using hpostGet
              obtain ⟨e, he1, he2, hev, hnum, hobj⟩ := mkCtaEv hic hgGetPos hactKind
              refine ⟨e, by simpa [hic] using hev, hnum, by simpa [hic] using hobj, fun _ => ?_⟩
              refine ⟨he1, pre, lp?, post, rfl, ?_, it, hit, hsubLt⟩
              rw [he2]; unfold groupCtaPos; simp only [preLen, lpLen, hlpLenEq, lpLenTarget]
            | true =>
              rw [hic] at hsound; simp only [Bool.true_eq_false, ↓reduceIte] at hsound
              obtain ⟨cp, amt, hcpMem, hcp1⟩ := hsound
              have hwiF : a.isWait = false := by
                unfold checkSingleSyncOpMatch at haChk
                cases it with
                | loop _ _ _ _ _ _ _ => simp at haChk
                | op _ _ _ _ _ =>
                  rw [hic] at haChk; simp only [Bool.and_eq_true, Bool.not_eq_true'] at haChk
                  exact haChk.2.1.1
              have hcpPost := copy_mem_of_item_in_list t env M₀ [] [] post hit hcpMem
              have hcpG : cp ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] g.items).2 := by
                rw [hitemsEq, evalItemsTagged_append, evalItemsTagged_append]
                exact List.mem_append_right _ hcpPost
              obtain ⟨e, hev, hnum, hobj, _⟩ := mkCopyEv hic hwiF hcpG (by simpa [hnumEq, hic] using hcp1)
              exact ⟨e, by simpa [hic] using hev, hnum, by simpa [hic] using hobj, fun h => by cases h⟩
        | succ _ => rw [hsec] at haChk; simp at haChk

/-! ### Decidable `RoundPrev` Verifier for `barSyncAt`/`barSyncNum` (`LoopDrf`) -/

private def isBarSyncOpLd (b : Nat) : SyncOpSym → Bool
  | .barSyncAt id _ | .barSyncNum id _ => id == b
  | _ => false

private def RawRoundPrevLd (o : Nat) (xs : List (SyncActTag × SyncAct × ℤ × Bool)) : Prop :=
  ∀ (i : Nat) (p : SyncActTag × SyncAct × ℤ × Bool), xs[i]? = some p → p.2.1 = .waitRound o →
    p.2.2.1 ≤ 0 ∨ ∃ i' < i, ∃ (p' : SyncActTag × SyncAct × ℤ × Bool), xs[i']? = some p' ∧ p'.2.1 = .waitRound o ∧ p.2.2.1 ≤ p'.2.2.1 + 1

private def RawCoveredUpToLd (o : Nat) (xs : List (SyncActTag × SyncAct × ℤ × Bool)) (z : ℤ) : Prop :=
  z ≤ 0 ∨ ∃ i < xs.length, ∃ (p : SyncActTag × SyncAct × ℤ × Bool), xs[i]? = some p ∧ p.2.1 = .waitRound o ∧ z ≤ p.2.2.1 + 1

private theorem rawCoveredUpToLd_append_left {o : Nat} {xs ys : List (SyncActTag × SyncAct × ℤ × Bool)} {z : ℤ}
    (h : RawCoveredUpToLd o xs z) : RawCoveredUpToLd o (xs ++ ys) z := by
  rcases h with hle | ⟨i, hilt, p, hget, hact, hz⟩
  · exact Or.inl hle
  · right; refine ⟨i, by simp; omega, p, ?_, hact, hz⟩
    rw [List.getElem?_append_left hilt]; exact hget

private theorem rawRoundPrevLd_append_noWait {o : Nat} {xs ys : List (SyncActTag × SyncAct × ℤ × Bool)}
    (hxs : RawRoundPrevLd o xs)
    (hno : ∀ (j : Nat) (p : SyncActTag × SyncAct × ℤ × Bool), ys[j]? = some p → p.2.1 ≠ .waitRound o) :
    RawRoundPrevLd o (xs ++ ys) := by
  intro i p hget hact
  by_cases hilt : i < xs.length
  · rw [List.getElem?_append_left hilt] at hget
    rcases hxs i p hget hact with h0 | ⟨i', hi', p', hget', hact', hle⟩
    · exact Or.inl h0
    · right; exact ⟨i', hi', p', by rw [List.getElem?_append_left (by omega)]; exact hget', hact', hle⟩
  · rw [List.getElem?_append_right (by omega)] at hget
    exact absurd hact (hno (i - xs.length) p hget)

private theorem rawRoundPrevLd_append_barSync {o : Nat} {xs : List (SyncActTag × SyncAct × ℤ × Bool)}
    {tag : SyncActTag} {a : Nat} {n z : ℤ}
    (hxs : RawRoundPrevLd o xs)
    (hcov : RawCoveredUpToLd o xs z)
    (hn : n ≤ z) :
    RawRoundPrevLd o (xs ++ [(tag, .contrib o a, n, false), (tag, .waitRound o, n, false)]) ∧
    RawCoveredUpToLd o (xs ++ [(tag, .contrib o a, n, false), (tag, .waitRound o, n, false)]) (n + 1) := by
  constructor
  · intro i p hget hact
    by_cases hilt : i < xs.length
    · rw [List.getElem?_append_left hilt] at hget
      rcases hxs i p hget hact with h0 | ⟨i', hi', p', hget', hact', hle⟩
      · exact Or.inl h0
      · right; exact ⟨i', hi', p', by rw [List.getElem?_append_left (by omega)]; exact hget', hact', hle⟩
    · rw [List.getElem?_append_right (by omega)] at hget
      have hd : i - xs.length = 0 ∨ i - xs.length = 1 := by
        have hlt := (List.getElem?_eq_some_iff.mp hget).1
        simp at hlt; omega
      rcases hd with h0 | h1
      · rw [h0] at hget; simp at hget; subst hget; simp at hact
      · rw [h1] at hget; simp at hget; subst hget
        rcases hcov with hz0 | ⟨i', hi', p', hget', hact', hle⟩
        · left; dsimp only; omega
        · right; refine ⟨i', by omega, p', ?_, hact', by dsimp only; omega⟩
          rw [List.getElem?_append_left hi']; exact hget'
  · right
    refine ⟨xs.length + 1, by simp, (tag, .waitRound o, n, false), ?_, rfl, le_refl _⟩
    rw [List.getElem?_append_right (by omega)]
    have hsub : xs.length + 1 - xs.length = 1 := by omega
    rw [hsub]; rfl

private theorem rawRoundPrevLd_append_barSync_le0 {o : Nat} {xs : List (SyncActTag × SyncAct × ℤ × Bool)}
    {tag : SyncActTag} {a : Nat} {n : ℤ}
    (hxs : RawRoundPrevLd o xs) (hn : n ≤ 0) :
    RawRoundPrevLd o (xs ++ [(tag, .contrib o a, n, false), (tag, .waitRound o, n, false)]) := by
  intro i p hget hact
  by_cases hilt : i < xs.length
  · rw [List.getElem?_append_left hilt] at hget
    rcases hxs i p hget hact with h0 | ⟨i', hi', p', hget', hact', hle⟩
    · exact Or.inl h0
    · right; exact ⟨i', hi', p', by rw [List.getElem?_append_left (by omega)]; exact hget', hact', hle⟩
  · rw [List.getElem?_append_right (by omega)] at hget
    have hd : i - xs.length = 0 ∨ i - xs.length = 1 := by
      have hlt := (List.getElem?_eq_some_iff.mp hget).1
      simp at hlt; omega
    rcases hd with h0 | h1
    · rw [h0] at hget; simp at hget; subst hget; simp at hact
    · rw [h1] at hget; simp at hget; subst hget; exact Or.inl hn

private theorem evalItem_noWaitBar_of_false {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {pathPfx : List Nat} {iters : List (Nat × Nat)} {site place : Nat} {gd : SymTerm} {op : SyncOpSym} {numTerm : SymTerm}
    {d b : Nat} (hns : itemsNoBarSyncLdDepth (d + 1) [.op site place gd op numTerm] = true)
    (hnb : isBarSyncOpLd b op = false) :
    ∀ (j : Nat) (p : SyncActTag × SyncAct × ℤ × Bool),
      (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [.op site place gd op numTerm]).1[j]? = some p →
      p.2.1 ≠ .waitRound (barObjId b) := by
  intro j p hget
  have hp : p ∈ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [.op site place gd op numTerm]).1 :=
    List.mem_of_getElem? hget
  unfold DlfSummary.evalItemsTagged at hp
  dsimp only at hp
  split at hp
  · simp [DlfSummary.evalItemsTagged] at hp
  · cases op with
    | barSync _ _ => simp [itemsNoBarSyncLdDepth] at hns
    | barSyncAt id _ =>
      have hne : id ≠ b := by simp [isBarSyncOpLd] at hnb; exact hnb
      simp only [DlfSummary.evalItemsTagged, List.append_nil, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp
      · intro heq; injection heq with ho; unfold barObjId at ho; omega
    | barSyncNum id _ =>
      have hne : id ≠ b := by simp [isBarSyncOpLd] at hnb; exact hnb
      simp only [DlfSummary.evalItemsTagged, List.append_nil, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp
      · intro heq; injection heq with ho; unfold barObjId at ho; omega
    | _ =>
      simp only [DlfSummary.evalItemsTagged, List.append_nil, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      all_goals (subst hp; simp)

private def checkFlatItemsBarRoundPrev (D : AffDom) (tmapVals : List (Nat × ℤ))
    (iterBind? : Option Aff3) (atoms : List (SymTerm × SymVal)) (fuel b : Nat) :
    Aff3 → List SyncItemSummary → Option Aff3
  | cur, [] => some cur
  | cur, it :: rest =>
    match it with
    | .loop .. => none
    | .op _ _ gd op numTerm =>
      if !isBarSyncOpLd b op then
        checkFlatItemsBarRoundPrev D tmapVals iterBind? atoms fuel b cur rest
      else
        let chkLe0 :=
          match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
          | some (.aff e) =>
            if e.aX == 0 && e.aQ == 0 && e.aJ == 0 && decide (e.aC ≤ 0) then
              checkFlatItemsBarRoundPrev D tmapVals iterBind? atoms fuel b cur rest
            else none
          | _ => none
        match evalSymVal D tmapVals iterBind? atoms fuel gd with
        | some vg =>
          match vg.asConst? with
          | some 0 => checkFlatItemsBarRoundPrev D tmapVals iterBind? atoms fuel b cur rest
          | some 1 =>
            match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
            | some (.aff e) =>
              if e.aX == 0 && cur.aX == 0 && e.aQ == cur.aQ && e.aJ == cur.aJ && decide (e.aC ≤ cur.aC) then
                checkFlatItemsBarRoundPrev D tmapVals iterBind? atoms fuel b ⟨0, e.aQ, e.aJ, e.aC + 1⟩ rest
              else none
            | _ => none
          | _ => chkLe0
        | none => chkLe0

private theorem checkFlatItemsBarRoundPrev_sound
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {iterBind? : Option Aff3}
    {atoms : List (SymTerm × SymVal)} {fuel d b : Nat}
    {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {pathPfx : List Nat}
    {x : ℤ} {q j : Nat} {iters : List (Nat × Nat)}
    (hD : D.Holds x q j)
    (htid : (iterListEnv env iters) .tid = some (.int (t : ℤ)))
    (hiter : ∀ eI, iterBind? = some eI → (iterListEnv env iters) (.iter 0) = some (.int (eI.eval x q j)))
    (htmaps : ∀ p ∈ tmapVals, (iterListEnv env iters) (.tmapBytes p.1) = some (.int p.2))
    (hatoms : AtomsSound (iterListEnv env iters) M₀ x q j t atoms) :
    ∀ (items : List SyncItemSummary) (acc : List (SyncActTag × SyncAct × ℤ × Bool)) (cur curEnd : Aff3),
      itemsNoBarSyncLdDepth (d + 1) items = true →
      cur.aX = 0 →
      RawRoundPrevLd (barObjId b) acc →
      RawCoveredUpToLd (barObjId b) acc (cur.eval x q j) →
      checkFlatItemsBarRoundPrev D tmapVals iterBind? atoms fuel b cur items = some curEnd →
      curEnd.aX = 0 ∧
      RawRoundPrevLd (barObjId b) (acc ++ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters items).1) ∧
      RawCoveredUpToLd (barObjId b) (acc ++ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters items).1) (curEnd.eval x q j) := by
  intro items
  induction items with
  | nil =>
    intro acc cur curEnd _ hcurX hrp hcov hchk
    unfold checkFlatItemsBarRoundPrev at hchk
    injection hchk with hEq; subst hEq
    simpa [DlfSummary.evalItemsTagged] using ⟨hcurX, hrp, hcov⟩
  | cons it rest ih =>
    intro acc cur curEnd hns hcurX hrp hcov hchk
    have hconsEq : it :: rest = [it] ++ rest := rfl
    rw [hconsEq, evalItemsTagged_append, ← List.append_assoc]
    have hns1 : itemsNoBarSyncLdDepth (d + 1) [it] = true ∧ itemsNoBarSyncLdDepth (d + 1) rest = true := by
      simp only [itemsNoBarSyncLdDepth, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hns ⊢
      exact hns
    unfold checkFlatItemsBarRoundPrev at hchk
    cases it with
    | loop _ _ _ _ _ _ _ => cases hchk
    | op site place gd op numTerm =>
      dsimp only at hchk
      by_cases hnb : isBarSyncOpLd b op = false
      · rw [hnb] at hchk; simp only [Bool.not_false, ↓reduceIte] at hchk
        have hrp1 := rawRoundPrevLd_append_noWait hrp
          (evalItem_noWaitBar_of_false (t := t) (env := env) (M₀ := M₀) (pathPfx := pathPfx) (iters := iters) hns1.1 hnb)
        have hcov1 := rawCoveredUpToLd_append_left (ys := (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [.op site place gd op numTerm]).1) hcov
        exact ih _ cur curEnd hns1.2 hcurX hrp1 hcov1 hchk
      · have hbt : isBarSyncOpLd b op = true := Bool.eq_true_of_not_eq_false hnb
        rw [hbt] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hbarEq : ∀ (z : ℤ), evalInt (iterListEnv env iters) M₀ gd = some 1 →
            evalInt (iterListEnv env iters) M₀ numTerm = some z →
            ∃ tag : SyncActTag,
              (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [.op site place gd op numTerm]).1 =
                [(tag, .contrib (barObjId b) 1, z, false), (tag, .waitRound (barObjId b), z, false)] := by
          intro z hgd1 hnEv
          cases op with
          | barSyncAt id _ =>
            have hid : id = b := beq_iff_eq.mp (by simpa [isBarSyncOpLd] using hbt)
            subst hid
            refine ⟨{ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := true }, ?_⟩
            simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd1, hnEv]
          | barSyncNum id _ =>
            have hid : id = b := beq_iff_eq.mp (by simpa [isBarSyncOpLd] using hbt)
            subst hid
            refine ⟨{ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := true }, ?_⟩
            simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd1, hnEv]
          | _ => simp [isBarSyncOpLd] at hbt
        have hle0Case : (match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
            | some (.aff e) =>
              if e.aX == 0 && e.aQ == 0 && e.aJ == 0 && decide (e.aC ≤ 0) then
                checkFlatItemsBarRoundPrev D tmapVals iterBind? atoms fuel b cur rest
              else none
            | _ => none) = some curEnd →
            curEnd.aX = 0 ∧
            RawRoundPrevLd (barObjId b) (acc ++ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [.op site place gd op numTerm]).1 ++
              (DlfSummary.evalItemsTagged t env M₀ pathPfx iters rest).1) ∧
            RawCoveredUpToLd (barObjId b) (acc ++ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [.op site place gd op numTerm]).1 ++
              (DlfSummary.evalItemsTagged t env M₀ pathPfx iters rest).1) (curEnd.eval x q j) := by
          intro hc0
          cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
          | none => rw [hvn] at hc0; cases hc0
          | some vn =>
            cases vn with
            | aff e =>
              rw [hvn] at hc0; dsimp only at hc0
              split_ifs at hc0 with hcond
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              obtain ⟨⟨⟨heX, heQ⟩, heJ⟩, heC⟩ := hcond
              obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff e) hvn
              have hznLe : zn ≤ 0 := by
                have : zn = e.eval x q j := hnM
                simp only [Aff3.eval, heX, heQ, heJ, zero_mul, zero_add] at this; omega
              have hrp1 : RawRoundPrevLd (barObjId b) (acc ++ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [.op site place gd op numTerm]).1) := by
                by_cases hgd1 : evalInt (iterListEnv env iters) M₀ gd = some 1
                · obtain ⟨tag, heq⟩ := hbarEq zn hgd1 hnEv
                  rw [heq]; exact rawRoundPrevLd_append_barSync_le0 hrp hznLe
                · have hne : (evalInt (iterListEnv env iters) M₀ gd != some 1) = true := bne_iff_ne.mpr hgd1
                  have hemp : (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [.op site place gd op numTerm]).1 = [] := by
                    simp [DlfSummary.evalItemsTagged, hne]
                  rw [hemp, List.append_nil]; exact hrp
              exact ih _ cur curEnd hns1.2 hcurX hrp1 (rawCoveredUpToLd_append_left hcov) hc0
            | _ => rw [hvn] at hc0; cases hc0
        cases hvg : evalSymVal D tmapVals iterBind? atoms fuel gd with
        | none => rw [hvg] at hchk; exact hle0Case hchk
        | some vg =>
          rw [hvg] at hchk; dsimp only at hchk
          cases hcg : vg.asConst? with
          | none => rw [hcg] at hchk; exact hle0Case hchk
          | some cg =>
            rw [hcg] at hchk
            cases cg with
            | negSucc _ => exact hle0Case hchk
            | ofNat n =>
              cases n with
              | zero =>
                obtain ⟨zg, hgEv, hgM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel gd vg hvg
                have hzg0 : zg = 0 := asConst?_matches_ld hcg hgM; subst hzg0
                have hemp : (DlfSummary.evalItemsTagged t env M₀ pathPfx iters [.op site place gd op numTerm]).1 = [] := by
                  simp [DlfSummary.evalItemsTagged, hgEv]
                rw [hemp, List.append_nil]
                exact ih acc cur curEnd hns1.2 hcurX hrp hcov hchk
              | succ m =>
                cases m with
                | zero =>
                  obtain ⟨zg, hgEv, hgM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel gd vg hvg
                  have hzg1 : zg = 1 := asConst?_matches_ld hcg hgM; subst hzg1
                  cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
                  | none => rw [hvn] at hchk; cases hchk
                  | some vn =>
                    cases vn with
                    | aff e =>
                      rw [hvn] at hchk; dsimp only at hchk
                      by_cases hcond : (e.aX == 0 && cur.aX == 0 && e.aQ == cur.aQ && e.aJ == cur.aJ && decide (e.aC ≤ cur.aC)) = true
                      · rw [if_pos hcond] at hchk
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                        obtain ⟨⟨⟨⟨heX, _⟩, heQ⟩, heJ⟩, heC⟩ := hcond
                        obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff e) hvn
                        have hzn : zn = e.eval x q j := hnM
                        have hle : zn ≤ cur.eval x q j := by
                          rw [hzn]; unfold Aff3.eval; rw [heX, hcurX, heQ, heJ]; omega
                        obtain ⟨tag, hEq1⟩ := hbarEq zn hgEv hnEv
                        rw [hEq1]
                        obtain ⟨hrp1, hcov1⟩ := rawRoundPrevLd_append_barSync hrp hcov hle
                        have hcov1' : RawCoveredUpToLd (barObjId b)
                            (acc ++ [(tag, .contrib (barObjId b) 1, zn, false), (tag, .waitRound (barObjId b), zn, false)])
                            ((⟨0, e.aQ, e.aJ, e.aC + 1⟩ : Aff3).eval x q j) := by
                          have hzn1 : (⟨0, e.aQ, e.aJ, e.aC + 1⟩ : Aff3).eval x q j = zn + 1 := by
                            rw [hzn]; unfold Aff3.eval; rw [heX]; ring
                          rw [hzn1]; exact hcov1
                        exact ih _ ⟨0, e.aQ, e.aJ, e.aC + 1⟩ curEnd hns1.2 rfl hrp1 hcov1' hchk
                      · rw [if_neg hcond] at hchk; cases hchk
                    | _ => rw [hvn] at hchk; cases hchk
                | succ _ => exact hle0Case hchk

def checkGroupBarRoundPrev1D (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (fuel : Nat)
    (g : SyncGroupSummary) (gm : GroupLoopMeta) (b : Nat) : Bool :=
  match splitGroupItemsWithPlace g.items with
  | none => false
  | some (pre, lp?, post) =>
    match checkFlatItemsBarRoundPrev D tmapVals none atomsTop fuel b (Aff3.const 0) pre with
    | none => false
    | some curPre =>
      if curPre.aX != 0 || curPre.aJ != 0 then false
      else
        let curAfter? : Option Aff3 :=
          match lp? with
          | none => some curPre
          | some (_, _, _, body) =>
            if !gm.hasLoop then some curPre
            else
              let m := body.countP fun it =>
                match it with | .op _ _ _ op _ => isBarSyncOpLd b op | .loop .. => false
              if m == 0 then some curPre
              else if gm.tripsQ == 0 && decide (gm.tripsC ≤ 0) then some curPre
              else if decide (0 ≤ gm.tripsQ) then
                let Dlp := D.withLoop gm.tripsQ.toNat gm.tripsC
                let ib := some (⟨0, 0, 1, 0⟩ : Aff3)
                match extendAtoms Dlp tmapVals ib fuel atomsTop sharedLoop with
                | none => none
                | some atomsLp =>
                  let cur0 : Aff3 := ⟨0, curPre.aQ, (m : ℤ), curPre.aC⟩
                  match checkFlatItemsBarRoundPrev Dlp tmapVals ib atomsLp fuel b cur0 body with
                  | none => none
                  | some curEnd =>
                    if curEnd == ⟨0, curPre.aQ, (m : ℤ), curPre.aC + (m : ℤ)⟩ then
                      if decide (0 ≤ gm.tripsQ + gm.tripsC) then
                        some ⟨0, curPre.aQ + (m : ℤ) * gm.tripsQ, 0, curPre.aC + (m : ℤ) * gm.tripsC⟩
                      else
                        some curPre
                    else none
              else none
        match curAfter? with
        | none => false
        | some curAfter =>
          (checkFlatItemsBarRoundPrev D tmapVals none atomsTop fuel b curAfter post).isSome

private theorem checkGroupBarRoundPrev1D_sound
    {S : DlfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {g : SyncGroupSummary} {gm : GroupLoopMeta} {gi b : Nat}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {x : ℤ} {q t : Nat}
    (hnoSym : checkNoSymGroups S = true)
    (hew : S.explicitWarpSync = false)
    (hdisj : checkGroupsDisjoint S = true)
    (hD0 : D.Holds x q 0)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atomsTop)
    (hgGet : S.groups[gi]? = some g)
    (hgmChk : checkGroupLoopMeta D tmapVals atomsTop fuel g gm = true)
    (hchk : checkGroupBarRoundPrev1D D tmapVals atomsTop sharedLoop fuel g gm b = true)
    (htMem : t ∈ g.threads)
    (htNum : t < S.numSyncThreads L cid M₀ cuts) :
    (S.syncModel L cid M₀ cuts).RoundPrev (S.syncPlan L cid M₀ cuts) (barObjId b) ⟨t, htNum⟩ := by
  unfold checkNoSymGroups at hnoSym
  obtain ⟨hdynB, hallNoSym⟩ := Bool.and_eq_true_iff.mp hnoSym
  have hdyn : S.dynamicCopyWg = false ∧ S.usesExtEval = false ∧ S.explicitWarpSync = false := by
    cases h1 : S.dynamicCopyWg <;> cases h2 : S.usesExtEval <;> simp_all
  have hgNoSym : itemsNoBarSyncLd g.items = true := List.all_eq_true.mp hallNoSym g (List.mem_of_getElem? hgGet)
  obtain ⟨htLt, hfind⟩ := groups_find_of_disjoint hdisj hgGet htMem
  set env := cutThreadEnv cuts L cid t
  have htid : env .tid = some (.int (t : ℤ)) := rfl
  have htmapsT : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2) := fun p hp => htmaps p hp
  have hatomsTopT : ∀ (jj : Nat) (its : List (Nat × Nat)),
      AtomsSound (iterListEnv env its) M₀ x q jj t atomsTop := fun jj its =>
    atomsSound_lift_ctaUniform_ld huniTop hatomsTop0 t jj its
  have hctaTh := cta_thread_allEvaluatedThreadsTagged (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) hdyn hgNoSym htLt hfind
  have hrawRP : RawRoundPrevLd (barObjId b) (DlfSummary.evalItemsTagged t env M₀ [] [] g.items).1 := by
    unfold checkGroupBarRoundPrev1D at hchk
    unfold checkGroupLoopMeta at hgmChk
    cases hsp : splitGroupItemsWithPlace g.items with
    | none => rw [hsp] at hchk; cases hchk
    | some triple =>
      rcases triple with ⟨pre, lp?, post⟩
      rw [hsp] at hchk hgmChk; dsimp only at hchk hgmChk
      have ⟨_, hspS⟩ := splitGroupItemsWithPlace_sound g.items pre post lp? hsp
      have hnsSplit : itemsNoBarSyncLdDepth 8 pre = true ∧ itemsNoBarSyncLdDepth 8 post = true ∧
          ∀ pL gd tr body, lp? = some (pL, gd, tr, body) → itemsNoBarSyncLdDepth 7 body = true := by
        cases hlpC : lp? with
        | none =>
          rw [hlpC] at hspS; rw [hspS.1] at hgNoSym
          simp only [itemsNoBarSyncLd, itemsNoBarSyncLdDepth, List.all_append, Bool.and_eq_true] at hgNoSym
          exact ⟨hgNoSym.1, hgNoSym.2, fun _ _ _ _ h => by cases h⟩
        | some lp =>
          rcases lp with ⟨pL, gd, tr, body⟩
          rw [hlpC] at hspS
          obtain ⟨sL, thL, heq, _, _⟩ := hspS
          rw [heq] at hgNoSym
          simp only [itemsNoBarSyncLd, itemsNoBarSyncLdDepth, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hgNoSym
          refine ⟨hgNoSym.1.1, hgNoSym.2, fun _ _ _ _ h => ?_⟩
          injection h with h'; rcases h' with ⟨_, _, _, rfl⟩; exact hgNoSym.1.2
      cases hpreChk : checkFlatItemsBarRoundPrev D tmapVals none atomsTop fuel b (Aff3.const 0) pre with
      | none => rw [hpreChk] at hchk; cases hchk
      | some curPre =>
        rw [hpreChk] at hchk; dsimp only at hchk
        by_cases hbad : (curPre.aX != 0 || curPre.aJ != 0) = true
        · rw [if_pos hbad] at hchk; cases hchk
        · rw [if_neg hbad] at hchk
          have hpreX : curPre.aX = 0 := by cases h : curPre.aX == 0; exfalso; apply hbad; simp [bne, h]; exact beq_iff_eq.mp h
          have hpreJ : curPre.aJ = 0 := by cases h : curPre.aJ == 0; exfalso; apply hbad; simp [bne, h]; exact beq_iff_eq.mp h
          have hpreS := checkFlatItemsBarRoundPrev_sound (d := 7) (pathPfx := []) hD0 (by simp [iterListEnv, htid]) (by simp)
            (fun p hp => by simp [iterListEnv, htmapsT p hp]) (hatomsTopT 0 []) pre [] (Aff3.const 0) curPre
            hnsSplit.1 rfl (fun _ _ h => by cases h) (Or.inl (by simp [Aff3.eval, Aff3.const])) hpreChk
          simp only [List.nil_append] at hpreS
          -- Now establish `RawRoundPrevLd` and `RawCoveredUpToLd` after `pre ++ lpList`
          have hAfterLp : ∃ lpList curAfter,
              g.items = pre ++ lpList ++ post ∧
              curAfter.aX = 0 ∧
              RawRoundPrevLd (barObjId b) ((DlfSummary.evalItemsTagged t env M₀ [] [] pre).1 ++
                (DlfSummary.evalItemsTagged t env M₀ [] [] lpList).1) ∧
              RawCoveredUpToLd (barObjId b) ((DlfSummary.evalItemsTagged t env M₀ [] [] pre).1 ++
                (DlfSummary.evalItemsTagged t env M₀ [] [] lpList).1) (curAfter.eval x q 0) ∧
              (checkFlatItemsBarRoundPrev D tmapVals none atomsTop fuel b curAfter post).isSome = true := by
            cases hlpC : lp? with
            | none =>
              rw [hlpC] at hchk hspS; dsimp only at hchk
              refine ⟨[], curPre, by simp [hspS.1], hpreX, by simpa [DlfSummary.evalItemsTagged] using hpreS.2.1,
                by simpa [DlfSummary.evalItemsTagged] using hpreS.2.2, hchk⟩
            | some lp =>
              rcases lp with ⟨placeL, gdL, trL, body⟩
              rw [hlpC] at hchk hgmChk hspS; dsimp only at hchk hgmChk
              obtain ⟨sL, thL, hitemsEq, hbodyOps, _⟩ := hspS
              have hbodyNs := hnsSplit.2.2 placeL gdL trL body hlpC
              by_cases hhl : (!gm.hasLoop) = true
              · rw [if_pos hhl] at hchk; dsimp only at hchk
                have hhlF : gm.hasLoop = false := by cases h : gm.hasLoop <;> simp_all
                cases hvg : evalSymVal D tmapVals none atomsTop fuel gdL with
                | none => rw [hvg] at hgmChk; cases hgmChk
                | some vg =>
                  rw [hvg] at hgmChk; dsimp only at hgmChk
                  cases hcg : vg.asConst? with
                  | none => rw [hcg] at hgmChk; cases hgmChk
                  | some cg =>
                    rw [hcg] at hgmChk
                    have hcg0 : cg = 0 := by
                      cases cg with
                      | negSucc _ => cases hgmChk
                      | ofNat n =>
                        cases n with
                        | zero => rfl
                        | succ m =>
                          cases m with
                          | zero => simp [hhlF] at hgmChk
                          | succ _ => cases hgmChk
                    subst hcg0
                    obtain ⟨zg, hgdEv, hgdM⟩ := evalSymVal_sound hD0 htid (by simp) htmapsT (by simpa [iterListEnv_nil_ld] using hatomsTopT 0 []) fuel gdL vg hvg
                    have hzg0 : zg = 0 := asConst?_matches_ld hcg hgdM; subst hzg0
                    have hemp : (DlfSummary.evalItemsTagged t env M₀ [] [] [.loop 0 sL placeL gdL trL thL body]).1 = [] := by
                      simp [DlfSummary.evalItemsTagged, iterListEnv_nil_ld, hgdEv]
                    refine ⟨[.loop 0 sL placeL gdL trL thL body], curPre, hitemsEq, hpreX,
                      by rw [hemp, List.append_nil]; exact hpreS.2.1,
                      by rw [hemp, List.append_nil]; exact hpreS.2.2, hchk⟩
              · rw [if_neg hhl] at hchk
                have hhlT : gm.hasLoop = true := by cases h : gm.hasLoop <;> simp_all
                -- Extract `gdL = 1` and `trL = tripsQ * q + tripsC` from `hgmChk`
                cases hvg : evalSymVal D tmapVals none atomsTop fuel gdL with
                | none => rw [hvg] at hgmChk; cases hgmChk
                | some vg =>
                  rw [hvg] at hgmChk; dsimp only at hgmChk
                  cases hcg : vg.asConst? with
                  | none => rw [hcg] at hgmChk; cases hgmChk
                  | some cg =>
                    rw [hcg] at hgmChk
                    have hcg1 : cg = 1 := by
                      cases cg with
                      | negSucc _ => cases hgmChk
                      | ofNat n =>
                        cases n with
                        | zero => simp [hhlT] at hgmChk
                        | succ m =>
                          cases m with
                          | zero => rfl
                          | succ _ => cases hgmChk
                    subst hcg1
                    obtain ⟨_, htrChk⟩ := Bool.and_eq_true_iff.mp hgmChk
                    cases hvt : evalSymVal D tmapVals none atomsTop fuel trL with
                    | none => rw [hvt] at htrChk; cases htrChk
                    | some vt =>
                      cases vt with
                      | aff eTr =>
                        rw [hvt] at htrChk; simp only [Bool.and_eq_true, beq_iff_eq] at htrChk
                        obtain ⟨⟨⟨heTrX, heTrJ⟩, heTrQ⟩, heTrC⟩ := htrChk
                        obtain ⟨zg, hgdEv, hgdM⟩ := evalSymVal_sound hD0 htid (by simp) htmapsT (by simpa [iterListEnv_nil_ld] using hatomsTopT 0 []) fuel gdL vg hvg
                        have hzg1 : zg = 1 := asConst?_matches_ld hcg hgdM; subst hzg1
                        obtain ⟨ztr, htrEv, htrM⟩ := evalSymVal_sound hD0 htid (by simp) htmapsT (by simpa [iterListEnv_nil_ld] using hatomsTopT 0 []) fuel trL (.aff eTr) hvt
                        have hztrEq : ztr = gm.tripsQ * (q : ℤ) + gm.tripsC := by
                          simpa [SymVal.Matches, Aff3.eval, heTrX, heTrJ, heTrQ, heTrC] using htrM
                        set nTrips : Nat := ((evalInt env M₀ trL).getD 0).toNat
                        have hlpEv : (DlfSummary.evalItemsTagged t env M₀ [] [] [.loop 0 sL placeL gdL trL thL body]).1 =
                            ((List.range nTrips).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
                              let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k)] body
                              (aAcc ++ bA, cAcc ++ bC)).1 := by
                          simp [DlfSummary.evalItemsTagged, iterListEnv_nil_ld, hgdEv, nTrips]
                        set m := body.countP fun it => match it with | .op _ _ _ op _ => isBarSyncOpLd b op | .loop .. => false
                        by_cases hm0 : (m == 0) = true
                        · rw [if_pos hm0] at hchk; dsimp only at hchk
                          have hmZ : m = 0 := beq_iff_eq.mp hm0
                          have hnoBody : ∀ (k : Nat), ∀ (j : Nat) (p : SyncActTag × SyncAct × ℤ × Bool), (DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k)] body).1[j]? = some p → p.2.1 ≠ .waitRound (barObjId b) := by
                            intro k
                            have hgo : ∀ (xs : List SyncItemSummary),
                                xs.all (fun it => match it with | .op .. => true | .loop .. => false) = true →
                                itemsNoBarSyncLdDepth 7 xs = true →
                                xs.countP (fun it => match it with | .op _ _ _ op _ => isBarSyncOpLd b op | .loop .. => false) = 0 →
                                ∀ (j : Nat) (p : SyncActTag × SyncAct × ℤ × Bool), (DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k)] xs).1[j]? = some p → p.2.1 ≠ .waitRound (barObjId b) := by
                              intro xs; induction xs with
                              | nil => intro _ _ _ j p h; simp [DlfSummary.evalItemsTagged] at h
                              | cons it0 tl iht =>
                                intro hops hns' hcnt j p hget
                                cases it0 with
                                | loop _ _ _ _ _ _ _ => simp at hops
                                | op s0 p0 g0 op0 n0 =>
                                  have hcons' : .op s0 p0 g0 op0 n0 :: tl = [.op s0 p0 g0 op0 n0] ++ tl := rfl
                                  rw [hcons', evalItemsTagged_append] at hget
                                  simp only [List.all_cons, Bool.and_eq_true] at hops
                                  simp only [itemsNoBarSyncLdDepth, List.all_cons, Bool.and_eq_true] at hns'
                                  have hnb0 : isBarSyncOpLd b op0 = false := by
                                    cases h : isBarSyncOpLd b op0
                                    · rfl
                                    · simp [List.countP_cons, h] at hcnt
                                  have hcntTl : tl.countP (fun it => match it with | .op _ _ _ op _ => isBarSyncOpLd b op | .loop .. => false) = 0 := by
                                    simp only [List.countP_cons, hnb0, Bool.false_eq_true, ↓reduceIte] at hcnt; exact hcnt
                                  by_cases hlt : j < (DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k)] [.op s0 p0 g0 op0 n0]).1.length
                                  · rw [List.getElem?_append_left hlt] at hget
                                    exact evalItem_noWaitBar_of_false (d := 6) (by simp [itemsNoBarSyncLdDepth, hns'.1]) hnb0 j p hget
                                  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
                                    exact iht hops.2 hns'.2 hcntTl _ p hget
                            exact hgo body (by rw [List.all_eq_true] at hbodyOps ⊢; intro it hit; have := hbodyOps it hit; cases it <;> exact this) hbodyNs hmZ
                          have hnoLoop : ∀ (n : Nat), ∀ (j : Nat) (p : SyncActTag × SyncAct × ℤ × Bool),
                              ((List.range n).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
                                let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k)] body
                                (aAcc ++ bA, cAcc ++ bC)).1[j]? = some p → p.2.1 ≠ .waitRound (barObjId b) := by
                            intro n; induction n with
                            | zero => intro j p h; simp at h
                            | succ n' ihn =>
                              intro j p hget
                              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hget
                              dsimp only at hget
                              by_cases hlt : j < ((List.range n').foldl (init := ([], [])) fun (aAcc, cAcc) k =>
                                  let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k)] body
                                  (aAcc ++ bA, cAcc ++ bC)).1.length
                              · rw [List.getElem?_append_left hlt] at hget; exact ihn j p hget
                              · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget; exact hnoBody n' _ p hget
                          refine ⟨[.loop 0 sL placeL gdL trL thL body], curPre, hitemsEq, hpreX,
                            by rw [hlpEv]; exact rawRoundPrevLd_append_noWait hpreS.2.1 (hnoLoop nTrips),
                            rawCoveredUpToLd_append_left hpreS.2.2, hchk⟩
                        · rw [if_neg hm0] at hchk
                          by_cases htr0 : (gm.tripsQ == 0 && decide (gm.tripsC ≤ 0)) = true
                          · rw [if_pos htr0] at hchk; dsimp only at hchk
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htr0
                            have hn0 : nTrips = 0 := by
                              dsimp only [nTrips]; rw [htrEv, Option.getD_some, hztrEq, htr0.1]; omega
                            have hemp : (DlfSummary.evalItemsTagged t env M₀ [] [] [.loop 0 sL placeL gdL trL thL body]).1 = [] := by
                              rw [hlpEv, hn0]; rfl
                            refine ⟨[.loop 0 sL placeL gdL trL thL body], curPre, hitemsEq, hpreX,
                              by rw [hemp, List.append_nil]; exact hpreS.2.1,
                              by rw [hemp, List.append_nil]; exact hpreS.2.2, hchk⟩
                          · rw [if_neg htr0] at hchk
                            by_cases hqnn : decide (0 ≤ gm.tripsQ) = true
                            · rw [if_pos hqnn] at hchk
                              have hqGe0 : 0 ≤ gm.tripsQ := decide_eq_true_eq.mp hqnn
                              set Dlp := D.withLoop gm.tripsQ.toNat gm.tripsC
                              set ib := some (⟨0, 0, 1, 0⟩ : Aff3)
                              cases hext : extendAtoms Dlp tmapVals ib fuel atomsTop sharedLoop with
                              | none => rw [hext] at hchk; cases hchk
                              | some atomsLp =>
                                rw [hext] at hchk; dsimp only at hchk
                                set cur0 : Aff3 := ⟨0, curPre.aQ, (m : ℤ), curPre.aC⟩
                                cases hbdChk : checkFlatItemsBarRoundPrev Dlp tmapVals ib atomsLp fuel b cur0 body with
                                | none => rw [hbdChk] at hchk; cases hchk
                                | some curEnd =>
                                  rw [hbdChk] at hchk; dsimp only at hchk
                                  by_cases hendEq : (curEnd == ⟨0, curPre.aQ, (m : ℤ), curPre.aC + (m : ℤ)⟩) = true
                                  · rw [if_pos hendEq] at hchk
                                    have hcurEndEq : curEnd = ⟨0, curPre.aQ, (m : ℤ), curPre.aC + (m : ℤ)⟩ := beq_iff_eq.mp hendEq
                                    -- Prove by induction on `n ≤ nTrips` that prefix + `range n` satisfies `RawRoundPrevLd` and `RawCoveredUpToLd` at `curPre + m * n`
                                    have hloopInd : ∀ (n : Nat), n ≤ nTrips →
                                        let accN := (DlfSummary.evalItemsTagged t env M₀ [] [] pre).1 ++
                                          ((List.range n).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
                                            let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ [placeL] [(0, k)] body
                                            (aAcc ++ bA, cAcc ++ bC)).1
                                        RawRoundPrevLd (barObjId b) accN ∧
                                        RawCoveredUpToLd (barObjId b) accN (curPre.eval x q 0 + (m : ℤ) * (n : ℤ)) := by
                                      intro n
                                      induction n with
                                      | zero =>
                                        intro _
                                        simpa using ⟨hpreS.2.1, hpreS.2.2⟩
                                      | succ n' ihn =>
                                        intro hleN
                                        obtain ⟨hrp', hcov'⟩ := ihn (by omega)
                                        have hn'Lt : (n' : ℤ) < (gm.tripsQ.toNat : ℤ) * (q : ℤ) + gm.tripsC := by
                                          have hlt : n' < nTrips := by omega
                                          dsimp only [nTrips] at hlt; rw [htrEv, Option.getD_some, hztrEq] at hlt
                                          have hqTo : (gm.tripsQ.toNat : ℤ) = gm.tripsQ := Int.toNat_of_nonneg hqGe0
                                          rw [hqTo]; omega
                                        have hDlp : Dlp.Holds x q n' :=
                                          ⟨hD0.1, hD0.2.1, hD0.2.2.1, hD0.2.2.2.1, hD0.2.2.2.2.1, hD0.2.2.2.2.2.1, hn'Lt⟩
                                        have htidK : (iterListEnv env [(0, n')]) .tid = some (.int (t : ℤ)) := by simp [iterListEnv, htid]
                                        have hiterK : ∀ eI, ib = some eI → (iterListEnv env [(0, n')]) (.iter 0) = some (.int (eI.eval x q n')) := by
                                          intro eI heI; injection heI with heI'; subst heI'
                                          simp [iterListEnv, Aff3.eval]
                                        have htmapsK : ∀ p ∈ tmapVals, (iterListEnv env [(0, n')]) (.tmapBytes p.1) = some (.int p.2) :=
                                          fun p hp => by simp [iterListEnv, htmapsT p hp]
                                        have hatomsLp := extendAtoms_sound hDlp htidK hiterK htmapsK sharedLoop atomsTop atomsLp (hatomsTopT n' [(0, n')]) hext
                                        have hcur0Eq : cur0.eval x q n' = curPre.eval x q 0 + (m : ℤ) * (n' : ℤ) := by
                                          simp only [cur0, Aff3.eval, hpreX, hpreJ]; ring
                                        have hstep := checkFlatItemsBarRoundPrev_sound (d := 6) (pathPfx := [placeL]) hDlp htidK hiterK htmapsK hatomsLp
                                          body _ cur0 curEnd hbodyNs rfl hrp' (hcur0Eq ▸ hcov') hbdChk
                                        have hendVal : curEnd.eval x q n' = curPre.eval x q 0 + (m : ℤ) * ((n' + 1 : Nat) : ℤ) := by
                                          rw [hcurEndEq]; simp only [Aff3.eval, hpreX, hpreJ]; push_cast; ring
                                        dsimp only
                                        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                                        dsimp only
                                        rw [← List.append_assoc]
                                        exact ⟨hstep.2.1, hendVal ▸ hstep.2.2⟩
                                    obtain ⟨hrpLp, hcovLp⟩ := hloopInd nTrips (le_refl nTrips)
                                    by_cases hsumNN : decide (0 ≤ gm.tripsQ + gm.tripsC) = true
                                    · rw [if_pos hsumNN] at hchk; dsimp only at hchk
                                      have hsumGe0 : 0 ≤ gm.tripsQ + gm.tripsC := decide_eq_true_eq.mp hsumNN
                                      have hq1 : 1 ≤ q := hD0.2.2.1
                                      have htrNN : 0 ≤ gm.tripsQ * (q : ℤ) + gm.tripsC := by nlinarith
                                      have hnTripsZ : (nTrips : ℤ) = gm.tripsQ * (q : ℤ) + gm.tripsC := by
                                        dsimp only [nTrips]; rw [htrEv, Option.getD_some, hztrEq]
                                        exact Int.toNat_of_nonneg htrNN
                                      have hcovAfter : (⟨0, curPre.aQ + (m : ℤ) * gm.tripsQ, 0, curPre.aC + (m : ℤ) * gm.tripsC⟩ : Aff3).eval x q 0 =
                                          curPre.eval x q 0 + (m : ℤ) * (nTrips : ℤ) := by
                                        rw [hnTripsZ]; simp only [Aff3.eval, hpreX, hpreJ]; ring
                                      refine ⟨[.loop 0 sL placeL gdL trL thL body], _, hitemsEq, rfl,
                                        by rw [hlpEv]; exact hrpLp, by rw [hlpEv, hcovAfter]; exact hcovLp, hchk⟩
                                    · rw [if_neg hsumNN] at hchk; dsimp only at hchk
                                      refine ⟨[.loop 0 sL placeL gdL trL thL body], curPre, hitemsEq, hpreX,
                                        by rw [hlpEv]; exact hrpLp, rawCoveredUpToLd_append_left hpreS.2.2, hchk⟩
                                  · rw [if_neg hendEq] at hchk; cases hchk
                            · rw [if_neg hqnn] at hchk; cases hchk
                      | _ => rw [hvt] at htrChk; cases htrChk
          obtain ⟨lpList, curAfter, hitemsEq, hcaX, hrpMid, hcovMid, hpostSome⟩ := hAfterLp
          cases hpostChk : checkFlatItemsBarRoundPrev D tmapVals none atomsTop fuel b curAfter post with
          | none => rw [hpostChk] at hpostSome; simp at hpostSome
          | some curFinal =>
            have hpostS := checkFlatItemsBarRoundPrev_sound (d := 7) (pathPfx := []) hD0 (by simp [iterListEnv, htid]) (by simp)
              (fun p hp => by simp [iterListEnv, htmapsT p hp]) (hatomsTopT 0 []) post _ curAfter curFinal
              hnsSplit.2.1 hcaX hrpMid hcovMid hpostChk
            rw [hitemsEq, evalItemsTagged_append, evalItemsTagged_append]
            exact hpostS.2.1
  -- Bridge `RawRoundPrevLd` on `(evalItemsTagged g.items).1` to `SyncModel.RoundPrev`
  intro i hact
  have hstrip := S.allEvaluatedThreadsTagged_strip L cid M₀ cuts
  have hallT : (S.allEvaluatedThreads L cid M₀ cuts)[t]? =
      some (((DlfSummary.evalItemsTagged t env M₀ [] [] g.items).1.map (fun p => (p.1, p.2.1, p.2.2.1))).map (·.2)) := by
    rw [← hstrip, Array.getElem?_map, hctaTh]; rfl
  have hallE : (S.allEvaluatedThreads L cid M₀ cuts)[t]'htNum =
      ((DlfSummary.evalItemsTagged t env M₀ [] [] g.items).1.map (fun p => (p.1, p.2.1, p.2.2.1))).map (·.2) := by
    have h1 := Array.getElem?_eq_getElem htNum (xs := S.allEvaluatedThreads L cid M₀ cuts)
    rw [hallT] at h1; exact (Option.some.inj h1).symm
  simp only [DlfSummary.syncModel, SyncModel.act, hallE, List.getElem?_map] at hact
  cases hpGet : (DlfSummary.evalItemsTagged t env M₀ [] [] g.items).1[i]? with
  | none => rw [hpGet] at hact; cases hact
  | some p =>
    rw [hpGet] at hact
    simp only [Option.map_some, Option.some.injEq] at hact
    have hpAct : p.2.1 = .waitRound (barObjId b) := hact
    have hnumAt : ∀ (k : Nat) (q_ : SyncActTag × SyncAct × ℤ × Bool),
        (DlfSummary.evalItemsTagged t env M₀ [] [] g.items).1[k]? = some q_ →
        (S.syncPlan L cid M₀ cuts).num (⟨t, htNum⟩, k) = q_.2.2.1 := by
      intro k q_ hqk
      unfold DlfSummary.syncPlan
      simp [hallE, List.getElem?_map, hqk]
    rcases hrawRP i p hpGet hpAct with hle0 | ⟨i', hi', p', hp'Get, hp'Act, hstep⟩
    · left; rw [hnumAt i p hpGet]; exact hle0
    · right; refine ⟨i', hi', ?_, ?_⟩
      · unfold DlfSummary.syncModel SyncModel.act
        simp [hallE, List.getElem?_map, hp'Get, hp'Act]
      · rw [hnumAt i p hpGet, hnumAt i' p' hp'Get]; exact hstep

private def collectWaitBarIdsLd : List LoopAnchorSpec → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | a :: rest, acc =>
    if a.isWait && !a.isCopy && a.objId % 5 == 1 then
      let key := (a.grpIdx, a.objId / 5)
      if acc.contains key then collectWaitBarIdsLd rest acc
      else collectWaitBarIdsLd rest (key :: acc)
    else collectWaitBarIdsLd rest acc

private theorem collectWaitBarIdsLd_mem :
    ∀ (as : List LoopAnchorSpec) (acc : List (Nat × Nat)) (x : Nat × Nat),
      (x ∈ acc ∨ ∃ a ∈ as, a.isWait = true ∧ a.isCopy = false ∧ a.objId % 5 = 1 ∧ x = (a.grpIdx, a.objId / 5)) →
      x ∈ collectWaitBarIdsLd as acc
  | [], acc, x, h => by
    rcases h with ha | ⟨_, hm, _⟩; exact ha; cases hm
  | a :: rest, acc, x, h => by
    unfold collectWaitBarIdsLd
    by_cases hc : (a.isWait && !a.isCopy && a.objId % 5 == 1) = true
    · rw [if_pos hc]; dsimp only
      by_cases hct : acc.contains (a.grpIdx, a.objId / 5) = true
      · rw [if_pos hct]
        apply collectWaitBarIdsLd_mem rest acc x
        rcases h with ha | ⟨a', hm, hw, hnc, hmod, hx⟩
        · exact Or.inl ha
        · rcases List.mem_cons.mp hm with rfl | htl
          · rw [hx]; exact Or.inl (List.contains_iff_mem.mp hct)
          · exact Or.inr ⟨a', htl, hw, hnc, hmod, hx⟩
      · rw [if_neg hct]
        apply collectWaitBarIdsLd_mem rest ((a.grpIdx, a.objId / 5) :: acc) x
        rcases h with ha | ⟨a', hm, hw, hnc, hmod, hx⟩
        · exact Or.inl (List.mem_cons_of_mem _ ha)
        · rcases List.mem_cons.mp hm with rfl | htl
          · rw [hx]; exact Or.inl List.mem_cons_self
          · exact Or.inr ⟨a', htl, hw, hnc, hmod, hx⟩
    · rw [if_neg hc]
      apply collectWaitBarIdsLd_mem rest acc x
      rcases h with ha | ⟨a', hm, hw, hnc, hmod, hx⟩
      · exact Or.inl ha
      · rcases List.mem_cons.mp hm with rfl | htl
        · exfalso; apply hc; simp [hw, hnc, hmod]
        · exact Or.inr ⟨a', htl, hw, hnc, hmod, hx⟩

def checkWaitRoundAnchors1D (S : DlfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (fuel : Nat)
    (gMetas : List GroupLoopMeta) (anchors : List LoopAnchorSpec) : Bool :=
  (collectWaitBarIdsLd anchors []).all fun (gi, b) =>
    match S.groups[gi]?, gMetas[gi]? with
    | some g, some gm => checkGroupBarRoundPrev1D D tmapVals atomsTop sharedLoop fuel g gm b
    | _, _ => false

/-! ### General k-Hop `SyncModel.BeforeWhen` Chain Verifier -/

/-- One hop in a k-hop synchronization chain: `anchors[srcId]` (contrib) → `anchors[dstId]` (wait). -/
structure LoopSyncHop where
  srcId   : Nat
  srcJRef : JRef
  dstId   : Nat
  dstJRef : JRef
  deriving BEq, DecidableEq, Repr, Inhabited

/-- A k-hop chain (`hops.length ≥ 1`) with intermediate representative CTA thread IDs `midTids`
(`midTids.length = hops.length - 1`). -/
structure LoopSyncChain where
  hops    : List LoopSyncHop
  midTids : List Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Decidable check that `anchor` is in bounds for `j := jr` under `LD : LinDom3`. -/
def checkAnchorInBounds (gMetas : List GroupLoopMeta) (LD : LinDom3) (a : LoopAnchorSpec) (jr : JRef) : Bool :=
  if a.sec == 1 then
    match gMetas[a.grpIdx]? with
    | some gm =>
      let jE := jr.toLinExpr3
      let kE := (jE.mulC (gm.unrollP : ℤ)).add (LinExpr3.const (a.phase : ℤ))
      let trE : LinExpr3 := ⟨gm.tripsQ, 0, 0, gm.tripsC⟩
      jE.nonnegOn LD && kE.ltOn trE LD
    | none => false
  else true

/-- Decidable check that two CTA anchors in the same group have `slot(a₁, jr₁) ≤ slot(a₂, jr₂)` under `LD`. -/
def checkMidSlotLe (gMetas : List GroupLoopMeta) (LD : LinDom3)
    (a₁ : LoopAnchorSpec) (jr₁ : JRef) (a₂ : LoopAnchorSpec) (jr₂ : JRef) : Bool :=
  a₁.grpIdx == a₂.grpIdx && !a₁.isCopy && !a₂.isCopy &&
  decide (a₁.sec ≤ 2 ∧ a₂.sec ≤ 2) &&
  if a₁.sec < a₂.sec then true
  else if a₁.sec > a₂.sec then false
  else if a₁.sec == 1 then
    match gMetas[a₁.grpIdx]? with
    | some gm =>
      let k₁ := (jr₁.toLinExpr3.mulC (gm.unrollP : ℤ)).add (LinExpr3.const (a₁.phase : ℤ))
      let k₂ := (jr₂.toLinExpr3.mulC (gm.unrollP : ℤ)).add (LinExpr3.const (a₂.phase : ℤ))
      k₁.ltOn k₂ LD ||
      (k₁.leOn k₂ LD && k₂.leOn k₁ LD &&
        decide (a₁.itemIdx < a₂.itemIdx ∨ (a₁.itemIdx = a₂.itemIdx ∧ a₁.actSub ≤ a₂.actSub)))
    | none => false
  else
    decide (a₁.itemIdx < a₂.itemIdx ∨ (a₁.itemIdx = a₂.itemIdx ∧ a₁.actSub ≤ a₂.actSub))

/-- Decidable check of a `LoopSyncChain` on domain `LD : LinDom3` against pre-verified `anchors`. -/
def checkLoopSyncChain (S : DlfSummary) (gMetas : List GroupLoopMeta) (anchors : Array LoopAnchorSpec)
    (LD : LinDom3) (ch : LoopSyncChain) : Bool :=
  let rec go : List LoopSyncHop → List Nat → Bool
    | [], _ => false
    | [h], [] =>
      match anchors[h.srcId]?, anchors[h.dstId]? with
      | some aS, some aD =>
        !aS.isWait && aD.isWait && aS.objId == aD.objId &&
        checkAnchorInBounds gMetas LD aS h.srcJRef &&
        checkAnchorInBounds gMetas LD aD h.dstJRef &&
        (aff3AtJRef aS.numAff h.srcJRef).leOn (aff3AtJRef aD.numAff h.dstJRef) LD
      | _, _ => false
    | h₁ :: h₂ :: rest, tMid :: tRest =>
      match anchors[h₁.srcId]?, anchors[h₁.dstId]?, anchors[h₂.srcId]? with
      | some aS, some aD, some aS2 =>
        !aS.isWait && aD.isWait && aS.objId == aD.objId &&
        checkAnchorInBounds gMetas LD aS h₁.srcJRef &&
        checkAnchorInBounds gMetas LD aD h₁.dstJRef &&
        (aff3AtJRef aS.numAff h₁.srcJRef).leOn (aff3AtJRef aD.numAff h₁.dstJRef) LD &&
        checkMidSlotLe gMetas LD aD h₁.dstJRef aS2 h₂.srcJRef &&
        (match S.groups[aD.grpIdx]? with
         | some gM => gM.threads.contains tMid
         | none => false) &&
        go (h₂ :: rest) tRest
      | _, _, _ => false
    | _, _ => false
  go ch.hops ch.midTids

/-- Decidable check of `ProgramPosLe` / `ProgramPosLt` between two `(path, kExpr?)` pairs on `LD`. -/
def checkPathPosCmp (strict : Bool) (LD : LinDom3)
    (p₁ : List Nat) (k₁? : Option LinExpr3) (p₂ : List Nat) (k₂? : Option LinExpr3) : Bool :=
  match p₁, p₂ with
  | [], [] => !strict
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x₁ :: r₁, x₂ :: r₂ =>
    if x₁ < x₂ then true
    else if x₂ < x₁ then false
    else
      match r₁, r₂ with
      | [], [] => !strict
      | [], _ :: _ => true
      | _ :: _, [] => false
      | y₁ :: [], y₂ :: [] =>
        match k₁?, k₂? with
        | some e₁, some e₂ =>
          e₁.ltOn e₂ LD ||
          (e₁.leOn e₂ LD && e₂.leOn e₁ LD &&
            (if strict then decide (y₁ < y₂) else decide (y₁ ≤ y₂)))
        | _, _ => false
      | _, _ => false

theorem checkPathPosCmp_sound {strict : Bool} {LD : LinDom3}
    {p₁ p₂ : List Nat} {k₁? k₂? : Option LinExpr3} {q : Nat} {v₁ v₂ : ℤ}
    {it₁ it₂ : List (Nat × Nat)}
    (hchk : checkPathPosCmp strict LD p₁ k₁? p₂ k₂? = true)
    (hD : LD.Holds q v₁ v₂)
    (hk₁ : ∀ e₁, k₁? = some e₁ → ((it₁.lookup 0).getD 0 : ℤ) = e₁.eval q v₁ v₂)
    (hk₂ : ∀ e₂, k₂? = some e₂ → ((it₂.lookup 0).getD 0 : ℤ) = e₂.eval q v₁ v₂) :
    if strict then ProgramPosLt p₁ it₁ p₂ it₂ else ProgramPosLe p₁ it₁ p₂ it₂ := by
  unfold checkPathPosCmp at hchk
  cases p₁ with
  | nil =>
    cases p₂ with
    | nil =>
      cases strict <;> simp_all [ProgramPosLe, ProgramPosLt, programPosCmp]
    | cons _ _ =>
      cases strict <;> simp [ProgramPosLe, ProgramPosLt, programPosCmp]
  | cons x₁ r₁ =>
    cases p₂ with
    | nil => simp at hchk
    | cons x₂ r₂ =>
      by_cases hlt : x₁ < x₂
      · cases strict <;> simp [ProgramPosLe, ProgramPosLt, programPosCmp, hlt]
      · by_cases hgt : x₂ < x₁
        · simp [hlt, hgt] at hchk
        · have heq : x₁ = x₂ := by omega
          subst heq
          simp only [lt_irrefl, ↓reduceIte] at hchk
          cases r₁ with
          | nil =>
            cases r₂ with
            | nil => cases strict <;> simp_all [ProgramPosLe, ProgramPosLt, programPosCmp]
            | cons _ _ => cases strict <;> simp [ProgramPosLe, ProgramPosLt, programPosCmp]
          | cons y₁ rr₁ =>
            cases r₂ with
            | nil => simp at hchk
            | cons y₂ rr₂ =>
              cases rr₁ with
              | cons _ _ => simp at hchk
              | nil =>
                cases rr₂ with
                | cons _ _ => simp at hchk
                | nil =>
                  cases hk1 : k₁? with
                  | none => rw [hk1] at hchk; simp at hchk
                  | some e₁ =>
                    cases hk2 : k₂? with
                    | none => rw [hk1, hk2] at hchk; simp at hchk
                    | some e₂ =>
                      rw [hk1, hk2] at hchk
                      have hv1 := hk₁ e₁ hk1
                      have hv2 := hk₂ e₂ hk2
                      rcases Bool.or_eq_true_iff.mp hchk with hltE | heqE
                      · have hltZ := LinExpr3.ltOn_sound hltE hD
                        have hltN : (it₁.lookup 0).getD 0 < (it₂.lookup 0).getD 0 := by omega
                        cases strict <;> simp [ProgramPosLe, ProgramPosLt, programPosCmp, hltN]
                      · obtain ⟨h12, hyB⟩ := Bool.and_eq_true_iff.mp heqE
                        obtain ⟨hle1, hle2⟩ := Bool.and_eq_true_iff.mp h12
                        have h1 := LinExpr3.leOn_sound hle1 hD
                        have h2 := LinExpr3.leOn_sound hle2 hD
                        have hkEqN : (it₁.lookup 0).getD 0 = (it₂.lookup 0).getD 0 := by omega
                        cases strict with
                        | true =>
                          have hyLt : y₁ < y₂ := decide_eq_true_eq.mp hyB
                          simp [ProgramPosLt, programPosCmp, hkEqN, hyLt]
                        | false =>
                          have hyLe : y₁ ≤ y₂ := decide_eq_true_eq.mp hyB
                          rcases Nat.eq_or_lt_of_le hyLe with rfl | hyLt
                          · right; simp [programPosCmp, hkEqN]
                          · left; simp [programPosCmp, hkEqN, hyLt]

/-- Master k-hop `SyncModel.BeforeWhen` soundness theorem for `checkLoopSyncChain`! -/
theorem syncBefore_of_loopSyncChain
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta} {anchors : Array LoopAnchorSpec}
    {LD : LinDom3} {ch : LoopSyncChain}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {x : ℤ} {q : Nat} {v₁ v₂ : ℤ}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {g₁ g₂ : SyncGroupSummary} {hFirst hLast : LoopSyncHop} {aFirst aLast : LoopAnchorSpec}
    (hnoSym : checkNoSymGroups S.sync = true)
    (hew : S.sync.explicitWarpSync = false)
    (hdisj : checkGroupsDisjoint S.sync = true)
    (hD0 : D.Holds x q 0)
    (hLD : LD.Holds q v₁ v₂)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atomsTop)
    (hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → gMetas[gi]? = some gm →
      checkGroupLoopMeta D tmapVals atomsTop fuel g gm = true)
    (hancAll : ∀ (id : Nat) a, anchors[id]? = some a →
      checkAnchorSpec S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (hRP : ∀ (id : Nat) a g t (htNum : t < S.sync.numSyncThreads L cid M₀ cuts),
      anchors[id]? = some a → a.isWait = true → a.isCopy = false → a.objId % 5 = 1 →
      S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
      (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, htNum⟩)
    (hchChk : checkLoopSyncChain S.sync gMetas anchors LD ch = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    (hFirstEq : ch.hops.head? = some hFirst)
    (hLastEq : ch.hops.getLast? = some hLast)
    (haFirstEq : anchors[hFirst.srcId]? = some aFirst)
    (haLastEq : anchors[hLast.dstId]? = some aLast)
    (hg₁ : S.sync.groups[aFirst.grpIdx]? = some g₁) (ht₁ : t₁ ∈ g₁.threads)
    (hg₂ : S.sync.groups[aLast.grpIdx]? = some g₂) (ht₂ : t₂ ∈ g₂.threads)
    (hDone :
      let itF : List (Nat × Nat) :=
        if aFirst.sec = 1 then
          [(0, (gMetas[aFirst.grpIdx]?.map (·.unrollP)).getD 1 * (hFirst.srcJRef.eval q v₁ v₂).toNat + aFirst.phase)]
        else []
      if a₁.engine then
        (aFirst.isCopy = true ∧ aFirst.path = a₁.syncPath ∧ itF = iters₁) ∨
        (a₁.donePath ≠ [] ∧ S.sync.hasCopyOpAt a₁.group a₁.syncPath = false ∧ aFirst.isCopy = false ∧
          ProgramPosLe a₁.donePath (DlfSummary.shiftDoneIters a₁.doneDelta iters₁) aFirst.path itF)
      else
        (aFirst.isCopy = false ∧ ProgramPosLe a₁.syncPath iters₁ aFirst.path itF))
    (hStart :
      let itL : List (Nat × Nat) :=
        if aLast.sec = 1 then
          [(0, (gMetas[aLast.grpIdx]?.map (·.unrollP)).getD 1 * (hLast.dstJRef.eval q v₁ v₂).toNat + aLast.phase)]
        else []
      aLast.isCopy = false ∧ ProgramPosLt aLast.path itL a₂.syncPath iters₂)
    (hProxy : a₁.async = false → a₂.async = true →
      let itF : List (Nat × Nat) :=
        if aFirst.sec = 1 then
          [(0, (gMetas[aFirst.grpIdx]?.map (·.unrollP)).getD 1 * (hFirst.srcJRef.eval q v₁ v₂).toNat + aFirst.phase)]
        else []
      aFirst.isCopy = false ∧
      ∃ f ∈ S.proxyFences, ∃ itFn : List (Nat × Nat),
        f.group = a₁.group ∧
        S.ActiveProxyFence L cid M₀ cuts f t₁ itFn ∧
        ProgramOrderLt a₁.syncPath a₁.syncOrder iters₁ f.syncPath f.syncOrder itFn ∧
        ProgramPosLe f.syncPath itFn aFirst.path itF) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ := by
  -- Helper: extract concrete `SyncEv` from `(a, jr, t)` given `checkAnchorInBounds`
  have extractEv : ∀ (a : LoopAnchorSpec) (jr : JRef) (t : Nat) (g : SyncGroupSummary),
      checkAnchorSpec S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true →
      checkAnchorInBounds gMetas LD a jr = true →
      S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
      ∃ gm, gMetas[a.grpIdx]? = some gm ∧
        let jN := (jr.eval q v₁ v₂).toNat
        let iters := if a.sec = 1 then [(0, gm.unrollP * jN + a.phase)] else []
        let tag : SyncActTag := { issuerTid := t, path := a.path, iters, isCopy := a.isCopy }
        ∃ (e : SyncEv (S.sync.numSyncThreads L cid M₀ cuts)),
          S.sync.eventTag? L cid M₀ cuts e = some tag ∧
          (S.sync.syncPlan L cid M₀ cuts).num e = (aff3AtJRef a.numAff jr).eval q v₁ v₂ ∧
          (if a.isWait then
             a.isCopy = false ∧
             ((∃ p, (S.sync.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitParity a.objId p)) ∨
              (a.objId % 5 = 1 ∧ (S.sync.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitRound a.objId)))
           else (S.sync.syncModel L cid M₀ cuts).contribObj? e = some a.objId) ∧
          (a.sec = 1 → (jN : ℤ) = jr.eval q v₁ v₂) ∧
          (a.isCopy = false → e.1.1 = t ∧
            ∃ pre lp? post, splitGroupItemsWithPlace g.items = some (pre, lp?, post) ∧
              e.2 = groupCtaPos t (cutThreadEnv cuts L cid t) M₀ pre lp? post a.sec (gm.unrollP * jN + a.phase) a.itemIdx a.actSub ∧
              (match a.sec with
               | 0 => ∃ it, pre[a.itemIdx]? = some it ∧ a.actSub < (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] [it]).1.length
               | 1 => ∃ placeL gd tr body it, lp? = some (placeL, gd, tr, body) ∧
                   evalInt (cutThreadEnv cuts L cid t) M₀ gd = some 1 ∧
                   gm.unrollP * jN + a.phase < ((evalInt (cutThreadEnv cuts L cid t) M₀ tr).getD 0).toNat ∧
                   body[a.itemIdx]? = some it ∧
                   a.actSub < (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [placeL] [(0, gm.unrollP * jN + a.phase)] [it]).1.length
               | _ => ∃ it, post[a.itemIdx]? = some it ∧ a.actSub < (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] [it]).1.length)) := by
    intro a jr t g haC hib hgG htG
    have hgmG : ∃ gm, gMetas[a.grpIdx]? = some gm := by
      unfold checkAnchorSpec at haC; rw [hgG] at haC
      cases hgm : gMetas[a.grpIdx]? with
      | none => rw [hgm] at haC; simp at haC
      | some gm => exact ⟨gm, rfl⟩
    obtain ⟨gm, hgmG⟩ := hgmG
    have hgmC := hgmAll a.grpIdx g gm hgG hgmG
    have haX0 : a.numAff.aX = 0 := by
      unfold checkAnchorSpec at haC; rw [hgG, hgmG] at haC; dsimp only at haC
      cases hsp : splitGroupItemsWithPlace g.items with
      | none => rw [hsp] at haC; cases haC
      | some trp =>
        rcases trp with ⟨pre, lp?, post⟩; rw [hsp] at haC; dsimp only at haC
        cases hsc : a.sec with
        | zero =>
          rw [hsc] at haC; obtain ⟨_, haC⟩ := Bool.and_eq_true_iff.mp haC
          cases hi : pre[a.itemIdx]? with
          | none => rw [hi] at haC; cases haC
          | some it =>
            rw [hi] at haC; unfold checkSingleSyncOpMatch at haC
            cases it with
            | loop _ _ _ _ _ _ _ => cases haC
            | op _ _ _ _ _ =>
              simp only [Bool.and_eq_true, beq_iff_eq] at haC; exact haC.1.1.2
        | succ s' =>
          cases s' with
          | zero =>
            rw [hsc] at haC; cases lp? with
            | none => cases haC
            | some l =>
              rcases l with ⟨_, _, _, body⟩; obtain ⟨_, haC⟩ := Bool.and_eq_true_iff.mp haC
              cases hi : body[a.itemIdx]? with
              | none => rw [hi] at haC; cases haC
              | some it =>
                rw [hi] at haC; dsimp only at haC
                cases hext : extendAtoms .. with
                | none => rw [hext] at haC; cases haC
                | some _ =>
                  rw [hext] at haC; unfold checkSingleSyncOpMatch at haC
                  cases it with
                  | loop _ _ _ _ _ _ _ => cases haC
                  | op _ _ _ _ _ =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at haC; exact haC.1.1.2
          | succ s'' =>
            cases s'' with
            | zero =>
              rw [hsc] at haC; obtain ⟨_, haC⟩ := Bool.and_eq_true_iff.mp haC
              cases hi : post[a.itemIdx]? with
              | none => rw [hi] at haC; cases haC
              | some it =>
                rw [hi] at haC; unfold checkSingleSyncOpMatch at haC
                cases it with
                | loop _ _ _ _ _ _ _ => cases haC
                | op _ _ _ _ _ =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at haC; exact haC.1.1.2
            | succ _ => rw [hsc] at haC; cases haC
    have haJ0_if : a.sec ≠ 1 → a.numAff.aJ = 0 := by
      intro hne
      unfold checkAnchorSpec at haC; rw [hgG, hgmG] at haC; dsimp only at haC
      cases hsp : splitGroupItemsWithPlace g.items with
      | none => rw [hsp] at haC; cases haC
      | some trp =>
        rcases trp with ⟨pre, lp?, post⟩; rw [hsp] at haC; dsimp only at haC
        cases hsc : a.sec with
        | zero => rw [hsc] at haC; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp haC).1
        | succ s' =>
          cases s' with
          | zero => exact absurd hsc hne
          | succ s'' =>
            cases s'' with
            | zero => rw [hsc] at haC; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp haC).1
            | succ _ => rw [hsc] at haC; cases haC
    have hjNN : a.sec = 1 → 0 ≤ jr.eval q v₁ v₂ := by
      intro hs1; unfold checkAnchorInBounds at hib; simp only [hs1, beq_self_eq_true, ↓reduceIte, hgmG] at hib
      exact LinExpr3.nonnegOn_sound (Bool.and_eq_true_iff.mp hib).1 hLD
    have hjBnd : a.sec = 1 → (gm.unrollP * (jr.eval q v₁ v₂).toNat + a.phase : ℤ) < gm.tripsQ * (q : ℤ) + gm.tripsC := by
      intro hs1; unfold checkAnchorInBounds at hib; simp only [hs1, beq_self_eq_true, ↓reduceIte, hgmG] at hib
      have hlt := LinExpr3.ltOn_sound (Bool.and_eq_true_iff.mp hib).2 hLD
      have hnn := hjNN hs1
      have htn : ((jr.eval q v₁ v₂).toNat : ℤ) = jr.eval q v₁ v₂ := Int.toNat_of_nonneg hnn
      simp only [LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const, JRef.eval] at hlt htn ⊢
      push_cast; rw [htn]; linarith
    obtain ⟨e, hev, hnum, hobj, hcta⟩ :=
      exists_syncEv_of_anchorSpec hnoSym hew hdisj hD0 htmaps huniTop hatomsTop0 hgG hgmG hgmC haC htG hjBnd
    have hnumEq : a.numAff.eval x q (jr.eval q v₁ v₂).toNat = (aff3AtJRef a.numAff jr).eval q v₁ v₂ := by
      by_cases hs1 : a.sec = 1
      · exact (aff3AtJRef_eval haX0 jr x q v₁ v₂ _ (Int.toNat_of_nonneg (hjNN hs1))).symm
      · have hj0 := haJ0_if hs1
        unfold aff3AtJRef LinExpr3.eval Aff3.eval; rw [haX0, hj0]; ring
    exact ⟨gm, hgmG, e, hev, by rw [hnum, hnumEq], hobj, fun hs1 => Int.toNat_of_nonneg (hjNN hs1), hcta⟩
  -- Inductive chain proof over `hops` and `midTids`, carrying exact CTA position of `c`
  have hchain : ∀ (hops : List LoopSyncHop) (mids : List Nat) (hF hL : LoopSyncHop) (aF aL : LoopAnchorSpec)
      (gF gL : SyncGroupSummary) (tF tL : Nat),
      checkLoopSyncChain.go S.sync gMetas anchors LD hops mids = true →
      hops.head? = some hF → hops.getLast? = some hL →
      anchors[hF.srcId]? = some aF → anchors[hL.dstId]? = some aL →
      S.sync.groups[aF.grpIdx]? = some gF → tF ∈ gF.threads →
      S.sync.groups[aL.grpIdx]? = some gL → tL ∈ gL.threads →
      ∃ (gmF gmL : GroupLoopMeta) (c w : SyncEv (S.sync.numSyncThreads L cid M₀ cuts)),
        gMetas[aF.grpIdx]? = some gmF ∧ gMetas[aL.grpIdx]? = some gmL ∧
        S.sync.eventTag? L cid M₀ cuts c = some {
          issuerTid := tF, path := aF.path,
          iters := if aF.sec = 1 then [(0, gmF.unrollP * (hF.srcJRef.eval q v₁ v₂).toNat + aF.phase)] else [],
          isCopy := aF.isCopy } ∧
        S.sync.eventTag? L cid M₀ cuts w = some {
          issuerTid := tL, path := aL.path,
          iters := if aL.sec = 1 then [(0, gmL.unrollP * (hL.dstJRef.eval q v₁ v₂).toNat + aL.phase)] else [],
          isCopy := aL.isCopy } ∧
        (aF.sec = 1 → ((hF.srcJRef.eval q v₁ v₂).toNat : ℤ) = hF.srcJRef.eval q v₁ v₂) ∧
        (aF.isCopy = false → c.1.1 = tF ∧
          ∃ pre lp? post, splitGroupItemsWithPlace gF.items = some (pre, lp?, post) ∧
            c.2 = groupCtaPos tF (cutThreadEnv cuts L cid tF) M₀ pre lp? post aF.sec (gmF.unrollP * (hF.srcJRef.eval q v₁ v₂).toNat + aF.phase) aF.itemIdx aF.actSub ∧
            (S.sync.syncModel L cid M₀ cuts).contribObj? c = some aF.objId) ∧
        (S.sync.syncModel L cid M₀ cuts).BeforeWhen (S.sync.syncPlan L cid M₀ cuts) (S.sync.memPhaseAllow L cid M₀ cuts) c w := by
    have mkHopBeforeWhen : ∀ {idW : Nat} {aD : LoopAnchorSpec} {gD : SyncGroupSummary} {tD : Nat}
        {c w : SyncEv (S.sync.numSyncThreads L cid M₀ cuts)} {tagC : SyncActTag},
        anchors[idW]? = some aD → aD.isWait = true → aD.isCopy = false →
        S.sync.groups[aD.grpIdx]? = some gD → tD ∈ gD.threads →
        S.sync.eventTag? L cid M₀ cuts c = some tagC → tagC.releasing = true →
        w.1.1 = tD →
        (S.sync.syncModel L cid M₀ cuts).contribObj? c = some aD.objId →
        ((∃ p, (S.sync.syncModel L cid M₀ cuts).act w.1 w.2 = some (.waitParity aD.objId p)) ∨
         (aD.objId % 5 = 1 ∧ (S.sync.syncModel L cid M₀ cuts).act w.1 w.2 = some (.waitRound aD.objId))) →
        (S.sync.syncPlan L cid M₀ cuts).num c ≤ (S.sync.syncPlan L cid M₀ cuts).num w →
        (S.sync.syncModel L cid M₀ cuts).BeforeWhen (S.sync.syncPlan L cid M₀ cuts) (S.sync.memPhaseAllow L cid M₀ cuts) c w := by
      intro idW aD gD tD c w tagC haD haDW haDNC hgD htD hcTag hrelC hwTid hcObj hwAct hleNum
      have htDLt : tD < S.sync.ntid := (groups_find_of_disjoint hdisj hgD htD).1
      have hallow : ∀ i', S.sync.memPhaseAllow L cid M₀ cuts c (w.1, i') := by
        intro i'
        refine ⟨fun _ => hwTid.symm ▸ htDLt, fun tag' htag' => ?_⟩
        rw [hcTag, Option.some.injEq] at htag'; subst htag'; exact hrelC
      rcases hwAct with ⟨p, hwp⟩ | ⟨hm5, hwr⟩
      · exact SyncModel.BeforeWhen.of_contrib_le_waitParity hE hW hcObj hwp hleNum hallow
      · have hrpW : (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) aD.objId w.1 := by
          have hwFin : w.1 = ⟨tD, hwTid ▸ w.1.2⟩ := Fin.ext hwTid
          rw [hwFin]
          exact hRP idW aD gD tD (hwTid ▸ w.1.2) haD haDW haDNC hm5 hgD htD
        exact SyncModel.BeforeWhen.of_contrib_le_waitRound hE hrpW hcObj hwr hleNum hallow
    intro hops
    induction hops with
    | nil => intro _ _ _ _ _ _ _ _ _ hc; simp [checkLoopSyncChain.go] at hc
    | cons h₁ rest ih =>
      intro mids hF hL aF aL gF gL tF tL hgo hF_eq hL_eq haF haL hgF htF hgL htL
      simp only [List.head?_cons, Option.some.injEq] at hF_eq; subst hF_eq
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hL_eq; subst hL_eq
        cases mids with
        | cons _ _ => simp [checkLoopSyncChain.go] at hgo
        | nil =>
          unfold checkLoopSyncChain.go at hgo
          rw [haF, haL] at hgo; dsimp only at hgo
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hgo
          obtain ⟨⟨⟨⟨⟨haFW, haLW⟩, hoEq⟩, hibF⟩, hibL⟩, hleB⟩ := hgo
          obtain ⟨gmF, hgmF, c, hcTag, hcNum, hcObj, hjF, hcCta⟩ :=
            extractEv aF h₁.srcJRef tF gF (hancAll h₁.srcId aF haF) hibF hgF htF
          obtain ⟨gmL, hgmL, w, hwTag, hwNum, hwObj, _, hwCta⟩ :=
            extractEv aL h₁.dstJRef tL gL (hancAll h₁.dstId aL haL) hibL hgL htL
          rw [haFW] at hcObj; simp only [Bool.false_eq_true, ↓reduceIte] at hcObj
          rw [haLW] at hwObj; simp only [↓reduceIte] at hwObj
          obtain ⟨haLNC, hwAct⟩ := hwObj
          have hwTid : w.1.1 = tL := (hwCta haLNC).1
          have hleNum : (S.sync.syncPlan L cid M₀ cuts).num c ≤ (S.sync.syncPlan L cid M₀ cuts).num w := by
            rw [hcNum, hwNum]; exact LinExpr3.leOn_sound hleB hLD
          refine ⟨gmF, gmL, c, w, hgmF, hgmL, hcTag, hwTag, hjF, fun hnc => ?_,
            mkHopBeforeWhen haL haLW haLNC hgL htL hcTag rfl hwTid (hoEq ▸ hcObj) hwAct hleNum⟩
          obtain ⟨hc1, pre, lp?, post, hsp, hc2, _⟩ := hcCta hnc
          exact ⟨hc1, pre, lp?, post, hsp, hc2, hcObj⟩
      | cons h₂ tail =>
        cases mids with
        | nil => simp [checkLoopSyncChain.go] at hgo
        | cons tMid tRest =>
          unfold checkLoopSyncChain.go at hgo
          rw [haF] at hgo
          cases haD1 : anchors[h₁.dstId]? with
          | none => rw [haD1] at hgo; simp at hgo
          | some aD1 =>
            cases haS2 : anchors[h₂.srcId]? with
            | none => rw [haD1, haS2] at hgo; simp at hgo
            | some aS2 =>
              rw [haD1, haS2] at hgo; dsimp only at hgo
              obtain ⟨hpre, hrec⟩ := Bool.and_eq_true_iff.mp hgo
              obtain ⟨hpre1, htMidChk⟩ := Bool.and_eq_true_iff.mp hpre
              obtain ⟨hpre2, hmidLeChk⟩ := Bool.and_eq_true_iff.mp hpre1
              obtain ⟨hpre3, hle1B⟩ := Bool.and_eq_true_iff.mp hpre2
              obtain ⟨hpre4, hibD1⟩ := Bool.and_eq_true_iff.mp hpre3
              obtain ⟨hpre5, hibF⟩ := Bool.and_eq_true_iff.mp hpre4
              obtain ⟨hpre6, hoEqB⟩ := Bool.and_eq_true_iff.mp hpre5
              obtain ⟨haFWB, haD1W⟩ := Bool.and_eq_true_iff.mp hpre6
              have haFW : aF.isWait = false := of_not_true haFWB
              have hoEq : aF.objId = aD1.objId := beq_iff_eq.mp hoEqB
              cases hgM : S.sync.groups[aD1.grpIdx]? with
              | none => rw [hgM] at htMidChk; cases htMidChk
              | some gM =>
                rw [hgM] at htMidChk
                have htMidMem : tMid ∈ gM.threads := List.contains_iff_mem.mp htMidChk
                -- Unpack `checkMidSlotLe`
                unfold checkMidSlotLe at hmidLeChk
                obtain ⟨hmidHdr, hmidOrd⟩ := Bool.and_eq_true_iff.mp hmidLeChk
                obtain ⟨hmidHdr1, hsecsLeB⟩ := Bool.and_eq_true_iff.mp hmidHdr
                obtain ⟨hmidHdr2, haS2NCB⟩ := Bool.and_eq_true_iff.mp hmidHdr1
                obtain ⟨hgrpEqB, haD1NCB⟩ := Bool.and_eq_true_iff.mp hmidHdr2
                have hgrpEq : aD1.grpIdx = aS2.grpIdx := beq_iff_eq.mp hgrpEqB
                have haD1NC : aD1.isCopy = false := of_not_true haD1NCB
                have haS2NC : aS2.isCopy = false := of_not_true haS2NCB
                have ⟨hsecD1Le, hsecS2Le⟩ := decide_eq_true_eq.mp hsecsLeB
                have hgM2 : S.sync.groups[aS2.grpIdx]? = some gM := hgrpEq ▸ hgM
                have hL_tail : (h₂ :: tail).getLast? = some hL := by
                  simpa [List.getLast?_cons_cons] using hL_eq
                -- Extract `c₁` (first hop src), `w₁` (first hop dst at tMid), and recursive chain `(c₂, wLast)` from `ih`
                obtain ⟨gmF, hgmF, c₁, hc₁Tag, hc₁Num, hc₁Obj, hjF, hc₁Cta⟩ :=
                  extractEv aF h₁.srcJRef tF gF (hancAll h₁.srcId aF haF) hibF hgF htF
                obtain ⟨gmM, hgmM, w₁, _, hw₁Num, hw₁Obj, hjD1, hw₁Cta⟩ :=
                  extractEv aD1 h₁.dstJRef tMid gM (hancAll h₁.dstId aD1 haD1) hibD1 hgM htMidMem
                obtain ⟨gmM2, gmL, c₂, wLast, hgmM2, hgmL, _, hwLastTag, hjS2, hc₂Cta, hbefTail⟩ :=
                  ih tRest h₂ hL aS2 aL gM gL tMid tL hrec rfl hL_tail haS2 haL hgM2 htMidMem hgL htL
                rw [haFW] at hc₁Obj; simp only [Bool.false_eq_true, ↓reduceIte] at hc₁Obj
                rw [haD1W] at hw₁Obj; simp only [↓reduceIte] at hw₁Obj
                obtain ⟨_, hw₁Act⟩ := hw₁Obj
                have hgmEq : gmM = gmM2 := by
                  have h := hgmM; rw [hgrpEq, hgmM2] at h; exact (Option.some.inj h).symm
                subst hgmEq
                -- Mid-thread order: `w₁ = c₂ ∨ BeforeWhen w₁ c₂`
                obtain ⟨hw₁T, pre₁, lp₁?, post₁, hsp₁, hw₁Pos, hw₁Wit⟩ := hw₁Cta haD1NC
                obtain ⟨hc₂T, pre₂, lp₂?, post₂, hsp₂, hc₂Pos, hc₂Obj⟩ := hc₂Cta haS2NC
                -- First hop: `BeforeWhen c₁ w₁`
                have hle1 : (S.sync.syncPlan L cid M₀ cuts).num c₁ ≤ (S.sync.syncPlan L cid M₀ cuts).num w₁ := by
                  rw [hc₁Num, hw₁Num]; exact LinExpr3.leOn_sound hle1B hLD
                have hbef1 : (S.sync.syncModel L cid M₀ cuts).BeforeWhen (S.sync.syncPlan L cid M₀ cuts) (S.sync.memPhaseAllow L cid M₀ cuts) c₁ w₁ :=
                  mkHopBeforeWhen haD1 haD1W haD1NC hgM htMidMem hc₁Tag rfl hw₁T (hoEq ▸ hc₁Obj) hw₁Act hle1
                rw [hsp₁] at hsp₂; injection hsp₂ with htrpEq
                injection htrpEq with hpreEq htrp2; injection htrp2 with hlpEq hpostEq
                subst hpreEq; subst hlpEq; subst hpostEq
                have hlex : aD1.sec < aS2.sec ∨ (aD1.sec = aS2.sec ∧
                    ((aD1.sec = 1 ∧ gmM.unrollP * (h₁.dstJRef.eval q v₁ v₂).toNat + aD1.phase <
                                     gmM.unrollP * (h₂.srcJRef.eval q v₁ v₂).toNat + aS2.phase) ∨
                     ((aD1.sec ≠ 1 ∨ gmM.unrollP * (h₁.dstJRef.eval q v₁ v₂).toNat + aD1.phase =
                                      gmM.unrollP * (h₂.srcJRef.eval q v₁ v₂).toNat + aS2.phase) ∧
                      (aD1.itemIdx < aS2.itemIdx ∨ (aD1.itemIdx = aS2.itemIdx ∧ aD1.actSub ≤ aS2.actSub))))) := by
                  by_cases hltS : aD1.sec < aS2.sec
                  · exact Or.inl hltS
                  · by_cases hgtS : aD1.sec > aS2.sec
                    · simp [hltS, hgtS] at hmidOrd
                    · have heqS : aD1.sec = aS2.sec := by omega
                      right; refine ⟨heqS, ?_⟩
                      simp only [hltS, hgtS, ↓reduceIte] at hmidOrd
                      by_cases hs1 : aD1.sec = 1
                      · simp only [hs1, beq_self_eq_true, ↓reduceIte, hgmM] at hmidOrd
                        have hjn1 := hjD1 hs1
                        have hjn2 := hjS2 (heqS ▸ hs1)
                        have hk1E : ((gmM.unrollP * (h₁.dstJRef.eval q v₁ v₂).toNat + aD1.phase : Nat) : ℤ) =
                            ((h₁.dstJRef.toLinExpr3.mulC (gmM.unrollP : ℤ)).add (LinExpr3.const (aD1.phase : ℤ))).eval q v₁ v₂ := by
                          simp only [LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const, JRef.eval] at hjn1 ⊢
                          push_cast; rw [hjn1]; ring
                        have hk2E : ((gmM.unrollP * (h₂.srcJRef.eval q v₁ v₂).toNat + aS2.phase : Nat) : ℤ) =
                            ((h₂.srcJRef.toLinExpr3.mulC (gmM.unrollP : ℤ)).add (LinExpr3.const (aS2.phase : ℤ))).eval q v₁ v₂ := by
                          simp only [LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const, JRef.eval] at hjn2 ⊢
                          push_cast; rw [hjn2]; ring
                        rcases Bool.or_eq_true_iff.mp hmidOrd with hltK | heqK
                        · left; refine ⟨hs1, ?_⟩
                          have := LinExpr3.ltOn_sound hltK hLD; omega
                        · right
                          obtain ⟨hK12, hidxB⟩ := Bool.and_eq_true_iff.mp heqK
                          obtain ⟨hleK1, hleK2⟩ := Bool.and_eq_true_iff.mp hK12
                          have h1 := LinExpr3.leOn_sound hleK1 hLD
                          have h2 := LinExpr3.leOn_sound hleK2 hLD
                          exact ⟨Or.inr (by omega), decide_eq_true_eq.mp hidxB⟩
                      · have hs1F : (aD1.sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
                        rw [hs1F] at hmidOrd; simp only [Bool.false_eq_true, ↓reduceIte] at hmidOrd
                        exact Or.inr ⟨Or.inl hs1, decide_eq_true_eq.mp hmidOrd⟩
                have hposLe : w₁.2 ≤ c₂.2 := by
                  rw [hw₁Pos, hc₂Pos]
                  exact groupCtaPos_le_of_slot hw₁Wit hsecD1Le hsecS2Le hlex
                have htidEq : w₁.1 = c₂.1 := Fin.ext (hw₁T.trans hc₂T.symm)
                have hbefMid : (S.sync.syncModel L cid M₀ cuts).BeforeWhen (S.sync.syncPlan L cid M₀ cuts) (S.sync.memPhaseAllow L cid M₀ cuts) c₁ c₂ := by
                  rcases Nat.eq_or_lt_of_le hposLe with heqP | hltP
                  · have hwEq : w₁ = c₂ := Prod.ext htidEq heqP
                    rw [← hwEq]; exact hbef1
                  · have hc₂Lt : c₂.2 < ((S.sync.syncModel L cid M₀ cuts).prog c₂.1).length := by
                      unfold SyncModel.contribObj? SyncModel.actAt at hc₂Obj
                      cases hact : (S.sync.syncModel L cid M₀ cuts).act c₂.1 c₂.2 with
                      | none => rw [hact] at hc₂Obj; cases hc₂Obj
                      | some _ => exact SyncModel.act_lt hact
                    have hprog : (S.sync.syncModel L cid M₀ cuts).BeforeWhen (S.sync.syncPlan L cid M₀ cuts) (S.sync.memPhaseAllow L cid M₀ cuts) w₁ c₂ := by
                      have hw1' : w₁ = (c₂.1, w₁.2) := Prod.ext htidEq rfl
                      rw [hw1']
                      exact SyncModel.BeforeWhen.of_prog hltP hc₂Lt
                    exact SyncModel.BeforeWhen.trans hbef1 hprog
                refine ⟨gmF, gmL, c₁, wLast, hgmF, hgmL, hc₁Tag, hwLastTag, hjF, fun hnc => ?_,
                  SyncModel.BeforeWhen.trans hbefMid hbefTail⟩
                obtain ⟨hc1, preF, lpF?, postF, hspF, hc2, _⟩ := hc₁Cta hnc
                exact ⟨hc1, preF, lpF?, postF, hspF, hc2, hc₁Obj⟩
  -- Apply `hchain` to `ch.hops` / `ch.midTids` and package `EvAtOrAfterDone` + `EvAtOrBeforeStart` + proxy fence
  obtain ⟨gmF, gmL, c, w, hgmF, hgmL, hcTag, hwTag, _, _, hbef⟩ :=
    hchain ch.hops ch.midTids hFirst hLast aFirst aLast g₁ g₂ t₁ t₂ hchChk hFirstEq hLastEq haFirstEq haLastEq hg₁ ht₁ hg₂ ht₂
  right
  refine ⟨c, w, ?_, ?_, hbef, ?_⟩
  · refine Or.inl ⟨_, hcTag, rfl, ?_⟩
    cases he1 : a₁.engine
    · simp only [he1, Bool.false_eq_true, ↓reduceIte] at hDone ⊢
      exact ⟨hDone.1, by simpa [hgmF] using hDone.2⟩
    · simp only [he1, ↓reduceIte] at hDone ⊢
      simpa [hgmF] using hDone
  · refine ⟨_, hwTag, rfl, ?_⟩
    simpa [hgmL] using hStart
  · intro ha1F ha2T
    obtain ⟨hncF, f, hfMem, itFn, hfg, hfact, hltF, hleF⟩ := hProxy ha1F ha2T
    refine ⟨_, hcTag, rfl, hncF, f, hfMem, itFn, hfg, hfact, hltF, ?_⟩
    simpa [hgmF] using hleF

/-! ## 7. Shared-Subterm Accelerated Guard & Deduplicated Address Tables -/

/-- Pre-evaluate a list of shared subterms under `evalAddrPar`, caching every exact integer result
at the head of `constAtoms` so subsequent evaluations hit in O(1). -/
def extendAddrAtoms (constAtoms : List (SymTerm × ℤ)) (tmapVals : List (Nat × ℤ))
    (tid part : Nat) (par? : Option Nat) (fuel : Nat) (shared : List SymTerm) :
    List (SymTerm × ℤ) :=
  shared.foldl (init := constAtoms) fun acc t =>
    match evalAddrPar acc tmapVals tid part par? fuel t with
    | some (.exact z) => (t, z) :: acc
    | _ => acc

theorem extendAddrAtoms_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {constAtoms : List (SymTerm × ℤ)} {tmapVals : List (Nat × ℤ)}
    {tid part : Nat} {par? : Option Nat} {fuel : Nat}
    (hatoms : ConstAtomsSound env M₀ constAtoms)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hpart : env .accessPart = some (.int (part : ℤ)))
    (hiter : ∀ r, par? = some r → ∃ k : Nat, env (.iter 0) = some (.int (k : ℤ)) ∧ k % 2 = r)
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2)) :
    ∀ shared : List SymTerm,
      ConstAtomsSound env M₀ (extendAddrAtoms constAtoms tmapVals tid part par? fuel shared) := by
  intro shared
  unfold extendAddrAtoms
  induction shared generalizing constAtoms with
  | nil => exact hatoms
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    cases he : evalAddrPar constAtoms tmapVals tid part par? fuel hd with
    | none => exact ih hatoms
    | some av =>
      cases av with
      | parity _ => exact ih hatoms
      | exact c =>
        apply ih
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · obtain ⟨z, hz, hzc⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel hd (.exact c) he
          rw [AddrVal.Holds] at hzc; subst hzc; exact hz
        · exact hatoms p htl

theorem extendAddrAtoms_sound_indep {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {constAtoms : List (SymTerm × ℤ)} {tmapVals : List (Nat × ℤ)}
    {tid part tidEval partEval : Nat} {par? : Option Nat} {fuel : Nat}
    (hatoms : ConstAtomsSound env M₀ constAtoms)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hpart : env .accessPart = some (.int (part : ℤ)))
    (hiter : ∀ r, par? = some r → ∃ k : Nat, env (.iter 0) = some (.int (k : ℤ)) ∧ k % 2 = r)
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2)) :
    ∀ shared : List SymTerm,
      (∀ s ∈ shared, (tidEval = tid ∨ mentionsTid s = false) ∧ (partEval = part ∨ mentionsPart s = false)) →
      ConstAtomsSound env M₀ (extendAddrAtoms constAtoms tmapVals tidEval partEval par? fuel shared) := by
  intro shared
  unfold extendAddrAtoms
  induction shared generalizing constAtoms with
  | nil => intro _; exact hatoms
  | cons hd tl ih =>
    intro hall
    simp only [List.foldl_cons]
    cases he : evalAddrPar constAtoms tmapVals tidEval partEval par? fuel hd with
    | none => exact ih hatoms (fun s hs => hall s (List.mem_cons_of_mem _ hs))
    | some av =>
      cases av with
      | parity _ => exact ih hatoms (fun s hs => hall s (List.mem_cons_of_mem _ hs))
      | exact c =>
        apply ih _ (fun s hs => hall s (List.mem_cons_of_mem _ hs))
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · have ⟨hT, hP⟩ := hall hd List.mem_cons_self
          have he1 : evalAddrPar constAtoms tmapVals tid partEval par? fuel hd = some (.exact c) := by
            rcases hT with rfl | hmt
            · exact he
            · rw [evalAddrPar_indep_tid constAtoms tmapVals (t₂ := tidEval) fuel hd hmt]; exact he
          have he2 : evalAddrPar constAtoms tmapVals tid part par? fuel hd = some (.exact c) := by
            rcases hP with rfl | hmp
            · exact he1
            · rw [evalAddrPar_indep_part constAtoms tmapVals (p₂ := partEval) fuel hd hmp]; exact he1
          obtain ⟨z, hz, hzc⟩ := evalAddrPar_sound hatoms htid hpart hiter htmaps fuel hd (.exact c) he2
          rw [AddrVal.Holds] at hzc; subst hzc; exact hz
        · exact hatoms p htl

/-- Evaluate a guard expression across all threads `t ∈ [0, ntid)` using `shared` subterm caching
(assuming the guard does not depend on `Var.accessPart` or `Var.iter 0`). -/
def evalGuardTidsExt (constAtoms : List (SymTerm × ℤ)) (tmapVals : List (Nat × ℤ))
    (shared : List SymTerm) (ntid fuel : Nat) (gTerm : SymTerm) : Option (List Nat) :=
  if mentionsPart gTerm || mentionsIter0 gTerm then none
  else if !mentionsTid gTerm then
    let shared0 := shared.filter (fun s => !mentionsTid s && !mentionsPart s)
    let atoms := extendAddrAtoms constAtoms tmapVals 0 0 none fuel shared0
    match evalAddrPar atoms tmapVals 0 0 none fuel gTerm with
    | some (.exact c) => some (if c == 1 then List.range ntid else [])
    | _ => none
  else
    let sharedNoP := shared.filter (fun s => !mentionsPart s)
    let rec go : List Nat → Option (List Nat)
      | [] => some []
      | t :: rest =>
        let atoms := extendAddrAtoms constAtoms tmapVals t 0 none fuel sharedNoP
        match evalAddrPar atoms tmapVals t 0 none fuel gTerm, go rest with
        | some (.exact c), some rs => some (if c == 1 then t :: rs else rs)
        | _, _ => none
    go (List.range ntid)

theorem evalGuardTidsExt_sound {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {constAtoms : List (SymTerm × ℤ)} {tmapVals : List (Nat × ℤ)}
    {shared : List SymTerm} {ntid fuel : Nat} {gTerm : SymTerm} {activeTids : List Nat}
    {t p : Nat} {iters : List (Nat × Nat)}
    (heval : evalGuardTidsExt constAtoms tmapVals shared ntid fuel gTerm = some activeTids)
    (htLt : t < ntid)
    (hatoms : ConstAtomsSound (accessValEnv cuts L cid t p iters) M₀ constAtoms)
    (htmaps : ∀ q ∈ tmapVals, accessValEnv cuts L cid t p iters (.tmapBytes q.1) = some (.int q.2))
    (hguard : HoldsIn (accessValEnv cuts L cid t p iters) M₀ gTerm) :
    t ∈ activeTids := by
  have htidEnv : accessValEnv cuts L cid t p iters .tid = some (.int (t : ℤ)) := by
    simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv]
  have hpartEnv : accessValEnv cuts L cid t p iters .accessPart = some (.int (p : ℤ)) := by simp [accessValEnv]
  have hiterNone : ∀ r, (none : Option Nat) = some r → ∃ k : Nat, accessValEnv cuts L cid t p iters (.iter 0) = some (.int (k : ℤ)) ∧ k % 2 = r :=
    fun _ h => by cases h
  have hguardInt : evalInt (accessValEnv cuts L cid t p iters) M₀ gTerm = some 1 := by
    unfold evalInt; rw [hguard]
  unfold evalGuardTidsExt at heval
  by_cases hmp : (mentionsPart gTerm || mentionsIter0 gTerm) = true
  · rw [if_pos hmp] at heval; cases heval
  · rw [if_neg hmp] at heval
    have hmpF : mentionsPart gTerm = false := by cases h1 : mentionsPart gTerm <;> simp_all
    by_cases hmt : (!mentionsTid gTerm) = true
    · rw [if_pos hmt] at heval; dsimp only at heval
      have hmtF : mentionsTid gTerm = false := of_not_true hmt
      set shared0 := shared.filter (fun s => !mentionsTid s && !mentionsPart s)
      set atoms := extendAddrAtoms constAtoms tmapVals 0 0 none fuel shared0
      have hatomsExt : ConstAtomsSound (accessValEnv cuts L cid t p iters) M₀ atoms := by
        refine extendAddrAtoms_sound_indep hatoms htidEnv hpartEnv hiterNone htmaps shared0 ?_
        intro s hs
        have hfl := (List.mem_filter.mp hs).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfl
        exact ⟨Or.inr hfl.1, Or.inr hfl.2⟩
      cases hres : evalAddrPar atoms tmapVals 0 0 none fuel gTerm with
      | none => rw [hres] at heval; cases heval
      | some av =>
        cases av with
        | parity _ => rw [hres] at heval; cases heval
        | exact c =>
          rw [hres] at heval; injection heval with haEq; subst haEq
          have hres' : evalAddrPar atoms tmapVals t p none fuel gTerm = some (.exact c) := by
            rw [evalAddrPar_indep_tid atoms tmapVals (t₂ := 0) fuel gTerm hmtF,
                evalAddrPar_indep_part atoms tmapVals (p₂ := 0) fuel gTerm hmpF, hres]
          obtain ⟨z, hz, hzc⟩ := evalAddrPar_sound hatomsExt htidEnv hpartEnv hiterNone htmaps fuel gTerm (.exact c) hres'
          rw [hguardInt, Option.some.injEq] at hz
          rw [AddrVal.Holds] at hzc
          have hc1 : c = 1 := (hz.trans hzc).symm
          subst hc1; simpa using List.mem_range.mpr htLt
    · rw [if_neg hmt] at heval; dsimp only at heval
      set sharedNoP := shared.filter (fun s => !mentionsPart s)
      have hgo : ∀ (ts : List Nat) (res : List Nat),
          evalGuardTidsExt.go constAtoms tmapVals fuel gTerm sharedNoP ts = some res →
          t ∈ ts → t ∈ res := by
        intro ts
        induction ts with
        | nil => intro _ _ ht; cases ht
        | cons hd tl ih =>
          intro res hres ht
          unfold evalGuardTidsExt.go at hres; dsimp only at hres
          cases he : evalAddrPar (extendAddrAtoms constAtoms tmapVals hd 0 none fuel sharedNoP) tmapVals hd 0 none fuel gTerm with
          | none => rw [he] at hres; cases hres
          | some av =>
            cases av with
            | parity _ => rw [he] at hres; cases hres
            | exact c =>
              cases hr : evalGuardTidsExt.go constAtoms tmapVals fuel gTerm sharedNoP tl with
              | none => rw [he, hr] at hres; cases hres
              | some rs =>
                rw [he, hr] at hres; injection hres with hres'; subst hres'
                rcases List.mem_cons.mp ht with rfl | htl
                · set atomsT := extendAddrAtoms constAtoms tmapVals t 0 none fuel sharedNoP
                  have hatomsExt : ConstAtomsSound (accessValEnv cuts L cid t p iters) M₀ atomsT := by
                    refine extendAddrAtoms_sound_indep hatoms htidEnv hpartEnv hiterNone htmaps sharedNoP ?_
                    intro s hs
                    exact ⟨Or.inl rfl, Or.inr (of_not_true (List.mem_filter.mp hs).2)⟩
                  have he' : evalAddrPar atomsT tmapVals t p none fuel gTerm = some (.exact c) := by
                    rw [evalAddrPar_indep_part atomsT tmapVals (p₂ := 0) fuel gTerm hmpF]; exact he
                  obtain ⟨z, hz, hzc⟩ := evalAddrPar_sound hatomsExt htidEnv hpartEnv hiterNone htmaps fuel gTerm (.exact c) he'
                  rw [hguardInt, Option.some.injEq] at hz
                  rw [AddrVal.Holds] at hzc
                  have hc1 : c = 1 := (hz.trans hzc).symm
                  subst hc1; simp
                · have hmem := ih rs hr htl
                  split_ifs
                  · exact List.mem_cons_of_mem _ hmem
                  · exact hmem
      exact hgo (List.range ntid) activeTids heval (List.mem_range.mpr htLt)

/-- Build `AddrProfile` for a standalone `(addr, tids, parts, par?)` using `extendAddrAtoms` caching
per `t` (so shared `tid`-dependent subterms are evaluated only once per thread!). -/
def buildAddrProfileExt (constAtoms : List (SymTerm × ℤ)) (tmapVals : List (Nat × ℤ))
    (shared : List SymTerm) (tids : List Nat) (parts : Nat) (par? : Option Nat) (fuel : Nat)
    (addr : SymTerm) : Option AddrProfile :=
  if !mentionsTid addr && !mentionsPart addr then
    let shared0 := shared.filter (fun s => !mentionsTid s && !mentionsPart s)
    let atoms0 := extendAddrAtoms constAtoms tmapVals 0 0 par? fuel shared0
    match evalAddrPar atoms0 tmapVals 0 0 par? fuel addr with
    | some (.exact c) => some (.constAddr c)
    | _ => none
  else if !mentionsPart addr then
    let sharedNoP := shared.filter (fun s => !mentionsPart s)
    let rec goT : List Nat → Option (List (Nat × ℤ))
      | [] => some []
      | t :: rest =>
        let atomsT := extendAddrAtoms constAtoms tmapVals t 0 par? fuel sharedNoP
        match evalAddrPar atomsT tmapVals t 0 par? fuel addr, goT rest with
        | some (.exact c), some rs => some ((t, c) :: rs)
        | _, _ => none
    (goT tids).map .byTid
  else
    let sharedNoP := shared.filter (fun s => !mentionsPart s)
    let sharedP := shared.filter mentionsPart
    let rec goP (atomsT : List (SymTerm × ℤ)) (t : Nat) : List Nat → Option (List (Nat × Nat × ℤ))
      | [] => some []
      | p :: rest =>
        let atomsTP := extendAddrAtoms atomsT tmapVals t p par? fuel sharedP
        match evalAddrPar atomsTP tmapVals t p par? fuel addr, goP atomsT t rest with
        | some (.exact c), some rs => some ((t, p, c) :: rs)
        | _, _ => none
    let rec goTP : List Nat → Option (List (Nat × Nat × ℤ))
      | [] => some []
      | t :: rest =>
        let atomsT := extendAddrAtoms constAtoms tmapVals t 0 par? fuel sharedNoP
        match goP atomsT t (List.range parts), goTP rest with
        | some r1, some r2 => some (r1 ++ r2)
        | _, _ => none
    (goTP tids).map .byTidPart

theorem buildAddrProfileExt_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {constAtoms : List (SymTerm × ℤ)} {tmapVals : List (Nat × ℤ)}
    {shared : List SymTerm} {tids : List Nat} {parts : Nat} {par? : Option Nat} {fuel : Nat}
    {addrTerm : SymTerm} {prof : AddrProfile} {t p : Nat} {addr : ℤ}
    (hbuild : buildAddrProfileExt constAtoms tmapVals shared tids parts par? fuel addrTerm = some prof)
    (htMem : t ∈ tids) (hpLt : p < parts)
    (hatoms : ConstAtomsSound env M₀ constAtoms)
    (htid : env .tid = some (.int (t : ℤ)))
    (hpart : env .accessPart = some (.int (p : ℤ)))
    (hiter : ∀ r, par? = some r → ∃ k : Nat, env (.iter 0) = some (.int (k : ℤ)) ∧ k % 2 = r)
    (htmaps : ∀ q ∈ tmapVals, env (.tmapBytes q.1) = some (.int q.2))
    (hev : evalInt env M₀ addrTerm = some addr) :
    prof.Contains t p addr := by
  unfold buildAddrProfileExt at hbuild
  by_cases h1 : (!mentionsTid addrTerm && !mentionsPart addrTerm) = true
  · rw [if_pos h1] at hbuild; dsimp only at hbuild
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    set shared0 := shared.filter (fun s => !mentionsTid s && !mentionsPart s)
    set atoms0 := extendAddrAtoms constAtoms tmapVals 0 0 par? fuel shared0
    have hatomsExt : ConstAtomsSound env M₀ atoms0 := by
      refine extendAddrAtoms_sound_indep hatoms htid hpart hiter htmaps shared0 ?_
      intro s hs
      have hfl := (List.mem_filter.mp hs).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfl
      exact ⟨Or.inr hfl.1, Or.inr hfl.2⟩
    cases he : evalAddrPar atoms0 tmapVals 0 0 par? fuel addrTerm with
    | none => rw [he] at hbuild; cases hbuild
    | some av =>
      cases av with
      | parity _ => rw [he] at hbuild; cases hbuild
      | exact c =>
        rw [he] at hbuild; injection hbuild with hprof; subst hprof
        have he' : evalAddrPar atoms0 tmapVals t p par? fuel addrTerm = some (.exact c) := by
          rw [evalAddrPar_indep_tid atoms0 tmapVals (t₂ := 0) fuel addrTerm h1.1,
              evalAddrPar_indep_part atoms0 tmapVals (p₂ := 0) fuel addrTerm h1.2, he]
        obtain ⟨z, hz, hzEq⟩ := evalAddrPar_sound hatomsExt htid hpart hiter htmaps fuel addrTerm (.exact c) he'
        rw [hev, Option.some.injEq] at hz; rw [AddrVal.Holds] at hzEq; exact hz.trans hzEq
  · rw [if_neg h1] at hbuild
    by_cases h2 : (!mentionsPart addrTerm) = true
    · rw [if_pos h2] at hbuild; dsimp only at hbuild
      have hmpF : mentionsPart addrTerm = false := of_not_true h2
      set sharedNoP := shared.filter (fun s => !mentionsPart s)
      cases hgo : buildAddrProfileExt.goT constAtoms tmapVals par? fuel addrTerm sharedNoP tids with
      | none => rw [hgo] at hbuild; cases hbuild
      | some tbl =>
        rw [hgo] at hbuild; simp only [Option.map_some, Option.some.injEq] at hbuild; subst hbuild
        have hmemGo : ∀ (ts : List Nat) (res : List (Nat × ℤ)),
            buildAddrProfileExt.goT constAtoms tmapVals par? fuel addrTerm sharedNoP ts = some res →
            t ∈ ts → ∃ c, evalAddrPar (extendAddrAtoms constAtoms tmapVals t 0 par? fuel sharedNoP) tmapVals t 0 par? fuel addrTerm = some (.exact c) ∧ (t, c) ∈ res := by
          intro ts
          induction ts with
          | nil => intro _ _ ht; cases ht
          | cons hd tl ih =>
            intro res hres ht
            unfold buildAddrProfileExt.goT at hres; dsimp only at hres
            cases he : evalAddrPar (extendAddrAtoms constAtoms tmapVals hd 0 par? fuel sharedNoP) tmapVals hd 0 par? fuel addrTerm with
            | none => rw [he] at hres; cases hres
            | some av =>
              cases av with
              | parity _ => rw [he] at hres; cases hres
              | exact c =>
                cases hr : buildAddrProfileExt.goT constAtoms tmapVals par? fuel addrTerm sharedNoP tl with
                | none => rw [he, hr] at hres; cases hres
                | some rs =>
                  rw [he, hr] at hres; injection hres with hres'; subst hres'
                  rcases List.mem_cons.mp ht with rfl | htl
                  · exact ⟨c, he, List.mem_cons_self⟩
                  · obtain ⟨c', he', hm'⟩ := ih rs hr htl
                    exact ⟨c', he', List.mem_cons_of_mem _ hm'⟩
        obtain ⟨c, he, hmem⟩ := hmemGo tids tbl hgo htMem
        set atomsT := extendAddrAtoms constAtoms tmapVals t 0 par? fuel sharedNoP
        have hatomsExt : ConstAtomsSound env M₀ atomsT := by
          refine extendAddrAtoms_sound_indep hatoms htid hpart hiter htmaps sharedNoP ?_
          intro s hs; exact ⟨Or.inl rfl, Or.inr (of_not_true (List.mem_filter.mp hs).2)⟩
        have he' : evalAddrPar atomsT tmapVals t p par? fuel addrTerm = some (.exact c) := by
          rw [evalAddrPar_indep_part atomsT tmapVals (p₂ := 0) fuel addrTerm hmpF]; exact he
        obtain ⟨z, hz, hzEq⟩ := evalAddrPar_sound hatomsExt htid hpart hiter htmaps fuel addrTerm (.exact c) he'
        rw [hev, Option.some.injEq] at hz; rw [AddrVal.Holds] at hzEq
        have hac : addr = c := hz.trans hzEq
        rw [hac]; exact hmem
    · rw [if_neg h2] at hbuild; dsimp only at hbuild
      set sharedNoP := shared.filter (fun s => !mentionsPart s)
      set sharedP := shared.filter mentionsPart
      cases hgo : buildAddrProfileExt.goTP constAtoms tmapVals parts par? fuel addrTerm sharedNoP sharedP tids with
      | none => rw [hgo] at hbuild; cases hbuild
      | some tbl =>
        rw [hgo] at hbuild; simp only [Option.map_some, Option.some.injEq] at hbuild; subst hbuild
        have hmemP : ∀ (atomsT : List (SymTerm × ℤ)) (t0 : Nat) (ps : List Nat) (res : List (Nat × Nat × ℤ)),
            buildAddrProfileExt.goP tmapVals par? fuel addrTerm sharedP atomsT t0 ps = some res →
            p ∈ ps → ∃ c, evalAddrPar (extendAddrAtoms atomsT tmapVals t0 p par? fuel sharedP) tmapVals t0 p par? fuel addrTerm = some (.exact c) ∧ (t0, p, c) ∈ res := by
          intro atomsT t0 ps
          induction ps with
          | nil => intro _ _ hp; cases hp
          | cons hd tl ih =>
            intro res hres hp
            unfold buildAddrProfileExt.goP at hres; dsimp only at hres
            cases he : evalAddrPar (extendAddrAtoms atomsT tmapVals t0 hd par? fuel sharedP) tmapVals t0 hd par? fuel addrTerm with
            | none => rw [he] at hres; cases hres
            | some av =>
              cases av with
              | parity _ => rw [he] at hres; cases hres
              | exact c =>
                cases hr : buildAddrProfileExt.goP tmapVals par? fuel addrTerm sharedP atomsT t0 tl with
                | none => rw [he, hr] at hres; cases hres
                | some rs =>
                  rw [he, hr] at hres; injection hres with hres'; subst hres'
                  rcases List.mem_cons.mp hp with rfl | htl
                  · exact ⟨c, he, List.mem_cons_self⟩
                  · obtain ⟨c', he', hm'⟩ := ih rs hr htl
                    exact ⟨c', he', List.mem_cons_of_mem _ hm'⟩
        have hmemTP : ∀ (ts : List Nat) (res : List (Nat × Nat × ℤ)),
            buildAddrProfileExt.goTP constAtoms tmapVals parts par? fuel addrTerm sharedNoP sharedP ts = some res →
            t ∈ ts → ∃ c, evalAddrPar (extendAddrAtoms (extendAddrAtoms constAtoms tmapVals t 0 par? fuel sharedNoP) tmapVals t p par? fuel sharedP) tmapVals t p par? fuel addrTerm = some (.exact c) ∧ (t, p, c) ∈ res := by
          intro ts
          induction ts with
          | nil => intro _ _ ht; cases ht
          | cons hd tl ih =>
            intro res hres ht
            unfold buildAddrProfileExt.goTP at hres; dsimp only at hres
            cases hr1 : buildAddrProfileExt.goP tmapVals par? fuel addrTerm sharedP (extendAddrAtoms constAtoms tmapVals hd 0 par? fuel sharedNoP) hd (List.range parts) with
            | none => rw [hr1] at hres; cases hres
            | some r1 =>
              cases hr2 : buildAddrProfileExt.goTP constAtoms tmapVals parts par? fuel addrTerm sharedNoP sharedP tl with
              | none => rw [hr1, hr2] at hres; cases hres
              | some r2 =>
                rw [hr1, hr2] at hres; injection hres with hres'; subst hres'
                rcases List.mem_cons.mp ht with rfl | htl
                · obtain ⟨c, he, hm⟩ := hmemP _ t (List.range parts) r1 hr1 (List.mem_range.mpr hpLt)
                  exact ⟨c, he, List.mem_append_left _ hm⟩
                · obtain ⟨c, he, hm⟩ := ih r2 hr2 htl
                  exact ⟨c, he, List.mem_append_right _ hm⟩
        obtain ⟨c, he, hmem⟩ := hmemTP tids tbl hgo htMem
        set atomsT := extendAddrAtoms constAtoms tmapVals t 0 par? fuel sharedNoP
        have hatomsT : ConstAtomsSound env M₀ atomsT := by
          refine extendAddrAtoms_sound_indep hatoms htid hpart hiter htmaps sharedNoP ?_
          intro s hs; exact ⟨Or.inl rfl, Or.inr (of_not_true (List.mem_filter.mp hs).2)⟩
        have hatomsTP : ConstAtomsSound env M₀ (extendAddrAtoms atomsT tmapVals t p par? fuel sharedP) :=
          extendAddrAtoms_sound hatomsT htid hpart hiter htmaps sharedP
        obtain ⟨z, hz, hzEq⟩ := evalAddrPar_sound hatomsTP htid hpart hiter htmaps fuel addrTerm (.exact c) he
        rw [hev, Option.some.injEq] at hz; rw [AddrVal.Holds] at hzEq
        have hac : addr = c := hz.trans hzEq
        rw [hac]; exact hmem

/-! ## 8. Vectorized `SymDag` Guard/Address Tables, Parametric Pair Rules & Case Theorem -/

/-- Compact DAG-indexed address specification (zero literal `AddrProfile` tables in certificates). -/
structure AddrSpec where
  root  : Nat
  tids  : List Nat
  parts : Nat
  par?  : Option Nat
  deriving BEq, Repr, Inhabited

/-- Compact DAG-indexed guard specification. -/
structure GuardSpec where
  root       : Nat
  activeTids : List Nat
  deriving BEq, Repr, Inhabited

/-- A deduplicated shared-memory address profile entry built once per CTA via vectorized `SymDag`. -/
structure AddrEntry where
  addr    : SymTerm
  tids    : List Nat
  parts   : Nat
  par?    : Option Nat
  prof    : AddrProfile
  minMax? : Option (ℤ × ℤ) := none
  deriving BEq, Repr, Inhabited

/-- Vectorized value of a `SymDag` node across all `t ∈ [0, ntid)` for a fixed `(part, par?)`. -/
inductive AddrVecVal where
  | none
  | scalar (z : ℤ)
  | parity (r : Nat)
  | simd32 (v : Nat)
  | simdHi (hi : Nat) (lo : Nat)
  | vec (zs : List ℤ)
  deriving Inhabited

/-- Binary trie of `AddrVecVal`s (depth 12 covers up to 4096 DAG nodes in `O(12)` steps). -/
inductive AVTree where
  | empty
  | node (v : AddrVecVal) (l r : AVTree)
  deriving Inhabited

def avGet : Nat → AVTree → Nat → AddrVecVal
  | _, .empty, _ => .none
  | 0, .node v _ _, _ => v
  | fuel + 1, .node v l r, k =>
    if k == 0 then v
    else if k % 2 == 0 then avGet fuel l (k / 2)
    else avGet fuel r (k / 2)

def avUnpack : AVTree → AddrVecVal × AVTree × AVTree
  | .empty => (.none, .empty, .empty)
  | .node u l r => (u, l, r)

def avSet : Nat → AVTree → Nat → AddrVecVal → AVTree
  | 0, tr, _, v =>
    let (_, l, r) := avUnpack tr
    .node v l r
  | fuel + 1, tr, k, v =>
    let (u, l, r) := avUnpack tr
    if k == 0 then .node v l r
    else if k % 2 == 0 then .node u (avSet fuel l (k / 2) v) r
    else .node u l (avSet fuel r (k / 2) v)

private theorem avGet_empty (fuel k : Nat) : avGet fuel .empty k = .none := by
  cases fuel <;> rfl

private theorem avGet_unpack (fuel : Nat) (tr : AVTree) (a : Nat) :
    let (u, l, r) := avUnpack tr
    avGet fuel (.node u l r) a = avGet fuel tr a := by
  cases tr with
  | empty =>
    cases fuel with
    | zero => rfl
    | succ f => dsimp only [avUnpack, avGet]; split_ifs <;> simp [avGet_empty]
  | node _ _ _ => rfl

private theorem avGet_avSet : ∀ (fuel : Nat) (tr : AVTree) (k : Nat) (v : AddrVecVal) (a : Nat),
    k < 2 ^ fuel → a < 2 ^ fuel →
    avGet fuel (avSet fuel tr k v) a = if a = k then v else avGet fuel tr a
  | 0, tr, k, v, a, hk, ha => by
    have hk0 : k = 0 := by simp at hk; omega
    have ha0 : a = 0 := by simp at ha; omega
    subst hk0 ha0; simp [avSet, avGet]
  | fuel + 1, tr, k, v, a, hk, ha => by
    have hpow : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
    have hk2 : k / 2 < 2 ^ fuel := by omega
    have ha2 : a / 2 < 2 ^ fuel := by omega
    have hunp := avGet_unpack (fuel + 1) tr a
    rcases hp : avUnpack tr with ⟨u, l, r⟩
    rw [hp] at hunp; dsimp only at hunp; rw [← hunp]
    unfold avSet; rw [hp]; dsimp only
    by_cases hk0 : k = 0
    · subst hk0; simp only [beq_self_eq_true, ↓reduceIte, avGet]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · have hba : (a == 0) = false := beq_eq_false_iff_ne.mpr ha0; simp [hba, ha0]
    · have hbk : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
      simp only [hbk, Bool.false_eq_true, ↓reduceIte]
      by_cases hkm : k % 2 = 0
      · have hbkm : (k % 2 == 0) = true := beq_iff_eq.mpr hkm
        simp only [hbkm, ↓reduceIte, avGet]
        by_cases ha0 : a = 0
        · subst ha0; simp [Ne.symm hk0]
        · have hba : (a == 0) = false := beq_eq_false_iff_ne.mpr ha0
          simp only [hba, Bool.false_eq_true, ↓reduceIte]
          by_cases ham : a % 2 = 0
          · have hbam : (a % 2 == 0) = true := beq_iff_eq.mpr ham
            simp only [hbam, ↓reduceIte, avGet_avSet fuel l (k / 2) v (a / 2) hk2 ha2]
            by_cases heq : a = k
            · simp [heq]
            · have hne2 : a / 2 ≠ k / 2 := by omega
              simp [heq, hne2]
          · have hbam : (a % 2 == 0) = false := beq_eq_false_iff_ne.mpr ham
            have hne : a ≠ k := by omega
            simp [hbam, hne]
      · have hbkm : (k % 2 == 0) = false := beq_eq_false_iff_ne.mpr hkm
        simp only [hbkm, Bool.false_eq_true, ↓reduceIte, avGet]
        by_cases ha0 : a = 0
        · subst ha0; simp [Ne.symm hk0]
        · have hba : (a == 0) = false := beq_eq_false_iff_ne.mpr ha0
          simp only [hba, Bool.false_eq_true, ↓reduceIte]
          by_cases ham : a % 2 = 0
          · have hbam : (a % 2 == 0) = true := beq_iff_eq.mpr ham
            have hne : a ≠ k := by omega
            simp [hbam, hne]
          · have hbam : (a % 2 == 0) = false := beq_eq_false_iff_ne.mpr ham
            simp only [hbam, ↓reduceIte, avGet_avSet fuel r (k / 2) v (a / 2) hk2 ha2]
            by_cases heq : a = k
            · simp [heq]
            · have hne2 : a / 2 ≠ k / 2 := by omega
              simp [heq, hne2]

private def revForceZ {α : Type} : List ℤ → List ℤ → (List ℤ → α) → α
  | [], acc, k => k acc
  | x :: xs, acc, k => revForceZ xs (x :: acc) k

private theorem revForceZ_eq {α : Type} : ∀ (xs acc : List ℤ) (k : List ℤ → α),
    revForceZ xs acc k = k (xs.reverse ++ acc)
  | [], acc, k => by simp [revForceZ]
  | x :: xs, acc, k => by unfold revForceZ; rw [revForceZ_eq]; simp

private def forceZListAcc {α : Type} : List ℤ → List ℤ → (List ℤ → α) → α
  | [], acc, k => revForceZ acc [] k
  | .ofNat n :: xs, acc, k => forceNatK n fun n' => forceZListAcc xs (.ofNat n' :: acc) k
  | .negSucc n :: xs, acc, k => forceNatK n fun n' => forceZListAcc xs (.negSucc n' :: acc) k

private theorem forceZListAcc_eq {α : Type} : ∀ (xs acc : List ℤ) (k : List ℤ → α),
    forceZListAcc xs acc k = k (acc.reverse ++ xs)
  | [], acc, k => by unfold forceZListAcc; rw [revForceZ_eq]
  | .ofNat n :: xs, acc, k => by
    unfold forceZListAcc; rw [forceNatK_eq, forceZListAcc_eq]; simp
  | .negSucc n :: xs, acc, k => by
    unfold forceZListAcc; rw [forceNatK_eq, forceZListAcc_eq]; simp

private def forceAVK {α : Type} (v : AddrVecVal) (k : AddrVecVal → α) : α :=
  match v with
  | .none => k .none
  | .scalar (.ofNat n) => forceNatK n fun n' => k (.scalar (.ofNat n'))
  | .scalar (.negSucc n) => forceNatK n fun n' => k (.scalar (.negSucc n'))
  | .parity 0 => k (.parity 0)
  | .parity (r + 1) => k (.parity (r + 1))
  | .simd32 m => forceNatK m fun m' => k (.simd32 m')
  | .simdHi hi lo => forceNatK hi fun hi' => forceNatK lo fun lo' => k (.simdHi hi' lo')
  | .vec zs => forceZListAcc zs [] fun zs' => k (.vec zs')

private theorem forceAVK_eq {α : Type} (v : AddrVecVal) (k : AddrVecVal → α) : forceAVK v k = k v := by
  cases v with
  | none => rfl
  | scalar z => cases z <;> simp [forceAVK, forceNatK_eq]
  | parity r => cases r <;> rfl
  | simd32 m => simp [forceAVK, forceNatK_eq]
  | simdHi hi lo => simp [forceAVK, forceNatK_eq]
  | vec zs => simp [forceAVK, forceZListAcc_eq]

private def avSetK {α : Type} : Nat → AVTree → Nat → AddrVecVal → (AVTree → α) → α
  | 0, tr, _, v, k =>
    match tr with
    | .empty => k (.node v .empty .empty)
    | .node _ l r => k (.node v l r)
  | fuel + 1, tr, i, v, k =>
    match tr with
    | .empty =>
      if i == 0 then k (.node v .empty .empty)
      else if i % 2 == 0 then
        avSetK fuel .empty (i / 2) v fun l' => k (.node .none l' .empty)
      else
        avSetK fuel .empty (i / 2) v fun r' => k (.node .none .empty r')
    | .node u l r =>
      if i == 0 then k (.node v l r)
      else if i % 2 == 0 then
        avSetK fuel l (i / 2) v fun l' => k (.node u l' r)
      else
        avSetK fuel r (i / 2) v fun r' => k (.node u l r')

private theorem avSetK_eq {α : Type} : ∀ (fuel : Nat) (tr : AVTree) (i : Nat) (v : AddrVecVal) (k : AVTree → α),
    avSetK fuel tr i v k = k (avSet fuel tr i v)
  | 0, .empty, _, _, _ => rfl
  | 0, .node _ _ _, _, _, _ => rfl
  | fuel + 1, tr, i, v, k => by
    cases tr with
    | empty =>
      unfold avSetK avSet avUnpack; dsimp only
      split_ifs <;> try rfl
      · exact avSetK_eq fuel .empty (i / 2) v _
      · exact avSetK_eq fuel .empty (i / 2) v _
    | node u l r =>
      unfold avSetK avSet avUnpack; dsimp only
      split_ifs <;> try rfl
      · exact avSetK_eq fuel l (i / 2) v _
      · exact avSetK_eq fuel r (i / 2) v _

private def mapZOpt (f : ℤ → Option ℤ) : List ℤ → Option (List ℤ)
  | [] => some []
  | x :: xs =>
    match f x, mapZOpt f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

private def zipZOpt (f : ℤ → ℤ → Option ℤ) : List ℤ → List ℤ → Option (List ℤ)
  | [], [] => some []
  | x :: xs, y :: ys =>
    match f x y, zipZOpt f xs ys with
    | some z, some zs => some (z :: zs)
    | _, _ => none
  | _, _ => none

private def zip3ZOpt (f : ℤ → ℤ → ℤ → Option ℤ) : List ℤ → List ℤ → List ℤ → Option (List ℤ)
  | [], [], [] => some []
  | x :: xs, y :: ys, z :: zs =>
    match f x y z, zip3ZOpt f xs ys zs with
    | some w, some ws => some (w :: ws)
    | _, _ => none
  | _, _, _ => none

private def selpZList : List ℤ → List ℤ → List ℤ → Option (List ℤ)
  | [], [], [] => some []
  | c :: cs, a :: as, b :: bs =>
    match selpZList cs as bs with
    | some rs => some ((if c == 1 then a else b) :: rs)
    | none => none
  | _, _, _ => none

private theorem mapZOpt_sound {f : ℤ → Option ℤ} :
    ∀ {xs ys : List ℤ}, mapZOpt f xs = some ys →
      ys.length = xs.length ∧ ∀ (k : Nat) (y : ℤ), ys[k]? = some y → ∃ x, xs[k]? = some x ∧ f x = some y
  | [], _, h => by simp [mapZOpt] at h; subst h; exact ⟨rfl, fun _ _ hk => by cases hk⟩
  | x :: xs, _, h => by
    unfold mapZOpt at h
    cases hf : f x with
    | none => rw [hf] at h; cases h
    | some y0 =>
      cases hr : mapZOpt f xs with
      | none => rw [hf, hr] at h; cases h
      | some ys0 =>
        rw [hf, hr] at h; injection h with h'; subst h'
        obtain ⟨hlen, hall⟩ := mapZOpt_sound hr
        refine ⟨by simp [hlen], fun k y hk => ?_⟩
        cases k with
        | zero => simp at hk; subst hk; exact ⟨x, rfl, hf⟩
        | succ k' => exact hall k' y hk

private theorem zipZOpt_sound {f : ℤ → ℤ → Option ℤ} :
    ∀ {xs ys zs : List ℤ}, zipZOpt f xs ys = some zs →
      zs.length = xs.length ∧ xs.length = ys.length ∧
      ∀ (k : Nat) (z : ℤ), zs[k]? = some z → ∃ x y, xs[k]? = some x ∧ ys[k]? = some y ∧ f x y = some z
  | [], [], _, h => by simp [zipZOpt] at h; subst h; exact ⟨rfl, rfl, fun _ _ hk => by cases hk⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | x :: xs, y :: ys, _, h => by
    unfold zipZOpt at h
    cases hf : f x y with
    | none => rw [hf] at h; cases h
    | some z0 =>
      cases hr : zipZOpt f xs ys with
      | none => rw [hf, hr] at h; cases h
      | some zs0 =>
        rw [hf, hr] at h; injection h with h'; subst h'
        obtain ⟨hl1, hl2, hall⟩ := zipZOpt_sound hr
        refine ⟨by simp [hl1], by simp [hl2], fun k z hk => ?_⟩
        cases k with
        | zero => simp at hk; subst hk; exact ⟨x, y, rfl, rfl, hf⟩
        | succ k' => exact hall k' z hk

private theorem zip3ZOpt_sound {f : ℤ → ℤ → ℤ → Option ℤ} :
    ∀ {xs ys zs ws : List ℤ}, zip3ZOpt f xs ys zs = some ws →
      ws.length = xs.length ∧ xs.length = ys.length ∧ ys.length = zs.length ∧
      ∀ (k : Nat) (w : ℤ), ws[k]? = some w →
        ∃ x y z, xs[k]? = some x ∧ ys[k]? = some y ∧ zs[k]? = some z ∧ f x y z = some w
  | [], [], [], _, h => by simp [zip3ZOpt] at h; subst h; exact ⟨rfl, rfl, rfl, fun _ _ hk => by cases hk⟩
  | x :: xs, y :: ys, z :: zs, _, h => by
    unfold zip3ZOpt at h
    cases hf : f x y z with
    | none => rw [hf] at h; cases h
    | some w0 =>
      cases hr : zip3ZOpt f xs ys zs with
      | none => rw [hf, hr] at h; cases h
      | some ws0 =>
        rw [hf, hr] at h; injection h with h'; subst h'
        obtain ⟨hl1, hl2, hl3, hall⟩ := zip3ZOpt_sound hr
        refine ⟨by simp [hl1], by simp [hl2], by simp [hl3], fun k w hk => ?_⟩
        cases k with
        | zero => simp at hk; subst hk; exact ⟨x, y, z, rfl, rfl, rfl, hf⟩
        | succ k' => exact hall k' w hk
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by cases h

private theorem selpZList_sound :
    ∀ {cs as bs rs : List ℤ}, selpZList cs as bs = some rs →
      rs.length = cs.length ∧ cs.length = as.length ∧ as.length = bs.length ∧
      ∀ (k : Nat) (r : ℤ), rs[k]? = some r →
        ∃ c a b, cs[k]? = some c ∧ as[k]? = some a ∧ bs[k]? = some b ∧ r = if c = 1 then a else b
  | [], [], [], _, h => by simp [selpZList] at h; subst h; exact ⟨rfl, rfl, rfl, fun _ _ hk => by cases hk⟩
  | c :: cs, a :: as, b :: bs, _, h => by
    unfold selpZList at h
    cases hr : selpZList cs as bs with
    | none => rw [hr] at h; cases h
    | some rs0 =>
      rw [hr] at h; injection h with h'; subst h'
      obtain ⟨hl1, hl2, hl3, hall⟩ := selpZList_sound hr
      refine ⟨by simp [hl1], by simp [hl2], by simp [hl3], fun k r hk => ?_⟩
      cases k with
      | zero =>
        simp at hk; subst hk
        refine ⟨c, a, b, rfl, rfl, rfl, ?_⟩
        by_cases hc : c = 1 <;> simp [hc]
      | succ k' => exact hall k' r hk
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by cases h

def evalAVNode (sc : SimdConsts) (tmapVals : List (Nat × ℤ)) (overrides : List (Nat × ℤ))
    (part : Nat) (par? : Option Nat)
    (tr : AVTree) (idx : Nat) (nd : SymDagNode) : AddrVecVal :=
  match overrides.lookup idx with
  | some z => .scalar z
  | none =>
    match nd with
    | .const z => .scalar z
    | .var .tid => .simd32 sc.tidSimd
    | .var .accessPart => .scalar (part : ℤ)
    | .var (.iter 0) =>
      match par? with
      | some r => if r < 2 then .parity r else .none
      | none => .none
    | .var (.tmapBytes mo) =>
      match tmapVals.lookup mo with
      | some z => .scalar z
      | none => .none
    | .var _ | .unknown => .none
    | .app1 f a =>
      if isPureIntFn1 f && Nat.ble (a + 1) idx then
        match avGet 12 tr a with
        | .scalar x =>
          match SymDag.fastFn1EvalIn (fun _ => none) f x with
          | some y => .scalar y
          | none => .none
        | .simd32 av =>
          match simdFn1 sc f av with
          | some rv => .simd32 rv
          | none =>
            match mapZOpt (SymDag.fastFn1EvalIn (fun _ => none) f) (unpackSimdGo av sc.ntid []) with
            | some ys => .vec ys
            | none => .none
        | .simdHi _ lo =>
          match f with
          | .lo .b64 => .simd32 lo
          | _ => .none
        | .vec xs =>
          match mapZOpt (SymDag.fastFn1EvalIn (fun _ => none) f) xs with
          | some ys => .vec ys
          | none => .none
        | _ => .none
      else .none
    | .app2 f a b =>
      if isPureIntFn2 f && Nat.ble (a + 1) idx && Nat.ble (b + 1) idx then
        match avGet 12 tr a, avGet 12 tr b with
        | .scalar x, .scalar y =>
          match SymDag.fastFn2Eval f x y with
          | some z => .scalar z
          | none => .none
        | .simd32 av, .simd32 bv =>
          match simdFn2VV sc f av bv with
          | some rv => .simd32 rv
          | none =>
            match zipZOpt (SymDag.fastFn2Eval f) (unpackSimdGo av sc.ntid []) (unpackSimdGo bv sc.ntid []) with
            | some zs => .vec zs
            | none => .none
        | .simd32 av, .scalar y =>
          match simdFn2VS sc f av y with
          | some rv => .simd32 rv
          | none =>
            match f, y with
            | .ibin .or { width := .w64, .. }, .ofNat yn =>
              if Nat.ble yn 18446744073709551615 then
                .simdHi (Nat.shiftRight yn 32) (Nat.lor av (Nat.mul sc.ones (Nat.land yn 4294967295)))
              else
                match mapZOpt (fun x => SymDag.fastFn2Eval f x (.ofNat yn)) (unpackSimdGo av sc.ntid []) with
                | some zs => .vec zs
                | none => .none
            | _, _ =>
              match mapZOpt (fun x => SymDag.fastFn2Eval f x y) (unpackSimdGo av sc.ntid []) with
              | some zs => .vec zs
              | none => .none
        | .scalar x, .simd32 bv =>
          match simdFn2SV sc f x bv with
          | some rv => .simd32 rv
          | none =>
            match f, x with
            | .ibin .or { width := .w64, .. }, .ofNat xn =>
              if Nat.ble xn 18446744073709551615 then
                .simdHi (Nat.shiftRight xn 32) (Nat.lor bv (Nat.mul sc.ones (Nat.land xn 4294967295)))
              else
                match mapZOpt (fun y => SymDag.fastFn2Eval f (.ofNat xn) y) (unpackSimdGo bv sc.ntid []) with
                | some zs => .vec zs
                | none => .none
            | _, _ =>
              match mapZOpt (fun y => SymDag.fastFn2Eval f x y) (unpackSimdGo bv sc.ntid []) with
              | some zs => .vec zs
              | none => .none
        | .simd32 av, .vec ys =>
          match zipZOpt (SymDag.fastFn2Eval f) (unpackSimdGo av sc.ntid []) ys with
          | some zs => .vec zs
          | none => .none
        | .vec xs, .simd32 bv =>
          match zipZOpt (SymDag.fastFn2Eval f) xs (unpackSimdGo bv sc.ntid []) with
          | some zs => .vec zs
          | none => .none
        | .scalar x, .vec ys =>
          match mapZOpt (fun y => SymDag.fastFn2Eval f x y) ys with
          | some zs => .vec zs
          | none => .none
        | .vec xs, .scalar y =>
          match mapZOpt (fun x => SymDag.fastFn2Eval f x y) xs with
          | some zs => .vec zs
          | none => .none
        | .vec xs, .vec ys =>
          match zipZOpt (SymDag.fastFn2Eval f) xs ys with
          | some zs => .vec zs
          | none => .none
        | .parity r, .scalar 2 =>
          match f with
          | .ibin .rem { basic := .u, width := .w32 } => .scalar (r : ℤ)
          | .zbin .emod _ => .scalar (r : ℤ)
          | _ => .none
        | .parity r, .scalar 1 =>
          match f with
          | .ibin .and { width := .w32, .. } => .scalar (r : ℤ)
          | _ => .none
        | .scalar 1, .parity r =>
          match f with
          | .ibin .and { width := .w32, .. } => .scalar (r : ℤ)
          | _ => .none
        | _, _ => .none
      else .none
    | .app3 .selp c a b =>
      if Nat.ble (c + 1) idx && Nat.ble (a + 1) idx && Nat.ble (b + 1) idx then
        let toL : AddrVecVal → Option (List ℤ)
          | .scalar z => some (List.replicate sc.ntid z)
          | .simd32 v => some (unpackSimdGo v sc.ntid [])
          | .vec xs => some xs
          | _ => none
        let toS : AddrVecVal → Option Nat
          | .simd32 v => some v
          | .scalar (.ofNat xn) => if Nat.ble xn 4294967295 then some (Nat.mul sc.ones xn) else none
          | _ => none
        match avGet 12 tr c with
        | .scalar p => if p == 1 then avGet 12 tr a else avGet 12 tr b
        | .simd32 cv =>
          if simdIsBool sc cv then
            match toS (avGet 12 tr a), toS (avGet 12 tr b) with
            | some av, some bv => .simd32 (simdSelp sc cv av bv)
            | _, _ =>
              match toL (avGet 12 tr a), toL (avGet 12 tr b) with
              | some as, some bs =>
                match selpZList (unpackSimdGo cv sc.ntid []) as bs with
                | some rs => .vec rs
                | none => .none
              | _, _ => .none
          else
            match toL (avGet 12 tr a), toL (avGet 12 tr b) with
            | some as, some bs =>
              match selpZList (unpackSimdGo cv sc.ntid []) as bs with
              | some rs => .vec rs
              | none => .none
            | _, _ => .none
        | .vec cs =>
          match toL (avGet 12 tr a), toL (avGet 12 tr b) with
          | some as, some bs =>
            match selpZList cs as bs with
            | some rs => .vec rs
            | none => .none
          | _, _ => .none
        | _ => .none
      else .none
    | .app3 (.madLo { basic := bas, width := .w32 }) a b c =>
      if Nat.ble (a + 1) idx && Nat.ble (b + 1) idx && Nat.ble (c + 1) idx then
        match avGet 12 tr a, avGet 12 tr b, avGet 12 tr c with
        | .scalar x, .scalar y, .scalar z =>
          match SymDag.fastFn3Eval (.madLo { basic := bas, width := .w32 }) x y z with
          | some w => .scalar w
          | none => .none
        | .scalar (.ofNat xn), .scalar (.ofNat yn), .simd32 cv =>
          let p := Nat.land (Nat.mul (Nat.land xn 4294967295) (Nat.land yn 4294967295)) 4294967295
          if Nat.beq p 0 then .simd32 cv
          else .simd32 (Nat.land (Nat.add (Nat.mul sc.ones p) cv) sc.mask32)
        | .simd32 av, .scalar (.ofNat yn), .simd32 cv =>
          let y32 := Nat.land yn 4294967295
          .simd32 (Nat.land (Nat.add (Nat.land (Nat.mul av y32) sc.mask32) cv) sc.mask32)
        | .scalar (.ofNat xn), .simd32 bv, .simd32 cv =>
          let x32 := Nat.land xn 4294967295
          .simd32 (Nat.land (Nat.add (Nat.land (Nat.mul bv x32) sc.mask32) cv) sc.mask32)
        | .simd32 av, .scalar (.ofNat yn), .scalar (.ofNat zn) =>
          let y32 := Nat.land yn 4294967295
          let z32 := Nat.land zn 4294967295
          .simd32 (Nat.land (Nat.add (Nat.land (Nat.mul av y32) sc.mask32) (Nat.mul sc.ones z32)) sc.mask32)
        | .scalar (.ofNat xn), .simd32 bv, .scalar (.ofNat zn) =>
          let x32 := Nat.land xn 4294967295
          let z32 := Nat.land zn 4294967295
          .simd32 (Nat.land (Nat.add (Nat.land (Nat.mul bv x32) sc.mask32) (Nat.mul sc.ones z32)) sc.mask32)
        | va, vb, vc =>
          let toL : AddrVecVal → Option (List ℤ)
            | .scalar z => some (List.replicate sc.ntid z)
            | .simd32 v => some (unpackSimdGo v sc.ntid [])
            | .vec xs => some xs
            | _ => none
          match toL va, toL vb, toL vc with
          | some as, some bs, some cs =>
            match zip3ZOpt (SymDag.fastFn3Eval (.madLo { basic := bas, width := .w32 })) as bs cs with
            | some ws => .vec ws
            | none => .none
          | _, _, _ => .none
      else .none
    | .app3 f a b c =>
      if isPureIntFn3 f && Nat.ble (a + 1) idx && Nat.ble (b + 1) idx && Nat.ble (c + 1) idx then
        match avGet 12 tr a, avGet 12 tr b, avGet 12 tr c with
        | .scalar x, .scalar y, .scalar z =>
          match SymDag.fastFn3Eval f x y z with
          | some w => .scalar w
          | none => .none
        | va, vb, vc =>
          let toL : AddrVecVal → Option (List ℤ)
            | .scalar z => some (List.replicate sc.ntid z)
            | .simd32 v => some (unpackSimdGo v sc.ntid [])
            | .vec xs => some xs
            | _ => none
          match toL va, toL vb, toL vc with
          | some as, some bs, some cs =>
            match zip3ZOpt (SymDag.fastFn3Eval f) as bs cs with
            | some ws => .vec ws
            | none => .none
          | _, _, _ => .none
      else .none

private def isPartDep (overrides : List (Nat × ℤ)) (btP : SymDag.BoolTreeV) (i : Nat) (nd : SymDagNode) : Bool :=
  if (overrides.lookup i).isSome then false
  else match nd with
    | .var .accessPart => true
    | .const _ | .var _ | .unknown => false
    | .app1 _ a => SymDag.btvGet 12 btP a
    | .app2 _ a b => SymDag.btvGet 12 btP a || SymDag.btvGet 12 btP b
    | .app3 _ a b c => SymDag.btvGet 12 btP a || SymDag.btvGet 12 btP b || SymDag.btvGet 12 btP c

private def isIterDep (overrides : List (Nat × ℤ)) (btI : SymDag.BoolTreeV) (i : Nat) (nd : SymDagNode) : Bool :=
  if (overrides.lookup i).isSome then false
  else match nd with
    | .var (.iter 0) => true
    | .const _ | .var _ | .unknown => false
    | .app1 _ a => SymDag.btvGet 12 btI a
    | .app2 _ a b => SymDag.btvGet 12 btI a || SymDag.btvGet 12 btI b
    | .app3 _ a b c => SymDag.btvGet 12 btI a || SymDag.btvGet 12 btI b || SymDag.btvGet 12 btI c

def evalAddrDagSplit (sc : SimdConsts) (tmapVals : List (Nat × ℤ)) (overrides : List (Nat × ℤ)) :
    List (Nat × SymDagNode) → SymDag.BoolTreeV → SymDag.BoolTreeV → AVTree →
    List (Nat × SymDagNode) → List (Nat × SymDagNode) →
    AVTree × List (Nat × SymDagNode) × List (Nat × SymDagNode)
  | [], _, _, tr, iAcc, pAcc => (tr, iAcc.reverse, pAcc.reverse)
  | (i, nd) :: rest, btI, btP, tr, iAcc, pAcc =>
    if isPartDep overrides btP i nd then
      evalAddrDagSplit sc tmapVals overrides rest btI (SymDag.btvSet 12 btP i true) tr iAcc ((i, nd) :: pAcc)
    else if isIterDep overrides btI i nd then
      evalAddrDagSplit sc tmapVals overrides rest (SymDag.btvSet 12 btI i true) btP tr ((i, nd) :: iAcc) pAcc
    else
      let v := evalAVNode sc tmapVals overrides 0 none tr i nd
      evalAddrDagSplit sc tmapVals overrides rest btI btP (avSet 12 tr i v) iAcc pAcc

def evalAddrDagSplitK {α : Type} (sc : SimdConsts) (tmapVals : List (Nat × ℤ)) (overrides : List (Nat × ℤ)) :
    List (Nat × SymDagNode) → SymDag.BoolTreeV → SymDag.BoolTreeV → AVTree →
    List (Nat × SymDagNode) → List (Nat × SymDagNode) →
    (AVTree → List (Nat × SymDagNode) → List (Nat × SymDagNode) → α) → α
  | [], _, _, tr, iAcc, pAcc, k => k tr iAcc.reverse pAcc.reverse
  | (i, nd) :: rest, btI, btP, tr, iAcc, pAcc, k =>
    if isPartDep overrides btP i nd then
      evalAddrDagSplitK sc tmapVals overrides rest btI (SymDag.btvSet 12 btP i true) tr iAcc ((i, nd) :: pAcc) k
    else if isIterDep overrides btI i nd then
      evalAddrDagSplitK sc tmapVals overrides rest (SymDag.btvSet 12 btI i true) btP tr ((i, nd) :: iAcc) pAcc k
    else
      forceAVK (evalAVNode sc tmapVals overrides 0 none tr i nd) fun v =>
        avSetK 12 tr i v fun tr' =>
          evalAddrDagSplitK sc tmapVals overrides rest btI btP tr' iAcc pAcc k

private theorem evalAddrDagSplitK_eq {α : Type} (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ)) :
    ∀ (ns : List (Nat × SymDagNode)) (btI btP : SymDag.BoolTreeV) (tr : AVTree)
      (iAcc pAcc : List (Nat × SymDagNode))
      (k : AVTree → List (Nat × SymDagNode) → List (Nat × SymDagNode) → α),
      evalAddrDagSplitK sc tmapVals overrides ns btI btP tr iAcc pAcc k =
        let res := evalAddrDagSplit sc tmapVals overrides ns btI btP tr iAcc pAcc
        k res.1 res.2.1 res.2.2
  | [], _, _, _, _, _, _ => rfl
  | (i, nd) :: rest, btI, btP, tr, iAcc, pAcc, k => by
    unfold evalAddrDagSplitK evalAddrDagSplit
    dsimp only
    split_ifs <;> (try rw [forceAVK_eq, avSetK_eq]) <;>
      exact evalAddrDagSplitK_eq sc tmapVals overrides rest _ _ _ _ _ k

def evalAddrDagDyn (sc : SimdConsts) (tmapVals : List (Nat × ℤ)) (overrides : List (Nat × ℤ))
    (part : Nat) (par? : Option Nat) :
    List (Nat × SymDagNode) → AVTree → AVTree
  | [], tr => tr
  | (i, nd) :: rest, tr =>
    let v := evalAVNode sc tmapVals overrides part par? tr i nd
    evalAddrDagDyn sc tmapVals overrides part par? rest (avSet 12 tr i v)

def evalAddrDagDynK {α : Type} (sc : SimdConsts) (tmapVals : List (Nat × ℤ)) (overrides : List (Nat × ℤ))
    (part : Nat) (par? : Option Nat) :
    List (Nat × SymDagNode) → AVTree → (AVTree → α) → α
  | [], tr, k => k tr
  | (i, nd) :: rest, tr, k =>
    forceAVK (evalAVNode sc tmapVals overrides part par? tr i nd) fun v =>
      avSetK 12 tr i v fun tr' =>
        evalAddrDagDynK sc tmapVals overrides part par? rest tr' k

private theorem evalAddrDagDynK_eq {α : Type} (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (part : Nat) (par? : Option Nat) :
    ∀ (ns : List (Nat × SymDagNode)) (tr : AVTree) (k : AVTree → α),
      evalAddrDagDynK sc tmapVals overrides part par? ns tr k =
        k (evalAddrDagDyn sc tmapVals overrides part par? ns tr)
  | [], _, _ => rfl
  | (i, nd) :: rest, tr, k => by
    unfold evalAddrDagDynK evalAddrDagDyn
    rw [forceAVK_eq, avSetK_eq]
    exact evalAddrDagDynK_eq sc tmapVals overrides part par? rest _ k

private def evalDynPartsK {α : Type} (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (par? : Option Nat) (partNodes : List (Nat × SymDagNode)) (startTr : AVTree) :
    Nat → Nat → List AVTree → (List AVTree → α) → α
  | _, 0, acc, k => k acc.reverse
  | cur, rem + 1, acc, k =>
    evalAddrDagDynK sc tmapVals overrides cur par? partNodes startTr fun tr =>
      evalDynPartsK sc tmapVals overrides par? partNodes startTr (Nat.add cur 1) rem (tr :: acc) k

private theorem evalDynPartsK_eq {α : Type} (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (par? : Option Nat) (partNodes : List (Nat × SymDagNode)) (startTr : AVTree) :
    ∀ (cur rem : Nat) (acc : List AVTree) (k : List AVTree → α),
      evalDynPartsK sc tmapVals overrides par? partNodes startTr cur rem acc k =
        k (acc.reverse ++ (List.range rem).map fun d =>
          evalAddrDagDyn sc tmapVals overrides (cur + d) par? partNodes startTr)
  | _, 0, acc, k => by simp [evalDynPartsK]
  | cur, rem + 1, acc, k => by
    unfold evalDynPartsK
    rw [evalAddrDagDynK_eq, evalDynPartsK_eq]
    congr 1
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.range_succ_eq_map,
        List.map_cons, List.map_map]
    congr 1; congr 1
    apply List.map_congr_left; intro d _; simp only [Function.comp_apply]; congr 1
    change cur + 1 + d = cur + (d + 1); omega

/-- Linear-time extraction of `(t, zs[t])` for strictly increasing `tids`. -/
def extractTidsZ : List ℤ → Nat → List Nat → Option (List (Nat × ℤ))
  | _, _, [] => some []
  | [], _, _ :: _ => none
  | z :: zs, cur, t :: ts =>
    if Nat.beq cur t then
      match extractTidsZ zs (Nat.add cur 1) ts with
      | some rest => some ((t, z) :: rest)
      | none => none
    else if Nat.ble (Nat.add cur 1) t then
      extractTidsZ zs (Nat.add cur 1) (t :: ts)
    else none

private theorem extractTidsZ_sound :
    ∀ {zs : List ℤ} {cur : Nat} {tids : List Nat} {res : List (Nat × ℤ)},
      extractTidsZ zs cur tids = some res →
      ∀ t ∈ tids, cur ≤ t ∧ ∃ z, zs[t - cur]? = some z ∧ (t, z) ∈ res
  | _, _, [], _, _, _, ht => by cases ht
  | [], _, _ :: _, _, h, _, _ => by cases h
  | z0 :: zs, cur, t0 :: ts, _, h, t, ht => by
    unfold extractTidsZ at h
    split_ifs at h with heq hlt
    · have hct : cur = t0 := Nat.beq_eq.mp heq
      subst hct
      cases hr : extractTidsZ zs (Nat.add cur 1) ts with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; injection h with h'; subst h'
        rcases List.mem_cons.mp ht with rfl | hts
        · exact ⟨Nat.le_refl _, z0, by simp, List.mem_cons_self⟩
        · obtain ⟨hle, z, hget, hm⟩ := extractTidsZ_sound hr t hts
          have hgt : cur < t := by change cur + 1 ≤ t at hle; omega
          have hsub : t - cur = (t - (cur + 1)) + 1 := by omega
          refine ⟨by omega, z, ?_, List.mem_cons_of_mem _ hm⟩
          rw [hsub]; simpa using hget
    · obtain ⟨hle, z, hget, hm⟩ := extractTidsZ_sound h t ht
      have hgt : cur < t := by change cur + 1 ≤ t at hle; omega
      have hsub : t - cur = (t - (cur + 1)) + 1 := by omega
      refine ⟨by omega, z, ?_, hm⟩
      rw [hsub]; simpa using hget

/-- Linear-time extraction of `(t, p, zs[t])` for a single part `p` and strictly increasing `tids`. -/
def extractTidPartZ (p : Nat) : List ℤ → Nat → List Nat → Option (List (Nat × Nat × ℤ))
  | _, _, [] => some []
  | [], _, _ :: _ => none
  | z :: zs, cur, t :: ts =>
    if Nat.beq cur t then
      match extractTidPartZ p zs (Nat.add cur 1) ts with
      | some rest => some ((t, p, z) :: rest)
      | none => none
    else if Nat.ble (Nat.add cur 1) t then
      extractTidPartZ p zs (Nat.add cur 1) (t :: ts)
    else none

private theorem extractTidPartZ_sound {p : Nat} :
    ∀ {zs : List ℤ} {cur : Nat} {tids : List Nat} {res : List (Nat × Nat × ℤ)},
      extractTidPartZ p zs cur tids = some res →
      ∀ t ∈ tids, cur ≤ t ∧ ∃ z, zs[t - cur]? = some z ∧ (t, p, z) ∈ res
  | _, _, [], _, _, _, ht => by cases ht
  | [], _, _ :: _, _, h, _, _ => by cases h
  | z0 :: zs, cur, t0 :: ts, _, h, t, ht => by
    unfold extractTidPartZ at h
    split_ifs at h with heq hlt
    · have hct : cur = t0 := Nat.beq_eq.mp heq
      subst hct
      cases hr : extractTidPartZ p zs (Nat.add cur 1) ts with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; injection h with h'; subst h'
        rcases List.mem_cons.mp ht with rfl | hts
        · exact ⟨Nat.le_refl _, z0, by simp, List.mem_cons_self⟩
        · obtain ⟨hle, z, hget, hm⟩ := extractTidPartZ_sound hr t hts
          have hgt : cur < t := by change cur + 1 ≤ t at hle; omega
          have hsub : t - cur = (t - (cur + 1)) + 1 := by omega
          refine ⟨by omega, z, ?_, List.mem_cons_of_mem _ hm⟩
          rw [hsub]; simpa using hget
    · obtain ⟨hle, z, hget, hm⟩ := extractTidPartZ_sound h t ht
      have hgt : cur < t := by change cur + 1 ≤ t at hle; omega
      have hsub : t - cur = (t - (cur + 1)) + 1 := by omega
      refine ⟨by omega, z, ?_, hm⟩
      rw [hsub]; simpa using hget

/-- Active thread list from a vectorized guard value `zs` (single O(ntid) pass). -/
def activeTidsOfVecZ : List ℤ → Nat → List Nat
  | [], _ => []
  | z :: zs, cur =>
    if z == 1 then cur :: activeTidsOfVecZ zs (Nat.add cur 1)
    else activeTidsOfVecZ zs (Nat.add cur 1)

private theorem activeTidsOfVecZ_sound :
    ∀ {zs : List ℤ} {cur t : Nat},
      cur ≤ t → zs[t - cur]? = some 1 → t ∈ activeTidsOfVecZ zs cur
  | [], _, _, _, h => by cases h
  | z0 :: zs, cur, t, hle, hget => by
    unfold activeTidsOfVecZ
    by_cases hEq : cur = t
    · subst hEq; simp at hget; subst hget; simp
    · have hgt : cur < t := by omega
      have hsub : t - cur = (t - (cur + 1)) + 1 := by omega
      rw [hsub] at hget
      have hmem := activeTidsOfVecZ_sound (cur := Nat.add cur 1) (t := t) (by change cur + 1 ≤ t; omega) (by simpa using hget)
      split_ifs
      · exact List.mem_cons_of_mem _ hmem
      · exact hmem

private def buildProfileFromAVTrees (baseTr : AVTree) (trsNone trs0 trs1 : List AVTree)
    (sp : AddrSpec) : Option AddrProfile :=
  let trsFor := match sp.par? with
    | none => trsNone
    | some 0 => trs0
    | some 1 => trs1
    | some _ => []
  if sp.parts == 1 && sp.par?.isNone then
    match avGet 12 baseTr sp.root with
    | .scalar z => some (.constAddr z)
    | .simd32 v => some (.simdParts [v] sp.tids true)
    | .vec zs => (extractTidsZ zs 0 sp.tids).map .byTid
    | _ =>
      match trsFor[0]? with
      | none => none
      | some tr =>
        match avGet 12 tr sp.root with
        | .scalar z => some (.constAddr z)
        | .simd32 v => some (.simdParts [v] sp.tids true)
        | .vec zs => (extractTidsZ zs 0 sp.tids).map .byTid
        | _ => none
  else if sp.parts == 1 then
    match trsFor[0]? with
    | none => none
    | some tr =>
      match avGet 12 tr sp.root with
      | .scalar z => some (.constAddr z)
      | .simd32 v => some (.simdParts [v] sp.tids true)
      | .vec zs => (extractTidsZ zs 0 sp.tids).map .byTid
      | _ => none
  else
    let rec goSimd : Nat → List AVTree → Option (List Nat)
      | _, [] => some []
      | p, tr :: rest =>
        if p < sp.parts then
          match avGet 12 tr sp.root, goSimd (p + 1) rest with
          | .simd32 v, some vs => some (v :: vs)
          | _, _ => none
        else some []
    let rec goP : Nat → List AVTree → Option (List (Nat × Nat × ℤ))
      | _, [] => some []
      | p, tr :: rest =>
        if p < sp.parts then
          match avGet 12 tr sp.root, goP (p + 1) rest with
          | .scalar z, some rs => some (sp.tids.map (fun t => (t, p, z)) ++ rs)
          | .simd32 v, some rs => some (extractTidPartSimd p v sp.tids ++ rs)
          | .vec zs, some rs =>
            match extractTidPartZ p zs 0 sp.tids with
            | some ps => some (ps ++ rs)
            | none => none
          | _, _ => none
        else some []
    if sp.parts ≤ trsFor.length then
      match goSimd 0 trsFor with
      | some vs => some (.simdParts vs sp.tids false)
      | none => (goP 0 trsFor).map .byTidPart
    else none

private def mapMArray {α β : Type} (f : α → Option β) (xs : Array α) : Option (Array β) :=
  (xs.toList.mapM f).map List.toArray

private def forceIntK' {β : Type} : ℤ → (ℤ → β) → β
  | .ofNat n, k => forceNatK n fun n' => k (.ofNat n')
  | .negSucc n, k => forceNatK n fun n' => k (.negSucc n')

private theorem forceIntK'_eq {β : Type} (z : ℤ) (k : ℤ → β) : forceIntK' z k = k z := by
  cases z <;> simp [forceIntK', forceNatK_eq]

private def revEntriesK {β : Type} : List AddrEntry → List AddrEntry → (List AddrEntry → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => revEntriesK xs (x :: acc) k

private theorem revEntriesK_eq {β : Type} : ∀ (xs acc : List AddrEntry) (k : List AddrEntry → β),
    revEntriesK xs acc k = k (xs.reverse ++ acc)
  | [], acc, k => by simp [revEntriesK]
  | x :: xs, acc, k => by
    unfold revEntriesK; rw [revEntriesK_eq xs (x :: acc) k]; simp [List.reverse_cons, List.append_assoc]

private def forceAddrEntriesK {β : Type} : List AddrEntry → List AddrEntry → (List AddrEntry → β) → β
  | [], acc, k => revEntriesK acc [] k
  | e :: es, acc, k =>
    match e.minMax? with
    | none => forceAddrEntriesK es (e :: acc) k
    | some (lo, hi) =>
      forceIntK' lo fun lo' =>
      forceIntK' hi fun hi' =>
        forceAddrEntriesK es ({ e with minMax? := some (lo', hi') } :: acc) k

private theorem forceAddrEntriesK_eq {β : Type} : ∀ (xs acc : List AddrEntry) (k : List AddrEntry → β),
    forceAddrEntriesK xs acc k = k (acc.reverse ++ xs)
  | [], acc, k => by simp [forceAddrEntriesK, revEntriesK_eq]
  | e :: es, acc, k => by
    unfold forceAddrEntriesK
    cases hmm : e.minMax? with
    | none =>
      rw [forceAddrEntriesK_eq es (e :: acc) k]; simp [List.reverse_cons, List.append_assoc]
    | some p =>
      rcases p with ⟨lo, hi⟩
      dsimp only
      rw [forceIntK'_eq, forceIntK'_eq, forceAddrEntriesK_eq]
      have heq : { e with minMax? := some (lo, hi) } = e := by cases e; simp_all
      rw [heq]; simp [List.reverse_cons, List.append_assoc]

private theorem mem_mapM_list_ld {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β} {y : β}, xs.mapM f = some ys → y ∈ ys → ∃ x ∈ xs, f x = some y
  | [], _, _, h, hy => by simp at h; subst h; cases hy
  | a :: as, _, y, h, hy => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hfa : f a with
    | none => rw [hfa] at h; cases h
    | some b =>
      rw [hfa] at h
      cases hrest : as.mapM f with
      | none => rw [hrest] at h; cases h
      | some bs =>
        rw [hrest] at h; simp only [pure, Option.some.injEq] at h; subst h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨a, List.mem_cons_self, hfa⟩
        · obtain ⟨x, hx, hfx⟩ := mem_mapM_list_ld hrest hy'
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private def maxPartsFor (par? : Option Nat) (specs : Array AddrSpec) : Nat :=
  specs.toList.foldl (fun acc sp => if sp.par? == par? then max acc sp.parts else acc) 0

private def anyDynNone (specs : Array AddrSpec) (baseTr : AVTree) : Bool :=
  specs.toList.any fun sp =>
    sp.par?.isNone && (sp.parts > 1 || match avGet 12 baseTr sp.root with | .scalar _ | .simd32 _ | .vec _ => false | _ => true)

/-- Vectorized SWAR/GMP-SIMD `SymDag` builder for globally shared `staticAddrs`. -/
def buildStaticAddrsDag (dag : SymDag) (tmapVals : List (Nat × ℤ)) (ntid : Nat)
    (specs : Array AddrSpec) : Option (Array AddrEntry) :=
  if !(dag.wf && decide (dag.size ≤ 4096) && decide (ntid < 2 ^ 32)) then none
  else
    SymDag.forceTermMapK dag.buildTermMap fun tm =>
    mkSimdConstsK ntid fun sc =>
    evalAddrDagSplitK sc tmapVals [] (SymDag.zipIdxDag dag.toList 0) .empty .empty .empty [] [] fun baseTr iterNodes partNodes =>
      let mNone := if anyDynNone specs baseTr then maxPartsFor none specs else 0
      let m0 := maxPartsFor (some 0) specs
      let m1 := maxPartsFor (some 1) specs
      evalDynPartsK sc tmapVals [] none partNodes baseTr 0 mNone [] fun trsNone =>
      (if m0 == 0 then fun k => k []
       else fun k => evalAddrDagDynK sc tmapVals [] 0 (some 0) iterNodes baseTr fun iterTr0 =>
         evalDynPartsK sc tmapVals [] (some 0) partNodes iterTr0 0 m0 [] k) fun trs0 =>
      (if m1 == 0 then fun k => k []
       else fun k => evalAddrDagDynK sc tmapVals [] 0 (some 1) iterNodes baseTr fun iterTr1 =>
         evalDynPartsK sc tmapVals [] (some 1) partNodes iterTr1 0 m1 [] k) fun trs1 =>
        mapMArray (fun sp =>
          if sp.root < dag.size then
            (buildProfileFromAVTrees baseTr trsNone trs0 trs1 sp).map fun prof =>
              { addr := SymDag.termMapGet dag.size tm sp.root
                tids := sp.tids, parts := sp.parts, par? := sp.par?, prof }
          else none) specs

/-- A deduplicated guard entry `(guardTerm, activeTids)` verified once per case. -/
structure GuardEntry where
  guard      : SymTerm
  activeTids : List Nat
  deriving BEq, Repr, Inhabited

/-- Vectorized SWAR/GMP-SIMD `SymDag` builder for per-case `guardTable` + `caseAddrs`. -/
def buildCaseGuardsAndAddrsDag (dag : SymDag) (constAtoms : List (SymTerm × ℤ))
    (overrides : List (Nat × ℤ)) (tmapVals : List (Nat × ℤ)) (ntid : Nat)
    (guardSpecs : Array GuardSpec) (caseSpecs : Array AddrSpec) :
    Option (Array GuardEntry × Array AddrEntry) :=
  if !(dag.wf && decide (dag.size ≤ 4096) && decide (ntid < 2 ^ 32)) then none
  else
    SymDag.forceTermMapK dag.buildTermMap fun tm =>
    let ovOk := overrides.all fun (nid, z) =>
      decide (nid < dag.size) &&
      constAtoms.any fun p => p.2 == z && symTermEq p.1 (SymDag.termMapGet dag.size tm nid)
    if !ovOk then none
    else
      mkSimdConstsK ntid fun sc =>
      evalAddrDagSplitK sc tmapVals overrides (SymDag.zipIdxDag dag.toList 0) .empty .empty .empty [] [] fun baseTr iterNodes partNodes =>
        let guards? : Option (Array GuardEntry) :=
          mapMArray (fun gs =>
            if gs.root < dag.size then
              match avGet 12 baseTr gs.root with
              | .scalar c =>
                let expected := if c == 1 then List.range ntid else []
                if gs.activeTids == expected then
                  some { guard := SymDag.termMapGet dag.size tm gs.root, activeTids := gs.activeTids }
                else none
              | .simd32 v =>
                if activeTidsOfSimdGo v ntid [] == gs.activeTids then
                  some { guard := SymDag.termMapGet dag.size tm gs.root, activeTids := gs.activeTids }
                else none
              | .vec zs =>
                if activeTidsOfVecZ zs 0 == gs.activeTids then
                  some { guard := SymDag.termMapGet dag.size tm gs.root, activeTids := gs.activeTids }
                else none
              | _ => none
            else none) guardSpecs
        match guards? with
        | none => none
        | some guardTbl =>
          let mNone := if anyDynNone caseSpecs baseTr then maxPartsFor none caseSpecs else 0
          let m0 := maxPartsFor (some 0) caseSpecs
          let m1 := maxPartsFor (some 1) caseSpecs
          evalDynPartsK sc tmapVals overrides none partNodes baseTr 0 mNone [] fun trsNone =>
          (if m0 == 0 then fun k => k []
           else fun k => evalAddrDagDynK sc tmapVals overrides 0 (some 0) iterNodes baseTr fun iterTr0 =>
             evalDynPartsK sc tmapVals overrides (some 0) partNodes iterTr0 0 m0 [] k) fun trs0 =>
          (if m1 == 0 then fun k => k []
           else fun k => evalAddrDagDynK sc tmapVals overrides 0 (some 1) iterNodes baseTr fun iterTr1 =>
             evalDynPartsK sc tmapVals overrides (some 1) partNodes iterTr1 0 m1 [] k) fun trs1 =>
            (mapMArray (fun sp =>
              if sp.root < dag.size then
                (buildProfileFromAVTrees baseTr trsNone trs0 trs1 sp).map fun prof =>
                  { addr := SymDag.termMapGet dag.size tm sp.root
                    tids := sp.tids, parts := sp.parts, par? := sp.par?, prof }
              else none) caseSpecs).map fun caseAddrs => (guardTbl, caseAddrs)

/-! ### Soundness of Vectorized `SymDag` Address & Guard Evaluation -/

private def AddrVecVal.Holds (env : Nat → Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (ntid : Nat)
    (t : SymTerm) : AddrVecVal → Prop
  | .none => True
  | .scalar z => ∀ tid < ntid, evalInt (env tid) M₀ t = some z
  | .parity r => r < 2 ∧ ∀ tid < ntid, ∃ k : Nat, evalInt (env tid) M₀ t = some (k : ℤ) ∧ k % 2 = r
  | .simd32 v => Simd32Clean ntid v ∧ ∀ tid < ntid, evalInt (env tid) M₀ t = some (simdLane v tid : ℤ)
  | .simdHi hi lo => hi < 2 ^ 32 ∧ Simd32Clean ntid lo ∧ ∀ tid < ntid, evalInt (env tid) M₀ t = some ((hi * 2 ^ 32 + simdLane lo tid : Nat) : ℤ)
  | .vec zs => zs.length = ntid ∧ ∀ tid < ntid, ∀ z, zs[tid]? = some z → evalInt (env tid) M₀ t = some z

private def AVTreeSound (env : Nat → Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (ntid : Nat)
    (dag : SymDag) (tr : AVTree) : Prop :=
  ∀ i < dag.size, (avGet 12 tr i).Holds env M₀ ntid (dag.termAt i)

private theorem symDag_wf_at {dag : SymDag} (hwf : dag.wf = true) {i : Nat} (hi : i < dag.size) :
    match dag[i]? with
    | some (.const _) | some (.var _) | some .unknown => True
    | some (.app1 _ a) => a < i
    | some (.app2 _ a b) => a < i ∧ b < i
    | some (.app3 _ a b c) => a < i ∧ b < i ∧ c < i
    | none => False := by
  have hgo : ∀ (ns : List SymDagNode) (base j : Nat),
      SymDag.wfGo ns base = true → j < ns.length →
      match ns[j]? with
      | some (.const _) | some (.var _) | some .unknown => True
      | some (.app1 _ a) => a < base + j
      | some (.app2 _ a b) => a < base + j ∧ b < base + j
      | some (.app3 _ a b c) => a < base + j ∧ b < base + j ∧ c < base + j
      | none => False := by
    intro ns
    induction ns with
    | nil => intro _ _ _ hj; simp at hj
    | cons nd rest ih =>
      intro base j hw hj
      cases j with
      | zero =>
        unfold SymDag.wfGo at hw
        cases nd with
        | const _ | var _ | unknown => trivial
        | app1 _ a =>
          dsimp only at hw; cases hb : Nat.ble (a + 1) base
          · rw [hb] at hw; cases hw
          · simpa using Nat.le_of_ble_eq_true hb
        | app2 _ a b =>
          dsimp only at hw; cases hb : (Nat.ble (a + 1) base && Nat.ble (b + 1) base)
          · rw [hb] at hw; cases hw
          · simp only [Bool.and_eq_true] at hb
            exact ⟨by simpa using Nat.le_of_ble_eq_true hb.1, by simpa using Nat.le_of_ble_eq_true hb.2⟩
        | app3 _ a b c =>
          dsimp only at hw; cases hb : (Nat.ble (a + 1) base && Nat.ble (b + 1) base && Nat.ble (c + 1) base)
          · rw [hb] at hw; cases hw
          · simp only [Bool.and_eq_true] at hb
            exact ⟨by simpa using Nat.le_of_ble_eq_true hb.1.1, by simpa using Nat.le_of_ble_eq_true hb.1.2,
                   by simpa using Nat.le_of_ble_eq_true hb.2⟩
      | succ j' =>
        unfold SymDag.wfGo at hw; dsimp only at hw
        have hwf_rest : SymDag.wfGo rest (Nat.add base 1) = true := by
          cases nd with
          | const _ | var _ | unknown => exact hw
          | app1 _ a => cases h : Nat.ble (a + 1) base <;> simp_all
          | app2 _ a b => cases h : (Nat.ble (a + 1) base && Nat.ble (b + 1) base) <;> simp_all
          | app3 _ a b c => cases h : (Nat.ble (a + 1) base && Nat.ble (b + 1) base && Nat.ble (c + 1) base) <;> simp_all
        have hsub := ih (Nat.add base 1) j' hwf_rest (by simp at hj; omega)
        have hidx : Nat.add base 1 + j' = base + (j' + 1) := by change base + 1 + j' = base + (j' + 1); omega
        rw [hidx] at hsub; exact hsub
  have h1 := hgo dag.toList 0 i hwf (by simpa using hi)
  simpa [Array.getElem?_toList] using h1

private theorem symDag_termAt_unfold {dag : SymDag} (hwf : dag.wf = true) {i : Nat} {nd : SymDagNode}
    (hi : i < dag.size) (hget : dag[i]? = some nd) :
    match nd with
    | .const z => dag.termAt i = .const z
    | .var v => dag.termAt i = .var v
    | .unknown => dag.termAt i = .unknown
    | .app1 f a => a < i ∧ dag.termAt i = .app1 f (dag.termAt a)
    | .app2 f a b => a < i ∧ b < i ∧ dag.termAt i = .app2 f (dag.termAt a) (dag.termAt b)
    | .app3 f a b c => a < i ∧ b < i ∧ c < i ∧ dag.termAt i = .app3 f (dag.termAt a) (dag.termAt b) (dag.termAt c) := by
  let stepT : Array SymTerm → SymDagNode → SymTerm := fun acc node =>
    match node with
    | .const z => .const z
    | .var v => .var v
    | .unknown => .unknown
    | .app1 f a => .app1 f (acc[a]?.getD .unknown)
    | .app2 f a b => .app2 f (acc[a]?.getD .unknown) (acc[b]?.getD .unknown)
    | .app3 f a b c => .app3 f (acc[a]?.getD .unknown) (acc[b]?.getD .unknown) (acc[c]?.getD .unknown)
  have hfold_sz : ∀ (xs : List SymDagNode) (init : Array SymTerm),
      (xs.foldl (fun a x => a.push (stepT a x)) init).size = init.size + xs.length := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x rest ih => intro init; simp only [List.foldl_cons, ih, Array.size_push, List.length_cons]; omega
  have hfold_pfx : ∀ (xs : List SymDagNode) (init : Array SymTerm) {j : Nat}, j < init.size →
      (xs.foldl (fun a x => a.push (stepT a x)) init)[j]? = init[j]? := by
    intro xs; induction xs with
    | nil => intro _ _ _; rfl
    | cons x rest ih =>
      intro init j hj; simp only [List.foldl_cons]
      rw [ih (init.push (stepT init x)) (by simp [Array.size_push]; omega), Array.getElem?_push]
      simp [Nat.ne_of_lt hj]
  have hbt : dag.buildTerms = dag.toList.foldl (fun acc x => acc.push (stepT acc x)) (Array.mkEmpty dag.size) := by
    unfold SymDag.buildTerms; rw [← Array.foldl_toList]; rfl
  have hgetL : dag.toList[i]? = some nd := by simpa [Array.getElem?_toList] using hget
  have hsplit : dag.toList = dag.toList.take i ++ nd :: dag.toList.drop (i + 1) := by
    have hltL : i < dag.toList.length := by simpa using hi
    have h1 := List.take_append_drop i dag.toList
    have h2 : dag.toList.drop i = nd :: dag.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hltL]
      have heq : dag.toList[i] = nd := by
        have := List.getElem?_eq_getElem hltL; rw [hgetL] at this; exact Option.some.inj this.symm
      rw [heq]
    rw [← h2, h1]
  set pfx := (dag.toList.take i).foldl (fun acc x => acc.push (stepT acc x)) (Array.mkEmpty dag.size)
  have hpfx_sz : pfx.size = i := by
    rw [hfold_sz]; simp [List.length_take]; omega
  have hbt_at : ∀ j < i, dag.buildTerms[j]? = pfx[j]? := by
    intro j hj
    rw [hbt, hsplit, List.foldl_append]
    exact hfold_pfx _ pfx (by omega)
  have hbt_i : dag.buildTerms[i]? = some (stepT pfx nd) := by
    rw [hbt, hsplit, List.foldl_append, List.foldl_cons]
    have h1 := hfold_pfx (dag.toList.drop (i + 1)) (pfx.push (stepT pfx nd)) (j := i) (by simp [Array.size_push, hpfx_sz])
    rw [h1, Array.getElem?_push]; simp [hpfx_sz]
  have hterm_lt : ∀ a < i, pfx[a]?.getD .unknown = dag.termAt a := by
    intro a ha; unfold SymDag.termAt; rw [hbt_at a ha]
  have hwfI := symDag_wf_at hwf hi; rw [hget] at hwfI
  cases nd with
  | const z => unfold SymDag.termAt; rw [hbt_i]; rfl
  | var v => unfold SymDag.termAt; rw [hbt_i]; rfl
  | unknown => unfold SymDag.termAt; rw [hbt_i]; rfl
  | app1 f a =>
    refine ⟨hwfI, ?_⟩
    unfold SymDag.termAt; rw [hbt_i]; dsimp only [stepT]
    have := hterm_lt a hwfI; unfold SymDag.termAt at this; rw [Option.getD_some, this]
  | app2 f a b =>
    refine ⟨hwfI.1, hwfI.2, ?_⟩
    unfold SymDag.termAt; rw [hbt_i]; dsimp only [stepT]
    have ha := hterm_lt a hwfI.1; have hb := hterm_lt b hwfI.2
    unfold SymDag.termAt at ha hb; rw [Option.getD_some, ha, hb]
  | app3 f a b c =>
    refine ⟨hwfI.1, hwfI.2.1, hwfI.2.2, ?_⟩
    unfold SymDag.termAt; rw [hbt_i]; dsimp only [stepT]
    have ha := hterm_lt a hwfI.1; have hb := hterm_lt b hwfI.2.1; have hc := hterm_lt c hwfI.2.2
    unfold SymDag.termAt at ha hb hc; rw [Option.getD_some, ha, hb, hc]

private theorem mem_of_lookup_eq_some_ld {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases heq : (k == a) with
    | true =>
      rw [heq] at h; injection h with hb; subst hb
      have hka := beq_iff_eq.mp heq; subst hka; exact List.mem_cons_self
    | false =>
      rw [heq] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_ld h)

private theorem evalAVNode_sound {env : Nat → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {dag : SymDag} {tmapVals overrides : List (Nat × ℤ)} {ntid part : Nat} {par? : Option Nat}
    {tr : AVTree} {i : Nat} {nd : SymDagNode}
    (hwf : dag.wf = true) (hnt : ntid < 2 ^ 32) (hi : i < dag.size) (hget : dag[i]? = some nd)
    (htr : AVTreeSound env M₀ ntid dag tr)
    (htid : ∀ t < ntid, env t .tid = some (.int (t : ℤ)))
    (hpart : nd = .var .accessPart → ∀ t < ntid, env t .accessPart = some (.int (part : ℤ)))
    (hiter : nd = .var (.iter 0) → ∀ r, par? = some r → ∀ t < ntid, ∃ k : Nat, env t (.iter 0) = some (.int (k : ℤ)) ∧ k % 2 = r)
    (htmaps : ∀ q ∈ tmapVals, ∀ t < ntid, env t (.tmapBytes q.1) = some (.int q.2))
    (hov : ∀ p ∈ overrides, ∀ t < ntid, evalInt (env t) M₀ (dag.termAt p.1) = some p.2) :
    (evalAVNode (mkSimdConsts ntid) tmapVals overrides part par? tr i nd).Holds
      env M₀ ntid (dag.termAt i) := by
  have unpackHolds : ∀ {av : Nat} {tm : SymTerm},
      (∀ t < ntid, evalInt (env t) M₀ tm = some (simdLane av t : ℤ)) →
      (unpackSimdGo av ntid []).length = ntid ∧
      ∀ t < ntid, ∀ x, (unpackSimdGo av ntid [])[t]? = some x → evalInt (env t) M₀ tm = some x := by
    intro av tm hL
    obtain ⟨hlen, hgetL⟩ := unpackSimdGo_sound av ntid []
    refine ⟨by simpa using hlen, fun t ht x hx => ?_⟩
    rw [hgetL t ht] at hx; injection hx with hx'; subst hx'; exact hL t ht
  unfold evalAVNode
  cases hlu : overrides.lookup i with
  | some z =>
    dsimp only [AddrVecVal.Holds]
    intro t ht; exact hov (i, z) (mem_of_lookup_eq_some_ld hlu) t ht
  | none =>
    dsimp only
    have hunf := symDag_termAt_unfold hwf hi hget
    cases nd with
    | const z => rw [hunf]; intro _ _; rfl
    | unknown => trivial
    | var v =>
      rw [hunf]
      cases v with
      | tid =>
        refine ⟨tidSimd_clean hnt, fun t ht => ?_⟩
        rw [tidSimd_lane hnt ht]; simp [evalInt, SymTerm.evalVal, htid t ht]
      | accessPart => intro t ht; simp [evalInt, SymTerm.evalVal, hpart rfl t ht]
      | iter d =>
        cases d with
        | succ _ => trivial
        | zero =>
          cases hpar : par? with
          | none => trivial
          | some r =>
            dsimp only; split_ifs with hr
            · refine ⟨hr, fun t ht => ?_⟩
              obtain ⟨k, hk, hkm⟩ := hiter rfl r hpar t ht
              exact ⟨k, by simp [evalInt, SymTerm.evalVal, hk], hkm⟩
            · trivial
      | tmapBytes mo =>
        dsimp only
        cases hl : tmapVals.lookup mo with
        | none => trivial
        | some z =>
          intro t ht; simp [evalInt, SymTerm.evalVal, htmaps (mo, z) (mem_of_lookup_eq_some_ld hl) t ht]
      | _ => trivial
    | app1 f a =>
      obtain ⟨haLt, hterm⟩ := hunf
      dsimp only
      split_ifs with hc
      · obtain ⟨hfP, _⟩ := Bool.and_eq_true_iff.mp hc
        have haH := htr a (Nat.lt_trans haLt hi)
        have eval1Step : ∀ {t : Nat} {x y : ℤ},
            evalInt (env t) M₀ (dag.termAt a) = some x →
            f.eval x = some y →
            evalInt (env t) M₀ (dag.termAt i) = some y := by
          intro t x y hev hfEq
          rw [hterm]; unfold evalInt at hev ⊢
          cases hve : SymTerm.evalVal (env t) M₀ (dag.termAt a) with
          | none => rw [hve] at hev; cases hev
          | some v =>
            cases v with
            | int x' =>
              rw [hve] at hev; injection hev with hx'; subst hx'
              simp [SymTerm.evalVal, hve, fn1_evalVal_pure_ld M₀ hfP, hfEq]
            | _ => rw [hve] at hev; cases hev
        have fast1Eq : ∀ {x y : ℤ}, SymDag.fastFn1EvalIn (fun _ => none) f x = some y → f.eval x = some y := by
          intro x y hfy
          have h1 := SymDag.fastFn1EvalIn_eq (fun _ => none) f x
          rw [hfy] at h1
          cases f <;> simp [isPureIntFn1, Fn1.evalIn] at hfP h1 ⊢ <;> exact h1.symm
        cases hva : avGet 12 tr a with
        | none | parity _ => trivial
        | scalar x =>
          rw [hva] at haH; dsimp only
          cases hfy : SymDag.fastFn1EvalIn (fun _ => none) f x with
          | none => trivial
          | some y => intro t ht; exact eval1Step (haH t ht) (fast1Eq hfy)
        | simd32 av =>
          rw [hva] at haH; dsimp only
          cases hsf : simdFn1 (mkSimdConsts ntid) f av with
          | some rv =>
            obtain ⟨hC, hL⟩ := simdFn1_sound haH.1 hsf
            exact ⟨hC, fun t ht => eval1Step (haH.2 t ht) (hL t ht)⟩
          | none =>
            dsimp only [mkSimdConsts]
            cases hmp : mapZOpt (SymDag.fastFn1EvalIn (fun _ => none) f) (unpackSimdGo av ntid []) with
            | none => trivial
            | some ys =>
              obtain ⟨hlen, hall⟩ := mapZOpt_sound hmp
              obtain ⟨huLen, huGet⟩ := unpackHolds haH.2
              refine ⟨hlen.trans huLen, fun t ht y hy => ?_⟩
              obtain ⟨x, hx, hfy⟩ := hall t y hy
              exact eval1Step (huGet t ht x hx) (fast1Eq hfy)
        | simdHi hi lo =>
          rw [hva] at haH; dsimp only
          cases f with
          | lo p =>
            cases p <;> (try dsimp only) <;> try trivial
            exact ⟨haH.2.1, fun t ht => eval1Step (haH.2.2 t ht) (simdLo64Hi_sound haH.2.1 t ht)⟩
          | _ => trivial
        | vec xs =>
          rw [hva] at haH; dsimp only
          cases hmp : mapZOpt (SymDag.fastFn1EvalIn (fun _ => none) f) xs with
          | none => trivial
          | some ys =>
            obtain ⟨hlen, hall⟩ := mapZOpt_sound hmp
            refine ⟨hlen.trans haH.1, fun t ht y hy => ?_⟩
            obtain ⟨x, hx, hfy⟩ := hall t y hy
            exact eval1Step (haH.2 t ht x hx) (fast1Eq hfy)
      · trivial
    | app2 f a b =>
      obtain ⟨haLt, hbLt, hterm⟩ := hunf
      dsimp only
      split_ifs with hc
      · have hfP : isPureIntFn2 f = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
        have haH := htr a (Nat.lt_trans haLt hi)
        have hbH := htr b (Nat.lt_trans hbLt hi)
        have eval2Step' : ∀ {t : Nat} {x y z : ℤ},
            evalInt (env t) M₀ (dag.termAt a) = some x →
            evalInt (env t) M₀ (dag.termAt b) = some y →
            f.eval x y = some z →
            evalInt (env t) M₀ (dag.termAt i) = some z := by
          intro t x y z hxa hyb hfz
          rw [hterm]; unfold evalInt at hxa hyb ⊢
          cases hva : SymTerm.evalVal (env t) M₀ (dag.termAt a) with
          | none => rw [hva] at hxa; cases hxa
          | some va =>
            cases va with
            | int x' =>
              rw [hva] at hxa; injection hxa with hx'; subst hx'
              cases hvb : SymTerm.evalVal (env t) M₀ (dag.termAt b) with
              | none => rw [hvb] at hyb; cases hyb
              | some vb =>
                cases vb with
                | int y' =>
                  rw [hvb] at hyb; injection hyb with hy'; subst hy'
                  simp [SymTerm.evalVal, hva, hvb, fn2_evalVal_pure_ld (env t) M₀ hfP, hfz]
                | _ => rw [hvb] at hyb; cases hyb
            | _ => rw [hva] at hxa; cases hxa
        have eval2Step : ∀ {t : Nat} {x y z : ℤ},
            evalInt (env t) M₀ (dag.termAt a) = some x →
            evalInt (env t) M₀ (dag.termAt b) = some y →
            SymDag.fastFn2Eval f x y = some z →
            evalInt (env t) M₀ (dag.termAt i) = some z := by
          intro t x y z hxa hyb hfz
          rw [SymDag.fastFn2Eval_eq] at hfz
          exact eval2Step' hxa hyb hfz
        cases hva : avGet 12 tr a <;> cases hvb : avGet 12 tr b <;> (try dsimp only) <;> try trivial
        · -- scalar, scalar
          rw [hva] at haH; rw [hvb] at hbH
          cases hfz : SymDag.fastFn2Eval f _ _ with
          | none => trivial
          | some z => intro t ht; exact eval2Step (haH t ht) (hbH t ht) hfz
        · -- scalar, parity
          rename_i x r
          cases x with
          | negSucc _ => trivial
          | ofNat n =>
            cases n with
            | zero => trivial
            | succ n' =>
              cases n' with
              | succ _ => trivial
              | zero =>
                rw [hva] at haH; rw [hvb] at hbH
                cases f with
                | ibin op ty =>
                  rcases ty with ⟨tb, tw⟩
                  cases op <;> cases tw <;> (try dsimp only) <;> try trivial
                  intro t ht
                  obtain ⟨k, hk, hkm⟩ := hbH.2 t ht
                  have hval : (Fn2.ibin .and { basic := tb, width := .w32 }).eval 1 (k : ℤ) = some (r : ℤ) := by
                    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
                    have h1b : bitsOf .w32 (if tb = .s then toSigned .w32 1 else 1) = 1 := by
                      cases tb <;> decide
                    have hkb : bitsOf .w32 (if tb = .s then toSigned .w32 (k : ℤ) else (k : ℤ)) =
                        (k : ℤ).toNat % 2 ^ 32 := by
                      cases tb <;> simp [bitsOf, toSigned, Width.bits] <;> (try split_ifs) <;> omega
                    rw [h1b, hkb]
                    have hand : (1 &&& ((k : ℤ).toNat % 2 ^ 32)) = k % 2 := by
                      rw [Nat.and_comm, Nat.and_one_is_mod]; omega
                    rw [hand]; omega
                  exact eval2Step' (haH t ht) hk hval
                | _ => trivial
        · -- scalar, simd32
          rename_i x bv
          rw [hva] at haH; rw [hvb] at hbH
          cases hsf : simdFn2SV (mkSimdConsts ntid) f x bv with
          | some rv =>
            obtain ⟨hC, hL⟩ := simdFn2SV_sound hbH.1 hsf
            exact ⟨hC, fun t ht => eval2Step' (haH t ht) (hbH.2 t ht) (hL t ht)⟩
          | none =>
            have hfb : AddrVecVal.Holds env M₀ ntid (dag.termAt i) (
                match mapZOpt (fun y => SymDag.fastFn2Eval f x y) (unpackSimdGo bv ntid []) with
                | some zs => .vec zs
                | none => .none) := by
              cases hmp : mapZOpt (fun y => SymDag.fastFn2Eval f x y) (unpackSimdGo bv ntid []) with
              | none => trivial
              | some zs =>
                obtain ⟨hlen, hall⟩ := mapZOpt_sound hmp
                obtain ⟨huLen, huGet⟩ := unpackHolds hbH.2
                refine ⟨hlen.trans huLen, fun t ht z hz => ?_⟩
                obtain ⟨y, hy, hfz⟩ := hall t z hz
                exact eval2Step (haH t ht) (huGet t ht y hy) hfz
            dsimp only [mkSimdConsts]
            split
            · rename_i bas xn
              split_ifs with hle
              · have hxn : xn < 2 ^ 64 := by have := Nat.le_of_ble_eq_true hle; omega
                obtain ⟨hhi, hC, hL⟩ := simdOr64SV_sound (bas := bas) hbH.1 hxn
                exact ⟨hhi, hC, fun t ht => eval2Step' (haH t ht) (hbH.2 t ht) (hL t ht)⟩
              · exact hfb
            · exact hfb
        · -- scalar, vec
          rw [hva] at haH; rw [hvb] at hbH
          cases hmp : mapZOpt _ _ with
          | none => trivial
          | some zs =>
            obtain ⟨hlen, hall⟩ := mapZOpt_sound hmp
            refine ⟨hlen.trans hbH.1, fun t ht z hz => ?_⟩
            obtain ⟨y, hy, hfz⟩ := hall t z hz
            exact eval2Step (haH t ht) (hbH.2 t ht y hy) hfz
        · -- parity, scalar
          rename_i r y
          cases y with
          | negSucc _ => trivial
          | ofNat n =>
            cases n with
            | zero => trivial
            | succ n' =>
              cases n' with
              | zero =>
                rw [hva] at haH; rw [hvb] at hbH
                cases f with
                | ibin op ty =>
                  rcases ty with ⟨tb, tw⟩
                  cases op <;> cases tw <;> (try dsimp only) <;> try trivial
                  intro t ht
                  obtain ⟨k, hk, hkm⟩ := haH.2 t ht
                  have hval : (Fn2.ibin .and { basic := tb, width := .w32 }).eval (k : ℤ) 1 = some (r : ℤ) := by
                    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
                    have h1b : bitsOf .w32 (if tb = .s then toSigned .w32 1 else 1) = 1 := by
                      cases tb <;> decide
                    have hkb : bitsOf .w32 (if tb = .s then toSigned .w32 (k : ℤ) else (k : ℤ)) =
                        (k : ℤ).toNat % 2 ^ 32 := by
                      cases tb <;> simp [bitsOf, toSigned, Width.bits] <;> (try split_ifs) <;> omega
                    rw [h1b, hkb]
                    have hand : (((k : ℤ).toNat % 2 ^ 32) &&& 1) = k % 2 := by
                      rw [Nat.and_one_is_mod]; omega
                    rw [hand]; omega
                  exact eval2Step' hk (hbH t ht) hval
                | _ => trivial
              | succ n'' =>
                cases n'' with
                | succ _ => trivial
                | zero =>
                  rw [hva] at haH; rw [hvb] at hbH
                  cases f with
                  | ibin op ty =>
                    rcases ty with ⟨tb, tw⟩
                    cases op <;> cases tb <;> cases tw <;> (try dsimp only) <;> try trivial
                    intro t ht
                    obtain ⟨k, hk, hkm⟩ := haH.2 t ht
                    have hval : (Fn2.ibin .rem { basic := .u, width := .w32 }).eval (k : ℤ) 2 = some (r : ℤ) := by
                      simp [Fn2.eval, IBin.eval, ITy.read, Width.bits]
                      have hr2 : r < 2 := haH.1
                      have htm : ((k : ℤ).tmod 2) = (r : ℤ) := by
                        rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
                      rw [htm]; omega
                    exact eval2Step' hk (hbH t ht) hval
                  | zbin op zt =>
                    cases op <;> dsimp only <;> try trivial
                    intro t ht
                    obtain ⟨k, hk, hkm⟩ := haH.2 t ht
                    have hval : (Fn2.zbin .emod zt).eval (k : ℤ) 2 = some (r : ℤ) := by
                      cases zt <;> simp [Fn2.eval, ZBin.evalInt, ZTy.holds] <;> omega
                    exact eval2Step' hk (hbH t ht) hval
                  | _ => trivial
        · -- simd32, scalar
          rename_i av y
          rw [hva] at haH; rw [hvb] at hbH
          cases hsf : simdFn2VS (mkSimdConsts ntid) f av y with
          | some rv =>
            obtain ⟨hC, hL⟩ := simdFn2VS_sound haH.1 hsf
            exact ⟨hC, fun t ht => eval2Step' (haH.2 t ht) (hbH t ht) (hL t ht)⟩
          | none =>
            have hfb : AddrVecVal.Holds env M₀ ntid (dag.termAt i) (
                match mapZOpt (fun x => SymDag.fastFn2Eval f x y) (unpackSimdGo av ntid []) with
                | some zs => .vec zs
                | none => .none) := by
              cases hmp : mapZOpt (fun x => SymDag.fastFn2Eval f x y) (unpackSimdGo av ntid []) with
              | none => trivial
              | some zs =>
                obtain ⟨hlen, hall⟩ := mapZOpt_sound hmp
                obtain ⟨huLen, huGet⟩ := unpackHolds haH.2
                refine ⟨hlen.trans huLen, fun t ht z hz => ?_⟩
                obtain ⟨x, hx, hfz⟩ := hall t z hz
                exact eval2Step (huGet t ht x hx) (hbH t ht) hfz
            dsimp only [mkSimdConsts]
            split
            · rename_i bas yn
              split_ifs with hle
              · have hyn : yn < 2 ^ 64 := by have := Nat.le_of_ble_eq_true hle; omega
                obtain ⟨hhi, hC, hL⟩ := simdOr64VS_sound (bas := bas) haH.1 hyn
                exact ⟨hhi, hC, fun t ht => eval2Step' (haH.2 t ht) (hbH t ht) (hL t ht)⟩
              · exact hfb
            · exact hfb
        · -- simd32, simd32
          rename_i av bv
          rw [hva] at haH; rw [hvb] at hbH
          cases hsf : simdFn2VV (mkSimdConsts ntid) f av bv with
          | some rv =>
            obtain ⟨hC, hL⟩ := simdFn2VV_sound haH.1 hbH.1 hsf
            exact ⟨hC, fun t ht => eval2Step' (haH.2 t ht) (hbH.2 t ht) (hL t ht)⟩
          | none =>
            dsimp only [mkSimdConsts]
            cases hzp : zipZOpt (SymDag.fastFn2Eval f) (unpackSimdGo av ntid []) (unpackSimdGo bv ntid []) with
            | none => trivial
            | some zs =>
              obtain ⟨hl1, _, hall⟩ := zipZOpt_sound hzp
              obtain ⟨haLen, haGet⟩ := unpackHolds haH.2
              obtain ⟨_, hbGet⟩ := unpackHolds hbH.2
              refine ⟨hl1.trans haLen, fun t ht z hz => ?_⟩
              obtain ⟨x, y, hx, hy, hfz⟩ := hall t z hz
              exact eval2Step (haGet t ht x hx) (hbGet t ht y hy) hfz
        · -- simd32, vec
          rename_i av ys
          rw [hva] at haH; rw [hvb] at hbH
          dsimp only [mkSimdConsts]
          cases hzp : zipZOpt (SymDag.fastFn2Eval f) (unpackSimdGo av ntid []) ys with
          | none => trivial
          | some zs =>
            obtain ⟨hl1, _, hall⟩ := zipZOpt_sound hzp
            obtain ⟨haLen, haGet⟩ := unpackHolds haH.2
            refine ⟨hl1.trans haLen, fun t ht z hz => ?_⟩
            obtain ⟨x, y, hx, hy, hfz⟩ := hall t z hz
            exact eval2Step (haGet t ht x hx) (hbH.2 t ht y hy) hfz
        · -- vec, scalar
          rw [hva] at haH; rw [hvb] at hbH
          cases hmp : mapZOpt _ _ with
          | none => trivial
          | some zs =>
            obtain ⟨hlen, hall⟩ := mapZOpt_sound hmp
            refine ⟨hlen.trans haH.1, fun t ht z hz => ?_⟩
            obtain ⟨x, hx, hfz⟩ := hall t z hz
            exact eval2Step (haH.2 t ht x hx) (hbH t ht) hfz
        · -- vec, simd32
          rename_i xs bv
          rw [hva] at haH; rw [hvb] at hbH
          dsimp only [mkSimdConsts]
          cases hzp : zipZOpt (SymDag.fastFn2Eval f) xs (unpackSimdGo bv ntid []) with
          | none => trivial
          | some zs =>
            obtain ⟨hl1, _, hall⟩ := zipZOpt_sound hzp
            obtain ⟨_, hbGet⟩ := unpackHolds hbH.2
            refine ⟨hl1.trans haH.1, fun t ht z hz => ?_⟩
            obtain ⟨x, y, hx, hy, hfz⟩ := hall t z hz
            exact eval2Step (haH.2 t ht x hx) (hbGet t ht y hy) hfz
        · -- vec, vec
          rw [hva] at haH; rw [hvb] at hbH
          cases hzp : zipZOpt _ _ _ with
          | none => trivial
          | some zs =>
            obtain ⟨hl1, _, hall⟩ := zipZOpt_sound hzp
            refine ⟨hl1.trans haH.1, fun t ht z hz => ?_⟩
            obtain ⟨x, y, hx, hy, hfz⟩ := hall t z hz
            exact eval2Step (haH.2 t ht x hx) (hbH.2 t ht y hy) hfz
      · trivial
    | app3 f a b c =>
      obtain ⟨haLt, hbLt, hcLt, hterm⟩ := hunf
      have haH := htr a (Nat.lt_trans haLt hi)
      have hbH := htr b (Nat.lt_trans hbLt hi)
      have hcH := htr c (Nat.lt_trans hcLt hi)
      have toL_sound : ∀ {v : AddrVecVal} {tm : SymTerm} {ls : List ℤ},
          v.Holds env M₀ ntid tm →
          (match v with | .scalar z => some (List.replicate (mkSimdConsts ntid).ntid z) | .simd32 u => some (unpackSimdGo u (mkSimdConsts ntid).ntid []) | .vec xs => some xs | _ => none) = some ls →
          ls.length = ntid ∧ ∀ t < ntid, ∀ x, ls[t]? = some x → evalInt (env t) M₀ tm = some x := by
        intro v tm ls hv hto
        cases v with
        | none | parity _ | simdHi _ _ => cases hto
        | scalar z =>
          injection hto with h'; subst h'
          refine ⟨by simp [mkSimdConsts], fun t ht x hx => ?_⟩
          simp [mkSimdConsts, List.getElem?_replicate, ht] at hx; subst hx; exact hv t ht
        | simd32 u =>
          injection hto with h'; subst h'
          exact unpackHolds hv.2
        | vec xs => injection hto with h'; subst h'; exact hv
      have toS_sound : ∀ {v : AddrVecVal} {tm : SymTerm} {sv : Nat},
          v.Holds env M₀ ntid tm →
          (match v with | .simd32 u => some u | .scalar (.ofNat xn) => if Nat.ble xn 4294967295 then some (Nat.mul (mkSimdConsts ntid).ones xn) else none | _ => none) = some sv →
          Simd32Clean ntid sv ∧ ∀ t < ntid, evalInt (env t) M₀ tm = some (simdLane sv t : ℤ) := by
        intro v tm sv hv hto
        cases v with
        | none | parity _ | simdHi _ _ | vec _ => cases hto
        | simd32 u => injection hto with h'; subst h'; exact hv
        | scalar z =>
          cases z with
          | negSucc _ => cases hto
          | ofNat xn =>
            dsimp only at hto; split_ifs at hto with hle
            injection hto with h'; subst h'
            have hxn : xn < 2 ^ 32 := by have := Nat.le_of_ble_eq_true hle; omega
            refine ⟨bcast32_clean ntid hxn, fun t ht => ?_⟩
            rw [bcast32_lane hxn ht]; exact hv t ht
      have eval3Gen : ∀ {g : Fn3} {t : Nat} {x y z w : ℤ},
          dag.termAt i = .app3 g (dag.termAt a) (dag.termAt b) (dag.termAt c) →
          isPureIntFn3 g = true →
          evalInt (env t) M₀ (dag.termAt a) = some x →
          evalInt (env t) M₀ (dag.termAt b) = some y →
          evalInt (env t) M₀ (dag.termAt c) = some z →
          SymDag.fastFn3Eval g x y z = some w →
          evalInt (env t) M₀ (dag.termAt i) = some w := by
        intro g t x y z w htm hgP hxa hyb hzc hfw
        rw [SymDag.fastFn3Eval_eq] at hfw
        rw [htm]; unfold evalInt at hxa hyb hzc ⊢
        cases h1 : SymTerm.evalVal (env t) M₀ (dag.termAt a) with
        | none => rw [h1] at hxa; cases hxa
        | some v1 =>
          cases v1 with
          | int x' =>
            rw [h1] at hxa; injection hxa with hx'; subst hx'
            cases h2 : SymTerm.evalVal (env t) M₀ (dag.termAt b) with
            | none => rw [h2] at hyb; cases hyb
            | some v2 =>
              cases v2 with
              | int y' =>
                rw [h2] at hyb; injection hyb with hy'; subst hy'
                cases h3 : SymTerm.evalVal (env t) M₀ (dag.termAt c) with
                | none => rw [h3] at hzc; cases hzc
                | some v3 =>
                  cases v3 with
                  | int z' =>
                    rw [h3] at hzc; injection hzc with hz'; subst hz'
                    have hfn := fn3_evalVal_pure_ld (𝕜 := 𝕜) hgP x' y' z'
                    cases g <;> first
                      | (simp [isPureIntFn3, Fn3.isData] at hgP; done)
                      | simp [SymTerm.evalVal, h1, h2, h3, hfn, hfw]
                  | _ => rw [h3] at hzc; cases hzc
              | _ => rw [h2] at hyb; cases hyb
          | _ => rw [h1] at hxa; cases hxa
      have nonSelp_sound : ∀ (g : Fn3),
          dag.termAt i = .app3 g (dag.termAt a) (dag.termAt b) (dag.termAt c) →
          AddrVecVal.Holds env M₀ ntid (dag.termAt i) (
          if isPureIntFn3 g && Nat.ble (a + 1) i && Nat.ble (b + 1) i && Nat.ble (c + 1) i then
            match avGet 12 tr a, avGet 12 tr b, avGet 12 tr c with
            | .scalar x, .scalar y, .scalar z =>
              match SymDag.fastFn3Eval g x y z with
              | some w => .scalar w
              | none => .none
            | va, vb, vc =>
              let toL : AddrVecVal → Option (List ℤ)
                | .scalar z => some (List.replicate (mkSimdConsts ntid).ntid z)
                | .simd32 u => some (unpackSimdGo u (mkSimdConsts ntid).ntid [])
                | .vec xs => some xs
                | _ => none
              match toL va, toL vb, toL vc with
              | some as, some bs, some cs =>
                match zip3ZOpt (SymDag.fastFn3Eval g) as bs cs with
                | some ws => .vec ws
                | none => .none
              | _, _, _ => .none
          else .none) := by
        intro g htm
        split_ifs with hc
        · have hgP := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1).1
          generalize avGet 12 tr a = va at haH ⊢
          generalize avGet 12 tr b = vb at hbH ⊢
          generalize avGet 12 tr c = vc at hcH ⊢
          split
          · rename_i x y z
            cases hfw : SymDag.fastFn3Eval g x y z with
            | none => trivial
            | some w => intro t ht; exact eval3Gen htm hgP (haH t ht) (hbH t ht) (hcH t ht) hfw
          · dsimp only
            split
            · rename_i as bs cs h1 h2 h3
              cases hzp : zip3ZOpt (SymDag.fastFn3Eval g) as bs cs with
              | none => trivial
              | some ws =>
                obtain ⟨hl1, _, _, hall⟩ := zip3ZOpt_sound hzp
                have haL := toL_sound haH h1
                have hbL := toL_sound hbH h2
                have hcL := toL_sound hcH h3
                refine ⟨hl1.trans haL.1, fun t ht w hw => ?_⟩
                obtain ⟨x, y, z, hx, hy, hz, hfw⟩ := hall t w hw
                exact eval3Gen htm hgP (haL.2 t ht x hx) (hbL.2 t ht y hy) (hcL.2 t ht z hz) hfw
            · trivial
        · trivial
      cases f with
      | selp =>
        have selpStep : ∀ {t : Nat} {p x : ℤ},
            evalInt (env t) M₀ (dag.termAt a) = some p →
            (p = 1 → evalInt (env t) M₀ (dag.termAt b) = some x) →
            (p ≠ 1 → evalInt (env t) M₀ (dag.termAt c) = some x) →
            evalInt (env t) M₀ (dag.termAt i) = some x := by
          intro t p x hpa hpb hpc
          rw [hterm]; unfold evalInt at hpa ⊢
          cases h1 : SymTerm.evalVal (env t) M₀ (dag.termAt a) with
          | none => rw [h1] at hpa; cases hpa
          | some v1 =>
            cases v1 with
            | int p' =>
              rw [h1] at hpa; injection hpa with hp'; subst hp'
              by_cases hp1 : p' = 1
              · have hzb := hpb hp1; unfold evalInt at hzb
                cases h2 : SymTerm.evalVal (env t) M₀ (dag.termAt b) with
                | none => rw [h2] at hzb; cases hzb
                | some v2 =>
                  cases v2 with
                  | int z' => rw [h2] at hzb; injection hzb with hz'; subst hz'; simp [SymTerm.evalVal, h1, h2, hp1]
                  | _ => rw [h2] at hzb; cases hzb
              · have hzc := hpc hp1; unfold evalInt at hzc
                cases h3 : SymTerm.evalVal (env t) M₀ (dag.termAt c) with
                | none => rw [h3] at hzc; cases hzc
                | some v3 =>
                  cases v3 with
                  | int z' => rw [h3] at hzc; injection hzc with hz'; subst hz'; simp [SymTerm.evalVal, h1, h3, hp1]
                  | _ => rw [h3] at hzc; cases hzc
            | _ => rw [h1] at hpa; cases hpa
        have selpVec_sound : ∀ {cs : List ℤ},
            (cs.length = ntid ∧ ∀ t < ntid, ∀ x, cs[t]? = some x → evalInt (env t) M₀ (dag.termAt a) = some x) →
            AddrVecVal.Holds env M₀ ntid (dag.termAt i) (
              match (match avGet 12 tr b with | .scalar z => some (List.replicate (mkSimdConsts ntid).ntid z) | .simd32 u => some (unpackSimdGo u (mkSimdConsts ntid).ntid []) | .vec xs => some xs | _ => none),
                    (match avGet 12 tr c with | .scalar z => some (List.replicate (mkSimdConsts ntid).ntid z) | .simd32 u => some (unpackSimdGo u (mkSimdConsts ntid).ntid []) | .vec xs => some xs | _ => none) with
              | some as, some bs =>
                match selpZList cs as bs with
                | some rs => .vec rs
                | none => .none
              | _, _ => .none) := by
          intro cs hcs
          cases hlb : (match avGet 12 tr b with | .scalar z => some (List.replicate (mkSimdConsts ntid).ntid z) | .simd32 u => some (unpackSimdGo u (mkSimdConsts ntid).ntid []) | .vec xs => some xs | _ => none) with
          | none => trivial
          | some bs =>
            cases hlc : (match avGet 12 tr c with | .scalar z => some (List.replicate (mkSimdConsts ntid).ntid z) | .simd32 u => some (unpackSimdGo u (mkSimdConsts ntid).ntid []) | .vec xs => some xs | _ => none) with
            | none => trivial
            | some cs2 =>
              dsimp only
              cases hsl : selpZList cs bs cs2 with
              | none => trivial
              | some rs =>
                obtain ⟨hl1, _, _, hall⟩ := selpZList_sound hsl
                obtain ⟨_, hbL⟩ := toL_sound hbH hlb
                obtain ⟨_, hcL⟩ := toL_sound hcH hlc
                refine ⟨hl1.trans hcs.1, fun t ht r hr => ?_⟩
                obtain ⟨cv, av, bv, hcg, hag, hbg, hrEq⟩ := hall t r hr
                exact selpStep (hcs.2 t ht cv hcg)
                  (fun h1 => by rw [if_pos h1] at hrEq; rw [hrEq]; exact hbL t ht av hag)
                  (fun hne => by rw [if_neg hne] at hrEq; rw [hrEq]; exact hcL t ht bv hbg)
        dsimp only
        split_ifs with hc
        · cases hva : avGet 12 tr a with
          | none | parity _ | simdHi _ _ => trivial
          | scalar p =>
            rw [hva] at haH; dsimp only
            split_ifs with hp1
            · have hp1' : p = 1 := beq_iff_eq.mp hp1
              subst hp1'
              cases hvb : avGet 12 tr b with
              | none => trivial
              | scalar zb =>
                rw [hvb] at hbH; intro t ht
                exact selpStep (haH t ht) (fun _ => hbH t ht) (fun h => absurd rfl h)
              | parity rb =>
                rw [hvb] at hbH; refine ⟨hbH.1, fun t ht => ?_⟩
                obtain ⟨k, hzb, hkm⟩ := hbH.2 t ht
                exact ⟨k, selpStep (haH t ht) (fun _ => hzb) (fun h => absurd rfl h), hkm⟩
              | simd32 vb =>
                rw [hvb] at hbH; refine ⟨hbH.1, fun t ht => ?_⟩
                exact selpStep (haH t ht) (fun _ => hbH.2 t ht) (fun h => absurd rfl h)
              | simdHi hib lob =>
                rw [hvb] at hbH; refine ⟨hbH.1, hbH.2.1, fun t ht => ?_⟩
                exact selpStep (haH t ht) (fun _ => hbH.2.2 t ht) (fun h => absurd rfl h)
              | vec zsb =>
                rw [hvb] at hbH; refine ⟨hbH.1, fun t ht z hz => ?_⟩
                exact selpStep (haH t ht) (fun _ => hbH.2 t ht z hz) (fun h => absurd rfl h)
            · have hpne : p ≠ 1 := fun h => hp1 (beq_iff_eq.mpr h)
              cases hvc : avGet 12 tr c with
              | none => trivial
              | scalar zc =>
                rw [hvc] at hcH; intro t ht
                exact selpStep (haH t ht) (fun h => absurd h hpne) (fun _ => hcH t ht)
              | parity rc =>
                rw [hvc] at hcH; refine ⟨hcH.1, fun t ht => ?_⟩
                obtain ⟨k, hzc, hkm⟩ := hcH.2 t ht
                exact ⟨k, selpStep (haH t ht) (fun h => absurd h hpne) (fun _ => hzc), hkm⟩
              | simd32 vc =>
                rw [hvc] at hcH; refine ⟨hcH.1, fun t ht => ?_⟩
                exact selpStep (haH t ht) (fun h => absurd h hpne) (fun _ => hcH.2 t ht)
              | simdHi hic loc =>
                rw [hvc] at hcH; refine ⟨hcH.1, hcH.2.1, fun t ht => ?_⟩
                exact selpStep (haH t ht) (fun h => absurd h hpne) (fun _ => hcH.2.2 t ht)
              | vec zsc =>
                rw [hvc] at hcH; refine ⟨hcH.1, fun t ht z hz => ?_⟩
                exact selpStep (haH t ht) (fun h => absurd h hpne) (fun _ => hcH.2 t ht z hz)
          | simd32 cv =>
            rw [hva] at haH; dsimp only
            split_ifs with hcb
            · cases hsb : (match avGet 12 tr b with | .simd32 u => some u | .scalar (.ofNat xn) => if Nat.ble xn 4294967295 then some (Nat.mul (mkSimdConsts ntid).ones xn) else none | _ => none) with
              | none => exact selpVec_sound (unpackHolds haH.2)
              | some bv =>
                cases hsc : (match avGet 12 tr c with | .simd32 u => some u | .scalar (.ofNat xn) => if Nat.ble xn 4294967295 then some (Nat.mul (mkSimdConsts ntid).ones xn) else none | _ => none) with
                | none => exact selpVec_sound (unpackHolds haH.2)
                | some cv2 =>
                  have hcB := simdIsBool_sound haH.1 hcb
                  obtain ⟨hbC, hbL⟩ := toS_sound hbH hsb
                  obtain ⟨hcC, hcL⟩ := toS_sound hcH hsc
                  refine ⟨simdSelp_clean hcB hbC hcC, fun t ht => ?_⟩
                  rw [simdSelp_lane hcB hbC hcC ht]
                  exact selpStep (haH.2 t ht)
                    (fun h1 => by have h1' : simdLane cv t = 1 := by omega
                                  rw [if_pos h1']; exact hbL t ht)
                    (fun hne => by have hne' : simdLane cv t ≠ 1 := by omega
                                   rw [if_neg hne']; exact hcL t ht)
            · exact selpVec_sound (unpackHolds haH.2)
          | vec cs =>
            rw [hva] at haH; dsimp only
            exact selpVec_sound haH
        · trivial
      | madLo ty =>
        rcases ty with ⟨bas, tw⟩
        cases tw with
        | w32 =>
          have hland32 : ∀ n : Nat, Nat.land n 4294967295 = n % 2 ^ 32 := by
            intro n; have h429 : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
            change (n &&& 4294967295) = n % 2 ^ 32; rw [h429]; exact Nat.and_two_pow_sub_one_eq_mod n 32
          have hmod32N : ∀ n : Nat, (n : ℤ) % 2 ^ 32 = ((n % 2 ^ 32 : Nat) : ℤ) := fun n => by
            exact_mod_cast (Int.natCast_emod n (2 ^ 32)).symm
          have hmadPure : isPureIntFn3 (.madLo { basic := bas, width := .w32 }) = true := rfl
          have hmadStep : ∀ {t : Nat} {x y z w : ℤ},
              evalInt (env t) M₀ (dag.termAt a) = some x →
              evalInt (env t) M₀ (dag.termAt b) = some y →
              evalInt (env t) M₀ (dag.termAt c) = some z →
              (Fn3.madLo { basic := bas, width := .w32 }).eval x y z = some w →
              evalInt (env t) M₀ (dag.termAt i) = some w := by
            intro t x y z w hxa hyb hzc hfw
            exact eval3Gen hterm hmadPure hxa hyb hzc (by rw [SymDag.fastFn3Eval_eq]; exact hfw)
          have hmod32L : ∀ (v t : Nat), (simdLane v t : ℤ) % 2 ^ 32 = (simdLane v t : ℤ) := fun v t =>
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast simdLane_lt v t)
          dsimp only; split_ifs with hc
          · generalize avGet 12 tr a = va at haH ⊢
            generalize avGet 12 tr b = vb at hbH ⊢
            generalize avGet 12 tr c = vc at hcH ⊢
            split
            · rename_i x y z
              cases hfw : SymDag.fastFn3Eval (.madLo { basic := bas, width := .w32 }) x y z with
              | none => trivial
              | some w => intro t ht; exact eval3Gen hterm hmadPure (haH t ht) (hbH t ht) (hcH t ht) hfw
            · rename_i xn yn cv
              have hpEq : Nat.land (Nat.mul (Nat.land xn 4294967295) (Nat.land yn 4294967295)) 4294967295 =
                  ((xn % 2 ^ 32) * (yn % 2 ^ 32)) % 2 ^ 32 := by rw [hland32, hland32, hland32]; rfl
              have hpLt : Nat.land (Nat.mul (Nat.land xn 4294967295) (Nat.land yn 4294967295)) 4294967295 < 2 ^ 32 := by
                rw [hpEq]; exact Nat.mod_lt _ (by decide)
              split_ifs with hp0
              · have hpZero : ((xn % 2 ^ 32) * (yn % 2 ^ 32)) % 2 ^ 32 = 0 := by rw [← hpEq]; exact Nat.beq_eq.mp hp0
                refine ⟨hcH.1, fun t ht => ?_⟩
                have hev := simdMadLo32_eval (bas := bas) (hmod32N xn) (hmod32N yn) (hmod32L cv t)
                rw [hpZero, Nat.zero_add, Nat.mod_eq_of_lt (simdLane_lt cv t)] at hev
                exact hmadStep (haH t ht) (hbH t ht) (hcH.2 t ht) hev
              · refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
                rw [simd_add_lane (bcast32_clean ntid hpLt) hcH.1 ht, bcast32_lane hpLt ht, hpEq]
                have hev := simdMadLo32_eval (bas := bas) (hmod32N xn) (hmod32N yn) (hmod32L cv t)
                exact hmadStep (haH t ht) (hbH t ht) (hcH.2 t ht) hev
            · rename_i av yn cv
              have hyLt : Nat.land yn 4294967295 < 2 ^ 32 := by rw [hland32]; exact Nat.mod_lt _ (by decide)
              refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
              rw [simd_add_lane (land_mask32_clean ntid _) hcH.1 ht, simd_mul_scalar_lane haH.1 hyLt ht, hland32]
              have hev := simdMadLo32_eval (bas := bas) (hmod32L av t) (hmod32N yn) (hmod32L cv t)
              exact hmadStep (haH.2 t ht) (hbH t ht) (hcH.2 t ht) hev
            · rename_i xn bv cv
              have hxLt : Nat.land xn 4294967295 < 2 ^ 32 := by rw [hland32]; exact Nat.mod_lt _ (by decide)
              refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
              rw [simd_add_lane (land_mask32_clean ntid _) hcH.1 ht, simd_mul_scalar_lane hbH.1 hxLt ht, hland32, Nat.mul_comm (simdLane bv t)]
              have hev := simdMadLo32_eval (bas := bas) (hmod32N xn) (hmod32L bv t) (hmod32L cv t)
              exact hmadStep (haH t ht) (hbH.2 t ht) (hcH.2 t ht) hev
            · rename_i av yn zn
              have hyLt : Nat.land yn 4294967295 < 2 ^ 32 := by rw [hland32]; exact Nat.mod_lt _ (by decide)
              have hzLt : Nat.land zn 4294967295 < 2 ^ 32 := by rw [hland32]; exact Nat.mod_lt _ (by decide)
              refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
              rw [simd_add_lane (land_mask32_clean ntid _) (bcast32_clean ntid hzLt) ht,
                  simd_mul_scalar_lane haH.1 hyLt ht, bcast32_lane hzLt ht, hland32, hland32]
              have hev := simdMadLo32_eval (bas := bas) (hmod32L av t) (hmod32N yn) (hmod32N zn)
              exact hmadStep (haH.2 t ht) (hbH t ht) (hcH t ht) hev
            · rename_i xn bv zn
              have hxLt : Nat.land xn 4294967295 < 2 ^ 32 := by rw [hland32]; exact Nat.mod_lt _ (by decide)
              have hzLt : Nat.land zn 4294967295 < 2 ^ 32 := by rw [hland32]; exact Nat.mod_lt _ (by decide)
              refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
              rw [simd_add_lane (land_mask32_clean ntid _) (bcast32_clean ntid hzLt) ht,
                  simd_mul_scalar_lane hbH.1 hxLt ht, bcast32_lane hzLt ht, hland32, hland32, Nat.mul_comm (simdLane bv t)]
              have hev := simdMadLo32_eval (bas := bas) (hmod32N xn) (hmod32L bv t) (hmod32N zn)
              exact hmadStep (haH t ht) (hbH.2 t ht) (hcH t ht) hev
            · split
              · rename_i as bs cs h1 h2 h3
                cases hzp : zip3ZOpt (SymDag.fastFn3Eval (.madLo { basic := bas, width := .w32 })) as bs cs with
                | none => trivial
                | some ws =>
                  obtain ⟨hl1, _, _, hall⟩ := zip3ZOpt_sound hzp
                  have haL := toL_sound haH h1
                  have hbL := toL_sound hbH h2
                  have hcL := toL_sound hcH h3
                  refine ⟨hl1.trans haL.1, fun t ht w hw => ?_⟩
                  obtain ⟨x, y, z, hx, hy, hz, hfw⟩ := hall t w hw
                  exact eval3Gen hterm hmadPure (haL.2 t ht x hx) (hbL.2 t ht y hy) (hcL.2 t ht z hz) hfw
              · trivial
          · trivial
        | _ => exact nonSelp_sound _ hterm
      | _ =>
        exact nonSelp_sound _ hterm

private theorem evalAddrDagSplit_sound {env : Nat → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {dag : SymDag} {tmapVals overrides : List (Nat × ℤ)} {ntid : Nat}
    (hwf : dag.wf = true) (hsz : dag.size ≤ 4096) (hnt : ntid < 2 ^ 32)
    (htid : ∀ t < ntid, env t .tid = some (.int (t : ℤ)))
    (htmaps : ∀ q ∈ tmapVals, ∀ t < ntid, env t (.tmapBytes q.1) = some (.int q.2))
    (hov : ∀ p ∈ overrides, ∀ t < ntid, evalInt (env t) M₀ (dag.termAt p.1) = some p.2) :
    ∀ (ns : List (Nat × SymDagNode)) (btI btP : SymDag.BoolTreeV) (tr : AVTree)
      (iAcc pAcc : List (Nat × SymDagNode)),
      (∀ p ∈ ns, p.1 < dag.size ∧ dag[p.1]? = some p.2) →
      (∀ p ∈ iAcc, p.1 < dag.size ∧ dag[p.1]? = some p.2 ∧ ((overrides.lookup p.1).isSome = false → p.2 ≠ .var .accessPart)) →
      (∀ p ∈ pAcc, p.1 < dag.size ∧ dag[p.1]? = some p.2) →
      AVTreeSound env M₀ ntid dag tr →
      let res := evalAddrDagSplit (mkSimdConsts ntid) tmapVals overrides ns btI btP tr iAcc pAcc
      AVTreeSound env M₀ ntid dag res.1 ∧
      (∀ p ∈ res.2.1, p.1 < dag.size ∧ dag[p.1]? = some p.2 ∧ ((overrides.lookup p.1).isSome = false → p.2 ≠ .var .accessPart)) ∧
      (∀ p ∈ res.2.2, p.1 < dag.size ∧ dag[p.1]? = some p.2) := by
  have hpow12 : (2 ^ 12 : Nat) = 4096 := by decide
  intro ns
  induction ns with
  | nil =>
    intro btI btP tr iAcc pAcc _ hiAcc hpAcc htr
    exact ⟨htr, fun p hp => hiAcc p (List.mem_reverse.mp hp), fun p hp => hpAcc p (List.mem_reverse.mp hp)⟩
  | cons p0 rest ih =>
    rcases p0 with ⟨i, nd⟩
    intro btI btP tr iAcc pAcc hns hiAcc hpAcc htr
    obtain ⟨hi, hget⟩ := hns (i, nd) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < dag.size ∧ dag[p.1]? = some p.2 :=
      fun p hp => hns p (List.mem_cons_of_mem _ hp)
    unfold evalAddrDagSplit
    by_cases hp : isPartDep overrides btP i nd = true
    · rw [if_pos hp]
      exact ih btI _ tr iAcc ((i, nd) :: pAcc) hrest hiAcc (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'; exact ⟨hi, hget⟩; exact hpAcc q hq') htr
    · rw [if_neg hp]
      have hneAP : (overrides.lookup i).isSome = false → nd ≠ .var .accessPart := fun hno hEq => by
        subst hEq; simp [isPartDep, hno] at hp
      by_cases hiDep : isIterDep overrides btI i nd = true
      · rw [if_pos hiDep]
        exact ih _ btP tr ((i, nd) :: iAcc) pAcc hrest (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq'; exact ⟨hi, hget, hneAP⟩; exact hiAcc q hq') hpAcc htr
      · rw [if_neg hiDep]
        have htr' : AVTreeSound env M₀ ntid dag (avSet 12 tr i (evalAVNode (mkSimdConsts ntid) tmapVals overrides
            0 none tr i nd)) := by
          intro j hj
          rw [avGet_avSet 12 tr i _ j (by rw [hpow12]; omega) (by rw [hpow12]; omega)]
          by_cases hji : j = i
          · subst hji
            by_cases hlu : (overrides.lookup j).isSome = true
            · obtain ⟨z, hz⟩ : ∃ z, overrides.lookup j = some z := Option.isSome_iff_exists.mp hlu
              rw [if_pos rfl]; unfold evalAVNode; rw [hz]; dsimp only [AddrVecVal.Holds]
              intro t ht; exact hov (j, z) (mem_of_lookup_eq_some_ld hz) t ht
            · have hno : (overrides.lookup j).isSome = false := Bool.eq_false_iff.mpr hlu
              rw [if_pos rfl]
              exact evalAVNode_sound (env := env) (part := 0) (par? := none) hwf hnt hi hget htr htid
                (fun hEq => absurd hEq (hneAP hno)) (fun _ _ h => by cases h) htmaps hov
          · rw [if_neg hji]; exact htr j hj
        exact ih btI btP _ iAcc pAcc hrest hiAcc hpAcc htr'

private theorem evalAddrDagDyn_sound {env : Nat → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {dag : SymDag} {tmapVals overrides : List (Nat × ℤ)} {ntid part : Nat} {par? : Option Nat}
    (hwf : dag.wf = true) (hsz : dag.size ≤ 4096) (hnt : ntid < 2 ^ 32)
    (htid : ∀ t < ntid, env t .tid = some (.int (t : ℤ)))
    (hiter : ∀ r, par? = some r → ∀ t < ntid, ∃ k : Nat, env t (.iter 0) = some (.int (k : ℤ)) ∧ k % 2 = r)
    (htmaps : ∀ q ∈ tmapVals, ∀ t < ntid, env t (.tmapBytes q.1) = some (.int q.2))
    (hov : ∀ p ∈ overrides, ∀ t < ntid, evalInt (env t) M₀ (dag.termAt p.1) = some p.2) :
    ∀ (ns : List (Nat × SymDagNode)) (tr : AVTree),
      (∀ p ∈ ns, p.1 < dag.size ∧ dag[p.1]? = some p.2 ∧
        ((overrides.lookup p.1).isSome = false → p.2 = .var .accessPart → ∀ t < ntid, env t .accessPart = some (.int (part : ℤ)))) →
      AVTreeSound env M₀ ntid dag tr →
      AVTreeSound env M₀ ntid dag
        (evalAddrDagDyn (mkSimdConsts ntid) tmapVals overrides part par? ns tr) := by
  have hpow12 : (2 ^ 12 : Nat) = 4096 := by decide
  intro ns
  induction ns with
  | nil => intro tr _ htr; exact htr
  | cons p0 rest ih =>
    rcases p0 with ⟨i, nd⟩
    intro tr hns htr
    obtain ⟨hi, hget, hpartI⟩ := hns (i, nd) List.mem_cons_self
    unfold evalAddrDagDyn
    apply ih _ (fun p hp => hns p (List.mem_cons_of_mem _ hp))
    intro j hj
    rw [avGet_avSet 12 tr i _ j (by rw [hpow12]; omega) (by rw [hpow12]; omega)]
    by_cases hji : j = i
    · subst hji; rw [if_pos rfl]
      by_cases hlu : (overrides.lookup j).isSome = true
      · obtain ⟨z, hz⟩ : ∃ z, overrides.lookup j = some z := Option.isSome_iff_exists.mp hlu
        unfold evalAVNode; rw [hz]; dsimp only [AddrVecVal.Holds]
        intro t ht; exact hov (j, z) (mem_of_lookup_eq_some_ld hz) t ht
      · have hno : (overrides.lookup j).isSome = false := Bool.eq_false_iff.mpr hlu
        exact evalAVNode_sound hwf hnt hi hget htr htid (hpartI hno) (fun _ => hiter) htmaps hov
    · rw [if_neg hji]; exact htr j hj

private theorem zipIdxDag_mem {dag : SymDag} :
    ∀ (ns : List SymDagNode) (base : Nat),
      (∀ j < ns.length, base + j < dag.size ∧ dag[base + j]? = ns[j]?) →
      ∀ p ∈ SymDag.zipIdxDag ns base, p.1 < dag.size ∧ dag[p.1]? = some p.2 := by
  intro ns
  induction ns with
  | nil => intro _ _ p hp; cases hp
  | cons nd rest ih =>
    intro base hall p hp
    unfold SymDag.zipIdxDag at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · have h0 := hall 0 (by simp); simpa using h0
    · refine ih (base + 1) (fun j hj => ?_) p hp'
      have h1 := hall (j + 1) (by simp; omega)
      have hadd : base + 1 + j = base + (j + 1) := by omega
      rw [hadd]; exact h1

private theorem buildProfileFromAVTrees_sound {env : Nat → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {dag : SymDag} {ntid : Nat} {baseTr : AVTree} {trsNone trs0 trs1 : List AVTree}
    {sp : AddrSpec} {prof : AddrProfile} {t p : Nat} {addr : ℤ}
    (hspLt : sp.root < dag.size)
    (hbuild : buildProfileFromAVTrees baseTr trsNone trs0 trs1 sp = some prof)
    (htLt : t < ntid) (htMem : t ∈ sp.tids) (hpLt : p < sp.parts)
    (hBaseS : AVTreeSound env M₀ ntid dag baseTr)
    (hTrsS : ∀ tr,
      (match sp.par? with | none => trsNone | some 0 => trs0 | some 1 => trs1 | some _ => [])[p]? = some tr →
      AVTreeSound env M₀ ntid dag tr)
    (hev : evalInt (env t) M₀ (dag.termAt sp.root) = some addr) :
    prof.Contains t p addr := by
  unfold buildProfileFromAVTrees at hbuild
  dsimp only at hbuild
  set trsFor := match sp.par? with | none => trsNone | some 0 => trs0 | some 1 => trs1 | some _ => []
  have h1Prof : ∀ (tr : AVTree), AVTreeSound env M₀ ntid dag tr →
      (match avGet 12 tr sp.root with
       | .scalar z => some (AddrProfile.constAddr z)
       | .simd32 v => some (AddrProfile.simdParts [v] sp.tids true)
       | .vec zs => (extractTidsZ zs 0 sp.tids).map .byTid
       | _ => none) = some prof → prof.Contains t p addr := by
    intro tr htr hm
    have hH := htr sp.root hspLt
    cases hv : avGet 12 tr sp.root with
    | none | parity _ | simdHi _ _ => rw [hv] at hm; cases hm
    | scalar z =>
      rw [hv] at hm hH; injection hm with h'; subst h'
      have hz := hH t htLt; rw [hev, Option.some.injEq] at hz; exact hz
    | simd32 v =>
      rw [hv] at hm hH; injection hm with h'; subst h'
      have hz := hH.2 t htLt; rw [hev, Option.some.injEq] at hz
      exact ⟨v, rfl, htMem, hz⟩
    | vec zs =>
      rw [hv] at hm hH; dsimp only at hm
      cases hex : extractTidsZ zs 0 sp.tids with
      | none => rw [hex] at hm; cases hm
      | some pairs =>
        rw [hex] at hm; injection hm with h'; subst h'
        obtain ⟨_, z, hget, hmem⟩ := extractTidsZ_sound hex t htMem
        have hz := hH.2 t htLt z (by simpa using hget)
        rw [hev, Option.some.injEq] at hz; subst hz; exact hmem
  by_cases hc1 : (sp.parts == 1 && sp.par?.isNone) = true
  · rw [if_pos hc1] at hbuild
    have hp0 : p = 0 := by have := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc1).1; omega
    subst hp0
    cases hv : avGet 12 baseTr sp.root with
    | scalar z =>
      rw [hv] at hbuild; exact h1Prof baseTr hBaseS (by rw [hv]; exact hbuild)
    | simd32 v =>
      rw [hv] at hbuild; exact h1Prof baseTr hBaseS (by rw [hv]; exact hbuild)
    | vec zs =>
      rw [hv] at hbuild; exact h1Prof baseTr hBaseS (by rw [hv]; exact hbuild)
    | none | parity _ | simdHi _ _ =>
      rw [hv] at hbuild
      cases htr0 : trsFor[0]? with
      | none => rw [htr0] at hbuild; cases hbuild
      | some tr => rw [htr0] at hbuild; exact h1Prof tr (hTrsS tr htr0) hbuild
  · rw [if_neg hc1] at hbuild
    by_cases hc2 : (sp.parts == 1) = true
    · rw [if_pos hc2] at hbuild
      have hp0 : p = 0 := by have := beq_iff_eq.mp hc2; omega
      subst hp0
      cases htr0 : trsFor[0]? with
      | none => rw [htr0] at hbuild; cases hbuild
      | some tr => rw [htr0] at hbuild; exact h1Prof tr (hTrsS tr htr0) hbuild
    · rw [if_neg hc2] at hbuild
      by_cases hlen : sp.parts ≤ trsFor.length
      · rw [if_pos hlen] at hbuild
        cases hgs : buildProfileFromAVTrees.goSimd sp 0 trsFor with
        | some vs =>
          rw [hgs] at hbuild; injection hbuild with h'; subst h'
          have hgsS : ∀ (q : Nat) (trs : List AVTree) (vs : List Nat),
              buildProfileFromAVTrees.goSimd sp q trs = some vs →
              q ≤ p → p < q + trs.length →
              ∀ tr, trs[p - q]? = some tr → AVTreeSound env M₀ ntid dag tr →
              ∃ v, vs[p - q]? = some v ∧ addr = (simdLane v t : ℤ) := by
            intro q trs
            induction trs generalizing q with
            | nil => intro _ _ _ hlt; simp at hlt; omega
            | cons tr rest ih =>
              intro vs hres hqp hlt tr' htr' htr'S
              unfold buildProfileFromAVTrees.goSimd at hres
              have hqLt : q < sp.parts := by omega
              rw [if_pos hqLt] at hres
              by_cases hEq : q = p
              · subst hEq
                simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at htr'
                subst htr'
                have hH := htr'S sp.root hspLt
                cases hv : avGet 12 tr sp.root with
                | simd32 v =>
                  rw [hv] at hres hH
                  cases hr : buildProfileFromAVTrees.goSimd sp (q + 1) rest with
                  | none => rw [hr] at hres; cases hres
                  | some vs' =>
                    rw [hr] at hres; injection hres with h'; subst h'
                    have hz := hH.2 t htLt; rw [hev, Option.some.injEq] at hz
                    exact ⟨v, by simp, hz⟩
                | _ => rw [hv] at hres; cases hres
              · have hgt : q < p := by omega
                have hsub : p - q = (p - (q + 1)) + 1 := by omega
                rw [hsub] at htr'
                cases hv : avGet 12 tr sp.root with
                | simd32 v =>
                  rw [hv] at hres
                  cases hr : buildProfileFromAVTrees.goSimd sp (q + 1) rest with
                  | none => rw [hr] at hres; cases hres
                  | some vs' =>
                    rw [hr] at hres; injection hres with h'; subst h'
                    obtain ⟨v', hv', haddr⟩ := ih (q + 1) vs' hr (by omega) (by simp at hlt; omega) tr' (by simpa using htr') htr'S
                    exact ⟨v', by rw [hsub]; exact hv', haddr⟩
                | _ => rw [hv] at hres; cases hres
          have htrEx : ∃ tr, trsFor[p]? = some tr := ⟨trsFor[p]'(by omega), List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨tr, htrGet⟩ := htrEx
          obtain ⟨v, hvGet, haddr⟩ := hgsS 0 trsFor vs hgs (Nat.zero_le p) (by omega) tr (by simpa using htrGet) (hTrsS tr htrGet)
          exact ⟨v, by simpa using hvGet, htMem, haddr⟩
        | none =>
          rw [hgs] at hbuild
          cases hgo : buildProfileFromAVTrees.goP sp 0 trsFor with
        | none => rw [hgo] at hbuild; cases hbuild
        | some triples =>
          rw [hgo] at hbuild; injection hbuild with h'; subst h'
          have hgoS : ∀ (q : Nat) (trs : List AVTree) (res : List (Nat × Nat × ℤ)),
              buildProfileFromAVTrees.goP sp q trs = some res →
              q ≤ p → p < q + trs.length →
              ∀ tr, trs[p - q]? = some tr → AVTreeSound env M₀ ntid dag tr →
              (t, p, addr) ∈ res := by
            intro q trs
            induction trs generalizing q with
            | nil => intro _ _ _ hlt; simp at hlt; omega
            | cons tr rest ih =>
              intro res hres hqp hlt tr' htr' htr'S
              unfold buildProfileFromAVTrees.goP at hres
              have hqLt : q < sp.parts := by omega
              rw [if_pos hqLt] at hres
              by_cases hEq : q = p
              · subst hEq
                simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at htr'
                subst htr'
                have hH := htr'S sp.root hspLt
                cases hv : avGet 12 tr sp.root with
                | none | parity _ | simdHi _ _ => rw [hv] at hres; cases hres
                | scalar z =>
                  rw [hv] at hres hH
                  cases hr : buildProfileFromAVTrees.goP sp (q + 1) rest with
                  | none => rw [hr] at hres; cases hres
                  | some rs =>
                    rw [hr] at hres; injection hres with h'; subst h'
                    have hz := hH t htLt; rw [hev, Option.some.injEq] at hz; subst hz
                    exact List.mem_append_left _ (List.mem_map.mpr ⟨t, htMem, rfl⟩)
                | simd32 v =>
                  rw [hv] at hres hH
                  cases hr : buildProfileFromAVTrees.goP sp (q + 1) rest with
                  | none => rw [hr] at hres; cases hres
                  | some rs =>
                    rw [hr] at hres; injection hres with h'; subst h'
                    have hz := hH.2 t htLt; rw [hev, Option.some.injEq] at hz; subst hz
                    exact List.mem_append_left _ (extractTidPartSimd_mem q v htMem)
                | vec zs =>
                  rw [hv] at hres hH
                  cases hr : buildProfileFromAVTrees.goP sp (q + 1) rest with
                  | none => rw [hr] at hres; cases hres
                  | some rs =>
                    rw [hr] at hres; dsimp only at hres
                    cases hex : extractTidPartZ q zs 0 sp.tids with
                    | none => rw [hex] at hres; cases hres
                    | some ps =>
                      rw [hex] at hres; injection hres with h'; subst h'
                      obtain ⟨_, z, hget, hmem⟩ := extractTidPartZ_sound hex t htMem
                      have hz := hH.2 t htLt z (by simpa using hget)
                      rw [hev, Option.some.injEq] at hz; subst hz
                      exact List.mem_append_left _ hmem
              · have hgt : q < p := by omega
                have hsub : p - q = (p - (q + 1)) + 1 := by omega
                rw [hsub] at htr'
                cases hv : avGet 12 tr sp.root with
                | none | parity _ | simdHi _ _ => rw [hv] at hres; cases hres
                | scalar z =>
                  rw [hv] at hres
                  cases hr : buildProfileFromAVTrees.goP sp (q + 1) rest with
                  | none => rw [hr] at hres; cases hres
                  | some rs =>
                    rw [hr] at hres; injection hres with h'; subst h'
                    exact List.mem_append_right _ (ih (q + 1) rs hr (by omega) (by simp at hlt; omega) tr' (by simpa using htr') htr'S)
                | simd32 v =>
                  rw [hv] at hres
                  cases hr : buildProfileFromAVTrees.goP sp (q + 1) rest with
                  | none => rw [hr] at hres; cases hres
                  | some rs =>
                    rw [hr] at hres; injection hres with h'; subst h'
                    exact List.mem_append_right _ (ih (q + 1) rs hr (by omega) (by simp at hlt; omega) tr' (by simpa using htr') htr'S)
                | vec zs =>
                  rw [hv] at hres
                  cases hr : buildProfileFromAVTrees.goP sp (q + 1) rest with
                  | none => rw [hr] at hres; cases hres
                  | some rs =>
                    rw [hr] at hres; dsimp only at hres
                    cases hex : extractTidPartZ q zs 0 sp.tids with
                    | none => rw [hex] at hres; cases hres
                    | some ps =>
                      rw [hex] at hres; injection hres with h'; subst h'
                      exact List.mem_append_right _ (ih (q + 1) rs hr (by omega) (by simp at hlt; omega) tr' (by simpa using htr') htr'S)
          have htrEx : ∃ tr, trsFor[p]? = some tr := ⟨trsFor[p]'(by omega), List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨tr, htrGet⟩ := htrEx
          exact hgoS 0 trsFor triples hgo (Nat.zero_le p) (by omega) tr (by simpa using htrGet) (hTrsS tr htrGet)
      · rw [if_neg hlen] at hbuild; cases hbuild

private theorem buildStaticAddrsDag_sound {env : Nat → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {dag : SymDag} {tmapVals : List (Nat × ℤ)} {ntid : Nat}
    {specs : Array AddrSpec} {entries : Array AddrEntry} {ae : AddrEntry} {t p : Nat} {addr : ℤ}
    (hb : buildStaticAddrsDag dag tmapVals ntid specs = some entries)
    (hmem : ae ∈ entries.toList)
    (htLt : t < ntid) (htMem : t ∈ ae.tids) (hpLt : p < ae.parts)
    (htid : ∀ t' < ntid, env t' .tid = some (.int (t' : ℤ)))
    (hpart : ∀ t' < ntid, env t' .accessPart = some (.int (p : ℤ)))
    (hiter : ∀ r, ae.par? = some r → ∀ t' < ntid, ∃ k : Nat, env t' (.iter 0) = some (.int (k : ℤ)) ∧ k % 2 = r)
    (htmaps : ∀ q ∈ tmapVals, ∀ t' < ntid, env t' (.tmapBytes q.1) = some (.int q.2))
    (hev : evalInt (env t) M₀ ae.addr = some addr) :
    ae.prof.Contains t p addr := by
  unfold buildStaticAddrsDag at hb
  by_cases hwfBad : (!(dag.wf && decide (dag.size ≤ 4096) && decide (ntid < 2 ^ 32))) = true
  · rw [if_pos hwfBad] at hb; cases hb
  rw [if_neg hwfBad] at hb
  have hwfAnd : dag.wf = true ∧ dag.size ≤ 4096 ∧ ntid < 2 ^ 32 := by
    cases h1 : dag.wf <;> cases h2 : decide (dag.size ≤ 4096) <;> cases h3 : decide (ntid < 2 ^ 32) <;> simp_all
  obtain ⟨hwf, hsz, hnt⟩ := hwfAnd
  rw [SymDag.forceTermMapK_eq, mkSimdConstsK_eq, evalAddrDagSplitK_eq] at hb
  dsimp only at hb
  rw [evalDynPartsK_eq] at hb
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at hb
  set sc := mkSimdConsts ntid
  set splitRes := evalAddrDagSplit sc tmapVals [] (SymDag.zipIdxDag dag.toList 0) .empty .empty .empty [] []
  have hzip : ∀ q ∈ SymDag.zipIdxDag dag.toList 0, q.1 < dag.size ∧ dag[q.1]? = some q.2 :=
    zipIdxDag_mem dag.toList 0 (fun j hj => ⟨by simpa using hj, by simp [Array.getElem?_toList]⟩)
  have hBaseS_all :=
    evalAddrDagSplit_sound (M₀ := M₀) (overrides := []) hwf hsz hnt htid htmaps (fun _ h => by cases h)
      (SymDag.zipIdxDag dag.toList 0) .empty .empty .empty [] [] hzip (fun _ h => by cases h) (fun _ h => by cases h)
      (fun i _ => by rw [avGet_empty]; trivial)
  set mNone := if anyDynNone specs splitRes.1 then maxPartsFor none specs else 0
  set m0 := maxPartsFor (some 0) specs
  set m1 := maxPartsFor (some 1) specs
  have hK0 : ∀ (k : List AVTree → Option (Array AddrEntry)),
      (if m0 == 0 then fun k => k []
       else fun k => evalAddrDagDynK sc tmapVals [] 0 (some 0) splitRes.2.1 splitRes.1 fun iterTr0 =>
         evalDynPartsK sc tmapVals [] (some 0) splitRes.2.2 iterTr0 0 m0 [] k) k =
      k (if m0 == 0 then [] else (List.range m0).map fun d =>
        evalAddrDagDyn sc tmapVals [] d (some 0) splitRes.2.2 (evalAddrDagDyn sc tmapVals [] 0 (some 0) splitRes.2.1 splitRes.1)) := by
    intro k; by_cases hm : (m0 == 0) = true <;> simp [hm, evalAddrDagDynK_eq, evalDynPartsK_eq]
  have hK1 : ∀ (k : List AVTree → Option (Array AddrEntry)),
      (if m1 == 0 then fun k => k []
       else fun k => evalAddrDagDynK sc tmapVals [] 0 (some 1) splitRes.2.1 splitRes.1 fun iterTr1 =>
         evalDynPartsK sc tmapVals [] (some 1) splitRes.2.2 iterTr1 0 m1 [] k) k =
      k (if m1 == 0 then [] else (List.range m1).map fun d =>
        evalAddrDagDyn sc tmapVals [] d (some 1) splitRes.2.2 (evalAddrDagDyn sc tmapVals [] 0 (some 1) splitRes.2.1 splitRes.1)) := by
    intro k; by_cases hm : (m1 == 0) = true <;> simp [hm, evalAddrDagDynK_eq, evalDynPartsK_eq]
  change (if m0 == 0 then fun k => k []
          else fun k => evalAddrDagDynK sc tmapVals [] 0 (some 0) splitRes.2.1 splitRes.1 fun iterTr0 =>
            evalDynPartsK sc tmapVals [] (some 0) splitRes.2.2 iterTr0 0 m0 [] k) _ = some entries at hb
  rw [hK0] at hb
  change (if m1 == 0 then fun k => k []
          else fun k => evalAddrDagDynK sc tmapVals [] 0 (some 1) splitRes.2.1 splitRes.1 fun iterTr1 =>
            evalDynPartsK sc tmapVals [] (some 1) splitRes.2.2 iterTr1 0 m1 [] k) _ = some entries at hb
  rw [hK1] at hb
  unfold mapMArray at hb
  set trsNone := (List.range mNone).map fun d => evalAddrDagDyn sc tmapVals [] d none splitRes.2.2 splitRes.1
  set trs0 := if m0 == 0 then [] else (List.range m0).map fun d =>
    evalAddrDagDyn sc tmapVals [] d (some 0) splitRes.2.2 (evalAddrDagDyn sc tmapVals [] 0 (some 0) splitRes.2.1 splitRes.1)
  set trs1 := if m1 == 0 then [] else (List.range m1).map fun d =>
    evalAddrDagDyn sc tmapVals [] d (some 1) splitRes.2.2 (evalAddrDagDyn sc tmapVals [] 0 (some 1) splitRes.2.1 splitRes.1)
  cases hm : specs.toList.mapM (fun sp : AddrSpec =>
      if sp.root < dag.size then
        (buildProfileFromAVTrees splitRes.1 trsNone trs0 trs1 sp).map fun prof =>
          ({ addr := SymDag.termMapGet dag.size dag.buildTermMap sp.root
             tids := sp.tids, parts := sp.parts, par? := sp.par?, prof } : AddrEntry)
      else none) with
  | none => rw [hm] at hb; cases hb
  | some ys =>
    rw [hm] at hb; simp only [Option.map_some, Option.some.injEq] at hb; subst hb
    obtain ⟨sp, _, hsp⟩ := mem_mapM_list_ld hm (by simpa using hmem)
    split_ifs at hsp with hspLt
    cases hbp : buildProfileFromAVTrees splitRes.1 trsNone trs0 trs1 sp with
    | none => rw [hbp] at hsp; cases hsp
    | some prof =>
      rw [hbp] at hsp; simp only [Option.map_some, Option.some.injEq] at hsp; subst hsp
      have htermEq : SymDag.termMapGet dag.size dag.buildTermMap sp.root = dag.termAt sp.root :=
        SymDag.termMapGet_eq_termAt dag sp.root
      rw [htermEq] at hev
      refine buildProfileFromAVTrees_sound hspLt hbp htLt htMem hpLt hBaseS_all.1 ?_ hev
      intro tr htr
      cases hpar : sp.par? with
      | none =>
        rw [hpar] at htr
        simp only [trsNone, List.getElem?_map, Option.map_eq_some_iff] at htr
        obtain ⟨d, hd, htrEq⟩ := htr
        have hdp : d = p := by
          have := (List.getElem?_eq_some_iff.mp hd).2; simp at this; exact this.symm
        subst hdp; subst htrEq
        exact evalAddrDagDyn_sound (par? := none) hwf hsz hnt htid
          (fun _ h => by cases h) htmaps (fun _ h => by cases h) splitRes.2.2 splitRes.1
          (fun q hq => let ⟨h1, h2⟩ := hBaseS_all.2.2 q hq; ⟨h1, h2, fun _ _ => hpart⟩) hBaseS_all.1
      | some r =>
        cases r with
        | zero =>
          rw [hpar] at htr
          dsimp only [trs0] at htr
          split_ifs at htr
          · simp at htr
          · simp only [List.getElem?_map, Option.map_eq_some_iff] at htr
            obtain ⟨d, hd, htrEq⟩ := htr
            have hdp : d = p := by
              have := (List.getElem?_eq_some_iff.mp hd).2; simp at this; exact this.symm
            subst hdp; subst htrEq
            have hIterS := evalAddrDagDyn_sound (par? := some 0) (part := 0) hwf hsz hnt htid
              (fun r' hr' => by injection hr' with h0; subst h0; exact hiter 0 hpar)
              htmaps (fun _ h => by cases h) splitRes.2.1 splitRes.1
              (fun q hq => let ⟨h1, h2, h3⟩ := hBaseS_all.2.1 q hq; ⟨h1, h2, fun hno hEq => absurd hEq (h3 hno)⟩)
              hBaseS_all.1
            exact evalAddrDagDyn_sound (par? := some 0) hwf hsz hnt htid
              (fun r' hr' => by injection hr' with h0; subst h0; exact hiter 0 hpar)
              htmaps (fun _ h => by cases h) splitRes.2.2 _
              (fun q hq => let ⟨h1, h2⟩ := hBaseS_all.2.2 q hq; ⟨h1, h2, fun _ _ => hpart⟩) hIterS
        | succ r' =>
          cases r' with
          | zero =>
            rw [hpar] at htr
            dsimp only [trs1] at htr
            split_ifs at htr
            · simp at htr
            · simp only [List.getElem?_map, Option.map_eq_some_iff] at htr
              obtain ⟨d, hd, htrEq⟩ := htr
              have hdp : d = p := by
                have := (List.getElem?_eq_some_iff.mp hd).2; simp at this; exact this.symm
              subst hdp; subst htrEq
              have hIterS := evalAddrDagDyn_sound (par? := some 1) (part := 0) hwf hsz hnt htid
                (fun r'' hr'' => by injection hr'' with h1; subst h1; exact hiter 1 hpar)
                htmaps (fun _ h => by cases h) splitRes.2.1 splitRes.1
                (fun q hq => let ⟨h1, h2, h3⟩ := hBaseS_all.2.1 q hq; ⟨h1, h2, fun hno hEq => absurd hEq (h3 hno)⟩)
                hBaseS_all.1
              exact evalAddrDagDyn_sound (par? := some 1) hwf hsz hnt htid
                (fun r'' hr'' => by injection hr'' with h1; subst h1; exact hiter 1 hpar)
                htmaps (fun _ h => by cases h) splitRes.2.2 _
                (fun q hq => let ⟨h1, h2⟩ := hBaseS_all.2.2 q hq; ⟨h1, h2, fun _ _ => hpart⟩) hIterS
          | succ _ => rw [hpar] at htr; simp at htr

private theorem buildCaseGuardsAndAddrsDag_sound {env : Nat → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {dag : SymDag} {constAtoms : List (SymTerm × ℤ)} {overrides tmapVals : List (Nat × ℤ)} {ntid : Nat}
    {guardSpecs : Array GuardSpec} {caseSpecs : Array AddrSpec}
    {guardTbl : Array GuardEntry} {caseAddrs : Array AddrEntry}
    (hb : buildCaseGuardsAndAddrsDag dag constAtoms overrides tmapVals ntid guardSpecs caseSpecs = some (guardTbl, caseAddrs))
    (hconst : ∀ t < ntid, ConstAtomsSound (env t) M₀ constAtoms)
    (htid : ∀ t < ntid, env t .tid = some (.int (t : ℤ)))
    (htmaps : ∀ q ∈ tmapVals, ∀ t < ntid, env t (.tmapBytes q.1) = some (.int q.2)) :
    (∀ ge ∈ guardTbl.toList, ∀ t < ntid, HoldsIn (env t) M₀ ge.guard → t ∈ ge.activeTids) ∧
    (∀ ae ∈ caseAddrs.toList, ∀ t < ntid, ∀ p < ae.parts, ∀ addr,
      t ∈ ae.tids →
      (∀ t' < ntid, env t' .accessPart = some (.int (p : ℤ))) →
      (∀ r, ae.par? = some r → ∀ t' < ntid, ∃ k : Nat, env t' (.iter 0) = some (.int (k : ℤ)) ∧ k % 2 = r) →
      evalInt (env t) M₀ ae.addr = some addr →
      ae.prof.Contains t p addr) := by
  unfold buildCaseGuardsAndAddrsDag at hb
  by_cases hwfBad : (!(dag.wf && decide (dag.size ≤ 4096) && decide (ntid < 2 ^ 32))) = true
  · rw [if_pos hwfBad] at hb; cases hb
  rw [if_neg hwfBad] at hb
  have hwfAnd : dag.wf = true ∧ dag.size ≤ 4096 ∧ ntid < 2 ^ 32 := by
    cases h1 : dag.wf <;> cases h2 : decide (dag.size ≤ 4096) <;> cases h3 : decide (ntid < 2 ^ 32) <;> simp_all
  obtain ⟨hwf, hsz, hnt⟩ := hwfAnd
  rw [SymDag.forceTermMapK_eq] at hb; dsimp only at hb
  by_cases hovBad : (!(overrides.all fun (nid, z) =>
      decide (nid < dag.size) &&
      constAtoms.any fun p => p.2 == z && symTermEq p.1 (SymDag.termMapGet dag.size dag.buildTermMap nid))) = true
  · rw [if_pos hovBad] at hb; cases hb
  rw [if_neg hovBad] at hb
  have hovOk : overrides.all (fun (nid, z) => decide (nid < dag.size) &&
      constAtoms.any fun p => p.2 == z && symTermEq p.1 (SymDag.termMapGet dag.size dag.buildTermMap nid)) = true := by
    cases h1 : overrides.all _ <;> simp_all
  have hovSound : ∀ q ∈ overrides, ∀ t < ntid, evalInt (env t) M₀ (dag.termAt q.1) = some q.2 := by
    intro ⟨nid, z⟩ hq t ht
    have h1 := List.all_eq_true.mp hovOk (nid, z) hq
    obtain ⟨_, hany⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨p, hpMem, hpEq⟩ := List.any_eq_true.mp hany
    obtain ⟨hzEq, htermEq⟩ := Bool.and_eq_true_iff.mp hpEq
    have hze : p.2 = z := beq_iff_eq.mp hzEq
    have hte : p.1 = dag.termAt nid := by
      rw [← SymDag.termMapGet_eq_termAt dag nid]; exact (symTermEq_iff _ _).mp htermEq
    have := hconst t ht p hpMem; rw [hte, hze] at this; exact this
  rw [mkSimdConstsK_eq, evalAddrDagSplitK_eq] at hb; dsimp only at hb
  set sc := mkSimdConsts ntid
  set splitRes := evalAddrDagSplit sc tmapVals overrides (SymDag.zipIdxDag dag.toList 0) .empty .empty .empty [] []
  have hzip : ∀ q ∈ SymDag.zipIdxDag dag.toList 0, q.1 < dag.size ∧ dag[q.1]? = some q.2 :=
    zipIdxDag_mem dag.toList 0 (fun j hj => ⟨by simpa using hj, by simp [Array.getElem?_toList]⟩)
  have hBaseS_all :=
    evalAddrDagSplit_sound hwf hsz hnt htid htmaps hovSound
      (SymDag.zipIdxDag dag.toList 0) .empty .empty .empty [] [] hzip (fun _ h => by cases h) (fun _ h => by cases h)
      (fun i _ => by rw [avGet_empty]; trivial)
  cases hg? : mapMArray (fun gs : GuardSpec =>
      if gs.root < dag.size then
        match avGet 12 splitRes.1 gs.root with
        | .scalar c =>
          let expected := if c == 1 then List.range ntid else []
          if gs.activeTids == expected then
            some ({ guard := SymDag.termMapGet dag.size dag.buildTermMap gs.root, activeTids := gs.activeTids } : GuardEntry)
          else none
        | .simd32 v =>
          if activeTidsOfSimdGo v ntid [] == gs.activeTids then
            some ({ guard := SymDag.termMapGet dag.size dag.buildTermMap gs.root, activeTids := gs.activeTids } : GuardEntry)
          else none
        | .vec zs =>
          if activeTidsOfVecZ zs 0 == gs.activeTids then
            some ({ guard := SymDag.termMapGet dag.size dag.buildTermMap gs.root, activeTids := gs.activeTids } : GuardEntry)
          else none
        | _ => none
      else none) guardSpecs with
  | none => rw [hg?] at hb; cases hb
  | some gTbl =>
    rw [hg?] at hb; dsimp only at hb
    rw [evalDynPartsK_eq] at hb
    simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at hb
    set mNone := if anyDynNone caseSpecs splitRes.1 then maxPartsFor none caseSpecs else 0
    set m0 := maxPartsFor (some 0) caseSpecs
    set m1 := maxPartsFor (some 1) caseSpecs
    have hK0 : ∀ (k : List AVTree → Option (Array GuardEntry × Array AddrEntry)),
        (if m0 == 0 then fun k => k []
         else fun k => evalAddrDagDynK sc tmapVals overrides 0 (some 0) splitRes.2.1 splitRes.1 fun iterTr0 =>
           evalDynPartsK sc tmapVals overrides (some 0) splitRes.2.2 iterTr0 0 m0 [] k) k =
        k (if m0 == 0 then [] else (List.range m0).map fun d =>
          evalAddrDagDyn sc tmapVals overrides d (some 0) splitRes.2.2 (evalAddrDagDyn sc tmapVals overrides 0 (some 0) splitRes.2.1 splitRes.1)) := by
      intro k; by_cases hm : (m0 == 0) = true <;> simp [hm, evalAddrDagDynK_eq, evalDynPartsK_eq]
    have hK1 : ∀ (k : List AVTree → Option (Array GuardEntry × Array AddrEntry)),
        (if m1 == 0 then fun k => k []
         else fun k => evalAddrDagDynK sc tmapVals overrides 0 (some 1) splitRes.2.1 splitRes.1 fun iterTr1 =>
           evalDynPartsK sc tmapVals overrides (some 1) splitRes.2.2 iterTr1 0 m1 [] k) k =
        k (if m1 == 0 then [] else (List.range m1).map fun d =>
          evalAddrDagDyn sc tmapVals overrides d (some 1) splitRes.2.2 (evalAddrDagDyn sc tmapVals overrides 0 (some 1) splitRes.2.1 splitRes.1)) := by
      intro k; by_cases hm : (m1 == 0) = true <;> simp [hm, evalAddrDagDynK_eq, evalDynPartsK_eq]
    change (if m0 == 0 then fun k => k []
            else fun k => evalAddrDagDynK sc tmapVals overrides 0 (some 0) splitRes.2.1 splitRes.1 fun iterTr0 =>
              evalDynPartsK sc tmapVals overrides (some 0) splitRes.2.2 iterTr0 0 m0 [] k) _ = some (guardTbl, caseAddrs) at hb
    rw [hK0] at hb
    change (if m1 == 0 then fun k => k []
            else fun k => evalAddrDagDynK sc tmapVals overrides 0 (some 1) splitRes.2.1 splitRes.1 fun iterTr1 =>
              evalDynPartsK sc tmapVals overrides (some 1) splitRes.2.2 iterTr1 0 m1 [] k) _ = some (guardTbl, caseAddrs) at hb
    rw [hK1] at hb
    set trsNone := (List.range mNone).map fun d => evalAddrDagDyn sc tmapVals overrides d none splitRes.2.2 splitRes.1
    set trs0 := if m0 == 0 then [] else (List.range m0).map fun d =>
      evalAddrDagDyn sc tmapVals overrides d (some 0) splitRes.2.2 (evalAddrDagDyn sc tmapVals overrides 0 (some 0) splitRes.2.1 splitRes.1)
    set trs1 := if m1 == 0 then [] else (List.range m1).map fun d =>
      evalAddrDagDyn sc tmapVals overrides d (some 1) splitRes.2.2 (evalAddrDagDyn sc tmapVals overrides 0 (some 1) splitRes.2.1 splitRes.1)
    unfold mapMArray at hb
    cases hc? : caseSpecs.toList.mapM (fun sp : AddrSpec =>
        if sp.root < dag.size then
          (buildProfileFromAVTrees splitRes.1 trsNone trs0 trs1 sp).map fun prof =>
            ({ addr := SymDag.termMapGet dag.size dag.buildTermMap sp.root
               tids := sp.tids, parts := sp.parts, par? := sp.par?, prof } : AddrEntry)
        else none) with
    | none => rw [hc?] at hb; cases hb
    | some cys =>
      rw [hc?] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨?_, ?_⟩
      · intro ge hge t htLt hguard
        have hguardInt : evalInt (env t) M₀ ge.guard = some 1 := by unfold evalInt; rw [hguard]
        unfold mapMArray at hg?
        cases hgm : guardSpecs.toList.mapM (fun gs : GuardSpec =>
            if gs.root < dag.size then
              match avGet 12 splitRes.1 gs.root with
              | .scalar c =>
                let expected := if c == 1 then List.range ntid else []
                if gs.activeTids == expected then
                  some ({ guard := SymDag.termMapGet dag.size dag.buildTermMap gs.root, activeTids := gs.activeTids } : GuardEntry)
                else none
              | .simd32 v =>
                if activeTidsOfSimdGo v ntid [] == gs.activeTids then
                  some ({ guard := SymDag.termMapGet dag.size dag.buildTermMap gs.root, activeTids := gs.activeTids } : GuardEntry)
                else none
              | .vec zs =>
                if activeTidsOfVecZ zs 0 == gs.activeTids then
                  some ({ guard := SymDag.termMapGet dag.size dag.buildTermMap gs.root, activeTids := gs.activeTids } : GuardEntry)
                else none
              | _ => none
            else none) with
        | none => rw [hgm] at hg?; cases hg?
        | some gys =>
          rw [hgm] at hg?; simp only [Option.map_some, Option.some.injEq] at hg?; subst hg?
          obtain ⟨gs, _, hgs⟩ := mem_mapM_list_ld hgm (by simpa using hge)
          split_ifs at hgs with hgsLt
          have hH := hBaseS_all.1 gs.root hgsLt
          cases hv : avGet 12 splitRes.1 gs.root with
          | none | parity _ | simdHi _ _ => rw [hv] at hgs; cases hgs
          | scalar c =>
            rw [hv] at hgs hH; dsimp only at hgs
            by_cases hEqB : (gs.activeTids == if c == 1 then List.range ntid else []) = true
            · rw [if_pos hEqB] at hgs
              injection hgs with h'; subst h'
              have htermEq := SymDag.termMapGet_eq_termAt dag gs.root
              rw [htermEq] at hguardInt
              have hc1 : c = 1 := by
                have hz := hH t htLt; rw [hguardInt, Option.some.injEq] at hz; exact hz.symm
              have hts := beq_iff_eq.mp hEqB
              have hrg : gs.activeTids = List.range ntid := by simpa [hc1] using hts
              simpa [hrg] using List.mem_range.mpr htLt
            · rw [if_neg hEqB] at hgs; cases hgs
          | simd32 v =>
            rw [hv] at hgs hH; dsimp only at hgs
            split_ifs at hgs with hEqB
            injection hgs with h'; subst h'
            have htermEq := SymDag.termMapGet_eq_termAt dag gs.root
            rw [htermEq] at hguardInt
            have hts := beq_iff_eq.mp hEqB
            rw [← hts]
            have hl1 : simdLane v t = 1 := by
              have hz := hH.2 t htLt; rw [hguardInt, Option.some.injEq] at hz; exact_mod_cast hz.symm
            exact activeTidsOfSimdGo_mem v ntid [] t (Or.inr ⟨htLt, hl1⟩)
          | vec zs =>
            rw [hv] at hgs hH; dsimp only at hgs
            split_ifs at hgs with hEqB
            injection hgs with h'; subst h'
            have htermEq := SymDag.termMapGet_eq_termAt dag gs.root
            rw [htermEq] at hguardInt
            have hts := beq_iff_eq.mp hEqB
            rw [← hts]
            have hzEx : ∃ z, zs[t]? = some z := ⟨zs[t]'(by rw [hH.1]; exact htLt), List.getElem?_eq_getElem (by rw [hH.1]; exact htLt)⟩
            obtain ⟨z, hzGet⟩ := hzEx
            have hz1 : z = 1 := by
              have := hH.2 t htLt z hzGet; rw [hguardInt, Option.some.injEq] at this; exact this.symm
            subst hz1
            exact activeTidsOfVecZ_sound (Nat.zero_le t) (by simpa using hzGet)
      · intro ae hae t htLt p hpLt addr htMem hpart hiter hev
        obtain ⟨sp, _, hsp⟩ := mem_mapM_list_ld hc? (by simpa using hae)
        split_ifs at hsp with hspLt
        cases hbp : buildProfileFromAVTrees splitRes.1 trsNone trs0 trs1 sp with
        | none => rw [hbp] at hsp; cases hsp
        | some prof =>
          rw [hbp] at hsp; simp only [Option.map_some, Option.some.injEq] at hsp; subst hsp
          have htermEq := SymDag.termMapGet_eq_termAt dag sp.root
          rw [htermEq] at hev
          refine buildProfileFromAVTrees_sound hspLt hbp htLt htMem hpLt hBaseS_all.1 ?_ hev
          intro tr htr
          cases hpar : sp.par? with
          | none =>
            rw [hpar] at htr
            simp only [trsNone, List.getElem?_map, Option.map_eq_some_iff] at htr
            obtain ⟨d, hd, htrEq⟩ := htr
            have hdp : d = p := by
              have := (List.getElem?_eq_some_iff.mp hd).2; simp at this; exact this.symm
            subst hdp; subst htrEq
            exact evalAddrDagDyn_sound (par? := none) hwf hsz hnt htid
              (fun _ h => by cases h) htmaps hovSound splitRes.2.2 splitRes.1
              (fun q hq => let ⟨h1, h2⟩ := hBaseS_all.2.2 q hq; ⟨h1, h2, fun _ _ => hpart⟩) hBaseS_all.1
          | some r =>
            cases r with
            | zero =>
              rw [hpar] at htr
              dsimp only [trs0] at htr
              split_ifs at htr
              · simp at htr
              · simp only [List.getElem?_map, Option.map_eq_some_iff] at htr
                obtain ⟨d, hd, htrEq⟩ := htr
                have hdp : d = p := by
                  have := (List.getElem?_eq_some_iff.mp hd).2; simp at this; exact this.symm
                subst hdp; subst htrEq
                have hIterS := evalAddrDagDyn_sound (par? := some 0) (part := 0) hwf hsz hnt htid
                  (fun r' hr' => by injection hr' with h0; subst h0; exact hiter 0 hpar)
                  htmaps hovSound splitRes.2.1 splitRes.1
                  (fun q hq => let ⟨h1, h2, h3⟩ := hBaseS_all.2.1 q hq; ⟨h1, h2, fun hno hEq => absurd hEq (h3 hno)⟩)
                  hBaseS_all.1
                exact evalAddrDagDyn_sound (par? := some 0) hwf hsz hnt htid
                  (fun r' hr' => by injection hr' with h0; subst h0; exact hiter 0 hpar)
                  htmaps hovSound splitRes.2.2 _
                  (fun q hq => let ⟨h1, h2⟩ := hBaseS_all.2.2 q hq; ⟨h1, h2, fun _ _ => hpart⟩) hIterS
            | succ r' =>
              cases r' with
              | zero =>
                rw [hpar] at htr
                dsimp only [trs1] at htr
                split_ifs at htr
                · simp at htr
                · simp only [List.getElem?_map, Option.map_eq_some_iff] at htr
                  obtain ⟨d, hd, htrEq⟩ := htr
                  have hdp : d = p := by
                    have := (List.getElem?_eq_some_iff.mp hd).2; simp at this; exact this.symm
                  subst hdp; subst htrEq
                  have hIterS := evalAddrDagDyn_sound (par? := some 1) (part := 0) hwf hsz hnt htid
                    (fun r'' hr'' => by injection hr'' with h1; subst h1; exact hiter 1 hpar)
                    htmaps hovSound splitRes.2.1 splitRes.1
                    (fun q hq => let ⟨h1, h2, h3⟩ := hBaseS_all.2.1 q hq; ⟨h1, h2, fun hno hEq => absurd hEq (h3 hno)⟩)
                    hBaseS_all.1
                  exact evalAddrDagDyn_sound (par? := some 1) hwf hsz hnt htid
                    (fun r'' hr'' => by injection hr'' with h1; subst h1; exact hiter 1 hpar)
                    htmaps hovSound splitRes.2.2 _
                    (fun q hq => let ⟨h1, h2⟩ := hBaseS_all.2.2 q hq; ⟨h1, h2, fun _ _ => hpart⟩) hIterS
              | succ _ => rw [hpar] at htr; simp at htr

/-- Per-access metadata within a single `PipeBridge` case. -/
structure AccessCaseInfo where
  guardIdx : Nat
  grpIdx   : Nat := 0
  hasLoop  : Bool := false
  phaseMod : Nat := 1
  tripsQ   : ℤ := 0
  tripsC   : ℤ := 0
  /-- `(isCaseAddr, entryIdx)` per phase `r ∈ [0, phaseMod)`. -/
  addrRefs : List (Bool × Nat) := []
  bboxes   : List (ℤ × ℤ) := []
  deriving BEq, Repr, Inhabited

/-- Pointwise discharge rule on a single domain `LD` (used for equality slices `v₂ = v₁ + d` and constant-trip cells). -/
inductive LoopEqRule where
  | exactDisj (skipSameTid skipSameTP sameTidPo : Bool)
  | syncChain (dir : Bool) (ch : LoopSyncChain)
  | singletonSelf
  deriving BEq, Repr, Inhabited

/-- Pairwise discharge rule for an active, bbox-overlapping phase pair `(i, r₁)` vs `(j, r₂)`. -/
inductive LoopPairRule where
  | exactDisj (skipSameTid skipSameTP sameTidPo : Bool)
  | syncOneDir (dir : Bool) (ch : LoopSyncChain)
  | topLoopSplit (onSide2 : Bool) (tQ tC : ℤ)
      (ltDir : Bool) (ltCh : LoopSyncChain)
      (geDir : Bool) (geCh : LoopSyncChain)
  | loopSplit (dLo dHi : ℤ)
      (fwdCh bwdCh : LoopSyncChain)
      (midRules : List (ℤ × LoopEqRule))
  | constIterMatrix (n₁ n₂ : Nat) (cells : List (Nat × Nat × LoopEqRule))
  deriving BEq, Repr, Inhabited

/-- Pack `(r₁, j, r₂, ruleIdx)` into a single `Nat` for ultra-fast Lean 4 elaboration & lookup
(`r₁ < 4`, `r₂ < 4`, `j < 4096`). -/
@[inline] def packRuleCode (r₁ j r₂ ruleIdx : Nat) : Nat :=
  r₁ + 4 * (r₂ + 4 * (j + 4096 * ruleIdx))

/-- Complete per-case DRF replay certificate referencing shared `staticAddrs`, vectorized `caseDag`,
pruned `anchors`, deduplicated `rulePool`, and integer-packed `rulesByI`. -/
structure LoopDrfCaseSpec where
  gMetas        : List GroupLoopMeta
  anchors       : Array LoopAnchorSpec
  caseDag       : SymDag
  caseOverrides : List (Nat × ℤ)
  guardSpecs    : Array GuardSpec
  caseSpecs     : Array AddrSpec
  accessInfos   : Array AccessCaseInfo
  /-- Deduplicated pool of `LoopPairRule`s shared across all pairs in this case. -/
  rulePool      : Array LoopPairRule
  /-- Per-`i` buckets of packed `Nat` codes `packRuleCode r₁ j r₂ ruleIdx`. -/
  rulesByI      : Array (List Nat)
  deriving Repr, Inhabited

@[inline] def lookupAddrEntry (staticAddrs caseAddrs : Array AddrEntry) (ref : Bool × Nat) : Option AddrEntry :=
  if ref.1 then caseAddrs[ref.2]? else staticAddrs[ref.2]?

/-- Upper bound `(hiQ, hiC)` on super-iteration `j = k / phaseMod` given `k = phaseMod * j + r < tripsQ * q + tripsC`
with `phaseMod ∣ tripsQ` (`phaseMod > 0`). -/
@[inline] def superIterHi (info : AccessCaseInfo) (r : Nat) : ℤ × ℤ :=
  if !info.hasLoop then (0, 0)
  else (info.tripsQ / (info.phaseMod : ℤ), (info.tripsC - 1 - (r : ℤ)) / (info.phaseMod : ℤ))

/-- Check if phase `r` of `info` is dead (no nonnegative super-iteration `j` exists for `1 ≤ q ≤ qMax`). -/
@[inline] def isPhaseDead (qMax : ℤ) (info : AccessCaseInfo) (r : Nat) : Bool :=
  if !info.hasLoop then false
  else
    let (hiQ, hiC) := superIterHi info r
    let hiAtMax := if hiQ ≥ 0 then hiQ * qMax + hiC else hiQ + hiC
    decide (hiAtMax < 0)

/-- Base `LinDom3` for a pair of phases `(info₁, r₁)` and `(info₂, r₂)` under `q ∈ [1, qMax]`. -/
def basePairDom (qMax : ℤ) (info₁ : AccessCaseInfo) (r₁ : Nat)
    (info₂ : AccessCaseInfo) (r₂ : Nat) : LinDom3 :=
  let (h1Q, h1C) := superIterHi info₁ r₁
  let (h2Q, h2C) := superIterHi info₂ r₂
  { qMax := qMax
    lo1Q := 0, lo1C := 0, hi1Q := h1Q, hi1C := h1C
    lo2Q := 0, lo2V1 := 0, lo2C := 0, hi2Q := h2Q, hi2V1 := 0, hi2C := h2C }

/-- Structural equality on symbolic iteration-bound lists `List (Nat × SymTerm)`. -/
def itersSymEq : List (Nat × SymTerm) → List (Nat × SymTerm) → Bool
  | [], [] => true
  | (d₁, t₁) :: r₁, (d₂, t₂) :: r₂ => d₁ == d₂ && symTermEq t₁ t₂ && itersSymEq r₁ r₂
  | _, _ => false

theorem itersSymEq_eq :
    ∀ {xs ys : List (Nat × SymTerm)}, itersSymEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (d₁, t₁) :: r₁, (d₂, t₂) :: r₂, h => by
    unfold itersSymEq at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, (symTermEq_iff t₁ t₂).mp h.1.2, itersSymEq_eq h.2]

/-- Pure/non-`accessPart` binary operators whose evaluation in `accessValEnv` agrees with
`iterListEnv (cutThreadEnv cuts L cid tid)`. -/
def isPartFreeFn2 : Fn2 → Bool
  | .carried _ _ _ | .cutValue _ _ | .readOf _ _ _ => true
  | f => isCtaUniformFn2 f

/-- Structural check that `t` does not mention `Var.accessPart` and uses only `isPartFreeFn2`/`isCtaUniformFn3`. -/
def isPartFreeTerm : SymTerm → Bool
  | .const _ | .unknown => true
  | .var .accessPart => false
  | .var _ => true
  | .app1 _ a => isPartFreeTerm a
  | .app2 f a b => isPartFreeFn2 f && isPartFreeTerm a && isPartFreeTerm b
  | .app3 f a b c => isCtaUniformFn3 f && isPartFreeTerm a && isPartFreeTerm b && isPartFreeTerm c

/-- Structural check that `t` mentions neither `Var.accessPart` nor `Var.iter _`. -/
def isPartIterFreeTerm : SymTerm → Bool
  | .const _ | .unknown => true
  | .var .accessPart | .var (.iter _) => false
  | .var _ => true
  | .app1 _ a => isPartIterFreeTerm a
  | .app2 f a b => isPartFreeFn2 f && isPartIterFreeTerm a && isPartIterFreeTerm b
  | .app3 f a b c => isCtaUniformFn3 f && isPartIterFreeTerm a && isPartIterFreeTerm b && isPartIterFreeTerm c

theorem evalVal_iterListEnv_eq_accessValEnv (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (tid part : Nat) (iters : List (Nat × Nat)) :
    ∀ (t : SymTerm), isPartFreeTerm t = true →
      t.evalVal (iterListEnv (cutThreadEnv cuts L cid tid) iters) M₀ =
      t.evalVal (accessValEnv cuts L cid tid part iters) M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, h => by
    cases v with
    | accessPart => simp [isPartFreeTerm] at h
    | iter d =>
      simp only [SymTerm.evalVal, iterListEnv, accessValEnv]
      cases List.lookup d iters <;> rfl
    | _ => rfl
  | .app1 f a, h => by
    simp only [isPartFreeTerm] at h
    simp [SymTerm.evalVal, evalVal_iterListEnv_eq_accessValEnv L cid M₀ cuts tid part iters a h]
  | .app2 f a b, h => by
    simp only [isPartFreeTerm, Bool.and_eq_true] at h
    have ha := evalVal_iterListEnv_eq_accessValEnv L cid M₀ cuts tid part iters a h.1.2
    have hb := evalVal_iterListEnv_eq_accessValEnv L cid M₀ cuts tid part iters b h.2
    simp only [SymTerm.evalVal, ha, hb]
    cases a.evalVal (accessValEnv cuts L cid tid part iters) M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal (accessValEnv cuts L cid tid part iters) M₀ with
      | none => rfl
      | some vb =>
        cases f <;> (try (simp [isPartFreeFn2, isCtaUniformFn2] at h; done)) <;> cases va <;> cases vb <;> rfl
  | .app3 f a b c, h => by
    simp only [isPartFreeTerm, Bool.and_eq_true] at h
    have ha := evalVal_iterListEnv_eq_accessValEnv L cid M₀ cuts tid part iters a h.1.1.2
    have hb := evalVal_iterListEnv_eq_accessValEnv L cid M₀ cuts tid part iters b h.1.2
    have hc := evalVal_iterListEnv_eq_accessValEnv L cid M₀ cuts tid part iters c h.2
    cases f <;> (try (simp [isCtaUniformFn3] at h; done)) <;> simp [SymTerm.evalVal, ha, hb, hc]

theorem evalVal_emptyIter_eq_accessValEnv (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (tid part : Nat) (iters : List (Nat × Nat)) :
    ∀ (t : SymTerm), isPartIterFreeTerm t = true →
      t.evalVal (iterListEnv (cutThreadEnv cuts L cid tid) []) M₀ =
      t.evalVal (accessValEnv cuts L cid tid part iters) M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, h => by
    cases v with
    | accessPart | iter _ => simp [isPartIterFreeTerm] at h
    | _ => rfl
  | .app1 f a, h => by
    simp only [isPartIterFreeTerm] at h
    simp [SymTerm.evalVal, evalVal_emptyIter_eq_accessValEnv L cid M₀ cuts tid part iters a h]
  | .app2 f a b, h => by
    simp only [isPartIterFreeTerm, Bool.and_eq_true] at h
    have ha := evalVal_emptyIter_eq_accessValEnv L cid M₀ cuts tid part iters a h.1.2
    have hb := evalVal_emptyIter_eq_accessValEnv L cid M₀ cuts tid part iters b h.2
    simp only [SymTerm.evalVal, ha, hb]
    cases a.evalVal (accessValEnv cuts L cid tid part iters) M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal (accessValEnv cuts L cid tid part iters) M₀ with
      | none => rfl
      | some vb =>
        cases f <;> (try (simp [isPartFreeFn2, isCtaUniformFn2] at h; done)) <;> cases va <;> cases vb <;> rfl
  | .app3 f a b c, h => by
    simp only [isPartIterFreeTerm, Bool.and_eq_true] at h
    have ha := evalVal_emptyIter_eq_accessValEnv L cid M₀ cuts tid part iters a h.1.1.2
    have hb := evalVal_emptyIter_eq_accessValEnv L cid M₀ cuts tid part iters b h.1.2
    have hc := evalVal_emptyIter_eq_accessValEnv L cid M₀ cuts tid part iters c h.2
    cases f <;> (try (simp [isCtaUniformFn3] at h; done)) <;> simp [SymTerm.evalVal, ha, hb, hc]

/-- Structural check that `target` occurs as a conjunct of `g`. -/
def isGuardConjunct (target : SymTerm) : SymTerm → Bool
  | .app2 (.pbin .and) a b =>
    symTermEq target (.app2 (.pbin .and) a b) || isGuardConjunct target a || isGuardConjunct target b
  | g => symTermEq target g

/-- Structural check that every conjunct of `gSub` occurs as a conjunct of `gSup`. -/
def isGuardImplied : SymTerm → SymTerm → Bool
  | .const z, gSup => if z == 1 then true else isGuardConjunct (.const z) gSup
  | .app2 (.pbin .and) a b, gSup => isGuardImplied a gSup && isGuardImplied b gSup
  | t, gSup => isGuardConjunct t gSup

private theorem holdsIn_pbin_and {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M₀ (.app2 (.pbin .and) a b)) :
    HoldsIn env M₀ a ∧ HoldsIn env M₀ b := by
  unfold HoldsIn at h ⊢
  simp only [SymTerm.evalVal] at h
  cases ha : SymTerm.evalVal env M₀ a with
  | none => rw [ha] at h; cases h
  | some va =>
    cases hb : SymTerm.evalVal env M₀ b with
    | none => rw [ha, hb] at h; cases h
    | some vb =>
      simp only [ha, hb, Option.bind_eq_bind, Option.bind_some] at h
      cases va with
      | int za =>
        cases vb with
        | int zb =>
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at h
          split_ifs at h with hc
          · simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact ⟨by rw [hc.1], by rw [hc.2]⟩
          · omega
        | num f x =>
          have h0 : Fn2.evalVal env M₀ (.pbin .and) (.int za) (.num f x) = some (.int 0) := by
            simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next, Thread.eval,
              Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set, PtxSem.Semantics.upd]
          rw [h0] at h; cases h
        | pair x y =>
          have h0 : Fn2.evalVal env M₀ (.pbin .and) (.int za) (.pair x y) = some (.int 0) := by
            simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next, Thread.eval,
              Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set, PtxSem.Semantics.upd]
          rw [h0] at h; cases h
      | num f x =>
        have h0 : Fn2.evalVal env M₀ (.pbin .and) (.num f x) vb = some (.int 0) := by
          simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next, Thread.eval,
            Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set, PtxSem.Semantics.upd]
        rw [h0] at h; cases h
      | pair x y =>
        have h0 : Fn2.evalVal env M₀ (.pbin .and) (.pair x y) vb = some (.int 0) := by
          simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next, Thread.eval,
            Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set, PtxSem.Semantics.upd]
        rw [h0] at h; cases h

private theorem holdsIn_isGuardConjunct {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {target : SymTerm} :
    ∀ {g : SymTerm}, isGuardConjunct target g = true → HoldsIn env M₀ g → HoldsIn env M₀ target := by
  intro g
  induction g with
  | app2 f a b iha ihb =>
    intro hchk hg
    cases f with
    | pbin pb =>
      cases pb with
      | and =>
        unfold isGuardConjunct at hchk
        rcases Bool.or_eq_true_iff.mp hchk with h12 | hb
        · rcases Bool.or_eq_true_iff.mp h12 with heq | ha
          · rw [(symTermEq_iff target _).mp heq]; exact hg
          · exact iha ha (holdsIn_pbin_and hg).1
        · exact ihb hb (holdsIn_pbin_and hg).2
      | _ =>
        unfold isGuardConjunct at hchk
        rw [(symTermEq_iff target _).mp hchk]; exact hg
    | _ =>
      unfold isGuardConjunct at hchk
      rw [(symTermEq_iff target _).mp hchk]; exact hg
  | _ =>
    intro hchk hg
    unfold isGuardConjunct at hchk
    rw [(symTermEq_iff target _).mp hchk]; exact hg

theorem holdsIn_isGuardImplied {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {gSup : SymTerm} :
    ∀ {gSub : SymTerm}, isGuardImplied gSub gSup = true → HoldsIn env M₀ gSup → HoldsIn env M₀ gSub := by
  intro gSub
  induction gSub with
  | const z =>
    intro hchk hg
    unfold isGuardImplied at hchk
    by_cases hz : (z == 1) = true
    · have hz1 : z = 1 := beq_iff_eq.mp hz; subst hz1; rfl
    · rw [if_neg hz] at hchk; exact holdsIn_isGuardConjunct hchk hg
  | app2 f a b iha ihb =>
    intro hchk hg
    cases f with
    | pbin pb =>
      cases pb with
      | and =>
        unfold isGuardImplied at hchk
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hchk
        have ha := iha h1 hg
        have hb := ihb h2 hg
        unfold HoldsIn at ha hb ⊢
        simp [SymTerm.evalVal, ha, hb, Fn2.evalVal, Fn2.isData, Fn2.eval]
      | _ => exact holdsIn_isGuardConjunct (by simpa [isGuardImplied] using hchk) hg
    | _ => exact holdsIn_isGuardConjunct (by simpa [isGuardImplied] using hchk) hg
  | _ =>
    intro hchk hg
    exact holdsIn_isGuardConjunct (by simpa [isGuardImplied] using hchk) hg

theorem programPosCmp_refl :
    ∀ (d : Nat) (p : List Nat) (it : List (Nat × Nat)),
      programPosCmp d p it p it = .eq
  | _, [], _ => rfl
  | d, x :: r, it => by
    unfold programPosCmp
    simp only [lt_irrefl, ↓reduceIte]
    cases r with
    | nil => rfl
    | cons y t =>
      simp only [lt_irrefl, ↓reduceIte]
      exact programPosCmp_refl (d + 1) (y :: t) it

/-- Decidable PTX ISA §8.9.5 proxy-fence check for a `LoopSyncChain`: whenever a generic access
`aSrc` (`async = false`) precedes an async access `aDst` (`async = true`), an active
`fence.proxy.async` in `S.proxyFences` must appear on `aSrc`'s thread in program order strictly
after `aSrc` and at or before the chain's CTA release anchor `aFirst`. -/
def checkProxyFenceForChain (S : DrfSummary) (LD : LinDom3)
    (aSrc aDst : SharedAccessSummary) (kSrc? : Option LinExpr3)
    (aFirst : LoopAnchorSpec) (kF? : Option LinExpr3) : Bool :=
  if !(!aSrc.async && aDst.async) then true
  else
    !aFirst.isCopy &&
    S.proxyFences.any fun f =>
      f.group == aSrc.group &&
      isGuardImplied f.guard aSrc.guard &&
      ((itersSymEq f.iters aSrc.iters &&
        isPartFreeTerm f.guard &&
        ((aSrc.syncPath == f.syncPath && decide (aSrc.syncOrder < f.syncOrder)) ||
         checkPathPosCmp true LD aSrc.syncPath kSrc? f.syncPath kSrc?) &&
        checkPathPosCmp false LD f.syncPath kSrc? aFirst.path kF?) ||
       (f.iters.isEmpty &&
        isPartIterFreeTerm f.guard &&
        checkPathPosCmp true LD aSrc.syncPath kSrc? f.syncPath none &&
        checkPathPosCmp false LD f.syncPath none aFirst.path kF?))

/-- Check a `LoopSyncChain` from side `1` to `2` (`dir = false`) or `2` to `1` (`dir = true`) on `LD`.
`hc₁` / `hc₂` are precomputed `S.sync.hasCopyOpAt aᵢ.group aᵢ.syncPath` booleans (cached once per access in `PhaseItem`). -/
def checkSyncChainForPair (S : DrfSummary) (gMetas : List GroupLoopMeta) (anchors : Array LoopAnchorSpec)
    (LD : LinDom3) (a₁ a₂ : SharedAccessSummary) (info₁ info₂ : AccessCaseInfo) (r₁ r₂ : Nat)
    (hc₁ hc₂ : Bool) (dir : Bool) (ch : LoopSyncChain) : Bool :=
  let aSrc := if dir then a₂ else a₁
  let aDst := if dir then a₁ else a₂
  let infoSrc := if dir then info₂ else info₁
  let infoDst := if dir then info₁ else info₂
  let rSrc := if dir then r₂ else r₁
  let rDst := if dir then r₁ else r₂
  let hcSrc := if dir then hc₂ else hc₁
  let vSrc : LinExpr3 := if dir then ⟨0, 0, 1, 0⟩ else ⟨0, 1, 0, 0⟩
  let vDst : LinExpr3 := if dir then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩
  checkLoopSyncChain S.sync gMetas anchors LD ch &&
  match ch.hops.head?, ch.hops.getLast? with
  | some hFirst, some hLast =>
    match anchors[hFirst.srcId]?, anchors[hLast.dstId]? with
    | some aFirst, some aLast =>
      match gMetas[aFirst.grpIdx]?, gMetas[aLast.grpIdx]? with
      | some gmF, some gmL =>
        aFirst.grpIdx == infoSrc.grpIdx && aLast.grpIdx == infoDst.grpIdx &&
        let kSrc? : Option LinExpr3 :=
          if infoSrc.hasLoop then some ((vSrc.mulC (infoSrc.phaseMod : ℤ)).add (LinExpr3.const (rSrc : ℤ)))
          else none
        let kDst? : Option LinExpr3 :=
          if infoDst.hasLoop then some ((vDst.mulC (infoDst.phaseMod : ℤ)).add (LinExpr3.const (rDst : ℤ)))
          else none
        let kF? : Option LinExpr3 :=
          if aFirst.sec == 1 then some ((hFirst.srcJRef.toLinExpr3.mulC (gmF.unrollP : ℤ)).add (LinExpr3.const (aFirst.phase : ℤ)))
          else none
        let kL? : Option LinExpr3 :=
          if aLast.sec == 1 then some ((hLast.dstJRef.toLinExpr3.mulC (gmL.unrollP : ℤ)).add (LinExpr3.const (aLast.phase : ℤ)))
          else none
        let doneOk : Bool :=
          if aSrc.engine then
            if aFirst.isCopy then
              aFirst.path == aSrc.syncPath &&
              (if infoSrc.hasLoop then
                aFirst.sec == 1 &&
                match kSrc?, kF? with
                | some ks, some kf => ks.leOn kf LD && kf.leOn ks LD
                | _, _ => false
               else aFirst.sec != 1)
            else
              !aSrc.donePath.isEmpty && !hcSrc &&
              checkPathPosCmp false LD aSrc.donePath (kSrc?.map (fun e => e.add (LinExpr3.const (aSrc.doneDelta : ℤ)))) aFirst.path kF?
          else
            !aFirst.isCopy && checkPathPosCmp false LD aSrc.syncPath kSrc? aFirst.path kF?
        let startOk : Bool :=
          !aLast.isCopy && checkPathPosCmp true LD aLast.path kL? aDst.syncPath kDst?
        doneOk && startOk && checkProxyFenceForChain S LD aSrc aDst kSrc? aFirst kF?
      | _, _ => false
    | _, _ => false
  | _, _ => false

def checkExactDisjHeader (i j : Nat) (a₁ a₂ : SharedAccessSummary) (info₁ info₂ : AccessCaseInfo)
    (r₁ r₂ : Nat) (skipSameTid skipSameTP sameTidPo itersKnownDiff : Bool) : Bool :=
  if skipSameTP && !(i == j && !itersKnownDiff &&
      (!info₁.hasLoop || (!a₁.engine && decide (a₁.syncPath.length = 2)))) then false
  else
    if !skipSameTid then true
    else if !sameTidPo then false
    else
      !a₁.engine && !a₂.engine && a₁.async == a₂.async && a₁.group == a₂.group &&
      (a₁.syncPath != a₂.syncPath || a₁.syncOrder != a₂.syncOrder ||
        (i == j &&
          (if itersKnownDiff then decide (a₁.syncPath.length = 2)
           else if info₁.hasLoop then
             decide (a₁.syncPath.length = 2) && (r₁ != r₂ || a₁.parts == 1)
           else a₁.parts == 1)))

/-- Check `exactDisj` (with optional same-thread synchronous program-order fallback `sameTidPo`). -/
def checkExactDisjRule (i j : Nat) (a₁ a₂ : SharedAccessSummary) (info₁ info₂ : AccessCaseInfo)
    (r₁ r₂ : Nat) (prof₁ prof₂ : AddrProfile) (skipSameTid skipSameTP sameTidPo : Bool)
    (itersKnownDiff : Bool) : Bool :=
  checkExactDisjHeader i j a₁ a₂ info₁ info₂ r₁ r₂ skipSameTid skipSameTP sameTidPo itersKnownDiff &&
  checkProfilesDisjoint prof₁ prof₂ a₁.bytes a₂.bytes skipSameTid skipSameTP

def checkLoopEqRule (S : DrfSummary) (gMetas : List GroupLoopMeta) (anchors : Array LoopAnchorSpec)
    (LD : LinDom3) (i j : Nat) (a₁ a₂ : SharedAccessSummary) (info₁ info₂ : AccessCaseInfo)
    (r₁ r₂ : Nat) (hc₁ hc₂ : Bool) (prof₁ prof₂ : AddrProfile) (isSingletonTid itersKnownDiff itersKnownEq : Bool) : LoopEqRule → Bool
  | .exactDisj skipSameTid skipSameTP sameTidPo =>
    checkExactDisjRule i j a₁ a₂ info₁ info₂ r₁ r₂ prof₁ prof₂ skipSameTid skipSameTP sameTidPo itersKnownDiff
  | .syncChain dir ch =>
    checkSyncChainForPair S gMetas anchors LD a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ dir ch
  | .singletonSelf =>
    i == j && isSingletonTid && itersKnownEq && a₁.parts == 1

def checkLoopPairRule (S : DrfSummary) (qMax : ℤ) (gMetas : List GroupLoopMeta) (anchors : Array LoopAnchorSpec)
    (i j : Nat) (a₁ a₂ : SharedAccessSummary) (info₁ info₂ : AccessCaseInfo)
    (r₁ r₂ : Nat) (hc₁ hc₂ : Bool) (prof₁ prof₂ : AddrProfile) (isSingletonTid : Bool) : LoopPairRule → Bool
  | .exactDisj skipSameTid skipSameTP sameTidPo =>
    checkExactDisjRule i j a₁ a₂ info₁ info₂ r₁ r₂ prof₁ prof₂ skipSameTid skipSameTP sameTidPo false
  | .syncOneDir dir ch =>
    let LD := basePairDom qMax info₁ r₁ info₂ r₂
    checkSyncChainForPair S gMetas anchors LD a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ dir ch
  | .topLoopSplit onSide2 tQ tC ltDir ltCh geDir geCh =>
    let base := basePairDom qMax info₁ r₁ info₂ r₂
    if onSide2 then
      !info₁.hasLoop && info₂.hasLoop &&
      let ldLt : LinDom3 := { base with hi2Q := tQ, hi2V1 := 0, hi2C := tC - 1 }
      let ldGe : LinDom3 := { base with lo2Q := tQ, lo2V1 := 0, lo2C := tC }
      (let empLt := LinExpr3.ltOn ⟨tQ, 0, 0, tC - 1⟩ ⟨0, 0, 0, 0⟩ base
       empLt || checkSyncChainForPair S gMetas anchors ldLt a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ ltDir ltCh) &&
      (let empGe := LinExpr3.ltOn ⟨base.hi2Q, 0, 0, base.hi2C⟩ ⟨tQ, 0, 0, tC⟩ base
       empGe || checkSyncChainForPair S gMetas anchors ldGe a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ geDir geCh)
    else
      info₁.hasLoop && !info₂.hasLoop &&
      let ldLt : LinDom3 := { base with hi1Q := tQ, hi1C := tC - 1 }
      let ldGe : LinDom3 := { base with lo1Q := tQ, lo1C := tC }
      (let empLt := LinExpr3.ltOn ⟨tQ, 0, 0, tC - 1⟩ ⟨0, 0, 0, 0⟩ base
       empLt || checkSyncChainForPair S gMetas anchors ldLt a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ ltDir ltCh) &&
      (let empGe := LinExpr3.ltOn ⟨base.hi1Q, 0, 0, base.hi1C⟩ ⟨tQ, 0, 0, tC⟩ base
       empGe || checkSyncChainForPair S gMetas anchors ldGe a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ geDir geCh)
  | .loopSplit dLo dHi fwdCh bwdCh midRules =>
    info₁.hasLoop && info₂.hasLoop &&
    let base := basePairDom qMax info₁ r₁ info₂ r₂
    -- `v₂ ≥ v₁ + (dHi + 1)` → `fwdCh` (dir = false: 1 → 2)
    let hi1CFwd := if base.hi2Q == base.hi1Q then min base.hi1C (base.hi2C - (dHi + 1)) else base.hi1C
    let ldFwd : LinDom3 := { base with hi1C := hi1CFwd, lo2Q := 0, lo2V1 := 1, lo2C := dHi + 1 }
    let empFwd := LinExpr3.ltOn ⟨base.hi2Q, 0, 0, base.hi2C⟩ ⟨0, 0, 0, dHi + 1⟩ base
    let okFwd := empFwd || checkSyncChainForPair S gMetas anchors ldFwd a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ false fwdCh
    -- `v₂ ≤ v₁ + (dLo - 1)` → `bwdCh` (dir = true: 2 → 1)
    let lo1CBwd := if base.lo2Q == base.lo1Q then max base.lo1C (base.lo2C - (dLo - 1)) else base.lo1C
    let ldBwd : LinDom3 := { base with lo1C := lo1CBwd, hi2Q := 0, hi2V1 := 1, hi2C := dLo - 1 }
    let empBwd := LinExpr3.ltOn ⟨base.hi1Q, 0, 0, base.hi1C + dLo - 1⟩ ⟨0, 0, 0, 0⟩ base
    let okBwd := empBwd || checkSyncChainForPair S gMetas anchors ldBwd a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ true bwdCh
    -- For every integer `d` with `dLo ≤ d ≤ dHi`, find `(d, rule)` in `midRules` and verify on `v₂ = v₁ + d`
    let cnt := if dLo ≤ dHi then (dHi - dLo + 1).toNat else 0
    let okMid := (List.range cnt).all fun off =>
      let d : ℤ := dLo + (off : ℤ)
      match midRules.find? (fun p => p.1 == d) with
      | none => false
      | some (_, eqRule) =>
        let ldEq : LinDom3 := { base with lo2Q := 0, lo2V1 := 1, lo2C := d, hi2Q := 0, hi2V1 := 1, hi2C := d }
        let itDiff := decide (info₁.phaseMod = info₂.phaseMod) && (decide (d ≠ 0) || decide (r₁ ≠ r₂))
        let itEq := decide (info₁.phaseMod = info₂.phaseMod) && decide (d = 0) && decide (r₁ = r₂)
        checkLoopEqRule S gMetas anchors ldEq i j a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ prof₁ prof₂ isSingletonTid itDiff itEq eqRule
    okFwd && okBwd && okMid
  | .constIterMatrix n₁ n₂ cells =>
    let base := basePairDom qMax info₁ r₁ info₂ r₂
    decide (base.hi1Q = 0 ∧ base.hi1C < (n₁ : ℤ) ∧ base.hi2Q = 0 ∧ base.hi2C < (n₂ : ℤ)) &&
    (List.range n₁).all fun v₁ =>
      (List.range n₂).all fun v₂ =>
        match cells.find? (fun c => c.1 == v₁ && c.2.1 == v₂) with
        | none => false
        | some (_, _, eqRule) =>
          let ldPt : LinDom3 :=
            { qMax := qMax
              lo1Q := 0, lo1C := (v₁ : ℤ), hi1Q := 0, hi1C := (v₁ : ℤ)
              lo2Q := 0, lo2V1 := 0, lo2C := (v₂ : ℤ), hi2Q := 0, hi2V1 := 0, hi2C := (v₂ : ℤ) }
          let itDiff :=
            if info₁.hasLoop && info₂.hasLoop then
              decide (info₁.phaseMod * v₁ + r₁ ≠ info₂.phaseMod * v₂ + r₂)
            else false
          let itEq :=
            if info₁.hasLoop && info₂.hasLoop then
              decide (info₁.phaseMod * v₁ + r₁ = info₂.phaseMod * v₂ + r₂)
            else !info₁.hasLoop && !info₂.hasLoop
          checkLoopEqRule S gMetas anchors ldPt i j a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ prof₁ prof₂ isSingletonTid itDiff itEq eqRule

/-- Check a single `AccessCaseInfo` against `S`, `guardTable`, `staticAddrs`, `caseAddrs`, and `atomsTop`. -/
def checkAccessCaseInfo (S : DrfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (fuel : Nat)
    (guardTable : Array GuardEntry) (staticAddrs caseAddrs : Array AddrEntry)
    (a : SharedAccessSummary) (info : AccessCaseInfo) : Bool :=
  match guardTable[info.guardIdx]? with
  | none => false
  | some ge =>
    symTermEq a.guard ge.guard &&
    if ge.activeTids.isEmpty then true
    else
      match S.sync.groups[info.grpIdx]? with
      | none => false
      | some g =>
        ge.activeTids.all (fun t => g.threads.contains t) &&
        decide (0 < info.phaseMod) &&
        (if !info.hasLoop then
          a.iters.isEmpty && info.phaseMod == 1
         else
          match a.iters with
          | [(0, tr)] =>
            isCtaConstAddrTerm tr &&
            decide (info.tripsQ % (info.phaseMod : ℤ) = 0) &&
            match evalSymVal D tmapVals none atomsTop fuel tr with
            | some (.aff e) => e.aX == 0 && e.aJ == 0 && e.aQ == info.tripsQ && e.aC == info.tripsC
            | _ => false
          | _ => false) &&
        info.addrRefs.length == info.phaseMod &&
        info.bboxes.length == info.phaseMod &&
        (List.range info.phaseMod).all fun r =>
          match info.addrRefs[r]?, info.bboxes[r]? with
          | some ref, some bb =>
            match lookupAddrEntry staticAddrs caseAddrs ref with
            | none => false
            | some ae =>
              symTermEq a.addr ae.addr &&
              a.parts == ae.parts &&
              ge.activeTids.all (fun t => ae.tids.contains t) &&
              (match ae.par? with
               | none => true
               | some pr => info.hasLoop && info.phaseMod % 2 == 0 && r % 2 == pr) &&
              ae.prof.bbox a.bytes == some bb
          | _, _ => false

private def forceIntK {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat n => forceNatK n fun n' => k (.ofNat n')
  | .negSucc n => forceNatK n fun n' => k (.negSucc n')

private theorem forceIntK_eq {α : Type} (z : ℤ) (k : ℤ → α) : forceIntK z k = k z := by
  cases z <;> simp [forceIntK, forceNatK_eq]

private def forceAff3K {α : Type} (e : Aff3) (k : Aff3 → α) : α :=
  forceIntK e.aX fun aX => forceIntK e.aQ fun aQ => forceIntK e.aJ fun aJ => forceIntK e.aC fun aC =>
    k ⟨aX, aQ, aJ, aC⟩

private theorem forceAff3K_eq {α : Type} (e : Aff3) (k : Aff3 → α) : forceAff3K e k = k e := by
  cases e; simp [forceAff3K, forceIntK_eq]

private def forceSymValK {α : Type} (v : SymVal) (k : SymVal → α) : α :=
  match v with
  | .aff e => forceAff3K e fun e' => k (.aff e')
  | .u32 e => forceAff3K e fun e' => k (.u32 e')
  | .par e => forceAff3K e fun e' => k (.par e')
  | .parOff o e => forceAff3K o fun o' => forceAff3K e fun e' => k (.parOff o' e')
  | .mod4 e => forceAff3K e fun e' => k (.mod4 e')
  | .slot b s => forceNatK b fun b' => forceNatK s fun s' => k (.slot b' s')
  | .anyInt => k .anyInt

private theorem forceSymValK_eq {α : Type} (v : SymVal) (k : SymVal → α) : forceSymValK v k = k v := by
  cases v <;> simp [forceSymValK, forceAff3K_eq, forceNatK_eq]

private def revForceAtoms {α : Type} :
    List (SymTerm × SymVal) → List (SymTerm × SymVal) → (List (SymTerm × SymVal) → α) → α
  | [], acc, k => k acc
  | p :: ps, acc, k => revForceAtoms ps (p :: acc) k

private theorem revForceAtoms_eq {α : Type} :
    ∀ (xs acc : List (SymTerm × SymVal)) (k : List (SymTerm × SymVal) → α),
      revForceAtoms xs acc k = k (xs.reverse ++ acc)
  | [], acc, k => by simp [revForceAtoms]
  | p :: ps, acc, k => by unfold revForceAtoms; rw [revForceAtoms_eq]; simp

private def forceAtomsK {α : Type} :
    List (SymTerm × SymVal) → List (SymTerm × SymVal) → (List (SymTerm × SymVal) → α) → α
  | [], acc, k => revForceAtoms acc [] k
  | (t, v) :: ps, acc, k => forceSymValK v fun v' => forceAtomsK ps ((t, v') :: acc) k

private theorem forceAtomsK_eq {α : Type} :
    ∀ (xs acc : List (SymTerm × SymVal)) (k : List (SymTerm × SymVal) → α),
      forceAtomsK xs acc k = k (acc.reverse ++ xs)
  | [], acc, k => by unfold forceAtomsK; rw [revForceAtoms_eq]
  | (t, v) :: ps, acc, k => by unfold forceAtomsK; rw [forceSymValK_eq, forceAtomsK_eq]; simp

private def lookupLoopAtomsCache (k : Nat × ℤ × Nat × Nat) :
    List ((Nat × ℤ × Nat × Nat) × List (SymTerm × SymVal)) → Option (List (SymTerm × SymVal))
  | [] => none
  | (k0, v) :: rest => if k0 == k then some v else lookupLoopAtomsCache k rest

private theorem lookupLoopAtomsCache_mem {k : Nat × ℤ × Nat × Nat} :
    ∀ {cache : List ((Nat × ℤ × Nat × Nat) × List (SymTerm × SymVal))} {v : List (SymTerm × SymVal)},
      lookupLoopAtomsCache k cache = some v → (k, v) ∈ cache
  | [], _, h => by cases h
  | (k0, v0) :: rest, v, h => by
    unfold lookupLoopAtomsCache at h
    split_ifs at h with heq
    · injection h with hv; subst hv
      have hk : k0 = k := beq_iff_eq.mp heq
      subst hk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupLoopAtomsCache_mem h)

/-- Check a list of `LoopAnchorSpec`s while caching strictly-forced `atomsLp` per `(tQ, tC, unrollP, phase)`. -/
def checkAnchorsCached (S : DlfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (fuel : Nat)
    (gMetas : List GroupLoopMeta) :
    List LoopAnchorSpec → List ((Nat × ℤ × Nat × Nat) × List (SymTerm × SymVal)) → Bool
  | [], _ => true
  | a :: rest, cache =>
    match S.groups[a.grpIdx]?, gMetas[a.grpIdx]? with
    | some g, some gm =>
      match splitGroupItemsWithPlace g.items with
      | none => false
      | some (pre, lp?, post) =>
        match a.sec with
        | 0 =>
          a.numAff.aJ == 0 &&
          (match pre[a.itemIdx]? with
           | some it => checkSingleSyncOpMatch D tmapVals none atomsTop fuel [] it a
           | none => false) &&
          checkAnchorsCached S D tmapVals atomsTop sharedLoop fuel gMetas rest cache
        | 1 =>
          match lp? with
          | some (placeL, _, _, body) =>
            if !(gm.hasLoop && a.phase < gm.unrollP) then false
            else
              match body[a.itemIdx]? with
              | some it =>
                let tQ : Nat := gm.tripsQ.toNat
                let tC : ℤ := max 1 gm.tripsC
                let Dlp := D.withLoop tQ tC
                let ib := some (⟨0, 0, (gm.unrollP : ℤ), (a.phase : ℤ)⟩ : Aff3)
                let key : Nat × ℤ × Nat × Nat := (tQ, tC, gm.unrollP, a.phase)
                match lookupLoopAtomsCache key cache with
                | some atomsLp =>
                  checkSingleSyncOpMatch Dlp tmapVals ib atomsLp fuel [placeL] it a &&
                  checkAnchorsCached S D tmapVals atomsTop sharedLoop fuel gMetas rest cache
                | none =>
                  match extendAtoms Dlp tmapVals ib fuel atomsTop sharedLoop with
                  | some atomsLp =>
                    forceAtomsK atomsLp [] fun atomsLp' =>
                      checkSingleSyncOpMatch Dlp tmapVals ib atomsLp' fuel [placeL] it a &&
                      checkAnchorsCached S D tmapVals atomsTop sharedLoop fuel gMetas rest ((key, atomsLp') :: cache)
                  | none => false
              | none => false
          | none => false
        | 2 =>
          a.numAff.aJ == 0 &&
          (match post[a.itemIdx]? with
           | some it => checkSingleSyncOpMatch D tmapVals none atomsTop fuel [] it a
           | none => false) &&
          checkAnchorsCached S D tmapVals atomsTop sharedLoop fuel gMetas rest cache
        | _ => false
    | _, _ => false

private theorem checkAnchorsCached_sound {S : DlfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta} :
    ∀ {anchors : List LoopAnchorSpec} {cache : List ((Nat × ℤ × Nat × Nat) × List (SymTerm × SymVal))},
      checkAnchorsCached S D tmapVals atomsTop sharedLoop fuel gMetas anchors cache = true →
      (∀ e ∈ cache,
        extendAtoms (D.withLoop e.1.1 e.1.2.1) tmapVals
          (some (⟨0, 0, (e.1.2.2.1 : ℤ), (e.1.2.2.2 : ℤ)⟩ : Aff3)) fuel atomsTop sharedLoop = some e.2) →
      ∀ a ∈ anchors, checkAnchorSpec S D tmapVals atomsTop sharedLoop fuel gMetas a = true
  | [], _, _, _, _, ha => by cases ha
  | a0 :: rest, cache, h, hcache, a, ha => by
    unfold checkAnchorsCached at h
    cases hg : S.groups[a0.grpIdx]? with
    | none => rw [hg] at h; cases h
    | some g =>
      cases hgm : gMetas[a0.grpIdx]? with
      | none => rw [hg, hgm] at h; cases h
      | some gm =>
        rw [hg, hgm] at h; dsimp only at h
        cases hsp : splitGroupItemsWithPlace g.items with
        | none => rw [hsp] at h; cases h
        | some splt =>
          rcases splt with ⟨pre, lp?, post⟩
          rw [hsp] at h; dsimp only at h
          cases hsec : a0.sec with
          | zero =>
            simp only [hsec] at h
            obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
            rcases List.mem_cons.mp ha with rfl | hmem
            · unfold checkAnchorSpec; simp only [hg, hgm, hsp, hsec]; exact h0
            · exact checkAnchorsCached_sound hrest hcache a hmem
          | succ s1 =>
            cases s1 with
            | zero =>
              simp only [hsec] at h
              cases hlp : lp? with
              | none => rw [hlp] at h; cases h
              | some lp =>
                rcases lp with ⟨placeL, gdL, trL, body⟩
                simp only [hlp] at h
                by_cases hok : (!(gm.hasLoop && decide (a0.phase < gm.unrollP))) = true
                · rw [if_pos hok] at h; cases h
                rw [if_neg hok] at h
                have hcond : (gm.hasLoop && decide (a0.phase < gm.unrollP)) = true := by
                  cases hb : (gm.hasLoop && decide (a0.phase < gm.unrollP)) <;> simp_all
                cases hit : body[a0.itemIdx]? with
                | none => rw [hit] at h; cases h
                | some it =>
                  simp only [hit] at h
                  cases hlu : lookupLoopAtomsCache (gm.tripsQ.toNat, max 1 gm.tripsC, gm.unrollP, a0.phase) cache with
                  | some atomsLp =>
                    simp only [hlu] at h
                    obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
                    have hextLp := hcache _ (lookupLoopAtomsCache_mem hlu)
                    rcases List.mem_cons.mp ha with rfl | hmem
                    · unfold checkAnchorSpec; simp only [hg, hgm, hsp, hsec, hlp, hcond, Bool.true_and, hit, hextLp]; exact h0
                    · exact checkAnchorsCached_sound hrest hcache a hmem
                  | none =>
                    simp only [hlu] at h
                    cases hext : extendAtoms (D.withLoop gm.tripsQ.toNat (max 1 gm.tripsC)) tmapVals
                        (some ⟨0, 0, (gm.unrollP : ℤ), (a0.phase : ℤ)⟩) fuel atomsTop sharedLoop with
                    | none => rw [hext] at h; cases h
                    | some atomsLp =>
                      simp only [hext, forceAtomsK_eq, List.reverse_nil, List.nil_append] at h
                      obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
                      rcases List.mem_cons.mp ha with rfl | hmem
                      · unfold checkAnchorSpec; simp only [hg, hgm, hsp, hsec, hlp, hcond, Bool.true_and, hit, hext]; exact h0
                      · refine checkAnchorsCached_sound hrest (fun e he => ?_) a hmem
                        rcases List.mem_cons.mp he with rfl | he'
                        · exact hext
                        · exact hcache e he'
            | succ s2 =>
              cases s2 with
              | zero =>
                simp only [hsec] at h
                obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
                rcases List.mem_cons.mp ha with rfl | hmem
                · unfold checkAnchorSpec; simp only [hg, hgm, hsp, hsec]; exact h0
                · exact checkAnchorsCached_sound hrest hcache a hmem
              | succ _ => simp only [hsec] at h; cases h

/-- O(n) subset check for sorted ascending `List Nat`s (structural on 1st arg `ys`, zero `WellFounded.fix`). -/
private def sortedSubsetAux : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => true
  | y :: ys, x :: xs =>
    if Nat.beq x y then sortedSubsetAux ys xs
    else if Nat.ble y x then sortedSubsetAux ys (x :: xs)
    else false

private theorem sortedSubsetAux_sound :
    ∀ (ys xs : List Nat), sortedSubsetAux ys xs = true → ∀ t ∈ xs, t ∈ ys
  | [], [], _, _, ht => by cases ht
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], _, _, ht => by cases ht
  | y :: ys, x :: xs, h, t, ht => by
    unfold sortedSubsetAux at h
    split_ifs at h with heq hle
    · have hxy : x = y := Nat.beq_eq.mp heq
      subst hxy
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sortedSubsetAux_sound ys xs h t ht')
    · exact List.mem_cons_of_mem _ (sortedSubsetAux_sound ys (x :: xs) h t ht)

/-- Fast subset check: O(n) when sorted ascending, quadratic fallback otherwise. -/
private def fastSubset (xs ys : List Nat) : Bool :=
  sortedSubsetAux ys xs || xs.all (fun t => ys.contains t)

private theorem fastSubset_sound {xs ys : List Nat} (h : fastSubset xs ys = true) :
    ∀ t ∈ xs, t ∈ ys := by
  unfold fastSubset at h
  rcases Bool.or_eq_true_iff.mp h with hs | ha
  · exact sortedSubsetAux_sound ys xs hs
  · intro t ht; exact List.contains_iff_mem.mp (List.all_eq_true.mp ha t ht)

/-- 3-level 8-way chunked lookup table (`8 × 8 = 64` per top chunk): built in two O(n)
    tail-recursive passes with ZERO closure wrapping and ≤27-step lookup in Lean 4 kernel. -/
private abbrev ChunkTable (α : Type) := List (List (List α))

private def revListK {α β : Type} : List α → List α → (List α → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => revListK xs (x :: acc) k

private theorem revListK_eq {α β : Type} : ∀ (xs acc : List α) (k : List α → β),
    revListK xs acc k = k (xs.reverse ++ acc)
  | [], acc, k => by simp [revListK]
  | x :: xs, acc, k => by
    unfold revListK; rw [revListK_eq xs (x :: acc) k]; simp [List.reverse_cons, List.append_assoc]

private def split8 {α : Type} : List α → List (List α)
  | [] => []
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
    [a0, a1, a2, a3, a4, a5, a6, a7] :: split8 rest
  | rest => [rest]

private def split8RevK {α β : Type} : List α → List (List α) → (List (List α) → β) → β
  | [], acc, k => revListK acc [] k
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, acc, k =>
    split8RevK rest ([a0, a1, a2, a3, a4, a5, a6, a7] :: acc) k
  | rest, acc, k => revListK (rest :: acc) [] k

private theorem split8RevK_eq {α β : Type} : ∀ (xs : List α) (acc : List (List α)) (k : List (List α) → β),
    split8RevK xs acc k = k (acc.reverse ++ split8 xs)
  | [], acc, k => by simp [split8RevK, split8, revListK_eq]
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, acc, k => by
    unfold split8RevK split8
    rw [split8RevK_eq rest _ k]
    simp [List.reverse_cons, List.append_assoc]
  | [a0], acc, k
  | [a0, a1], acc, k
  | [a0, a1, a2], acc, k
  | [a0, a1, a2, a3], acc, k
  | [a0, a1, a2, a3, a4], acc, k
  | [a0, a1, a2, a3, a4, a5], acc, k
  | [a0, a1, a2, a3, a4, a5, a6], acc, k => by
    simp [split8RevK, split8, revListK_eq, List.reverse_cons, List.append_assoc]

private theorem getElem?_split8 {α : Type} :
    ∀ (xs : List α) (k : Nat), ((split8 xs)[k / 8]?).bind (·[k % 8]?) = xs[k]?
  | [], _ => by simp [split8]
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, k => by
    unfold split8
    by_cases hk : k < 8
    · have hq : k / 8 = 0 := Nat.div_eq_of_lt hk
      have hr : k % 8 = k := Nat.mod_eq_of_lt hk
      rw [hq, hr]
      have hcat : a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =
          [a0, a1, a2, a3, a4, a5, a6, a7] ++ rest := rfl
      rw [hcat, List.getElem?_append_left (by simp; omega)]
      rfl
    · have hq : k / 8 = (k - 8) / 8 + 1 := by omega
      have hr : k % 8 = (k - 8) % 8 := by omega
      rw [hq, hr]
      have hcat : a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =
          [a0, a1, a2, a3, a4, a5, a6, a7] ++ rest := rfl
      rw [hcat, List.getElem?_append_right (by simp; omega)]
      simpa using getElem?_split8 rest (k - 8)
  | [a0], k
  | [a0, a1], k
  | [a0, a1, a2], k
  | [a0, a1, a2, a3], k
  | [a0, a1, a2, a3, a4], k
  | [a0, a1, a2, a3, a4, a5], k
  | [a0, a1, a2, a3, a4, a5, a6], k => by
    unfold split8
    by_cases hk : k < 8
    · rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl

private def ChunkTable.ofList {α : Type} (xs : List α) : ChunkTable α :=
  split8 (split8 xs)

private def ChunkTable.ofListK {α β : Type} (xs : List α) (k : ChunkTable α → β) : β :=
  split8RevK xs [] fun c1 => split8RevK c1 [] k

private theorem ChunkTable.ofListK_eq {α β : Type} (xs : List α) (k : ChunkTable α → β) :
    ChunkTable.ofListK xs k = k (ChunkTable.ofList xs) := by
  unfold ChunkTable.ofListK ChunkTable.ofList
  rw [split8RevK_eq, List.reverse_nil, List.nil_append, split8RevK_eq, List.reverse_nil, List.nil_append]

private def ChunkTable.get {α : Type} (t : ChunkTable α) (i : Nat) : Option α :=
  match t[Nat.div i 64]? with
  | none => none
  | some mid =>
    match mid[Nat.mod (Nat.div i 8) 8]? with
    | none => none
    | some leaf => leaf[Nat.mod i 8]?

private theorem ChunkTable.get_ofList {α : Type} (xs : List α) (i : Nat) :
    ChunkTable.get (ChunkTable.ofList xs) i = xs[i]? := by
  unfold ChunkTable.get ChunkTable.ofList
  have hdiv : Nat.div i 64 = (i / 8) / 8 := by change i / 64 = (i / 8) / 8; omega
  have h1 : (((split8 (split8 xs))[Nat.div i 64]?).bind (·[Nat.mod (Nat.div i 8) 8]?)) = (split8 xs)[i / 8]? := by
    rw [hdiv]; exact getElem?_split8 (split8 xs) (i / 8)
  have h2 : ((split8 xs)[i / 8]?).bind (·[Nat.mod i 8]?) = xs[i]? := getElem?_split8 xs i
  rw [← h2, ← h1]
  cases (split8 (split8 xs))[Nat.div i 64]? with
  | none => rfl
  | some mid =>
    dsimp only [Option.bind]
    cases mid[Nat.mod (Nat.div i 8) 8]? <;> rfl

/-- Fast O(1) chunked lookup of an `AddrEntry` in prebuilt `ChunkTable`s (`staticTable`, `caseTable`). -/
@[inline] private def lookupAddrTree (stTr caTr : ChunkTable AddrEntry) (ref : Bool × Nat) : Option AddrEntry :=
  if ref.1 then ChunkTable.get caTr ref.2 else ChunkTable.get stTr ref.2

/-- O(1) bbox check against precomputed `AddrEntry.minMax?`. -/
@[inline] private def checkMinMaxBbox (mm? : Option (ℤ × ℤ)) (bytes : Nat) (bb : ℤ × ℤ) : Bool :=
  if bytes == 0 then false
  else
    match mm? with
    | none => false
    | some (lo, hi) =>
      let hiEnd := hi + (bytes : ℤ)
      decide (0 ≤ lo && hiEnd ≤ 4294967296) && lo == bb.1 && hiEnd == bb.2

private theorem checkMinMaxBbox_sound {prof : AddrProfile} {mm? : Option (ℤ × ℤ)} {bytes : Nat} {bb : ℤ × ℤ}
    (hmm : mm? = prof.minMax) (h : checkMinMaxBbox mm? bytes bb = true) :
    prof.bbox bytes = some bb := by
  unfold checkMinMaxBbox at h
  unfold AddrProfile.bbox
  by_cases hb0 : (bytes == 0) = true
  · rw [if_pos hb0] at h; cases h
  · rw [if_neg hb0] at h ⊢
    rw [hmm] at h
    cases hpm : prof.minMax with
    | none => rw [hpm] at h; cases h
    | some p =>
      rcases p with ⟨lo, hi⟩
      rw [hpm] at h; dsimp only at h ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨h0, htop⟩, h1⟩, h2⟩ := h
      have hrng : (0 ≤ lo && hi + (bytes : ℤ) ≤ 4294967296) = true := by
        simp [h0, htop]
      rw [if_pos hrng]; congr 1; exact Prod.ext h1 h2

/-- Plain (uncached) per-access specification checked by `checkAccessListFast`. -/
private def checkAccessCaseInfoFast (S : DrfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (fuel : Nat) (sc : SimdConsts)
    (gdTr : ChunkTable GuardEntry) (stTr caTr : ChunkTable AddrEntry)
    (a : SharedAccessSummary) (info : AccessCaseInfo) : Bool :=
  match ChunkTable.get gdTr info.guardIdx with
  | none => false
  | some ge =>
    symTermEq a.guard ge.guard &&
    if ge.activeTids.isEmpty then true
    else
      match S.sync.groups[info.grpIdx]? with
      | none => false
      | some g =>
        fastSubset ge.activeTids g.threads &&
        decide (0 < info.phaseMod) &&
        (if !info.hasLoop then
          a.iters.isEmpty && info.phaseMod == 1
         else
          match a.iters with
          | [(0, tr)] =>
            isCtaConstAddrTerm tr &&
            decide (info.tripsQ % (info.phaseMod : ℤ) = 0) &&
            match evalSymVal D tmapVals none atomsTop fuel tr with
            | some (.aff e) => e.aX == 0 && e.aJ == 0 && e.aQ == info.tripsQ && e.aC == info.tripsC
            | _ => false
          | _ => false) &&
        info.addrRefs.length == info.phaseMod &&
        info.bboxes.length == info.phaseMod &&
        (List.range info.phaseMod).all fun r =>
          match info.addrRefs[r]?, info.bboxes[r]? with
          | some ref, some bb =>
            match lookupAddrTree stTr caTr ref with
            | none => false
            | some ae =>
              symTermEq a.addr ae.addr &&
              a.parts == ae.parts &&
              fastSubset ge.activeTids ae.tids &&
              (match ae.par? with
               | none => true
               | some pr => info.hasLoop && info.phaseMod % 2 == 0 && r % 2 == pr) &&
              ae.prof.checkBboxFast sc a.bytes bb
          | _, _ => false

/-- Cached trip-count check + O(1) SWAR bbox check (`ae.prof.checkBboxFast sc`). -/
private def checkAccessListFast (S : DrfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (fuel : Nat) (sc : SimdConsts)
    (gdTr : ChunkTable GuardEntry) (stTr caTr : ChunkTable AddrEntry)
    (trCache : List (SymTerm × ℤ × ℤ)) :
    List SharedAccessSummary → List AccessCaseInfo → Bool
  | [], [] => true
  | a :: as, info :: infos =>
    match ChunkTable.get gdTr info.guardIdx with
    | none => false
    | some ge =>
      symTermEq a.guard ge.guard &&
      if ge.activeTids.isEmpty then
        checkAccessListFast S D tmapVals atomsTop fuel sc gdTr stTr caTr trCache as infos
      else
        match S.sync.groups[info.grpIdx]? with
        | none => false
        | some g =>
          fastSubset ge.activeTids g.threads &&
          decide (0 < info.phaseMod) &&
          let trRes : Option (List (SymTerm × ℤ × ℤ)) :=
            if !info.hasLoop then
              if a.iters.isEmpty && info.phaseMod == 1 then some trCache else none
            else
              match a.iters with
              | [(0, tr)] =>
                if !decide (info.tripsQ % (info.phaseMod : ℤ) = 0) then none
                else
                  match trCache.find? (fun c => symTermEq tr c.1) with
                  | some (_, tq, tc) =>
                    if tq == info.tripsQ && tc == info.tripsC then some trCache else none
                  | none =>
                    if !isCtaConstAddrTerm tr then none
                    else
                      match evalSymVal D tmapVals none atomsTop fuel tr with
                      | some (.aff e) =>
                        if e.aX == 0 && e.aJ == 0 && e.aQ == info.tripsQ && e.aC == info.tripsC then
                          some ((tr, info.tripsQ, info.tripsC) :: trCache)
                        else none
                      | _ => none
              | _ => none
          match trRes with
          | none => false
          | some trCache' =>
            info.addrRefs.length == info.phaseMod &&
            info.bboxes.length == info.phaseMod &&
            ((List.range info.phaseMod).all fun r =>
              match info.addrRefs[r]?, info.bboxes[r]? with
              | some ref, some bb =>
                match lookupAddrTree stTr caTr ref with
                | none => false
                | some ae =>
                  symTermEq a.addr ae.addr &&
                  a.parts == ae.parts &&
                  fastSubset ge.activeTids ae.tids &&
                  (match ae.par? with
                   | none => true
                   | some pr => info.hasLoop && info.phaseMod % 2 == 0 && r % 2 == pr) &&
                  ae.prof.checkBboxFast sc a.bytes bb
              | _, _ => false) &&
            checkAccessListFast S D tmapVals atomsTop fuel sc gdTr stTr caTr trCache' as infos
  | _, _ => false

private theorem checkAccessListFast_sound {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {fuel : Nat} {sc : SimdConsts}
    {gdTr : ChunkTable GuardEntry} {stTr caTr : ChunkTable AddrEntry} :
    ∀ {trCache : List (SymTerm × ℤ × ℤ)} {as : List SharedAccessSummary} {infos : List AccessCaseInfo},
      (∀ c ∈ trCache, isCtaConstAddrTerm c.1 = true ∧
        ∃ e, evalSymVal D tmapVals none atomsTop fuel c.1 = some (.aff e) ∧
          e.aX = 0 ∧ e.aJ = 0 ∧ e.aQ = c.2.1 ∧ e.aC = c.2.2) →
      checkAccessListFast S D tmapVals atomsTop fuel sc gdTr stTr caTr trCache as infos = true →
      as.length = infos.length ∧
      ∀ (idx : Nat) a info, as[idx]? = some a → infos[idx]? = some info →
        checkAccessCaseInfoFast S D tmapVals atomsTop fuel sc gdTr stTr caTr a info = true
  | _, [], [], _, _ => ⟨rfl, fun _ _ _ ha => by cases ha⟩
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by cases h
  | trCache, a0 :: as, info0 :: infos, hcache, h => by
    unfold checkAccessListFast at h
    cases hge : ChunkTable.get gdTr info0.guardIdx with
    | none => rw [hge] at h; cases h
    | some ge =>
      rw [hge] at h
      obtain ⟨hgdEq, h1⟩ := Bool.and_eq_true_iff.mp h
      by_cases hemp : ge.activeTids.isEmpty = true
      · rw [if_pos hemp] at h1
        obtain ⟨hlen, hall⟩ := checkAccessListFast_sound hcache h1
        refine ⟨by simp [hlen], fun idx a info ha hi => ?_⟩
        cases idx with
        | zero =>
          simp at ha hi; subst ha hi
          unfold checkAccessCaseInfoFast; rw [hge]; dsimp only; rw [hgdEq, if_pos hemp]; rfl
        | succ idx' => exact hall idx' a info (by simpa using ha) (by simpa using hi)
      · rw [if_neg hemp] at h1
        cases hg : S.sync.groups[info0.grpIdx]? with
        | none => rw [hg] at h1; cases h1
        | some g =>
          rw [hg] at h1; dsimp only at h1
          obtain ⟨hsubPm, h3⟩ := Bool.and_eq_true_iff.mp h1
          obtain ⟨hsub, hpm⟩ := Bool.and_eq_true_iff.mp hsubPm
          have hloopRes : ∃ trCache',
              (if !info0.hasLoop then
                 if a0.iters.isEmpty && info0.phaseMod == 1 then some trCache else none
               else
                 match a0.iters with
                 | [(0, tr)] =>
                   if !decide (info0.tripsQ % (info0.phaseMod : ℤ) = 0) then none
                   else
                     match trCache.find? (fun c => symTermEq tr c.1) with
                     | some (_, tq, tc) =>
                       if tq == info0.tripsQ && tc == info0.tripsC then some trCache else none
                     | none =>
                       if !isCtaConstAddrTerm tr then none
                       else
                         match evalSymVal D tmapVals none atomsTop fuel tr with
                         | some (.aff e) =>
                           if e.aX == 0 && e.aJ == 0 && e.aQ == info0.tripsQ && e.aC == info0.tripsC then
                             some ((tr, info0.tripsQ, info0.tripsC) :: trCache)
                           else none
                         | _ => none
                 | _ => none) = some trCache' ∧
              (∀ c ∈ trCache', isCtaConstAddrTerm c.1 = true ∧
                ∃ e, evalSymVal D tmapVals none atomsTop fuel c.1 = some (.aff e) ∧
                  e.aX = 0 ∧ e.aJ = 0 ∧ e.aQ = c.2.1 ∧ e.aC = c.2.2) ∧
              (if !info0.hasLoop then
                 a0.iters.isEmpty && info0.phaseMod == 1
               else
                 match a0.iters with
                 | [(0, tr)] =>
                   isCtaConstAddrTerm tr &&
                   decide (info0.tripsQ % (info0.phaseMod : ℤ) = 0) &&
                   match evalSymVal D tmapVals none atomsTop fuel tr with
                   | some (.aff e) => e.aX == 0 && e.aJ == 0 && e.aQ == info0.tripsQ && e.aC == info0.tripsC
                   | _ => false
                 | _ => false) = true := by
            cases hlp : info0.hasLoop with
            | false =>
              rw [hlp] at h3; simp only [Bool.not_false, ↓reduceIte] at h3 ⊢
              by_cases hc : (a0.iters.isEmpty && info0.phaseMod == 1) = true
              · rw [if_pos hc] at h3 ⊢; exact ⟨trCache, rfl, hcache, hc⟩
              · rw [if_neg hc] at h3; cases h3
            | true =>
              rw [hlp] at h3; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
              cases hit : a0.iters with
              | nil => rw [hit] at h3; simp at h3
              | cons p0 rest =>
                cases rest with
                | cons _ _ => rw [hit] at h3; simp at h3
                | nil =>
                  rcases p0 with ⟨d0, tr⟩
                  cases d0 with
                  | succ _ => rw [hit] at h3; simp at h3
                  | zero =>
                    rw [hit] at h3; simp only at h3 ⊢
                    by_cases hdvd : decide (info0.tripsQ % (info0.phaseMod : ℤ) = 0) = true
                    · rw [hdvd] at h3 ⊢; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                      cases hfind : trCache.find? (fun c => symTermEq tr c.1) with
                      | some c =>
                        rw [hfind] at h3
                        rcases c with ⟨tr', tq, tc⟩; dsimp only at h3
                        by_cases heq : (tq == info0.tripsQ && tc == info0.tripsC) = true
                        · rw [if_pos heq] at h3
                          have hmem := List.mem_of_find?_eq_some hfind
                          have hsym := List.find?_some hfind
                          have htrEq : tr = tr' := (symTermEq_iff tr tr').mp hsym
                          subst htrEq
                          obtain ⟨hconst, e, hev, heX, heJ, heQ, heC⟩ := hcache (tr, tq, tc) hmem
                          obtain ⟨hqE, hcE⟩ := Bool.and_eq_true_iff.mp heq
                          have hq' := beq_iff_eq.mp hqE
                          have hc' := beq_iff_eq.mp hcE
                          refine ⟨trCache, ?_, hcache, ?_⟩
                          · simp [hfind, heq]
                          · simp [hconst, hev, heX, heJ, heQ, heC, hq', hc']
                        · rw [if_neg heq] at h3; cases h3
                      | none =>
                        rw [hfind] at h3
                        by_cases hconst : isCtaConstAddrTerm tr = true
                        · rw [hconst] at h3; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                          cases hev : evalSymVal D tmapVals none atomsTop fuel tr with
                          | none => rw [hev] at h3; cases h3
                          | some sv =>
                            cases sv with
                            | aff e =>
                              rw [hev] at h3; dsimp only at h3
                              by_cases hok : (e.aX == 0 && e.aJ == 0 && e.aQ == info0.tripsQ && e.aC == info0.tripsC) = true
                              · rw [if_pos hok] at h3
                                refine ⟨(tr, info0.tripsQ, info0.tripsC) :: trCache, ?_, ?_, ?_⟩
                                · simp [hfind, hconst, hev, hok]
                                · intro c hc
                                  rcases List.mem_cons.mp hc with rfl | hcm
                                  · simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                    exact ⟨hconst, e, hev, hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩
                                  · exact hcache c hcm
                                · simp [hconst, hev, hok]
                              · rw [if_neg hok] at h3; cases h3
                            | _ => rw [hev] at h3; cases h3
                        · have hcf : isCtaConstAddrTerm tr = false := Bool.eq_false_iff.mpr hconst
                          rw [hcf] at h3; simp at h3
                    · have hdvdf : decide (info0.tripsQ % (info0.phaseMod : ℤ) = 0) = false := Bool.eq_false_iff.mpr hdvd
                      rw [hdvdf] at h3; simp at h3
          obtain ⟨trCache', htrResEq, hcache', hloopPlain⟩ := hloopRes
          rw [htrResEq] at h3; dsimp only at h3
          obtain ⟨hrest0, hrest⟩ := Bool.and_eq_true_iff.mp h3
          obtain ⟨hrest1, hphaseAll⟩ := Bool.and_eq_true_iff.mp hrest0
          obtain ⟨hrefLen, hbbLen⟩ := Bool.and_eq_true_iff.mp hrest1
          obtain ⟨hlen, hall⟩ := checkAccessListFast_sound hcache' hrest
          refine ⟨by simp [hlen], fun idx a info ha hi => ?_⟩
          cases idx with
          | zero =>
            simp at ha hi; subst ha hi
            unfold checkAccessCaseInfoFast
            rw [hge]; dsimp only; rw [hgdEq, if_neg hemp, hg]; dsimp only
            simp only [hsub, hpm, hloopPlain, hrefLen, hbbLen, hphaseAll, Bool.and_true, Bool.true_and]
          | succ idx' => exact hall idx' a info (by simpa using ha) (by simpa using hi)

/-- Precomputed per-`PhaseItem` SIMD bitmask cache eliminating redundant `simdPartsMaskGo` scans across `exactDisj` pairs. -/
private structure SimdMaskCache where
  base     : Nat
  bytes    : Nat
  mask     : Nat
  distinct : Bool
  isSingle : Bool

private def SimdMaskCache.Valid (stTr caTr : ChunkTable AddrEntry) (a : SharedAccessSummary)
    (info : AccessCaseInfo) (r : Nat) (c : SimdMaskCache) : Prop :=
  ∃ ref ae vs tids,
    info.addrRefs[r]? = some ref ∧
    lookupAddrTree stTr caTr ref = some ae ∧
    ae.prof = .simdParts vs tids c.isSingle ∧
    c.bytes = a.bytes ∧ 0 < c.bytes ∧
    simdPartsMaskGo c.base c.bytes 8192 c.distinct tids 0 vs = some c.mask

private def mkSimdMaskCache (stTr caTr : ChunkTable AddrEntry) (a : SharedAccessSummary)
    (info : AccessCaseInfo) (r : Nat) (bbLo : ℤ) : Option SimdMaskCache :=
  if Nat.beq a.bytes 0 then none
  else
    match info.addrRefs[r]? with
    | none => none
    | some ref =>
      match lookupAddrTree stTr caTr ref with
      | none => none
      | some ae =>
        match ae.prof with
        | .simdParts vs tids isSingle =>
          let b0 := if bbLo ≤ 0 then 0 else bbLo.toNat
          let base := Nat.sub b0 (Nat.mod b0 4096)
          match simdPartsMaskGo base a.bytes 8192 true tids 0 vs with
          | some m => some ⟨base, a.bytes, m, true, isSingle⟩
          | none =>
            match simdPartsMaskGo base a.bytes 8192 false tids 0 vs with
            | some m => some ⟨base, a.bytes, m, false, isSingle⟩
            | none => none
        | _ => none

private theorem mkSimdMaskCache_valid {stTr caTr : ChunkTable AddrEntry} {a : SharedAccessSummary}
    {info : AccessCaseInfo} {r : Nat} {bbLo : ℤ} {c : SimdMaskCache}
    (h : mkSimdMaskCache stTr caTr a info r bbLo = some c) :
    c.Valid stTr caTr a info r := by
  unfold mkSimdMaskCache at h
  by_cases hb0 : Nat.beq a.bytes 0 = true
  · rw [if_pos hb0] at h; cases h
  · rw [if_neg hb0] at h
    have hbPos : 0 < a.bytes := by
      cases hq : a.bytes with
      | zero => exfalso; apply hb0; simp [hq]
      | succ n => omega
    cases href : info.addrRefs[r]? with
    | none => rw [href] at h; cases h
    | some ref =>
      rw [href] at h; dsimp only at h
      cases hae : lookupAddrTree stTr caTr ref with
      | none => rw [hae] at h; cases h
      | some ae =>
        rw [hae] at h; dsimp only at h
        cases hprof : ae.prof with
        | constAddr _ | byTid _ | byTidPart _ => rw [hprof] at h; cases h
        | simdParts vs tids isSingle =>
          rw [hprof] at h; dsimp only at h
          set b0 := if bbLo ≤ 0 then 0 else bbLo.toNat
          set base := Nat.sub b0 (Nat.mod b0 4096)
          cases hm1 : simdPartsMaskGo base a.bytes 8192 true tids 0 vs with
          | some m =>
            rw [hm1] at h; injection h with hc; subst hc
            exact ⟨ref, ae, vs, tids, href, hae, hprof, rfl, hbPos, hm1⟩
          | none =>
            rw [hm1] at h; dsimp only at h
            cases hm2 : simdPartsMaskGo base a.bytes 8192 false tids 0 vs with
            | some m =>
              rw [hm2] at h; injection h with hc; subst hc
              exact ⟨ref, ae, vs, tids, href, hae, hprof, rfl, hbPos, hm2⟩
            | none => rw [hm2] at h; cases h

private def checkCachedSimdDisjoint (sameItem : Bool) (c₁ c₂ : SimdMaskCache) (bytes₁ bytes₂ : Nat)
    (skipSameTid skipSameTP : Bool) : Bool :=
  if Nat.beq bytes₁ 0 || !Nat.beq bytes₁ bytes₂ || !Nat.beq c₁.bytes bytes₁ || !Nat.beq c₂.bytes bytes₂ then false
  else if sameItem && (skipSameTid || (skipSameTP && !c₁.isSingle)) then
    c₁.distinct
  else if Nat.beq c₁.base c₂.base then
    Nat.beq (Nat.land c₁.mask c₂.mask) 0
  else if Nat.ble c₁.base c₂.base then
    let d := Nat.sub c₂.base c₁.base
    Nat.beq (Nat.mod d bytes₁) 0 &&
    Nat.beq (Nat.land c₁.mask (Nat.shiftLeft c₂.mask (Nat.div d bytes₁))) 0
  else
    let d := Nat.sub c₁.base c₂.base
    Nat.beq (Nat.mod d bytes₁) 0 &&
    Nat.beq (Nat.land (Nat.shiftLeft c₁.mask (Nat.div d bytes₁)) c₂.mask) 0

private theorem disjointMod_of_checkCachedSimdDisjoint
    {stTr caTr : ChunkTable AddrEntry} {a₁ a₂ : SharedAccessSummary}
    {info₁ info₂ : AccessCaseInfo} {r₁ r₂ : Nat} {ref₁ ref₂ : Bool × Nat}
    {ae₁ ae₂ : AddrEntry} {c₁ c₂ : SimdMaskCache}
    {sameItem skipSameTid skipSameTP : Bool} {t₁ p₁ t₂ p₂ : Nat} {z₁ z₂ : ℤ}
    (href₁ : info₁.addrRefs[r₁]? = some ref₁) (hae₁ : lookupAddrTree stTr caTr ref₁ = some ae₁)
    (href₂ : info₂.addrRefs[r₂]? = some ref₂) (hae₂ : lookupAddrTree stTr caTr ref₂ = some ae₂)
    (hv₁ : c₁.Valid stTr caTr a₁ info₁ r₁) (hv₂ : c₂.Valid stTr caTr a₂ info₂ r₂)
    (hsame : sameItem = true → ae₁.prof = ae₂.prof)
    (hchk : checkCachedSimdDisjoint sameItem c₁ c₂ a₁.bytes a₂.bytes skipSameTid skipSameTP = true)
    (hc₁ : ae₁.prof.Contains t₁ p₁ z₁) (hc₂ : ae₂.prof.Contains t₂ p₂ z₂)
    (hneT : skipSameTid = true → t₁ ≠ t₂)
    (hneTP : skipSameTP = true → (t₁, p₁) ≠ (t₂, p₂)) :
    DisjointMod 4294967296 z₁ a₁.bytes z₂ a₂.bytes := by
  obtain ⟨ref₁', ae₁', vs₁, tids₁, hr1', ha1', hpr1, hby1, hbPos1, hmask1⟩ := hv₁
  obtain ⟨ref₂', ae₂', vs₂, tids₂, hr2', ha2', hpr2, hby2, hbPos2, hmask2⟩ := hv₂
  rw [href₁, Option.some.injEq] at hr1'; subst hr1'
  rw [hae₁, Option.some.injEq] at ha1'; subst ha1'
  rw [href₂, Option.some.injEq] at hr2'; subst hr2'
  rw [hae₂, Option.some.injEq] at ha2'; subst ha2'
  unfold checkCachedSimdDisjoint at hchk
  by_cases hbad : (Nat.beq a₁.bytes 0 || !Nat.beq a₁.bytes a₂.bytes || !Nat.beq c₁.bytes a₁.bytes || !Nat.beq c₂.bytes a₂.bytes) = true
  · rw [if_pos hbad] at hchk; cases hchk
  · rw [if_neg hbad] at hchk
    have hbEq : a₁.bytes = a₂.bytes := by
      cases h : Nat.beq a₁.bytes a₂.bytes with
      | true => exact Nat.eq_of_beq_eq_true h
      | false => exfalso; apply hbad; simp [h]
    rw [← hbEq]; rw [← hbEq] at hby2
    rw [hby1] at hmask1; rw [hby2] at hmask2
    rw [hpr1] at hc₁; rw [hpr2] at hc₂
    obtain ⟨v₁, hv1Get, ht1Mem, rfl⟩ := hc₁
    obtain ⟨v₂, hv2Get, ht2Mem, rfl⟩ := hc₂
    have hget1 : vs₁[if c₁.isSingle then 0 else p₁]? = some v₁ := by
      cases hc : c₁.isSingle <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv1Get ⊢ <;> exact hv1Get
    have hget2 : vs₂[if c₂.isSingle then 0 else p₂]? = some v₂ := by
      cases hc : c₂.isSingle <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv2Get ⊢ <;> exact hv2Get
    have hs1 := simdPartsMaskGo_sound vs₁ 0 c₁.mask hmask1
    have hs2 := simdPartsMaskGo_sound vs₂ 0 c₂.mask hmask2
    have ⟨hlo1, htop1, hmod1, hbit1⟩ := hs1.2.1 _ v₁ hget1 t₁ ht1Mem
    have ⟨hlo2, htop2, hmod2, hbit2⟩ := hs2.2.1 _ v₂ hget2 t₂ ht2Mem
    by_cases hself : (sameItem && (skipSameTid || (skipSameTP && !c₁.isSingle))) = true
    · rw [if_pos hself] at hchk
      obtain ⟨hsameT, hskOr⟩ := Bool.and_eq_true_iff.mp hself
      have hprofEq := hsame hsameT
      rw [hpr1, hpr2] at hprofEq
      injection hprofEq with hvsEq htidsEq hisEq
      subst hvsEq; subst htidsEq; rw [← hisEq] at hget2
      have hpairNe : t₁ ≠ t₂ ∨ (if c₁.isSingle then 0 else p₁) ≠ (if c₁.isSingle then 0 else p₂) := by
        rcases Bool.or_eq_true_iff.mp hskOr with hskT | hskTP
        · exact Or.inl (hneT hskT)
        · obtain ⟨hskTP', hns⟩ := Bool.and_eq_true_iff.mp hskTP
          have hisF : c₁.isSingle = false := Bool.eq_false_iff.mpr (by simpa using hns)
          have htp := hneTP hskTP'
          by_cases ht : t₁ = t₂
          · right; simp only [hisF, Bool.false_eq_true, ↓reduceIte]
            intro hp; exact htp (Prod.ext ht hp)
          · exact Or.inl ht
      have ⟨hlo2', htop2', hmod2', _⟩ := hs1.2.1 _ v₂ hget2 t₂ ht2Mem
      have hne := (hs1.2.2 hchk).2 _ v₁ _ v₂ t₁ t₂ hget1 hget2 ht1Mem ht2Mem hpairNe
      exact disjointMod_of_aligned_slots (by omega) hlo1 htop1 hmod1 hlo2' htop2' hmod2' hne
    · rw [if_neg hself] at hchk
      by_cases hbeq : Nat.beq c₁.base c₂.base = true
      · rw [if_pos hbeq] at hchk
        have hbaseEq : c₁.base = c₂.base := Nat.eq_of_beq_eq_true hbeq
        have hland0 : c₁.mask &&& c₂.mask = 0 := Nat.eq_of_beq_eq_true hchk
        have hne : (simdLane v₁ t₁ - c₁.base) / a₁.bytes ≠ (simdLane v₂ t₂ - c₁.base) / a₁.bytes := by
          intro hq
          have h0 := congrArg (fun n => n.testBit ((simdLane v₁ t₁ - c₁.base) / a₁.bytes)) hland0
          rw [Nat.testBit_and, hbit1, hq, hbaseEq, hbit2] at h0; simp at h0
        exact disjointMod_of_aligned_slots (by omega) hlo1 htop1 hmod1 (by omega) htop2 (by rw [hbaseEq]; exact hmod2) hne
      · rw [if_neg hbeq] at hchk
        by_cases hble : Nat.ble c₁.base c₂.base = true
        · rw [if_pos hble] at hchk
          have hle : c₁.base ≤ c₂.base := Nat.le_of_ble_eq_true hble
          obtain ⟨hmodDB, hlandB⟩ := Bool.and_eq_true_iff.mp hchk
          have hmodD : (c₂.base - c₁.base) % a₁.bytes = 0 := Nat.eq_of_beq_eq_true hmodDB
          have hland0 : c₁.mask &&& (c₂.mask <<< ((c₂.base - c₁.base) / a₁.bytes)) = 0 := Nat.eq_of_beq_eq_true hlandB
          set sh := (c₂.base - c₁.base) / a₁.bytes
          have hdEq : c₂.base - c₁.base = sh * a₁.bytes := by
            have hdm := Nat.div_add_mod (c₂.base - c₁.base) a₁.bytes
            rw [hmodD, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
          have hdiffEq : simdLane v₂ t₂ - c₁.base = (simdLane v₂ t₂ - c₂.base) + sh * a₁.bytes := by omega
          have hmod2' : (simdLane v₂ t₂ - c₁.base) % a₁.bytes = 0 := by
            rw [hdiffEq, Nat.add_mul_mod_self_right]; exact hmod2
          have hq2Eq : (simdLane v₂ t₂ - c₁.base) / a₁.bytes = (simdLane v₂ t₂ - c₂.base) / a₁.bytes + sh := by
            rw [hdiffEq, Nat.add_mul_div_right _ _ (by omega)]
          have hne : (simdLane v₁ t₁ - c₁.base) / a₁.bytes ≠ (simdLane v₂ t₂ - c₁.base) / a₁.bytes := by
            intro hq
            have h0 := congrArg (fun n => n.testBit ((simdLane v₁ t₁ - c₁.base) / a₁.bytes)) hland0
            rw [Nat.testBit_and, hbit1, hq, hq2Eq, Nat.testBit_shiftLeft] at h0
            have hge : sh ≤ (simdLane v₂ t₂ - c₂.base) / a₁.bytes + sh := Nat.le_add_left _ _
            have hsub : (simdLane v₂ t₂ - c₂.base) / a₁.bytes + sh - sh = (simdLane v₂ t₂ - c₂.base) / a₁.bytes := Nat.add_sub_cancel _ _
            simp [hge, hsub, hbit2] at h0
          exact disjointMod_of_aligned_slots (by omega) hlo1 htop1 hmod1 (by omega) htop2 hmod2' hne
        · rw [if_neg hble] at hchk
          have hgt : c₂.base ≤ c₁.base := by
            by_contra hlt; exact hble (Nat.ble_eq.mpr (by omega))
          obtain ⟨hmodDB, hlandB⟩ := Bool.and_eq_true_iff.mp hchk
          have hmodD : (c₁.base - c₂.base) % a₁.bytes = 0 := Nat.eq_of_beq_eq_true hmodDB
          have hland0 : (c₁.mask <<< ((c₁.base - c₂.base) / a₁.bytes)) &&& c₂.mask = 0 := Nat.eq_of_beq_eq_true hlandB
          set sh := (c₁.base - c₂.base) / a₁.bytes
          have hdEq : c₁.base - c₂.base = sh * a₁.bytes := by
            have hdm := Nat.div_add_mod (c₁.base - c₂.base) a₁.bytes
            rw [hmodD, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
          have hdiffEq : simdLane v₁ t₁ - c₂.base = (simdLane v₁ t₁ - c₁.base) + sh * a₁.bytes := by omega
          have hmod1' : (simdLane v₁ t₁ - c₂.base) % a₁.bytes = 0 := by
            rw [hdiffEq, Nat.add_mul_mod_self_right]; exact hmod1
          have hq1Eq : (simdLane v₁ t₁ - c₂.base) / a₁.bytes = (simdLane v₁ t₁ - c₁.base) / a₁.bytes + sh := by
            rw [hdiffEq, Nat.add_mul_div_right _ _ (by omega)]
          have hne : (simdLane v₁ t₁ - c₂.base) / a₁.bytes ≠ (simdLane v₂ t₂ - c₂.base) / a₁.bytes := by
            intro hq
            have h0 := congrArg (fun n => n.testBit ((simdLane v₂ t₂ - c₂.base) / a₁.bytes)) hland0
            rw [Nat.testBit_and, hbit2, ← hq, hq1Eq, Nat.testBit_shiftLeft] at h0
            have hge : sh ≤ (simdLane v₁ t₁ - c₁.base) / a₁.bytes + sh := Nat.le_add_left _ _
            have hsub : (simdLane v₁ t₁ - c₁.base) / a₁.bytes + sh - sh = (simdLane v₁ t₁ - c₁.base) / a₁.bytes := Nat.add_sub_cancel _ _
            simp [hge, hsub, hbit1] at h0
          exact disjointMod_of_aligned_slots (by omega) (by omega) htop1 hmod1' hlo2 htop2 hmod2 hne

private def collectExactMaskAux (rlTr : ChunkTable LoopPairRule) : Nat → List (List Nat) → Nat → Nat
  | _, [], acc => acc
  | i, bkt :: rest, acc =>
    let acc' := bkt.foldl (fun m code =>
      match ChunkTable.get rlTr (code / 65536) with
      | some (.exactDisj _ _ _) =>
        let j := ((code % 65536) / 4) / 4
        Nat.lor (Nat.lor m (Nat.shiftLeft 1 i)) (Nat.shiftLeft 1 j)
      | _ => m) acc
    collectExactMaskAux rlTr (Nat.add i 1) rest acc'

/-- Active non-dead phase item for O(N log N) bounding-box sweep-line pair checking. -/
private structure PhaseItem where
  idx       : Nat
  phase     : Nat
  a         : SharedAccessSummary
  info      : AccessCaseInfo
  ge        : GuardEntry
  hasCopyOp : Bool
  bbLo      : ℤ
  bbHi      : ℤ
  bucket    : List Nat
  mask?     : Option SimdMaskCache

private def addPhasesAux (stTr caTr : ChunkTable AddrEntry) (exactMask : Nat)
    (qMax : ℤ) (i : Nat) (a : SharedAccessSummary) (info : AccessCaseInfo)
    (ge : GuardEntry) (hasCopyOp : Bool) (bucket : List Nat) : Nat → List (ℤ × ℤ) → List PhaseItem → List PhaseItem
  | _, [], ps => ps
  | r, bb :: bbs, ps =>
    if isPhaseDead qMax info r then addPhasesAux stTr caTr exactMask qMax i a info ge hasCopyOp bucket (Nat.add r 1) bbs ps
    else
      let m? := if exactMask.testBit i then mkSimdMaskCache stTr caTr a info r bb.1 else none
      addPhasesAux stTr caTr exactMask qMax i a info ge hasCopyOp bucket (Nat.add r 1) bbs
        ({ idx := i, phase := r, a, info, ge, hasCopyOp, bbLo := bb.1, bbHi := bb.2, bucket, mask? := m? } :: ps)

private theorem addPhasesAux_mem {stTr caTr : ChunkTable AddrEntry} {exactMask : Nat}
    {qMax : ℤ} {i : Nat} {a : SharedAccessSummary} {info : AccessCaseInfo}
    {ge : GuardEntry} {hasCopyOp : Bool} {bucket : List Nat} :
    ∀ {r0 : Nat} {bbs : List (ℤ × ℤ)} {ps : List PhaseItem} {x : PhaseItem},
      x ∈ ps → x ∈ addPhasesAux stTr caTr exactMask qMax i a info ge hasCopyOp bucket r0 bbs ps
  | _, [], _, _, hx => hx
  | r0, bb :: bbs, ps, x, hx => by
    unfold addPhasesAux
    by_cases hdead : isPhaseDead qMax info r0 = true
    · rw [if_pos hdead]; exact addPhasesAux_mem hx
    · rw [if_neg hdead]; exact addPhasesAux_mem (List.mem_cons_of_mem _ hx)

private theorem addPhasesAux_get {stTr caTr : ChunkTable AddrEntry} {exactMask : Nat}
    {qMax : ℤ} {i : Nat} {a : SharedAccessSummary} {info : AccessCaseInfo}
    {ge : GuardEntry} {hasCopyOp : Bool} {bucket : List Nat} :
    ∀ {r0 : Nat} {bbs : List (ℤ × ℤ)} {ps : List PhaseItem} {r : Nat} {bb : ℤ × ℤ},
      r0 ≤ r → bbs[r - r0]? = some bb → isPhaseDead qMax info r = false →
      ∃ m?, (∀ c, m? = some c → c.Valid stTr caTr a info r) ∧
        { idx := i, phase := r, a, info, ge, hasCopyOp, bbLo := bb.1, bbHi := bb.2, bucket, mask? := m? } ∈
          addPhasesAux stTr caTr exactMask qMax i a info ge hasCopyOp bucket r0 bbs ps
  | _, [], _, _, _, _, hget, _ => by cases hget
  | r0, bb0 :: bbs, ps, r, bb, hle, hget, hnd => by
    unfold addPhasesAux
    by_cases heq : r = r0
    · subst heq
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      rw [hnd]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨if exactMask.testBit i then mkSimdMaskCache stTr caTr a info r bb0.1 else none, ?_,
        addPhasesAux_mem List.mem_cons_self⟩
      intro c hc
      by_cases hbit : exactMask.testBit i = true
      · rw [if_pos hbit] at hc; exact mkSimdMaskCache_valid hc
      · rw [if_neg hbit] at hc; cases hc
    · have hgt : r0 < r := by omega
      have hsub : r - r0 = (r - (r0 + 1)) + 1 := by omega
      rw [hsub] at hget
      by_cases hdead : isPhaseDead qMax info r0 = true
      · rw [if_pos hdead]
        exact addPhasesAux_get (by change r0 + 1 ≤ r; omega) (by simpa using hget) hnd
      · rw [if_neg hdead]
        exact addPhasesAux_get (by change r0 + 1 ≤ r; omega) (by simpa using hget) hnd

private def collectPhaseItemsAux (S : DlfSummary) (qMax : ℤ) (gdTr : ChunkTable GuardEntry)
    (stTr caTr : ChunkTable AddrEntry) (exactMask : Nat) :
    Nat → List SharedAccessSummary → List AccessCaseInfo → List (List Nat) → List PhaseItem → Option (List PhaseItem)
  | _, [], [], _, acc => some acc
  | i, a :: as, info :: infos, buckets, acc =>
    let (bucket, bRest) := match buckets with | b :: bs => (b, bs) | [] => ([], [])
    match ChunkTable.get gdTr info.guardIdx with
    | none => none
    | some ge =>
      if ge.activeTids.isEmpty then
        collectPhaseItemsAux S qMax gdTr stTr caTr exactMask (Nat.add i 1) as infos bRest acc
      else
        if a.engine && !a.donePath.isEmpty && S.hasCopyOpAt a.group a.syncPath then
          let acc' := addPhasesAux stTr caTr exactMask qMax i a info ge true bucket 0 info.bboxes acc
          collectPhaseItemsAux S qMax gdTr stTr caTr exactMask (Nat.add i 1) as infos bRest acc'
        else
          let acc' := addPhasesAux stTr caTr exactMask qMax i a info ge false bucket 0 info.bboxes acc
          collectPhaseItemsAux S qMax gdTr stTr caTr exactMask (Nat.add i 1) as infos bRest acc'
  | _, _, _, _, _ => none

private theorem collectPhaseItemsAux_mem {S : DlfSummary} {qMax : ℤ} {gdTr : ChunkTable GuardEntry}
    {stTr caTr : ChunkTable AddrEntry} {exactMask : Nat} :
    ∀ {i0 : Nat} {as : List SharedAccessSummary} {infos : List AccessCaseInfo}
      {bs : List (List Nat)} {acc res : List PhaseItem} {x : PhaseItem},
      collectPhaseItemsAux S qMax gdTr stTr caTr exactMask i0 as infos bs acc = some res →
      x ∈ acc → x ∈ res
  | _, [], [], _, _, _, _, h, hx => by
    unfold collectPhaseItemsAux at h; injection h with h'; subst h'; exact hx
  | _, [], _ :: _, _, _, _, _, h, _ | _, _ :: _, [], _, _, _, _, h, _ => by cases h
  | i0, a :: as, info :: infos, bs, acc, res, x, h, hx => by
    unfold collectPhaseItemsAux at h
    cases hge : ChunkTable.get gdTr info.guardIdx with
    | none => rw [hge] at h; cases h
    | some ge =>
      rw [hge] at h; dsimp only at h
      split_ifs at h
      · exact collectPhaseItemsAux_mem h hx
      · exact collectPhaseItemsAux_mem h (addPhasesAux_mem hx)
      · exact collectPhaseItemsAux_mem h (addPhasesAux_mem hx)

private theorem collectPhaseItemsAux_get {S : DlfSummary} {qMax : ℤ} {gdTr : ChunkTable GuardEntry}
    {stTr caTr : ChunkTable AddrEntry} {exactMask : Nat} :
    ∀ {i0 : Nat} {as : List SharedAccessSummary} {infos : List AccessCaseInfo}
      {bs : List (List Nat)} {acc res : List PhaseItem}
      {i r : Nat} {a : SharedAccessSummary} {info : AccessCaseInfo} {ge : GuardEntry} {bb : ℤ × ℤ},
      collectPhaseItemsAux S qMax gdTr stTr caTr exactMask i0 as infos bs acc = some res →
      i0 ≤ i → as[i - i0]? = some a → infos[i - i0]? = some info →
      ChunkTable.get gdTr info.guardIdx = some ge → ge.activeTids.isEmpty = false →
      info.bboxes[r]? = some bb → isPhaseDead qMax info r = false →
      ∃ bucket m?, (∀ c, m? = some c → c.Valid stTr caTr a info r) ∧
        ({ idx := i, phase := r, a, info, ge, hasCopyOp := (a.engine && !a.donePath.isEmpty && S.hasCopyOpAt a.group a.syncPath), bbLo := bb.1, bbHi := bb.2, bucket, mask? := m? } : PhaseItem) ∈ res
  | _, [], [], _, _, _, _, _, _, _, _, _, _, _, ha, _, _, _, _, _ => by cases ha
  | _, [], _ :: _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _
  | _, _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by cases h
  | i0, a0 :: as, info0 :: infos, bs, acc, res, i, r, a, info, ge, bb, h, hle, ha, hi, hge, hne, hbb, hnd => by
    unfold collectPhaseItemsAux at h
    by_cases heq : i = i0
    · subst heq
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ha hi
      subst ha hi
      rw [hge] at h; dsimp only at h
      rw [hne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcp : (a0.engine && !a0.donePath.isEmpty && S.hasCopyOpAt a0.group a0.syncPath) = true
      · rw [if_pos hcp] at h; rw [hcp]
        cases bs with
        | nil =>
          obtain ⟨m?, hmOk, hmem⟩ := addPhasesAux_get (stTr := stTr) (caTr := caTr) (exactMask := exactMask) (Nat.zero_le r) (by simpa using hbb) hnd
          exact ⟨[], m?, hmOk, collectPhaseItemsAux_mem h hmem⟩
        | cons b bs' =>
          obtain ⟨m?, hmOk, hmem⟩ := addPhasesAux_get (stTr := stTr) (caTr := caTr) (exactMask := exactMask) (Nat.zero_le r) (by simpa using hbb) hnd
          exact ⟨b, m?, hmOk, collectPhaseItemsAux_mem h hmem⟩
      · have hcpf : (a0.engine && !a0.donePath.isEmpty && S.hasCopyOpAt a0.group a0.syncPath) = false :=
          Bool.eq_false_iff.mpr hcp
        rw [if_neg hcp] at h; rw [hcpf]
        cases bs with
        | nil =>
          obtain ⟨m?, hmOk, hmem⟩ := addPhasesAux_get (stTr := stTr) (caTr := caTr) (exactMask := exactMask) (Nat.zero_le r) (by simpa using hbb) hnd
          exact ⟨[], m?, hmOk, collectPhaseItemsAux_mem h hmem⟩
        | cons b bs' =>
          obtain ⟨m?, hmOk, hmem⟩ := addPhasesAux_get (stTr := stTr) (caTr := caTr) (exactMask := exactMask) (Nat.zero_le r) (by simpa using hbb) hnd
          exact ⟨b, m?, hmOk, collectPhaseItemsAux_mem h hmem⟩
    · have hgt : i0 < i := by omega
      have hsub : i - i0 = (i - (i0 + 1)) + 1 := by omega
      rw [hsub] at ha hi
      cases hge0 : ChunkTable.get gdTr info0.guardIdx with
      | none => rw [hge0] at h; cases h
      | some ge0 =>
        rw [hge0] at h; dsimp only at h
        split_ifs at h
        · exact collectPhaseItemsAux_get h (by change i0 + 1 ≤ i; omega) (by simpa using ha) (by simpa using hi) hge hne hbb hnd
        · exact collectPhaseItemsAux_get h (by change i0 + 1 ≤ i; omega) (by simpa using ha) (by simpa using hi) hge hne hbb hnd
        · exact collectPhaseItemsAux_get h (by change i0 + 1 ≤ i; omega) (by simpa using ha) (by simpa using hi) hge hne hbb hnd

private def mergePhasesAux : Nat → List PhaseItem → List PhaseItem → List PhaseItem
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if decide (x.bbLo ≤ y.bbLo) then x :: mergePhasesAux fuel xs (y :: ys)
    else y :: mergePhasesAux fuel (x :: xs) ys

private theorem mem_mergePhasesAux {x : PhaseItem} : ∀ (fuel : Nat) (xs ys : List PhaseItem),
    x ∈ xs ∨ x ∈ ys → x ∈ mergePhasesAux fuel xs ys
  | 0, _, _, h => List.mem_append.mpr h
  | _ + 1, [], ys, h => by
    simp only [mergePhasesAux]
    rcases h with h | h
    · cases h
    · exact h
  | _ + 1, a :: as, [], h => by
    simp only [mergePhasesAux]
    rcases h with h | h
    · exact h
    · cases h
  | fuel + 1, a :: as, b :: bs, h => by
    unfold mergePhasesAux
    split_ifs
    · rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergePhasesAux fuel as (b :: bs) (Or.inl h1))
      · exact List.mem_cons_of_mem _ (mem_mergePhasesAux fuel as (b :: bs) (Or.inr h))
    · rcases h with h | h
      · exact List.mem_cons_of_mem _ (mem_mergePhasesAux fuel (a :: as) bs (Or.inl h))
      · rcases List.mem_cons.mp h with rfl | h1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergePhasesAux fuel (a :: as) bs (Or.inr h1))

private def splitHalfPhasesAux : List PhaseItem → List PhaseItem → List PhaseItem → List PhaseItem × List PhaseItem
  | [], l, r => (l, r)
  | [x], l, r => (x :: l, r)
  | x :: y :: rest, l, r => splitHalfPhasesAux rest (x :: l) (y :: r)

private theorem mem_splitHalfPhasesAux {x : PhaseItem} :
    ∀ (xs l r : List PhaseItem),
      (x ∈ xs ∨ x ∈ l ∨ x ∈ r) →
      x ∈ (splitHalfPhasesAux xs l r).1 ∨ x ∈ (splitHalfPhasesAux xs l r).2
  | [], l, r, h => by
    unfold splitHalfPhasesAux
    rcases h with hx | hl | hr
    · cases hx
    · exact Or.inl hl
    · exact Or.inr hr
  | [a], l, r, h => by
    unfold splitHalfPhasesAux
    rcases h with hx | hl | hr
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl List.mem_cons_self
      · cases hx'
    · exact Or.inl (List.mem_cons_of_mem _ hl)
    · exact Or.inr hr
  | a :: b :: rest, l, r, h => by
    unfold splitHalfPhasesAux
    apply mem_splitHalfPhasesAux rest (a :: l) (b :: r)
    rcases h with hx | hl | hr
    · rcases List.mem_cons.mp hx with rfl | h1
      · exact Or.inr (Or.inl List.mem_cons_self)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact Or.inl h2
    · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hl))
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hr))

private def sortPhasesAux : Nat → List PhaseItem → List PhaseItem
  | 0, xs => xs
  | _, [] => []
  | _, [x] => [x]
  | fuel + 1, xs =>
    match splitHalfPhasesAux xs [] [] with
    | (l, r) => mergePhasesAux 10000 (sortPhasesAux fuel l) (sortPhasesAux fuel r)

private theorem mem_sortPhasesAux {x : PhaseItem} : ∀ (fuel : Nat) (xs : List PhaseItem),
    x ∈ xs → x ∈ sortPhasesAux fuel xs
  | 0, _, h => h
  | _ + 1, [], h => by cases h
  | _ + 1, [_], h => h
  | fuel + 1, a :: b :: rest, h => by
    unfold sortPhasesAux
    have hsp := mem_splitHalfPhasesAux (a :: b :: rest) [] [] (Or.inl h)
    cases hpair : splitHalfPhasesAux (a :: b :: rest) [] [] with
    | mk l r =>
      rw [hpair] at hsp
      dsimp only
      apply mem_mergePhasesAux
      rcases hsp with hL | hR
      · exact Or.inl (mem_sortPhasesAux fuel l hL)
      · exact Or.inr (mem_sortPhasesAux fuel r hR)

private def revPhasesK {β : Type} : List PhaseItem → List PhaseItem → (List PhaseItem → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => revPhasesK xs (x :: acc) k

private theorem revPhasesK_eq {β : Type} : ∀ (xs acc : List PhaseItem) (k : List PhaseItem → β),
    revPhasesK xs acc k = k (xs.reverse ++ acc)
  | [], acc, k => by simp [revPhasesK]
  | x :: xs, acc, k => by
    unfold revPhasesK; rw [revPhasesK_eq xs (x :: acc) k]; simp [List.reverse_cons, List.append_assoc]

private def forcePhasesK {β : Type} : List PhaseItem → List PhaseItem → (List PhaseItem → β) → β
  | [], acc, k => revPhasesK acc [] k
  | x :: xs, acc, k => forcePhasesK xs (x :: acc) k

private theorem forcePhasesK_eq {β : Type} : ∀ (xs acc : List PhaseItem) (k : List PhaseItem → β),
    forcePhasesK xs acc k = k (acc.reverse ++ xs)
  | [], acc, k => by simp [forcePhasesK, revPhasesK_eq]
  | x :: xs, acc, k => by
    unfold forcePhasesK; rw [forcePhasesK_eq xs (x :: acc) k]; simp [List.reverse_cons, List.append_assoc]

private def checkLoopPairRuleCached (S : DrfSummary) (qMax : ℤ) (gMetas : List GroupLoopMeta) (anchors : Array LoopAnchorSpec)
    (i j : Nat) (a₁ a₂ : SharedAccessSummary) (info₁ info₂ : AccessCaseInfo)
    (r₁ r₂ : Nat) (hc₁ hc₂ : Bool) (prof₁ prof₂ : AddrProfile)
    (m₁? m₂? : Option SimdMaskCache) (isSingletonTid : Bool) (rule : LoopPairRule) : Bool :=
  match rule, m₁?, m₂? with
  | .exactDisj skT skTP po, some c₁, some c₂ =>
    if checkExactDisjHeader i j a₁ a₂ info₁ info₂ r₁ r₂ skT skTP po false &&
       checkCachedSimdDisjoint (i == j && r₁ == r₂) c₁ c₂ a₁.bytes a₂.bytes skT skTP then
      true
    else
      checkLoopPairRule S qMax gMetas anchors i j a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ prof₁ prof₂ isSingletonTid rule
  | _, _, _ =>
    checkLoopPairRule S qMax gMetas anchors i j a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ prof₁ prof₂ isSingletonTid rule

private def checkOnePhasePair (S : DrfSummary) (qMax : ℤ)
    (gMetas : List GroupLoopMeta) (anchors : Array LoopAnchorSpec)
    (stTr caTr : ChunkTable AddrEntry) (rlTr : ChunkTable LoopPairRule)
    (e₁ e₂ : PhaseItem) : Bool :=
  if !(e₁.a.write || e₂.a.write) then true
  else if checkBboxDisjoint (e₁.bbLo, e₁.bbHi) (e₂.bbLo, e₂.bbHi) then true
  else
    let p := if Nat.ble e₁.idx e₂.idx then (e₁, e₂) else (e₂, e₁)
    let p₁ := p.1
    let p₂ := p.2
    if p₁.idx == p₂.idx && !p₁.info.hasLoop && p₁.ge.activeTids.length == 1 && p₁.a.parts == 1 then true
    else
      let key := p₁.phase + 4 * (p₂.phase + 4 * p₂.idx)
      match p₁.bucket.find? (fun code => code % 65536 == key) with
      | none => false
      | some code =>
        match ChunkTable.get rlTr (code / 65536) with
        | none => false
        | some rule =>
          match p₁.info.addrRefs[p₁.phase]?, p₂.info.addrRefs[p₂.phase]? with
          | some ref₁, some ref₂ =>
            match lookupAddrTree stTr caTr ref₁, lookupAddrTree stTr caTr ref₂ with
            | some ae₁, some ae₂ =>
              checkLoopPairRuleCached S qMax gMetas anchors
                p₁.idx p₂.idx p₁.a p₂.a p₁.info p₂.info p₁.phase p₂.phase
                p₁.hasCopyOp p₂.hasCopyOp
                ae₁.prof ae₂.prof p₁.mask? p₂.mask? (p₁.ge.activeTids.length == 1) rule
            | _, _ => false
          | _, _ => false

private def checkSweepInner (S : DrfSummary) (qMax : ℤ)
    (gMetas : List GroupLoopMeta) (anchors : Array LoopAnchorSpec)
    (stTr caTr : ChunkTable AddrEntry) (rlTr : ChunkTable LoopPairRule)
    (e₁ : PhaseItem) : List PhaseItem → Bool
  | [] => true
  | e₂ :: rest =>
    if decide (e₁.bbHi ≤ e₂.bbLo) then true
    else
      checkOnePhasePair S qMax gMetas anchors stTr caTr rlTr e₁ e₂ &&
      checkSweepInner S qMax gMetas anchors stTr caTr rlTr e₁ rest

private def checkSweepOuter (S : DrfSummary) (qMax : ℤ)
    (gMetas : List GroupLoopMeta) (anchors : Array LoopAnchorSpec)
    (stTr caTr : ChunkTable AddrEntry) (rlTr : ChunkTable LoopPairRule) :
    List PhaseItem → Bool
  | [] => true
  | [e₁] => checkOnePhasePair S qMax gMetas anchors stTr caTr rlTr e₁ e₁
  | e₁ :: e₂ :: rest =>
    decide (e₁.bbLo ≤ e₂.bbLo) &&
    checkOnePhasePair S qMax gMetas anchors stTr caTr rlTr e₁ e₁ &&
    checkSweepInner S qMax gMetas anchors stTr caTr rlTr e₁ (e₂ :: rest) &&
    checkSweepOuter S qMax gMetas anchors stTr caTr rlTr (e₂ :: rest)

private theorem checkSweepOuter_sorted {S : DrfSummary} {qMax : ℤ}
    {gMetas : List GroupLoopMeta} {anchors : Array LoopAnchorSpec}
    {stTr caTr : ChunkTable AddrEntry} {rlTr : ChunkTable LoopPairRule} :
    ∀ {xs : List PhaseItem} {e₀ e : PhaseItem},
      checkSweepOuter S qMax gMetas anchors stTr caTr rlTr (e₀ :: xs) = true →
      e ∈ xs → e₀.bbLo ≤ e.bbLo
  | [], _, _, _, he => by cases he
  | e₁ :: rest, e₀, e, h, he => by
    unfold checkSweepOuter at h
    obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp h0
    obtain ⟨hleB, _⟩ := Bool.and_eq_true_iff.mp h1
    have hle01 : e₀.bbLo ≤ e₁.bbLo := decide_eq_true_eq.mp hleB
    rcases List.mem_cons.mp he with rfl | he'
    · exact hle01
    · exact le_trans hle01 (checkSweepOuter_sorted hrest he')

private theorem checkSweepInner_sound {S : DrfSummary} {qMax : ℤ}
    {gMetas : List GroupLoopMeta} {anchors : Array LoopAnchorSpec}
    {stTr caTr : ChunkTable AddrEntry} {rlTr : ChunkTable LoopPairRule}
    {e₁ : PhaseItem} :
    ∀ {xs : List PhaseItem} {e₂ : PhaseItem},
      checkSweepOuter S qMax gMetas anchors stTr caTr rlTr xs = true →
      checkSweepInner S qMax gMetas anchors stTr caTr rlTr e₁ xs = true →
      e₂ ∈ xs →
      checkBboxDisjoint (e₁.bbLo, e₁.bbHi) (e₂.bbLo, e₂.bbHi) = true ∨
      checkOnePhasePair S qMax gMetas anchors stTr caTr rlTr e₁ e₂ = true
  | [], _, _, _, he => by cases he
  | e0 :: rest, e₂, hOut, hIn, he => by
    unfold checkSweepInner at hIn
    by_cases hstop : decide (e₁.bbHi ≤ e0.bbLo) = true
    · left
      have hhi0 : e₁.bbHi ≤ e0.bbLo := decide_eq_true_eq.mp hstop
      have hle02 : e0.bbLo ≤ e₂.bbLo := by
        rcases List.mem_cons.mp he with rfl | he'
        · exact le_refl _
        · exact checkSweepOuter_sorted hOut he'
      unfold checkBboxDisjoint; exact decide_eq_true_eq.mpr (Or.inl (le_trans hhi0 hle02))
    · rw [if_neg hstop] at hIn
      obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp hIn
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr h0
      · have hOutRest : checkSweepOuter S qMax gMetas anchors stTr caTr rlTr rest = true := by
          cases rest with
          | nil => rfl
          | cons e3 tl =>
            unfold checkSweepOuter at hOut; exact (Bool.and_eq_true_iff.mp hOut).2
        exact checkSweepInner_sound hOutRest hrest he'

private theorem checkSweepOuter_pair {S : DrfSummary} {qMax : ℤ}
    {gMetas : List GroupLoopMeta} {anchors : Array LoopAnchorSpec}
    {stTr caTr : ChunkTable AddrEntry} {rlTr : ChunkTable LoopPairRule} :
    ∀ {xs : List PhaseItem} {e₁ e₂ : PhaseItem},
      checkSweepOuter S qMax gMetas anchors stTr caTr rlTr xs = true →
      e₁ ∈ xs → e₂ ∈ xs →
      checkBboxDisjoint (e₁.bbLo, e₁.bbHi) (e₂.bbLo, e₂.bbHi) = true ∨
      checkOnePhasePair S qMax gMetas anchors stTr caTr rlTr e₁ e₂ = true ∨
      checkOnePhasePair S qMax gMetas anchors stTr caTr rlTr e₂ e₁ = true
  | [], _, _, _, h1, _ => by cases h1
  | [e0], e₁, e₂, h, h1, h2 => by
    simp only [List.mem_singleton] at h1 h2; subst h1 h2
    exact Or.inr (Or.inl h)
  | e0 :: e3 :: rest, e₁, e₂, h, h1, h2 => by
    unfold checkSweepOuter at h
    obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h0a, hIn⟩ := Bool.and_eq_true_iff.mp h0
    obtain ⟨_, hSelf⟩ := Bool.and_eq_true_iff.mp h0a
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact Or.inr (Or.inl hSelf)
      · rcases checkSweepInner_sound hrest hIn h2' with hd | hp
        · exact Or.inl hd
        · exact Or.inr (Or.inl hp)
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rcases checkSweepInner_sound hrest hIn h1' with hd | hp
        · left
          unfold checkBboxDisjoint at hd ⊢
          have := decide_eq_true_eq.mp hd
          exact decide_eq_true_eq.mpr this.symm
        · exact Or.inr (Or.inr hp)
      · exact checkSweepOuter_pair hrest h1' h2'

/-- O(N log N) sweep-line pairwise DRF check replacing O(N²) upper-triangular scan. -/
private def checkPairsSweep (S : DrfSummary) (qMax : ℤ)
    (gMetas : List GroupLoopMeta) (anchors : Array LoopAnchorSpec)
    (gdTr : ChunkTable GuardEntry) (stTr caTr : ChunkTable AddrEntry) (rlTr : ChunkTable LoopPairRule)
    (as : List SharedAccessSummary) (infos : List AccessCaseInfo) (buckets : List (List Nat)) : Bool :=
  let exactMask := collectExactMaskAux rlTr 0 buckets 0
  match collectPhaseItemsAux S.sync qMax gdTr stTr caTr exactMask 0 as infos buckets [] with
  | none => false
  | some items =>
    forcePhasesK (sortPhasesAux 12 items) [] fun sorted =>
      checkSweepOuter S qMax gMetas anchors stTr caTr rlTr sorted

/-- Check all upper-triangular pairs `(i, r₁, j, r₂)` in a `LoopDrfCaseSpec` using vectorized `SymDag`, `ChunkTable`, and O(N log N) bbox sweep-line. -/
def checkLoopDrfCase (S : DrfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (baseAtoms : List (SymTerm × SymVal)) (sharedTop sharedLoop : List SymTerm)
    (fuel : Nat) (staticAddrs : Array AddrEntry) (spec : LoopDrfCaseSpec) : Bool :=
  !S.sync.explicitWarpSync &&
  checkNoSymGroups S.sync &&
  checkGroupsDisjoint S.sync &&
  match extendAtoms D tmapVals none fuel baseAtoms sharedTop with
  | none => false
  | some atomsTopRaw =>
    forceAtomsK atomsTopRaw [] fun atomsTop =>
    let constAtoms := extractConstAtoms atomsTop
    match buildCaseGuardsAndAddrsDag spec.caseDag constAtoms spec.caseOverrides tmapVals S.ntid spec.guardSpecs spec.caseSpecs with
    | none => false
    | some (guardTable, caseAddrs) =>
      mkSimdConstsK S.ntid fun sc =>
      ChunkTable.ofListK staticAddrs.toList fun stTr =>
      ChunkTable.ofListK caseAddrs.toList fun caTr =>
      ChunkTable.ofListK guardTable.toList fun gdTr =>
      ChunkTable.ofListK spec.rulePool.toList fun rlTr =>
        atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) &&
        spec.gMetas.length == S.sync.groups.length &&
        (List.range S.sync.groups.length).all (fun gi =>
          match S.sync.groups[gi]?, spec.gMetas[gi]? with
          | some g, some gm => checkGroupLoopMeta D tmapVals atomsTop fuel g gm
          | _, _ => false) &&
        checkAnchorsCached S.sync D tmapVals atomsTop sharedLoop fuel spec.gMetas spec.anchors.toList [] &&
        checkWaitRoundAnchors1D S.sync D tmapVals atomsTop sharedLoop fuel spec.gMetas spec.anchors.toList &&
        checkAccessListFast S D tmapVals atomsTop fuel sc gdTr stTr caTr [] S.sharedAccesses spec.accessInfos.toList &&
        checkPairsSweep S D.qMax spec.gMetas spec.anchors gdTr stTr caTr rlTr
          S.sharedAccesses spec.accessInfos.toList spec.rulesByI.toList

/-! ### Soundness Lemmas for `checkLoopDrfCase` -/

private theorem programPosCmp_anti :
    ∀ (d : Nat) (p₁ : List Nat) (it₁ : List (Nat × Nat)) (p₂ : List Nat) (it₂ : List (Nat × Nat)),
      (programPosCmp d p₁ it₁ p₂ it₂ = .lt ↔ programPosCmp d p₂ it₂ p₁ it₁ = .gt) ∧
      (programPosCmp d p₁ it₁ p₂ it₂ = .eq → programPosCmp d p₂ it₂ p₁ it₁ = .eq)
  | _, [], _, [], _ => by simp [programPosCmp]
  | _, [], _, _ :: _, _ => by simp [programPosCmp]
  | _, _ :: _, _, [], _ => by simp [programPosCmp]
  | d, x₁ :: r₁, it₁, x₂ :: r₂, it₂ => by
    unfold programPosCmp
    by_cases h1 : x₁ < x₂
    · have h2 : ¬ x₂ < x₁ := by omega
      simp [h1, h2]
    · by_cases h2 : x₂ < x₁
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]
        cases r₁ with
        | nil =>
          cases r₂ with
          | nil => simp
          | cons _ _ => simp
        | cons y₁ t₁ =>
          cases r₂ with
          | nil => simp
          | cons y₂ t₂ =>
            dsimp only
            by_cases hk1 : (it₁.lookup d).getD 0 < (it₂.lookup d).getD 0
            · have hk2 : ¬ (it₂.lookup d).getD 0 < (it₁.lookup d).getD 0 := by omega
              simp [hk1, hk2]
            · by_cases hk2 : (it₂.lookup d).getD 0 < (it₁.lookup d).getD 0
              · simp [hk1, hk2]
              · simp only [hk1, hk2, ↓reduceIte]
                exact programPosCmp_anti (d + 1) (y₁ :: t₁) it₁ (y₂ :: t₂) it₂

private theorem programPosCmp_ne_eq_of_path_ne :
    ∀ (d : Nat) (p₁ : List Nat) (it₁ : List (Nat × Nat)) (p₂ : List Nat) (it₂ : List (Nat × Nat)),
      p₁ ≠ p₂ → programPosCmp d p₁ it₁ p₂ it₂ ≠ .eq
  | _, [], _, [], _, hne => absurd rfl hne
  | _, [], _, _ :: _, _, _ => by simp [programPosCmp]
  | _, _ :: _, _, [], _, _ => by simp [programPosCmp]
  | d, x₁ :: r₁, it₁, x₂ :: r₂, it₂, hne => by
    unfold programPosCmp
    by_cases h1 : x₁ < x₂
    · simp [h1]
    · by_cases h2 : x₂ < x₁
      · simp [h1, h2]
      · have hx : x₁ = x₂ := by omega
        subst hx
        simp only [h1, h2, ↓reduceIte]
        have hr : r₁ ≠ r₂ := fun h => hne (by rw [h])
        cases r₁ with
        | nil =>
          cases r₂ with
          | nil => exact absurd rfl hr
          | cons _ _ => simp
        | cons y₁ t₁ =>
          cases r₂ with
          | nil => simp
          | cons y₂ t₂ =>
            dsimp only
            by_cases hk1 : (it₁.lookup d).getD 0 < (it₂.lookup d).getD 0
            · simp [hk1]
            · by_cases hk2 : (it₂.lookup d).getD 0 < (it₁.lookup d).getD 0
              · simp [hk1, hk2]
              · simp only [hk1, hk2, ↓reduceIte]
                exact programPosCmp_ne_eq_of_path_ne (d + 1) (y₁ :: t₁) it₁ (y₂ :: t₂) it₂ hr

private theorem programPosCmp_ne_eq_of_iter0_ne {p : List Nat} {k₁ k₂ : Nat}
    (hlen : p.length = 2) (hne : k₁ ≠ k₂) :
    programPosCmp 0 p [(0, k₁)] p [(0, k₂)] ≠ .eq := by
  cases p with
  | nil => simp at hlen
  | cons x r =>
    cases r with
    | nil => simp at hlen
    | cons y r' =>
      cases r' with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [programPosCmp, lt_irrefl, ↓reduceIte, List.lookup, BEq.rfl, Option.getD_some]
        by_cases h1 : k₁ < k₂
        · simp [h1]
        · have h2 : k₂ < k₁ := by omega
          simp [h1, h2]

private theorem syncHbOrdered_of_sameTid_trichotomy {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (he₁ : a₁.engine = false) (he₂ : a₂.engine = false)
    (haAsync : a₁.async = a₂.async)
    (hg : a₁.group = a₂.group) (ht : t₁ = t₂)
    (hne : programPosCmp 0 a₁.syncPath it₁ a₂.syncPath it₂ ≠ .eq ∨ a₁.syncOrder ≠ a₂.syncOrder) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  have hf12 : a₁.async = false → a₂.async = true → S.HasProxyFenceBetween L cid M₀ cuts a₁ t₁ it₁ a₂ it₂ :=
    fun h1 h2 => by rw [haAsync, h2] at h1; cases h1
  have hf21 : a₂.async = false → a₁.async = true → S.HasProxyFenceBetween L cid M₀ cuts a₂ t₂ it₂ a₁ it₁ :=
    fun h1 h2 => by rw [← haAsync, h2] at h1; cases h1
  cases hcmp : programPosCmp 0 a₁.syncPath it₁ a₂.syncPath it₂ with
  | lt =>
    exact Or.inl (DrfSummary.syncBefore_of_progOrder he₁ hg ht (Or.inl hcmp) hf12)
  | gt =>
    have hlt2 : programPosCmp 0 a₂.syncPath it₂ a₁.syncPath it₁ = .lt :=
      (programPosCmp_anti 0 a₂.syncPath it₂ a₁.syncPath it₁).1.mpr hcmp
    exact Or.inr (DrfSummary.syncBefore_of_progOrder he₂ hg.symm ht.symm (Or.inl hlt2) hf21)
  | eq =>
    have hord : a₁.syncOrder ≠ a₂.syncOrder := by
      rcases hne with hne' | hord
      · exact absurd hcmp hne'
      · exact hord
    have hcmp2 : programPosCmp 0 a₂.syncPath it₂ a₁.syncPath it₁ = .eq :=
      (programPosCmp_anti 0 a₁.syncPath it₁ a₂.syncPath it₂).2 hcmp
    rcases Nat.lt_or_gt_of_ne hord with h1 | h2
    · exact Or.inl (DrfSummary.syncBefore_of_progOrder he₁ hg ht (Or.inr ⟨hcmp, h1⟩) hf12)
    · exact Or.inr (DrfSummary.syncBefore_of_progOrder he₂ hg.symm ht.symm (Or.inr ⟨hcmp2, h2⟩) hf21)

private theorem j_le_of_ediv {p : Nat} {j : Nat} {r : Nat} {tQ tC : ℤ} {q : Nat}
    (hp : 0 < p) (hdvd : tQ % (p : ℤ) = 0) (hlt : ((p * j + r : Nat) : ℤ) < tQ * (q : ℤ) + tC) :
    (j : ℤ) ≤ (tQ / (p : ℤ)) * (q : ℤ) + (tC - 1 - (r : ℤ)) / (p : ℤ) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  have htQ : tQ = (p : ℤ) * (tQ / (p : ℤ)) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdvd)).symm
  have hle : (p : ℤ) * (j : ℤ) ≤ (p : ℤ) * ((tQ / (p : ℤ)) * (q : ℤ)) + (tC - 1 - (r : ℤ)) := by
    push_cast at hlt; nlinarith
  have h1 : (p : ℤ) * ((j : ℤ) - (tQ / (p : ℤ)) * (q : ℤ)) ≤ tC - 1 - (r : ℤ) := by linarith
  have hdiv := Int.ediv_le_ediv hpZ h1
  rw [Int.mul_ediv_cancel_left _ (ne_of_gt hpZ)] at hdiv
  linarith

private theorem checkProxyFenceForChain_sound
    {S : DrfSummary} {LD : LinDom3} {aSrc aDst : SharedAccessSummary}
    {kSrc? : Option LinExpr3} {aFirst : LoopAnchorSpec} {kF? : Option LinExpr3}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q : Nat} {v₁ v₂ : ℤ} {tS pS : Nat} {itS itF : List (Nat × Nat)}
    (hLD : LD.Holds q v₁ v₂)
    (hoccS : S.ActiveSharedOcc L cid M₀ cuts aSrc tS pS itS)
    (hkSrc : ∀ e, kSrc? = some e → ((itS.lookup 0).getD 0 : ℤ) = e.eval q v₁ v₂)
    (hkF : ∀ e, kF? = some e → ((itF.lookup 0).getD 0 : ℤ) = e.eval q v₁ v₂)
    (hchk : checkProxyFenceForChain S LD aSrc aDst kSrc? aFirst kF? = true)
    (has1 : aSrc.async = false) (has2 : aDst.async = true) :
    aFirst.isCopy = false ∧
    ∃ f ∈ S.proxyFences, ∃ itFn : List (Nat × Nat),
      f.group = aSrc.group ∧
      S.ActiveProxyFence L cid M₀ cuts f tS itFn ∧
      ProgramOrderLt aSrc.syncPath aSrc.syncOrder itS f.syncPath f.syncOrder itFn ∧
      ProgramPosLe f.syncPath itFn aFirst.path itF := by
  unfold checkProxyFenceForChain at hchk
  simp only [has1, has2, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  obtain ⟨hncB, hany⟩ := Bool.and_eq_true_iff.mp hchk
  refine ⟨of_not_true hncB, ?_⟩
  obtain ⟨f, hfMem, hfOk⟩ := List.any_eq_true.mp hany
  obtain ⟨h1, hbranches⟩ := Bool.and_eq_true_iff.mp hfOk
  obtain ⟨hgB, hgdB⟩ := Bool.and_eq_true_iff.mp h1
  have hgEq : f.group = aSrc.group := beq_iff_eq.mp hgB
  have hgdAcc : HoldsIn (accessValEnv cuts L cid tS pS itS) M₀ f.guard :=
    holdsIn_isGuardImplied hgdB hoccS.2.2.2
  rcases Bool.or_eq_true_iff.mp hbranches with hSame | hEmpty
  · obtain ⟨h2, hleB⟩ := Bool.and_eq_true_iff.mp hSame
    obtain ⟨h3, hltOr⟩ := Bool.and_eq_true_iff.mp h2
    obtain ⟨hitB, hpfB⟩ := Bool.and_eq_true_iff.mp h3
    have hitEq : f.iters = aSrc.iters := itersSymEq_eq hitB
    have hgdIter : HoldsIn (iterListEnv (cutThreadEnv cuts L cid tS) itS) M₀ f.guard := by
      unfold HoldsIn at hgdAcc ⊢
      rwa [evalVal_iterListEnv_eq_accessValEnv L cid M₀ cuts tS pS itS f.guard hpfB]
    have hActF : S.ActiveProxyFence L cid M₀ cuts f tS itS :=
      ⟨hoccS.1, hitEq ▸ hoccS.2.2.1, hgdIter⟩
    have hPoLt : ProgramOrderLt aSrc.syncPath aSrc.syncOrder itS f.syncPath f.syncOrder itS := by
      rcases Bool.or_eq_true_iff.mp hltOr with hOrd | hPos
      · obtain ⟨hpEqB, hOrdB⟩ := Bool.and_eq_true_iff.mp hOrd
        have hpEq : aSrc.syncPath = f.syncPath := beq_iff_eq.mp hpEqB
        exact Or.inr ⟨by rw [hpEq]; exact programPosCmp_refl 0 f.syncPath itS, decide_eq_true_eq.mp hOrdB⟩
      · exact Or.inl (by simpa using checkPathPosCmp_sound hPos hLD hkSrc hkSrc)
    have hPosLe : ProgramPosLe f.syncPath itS aFirst.path itF := by
      simpa using checkPathPosCmp_sound hleB hLD hkSrc hkF
    exact ⟨f, hfMem, itS, hgEq, hActF, hPoLt, hPosLe⟩
  · obtain ⟨h2, hleB⟩ := Bool.and_eq_true_iff.mp hEmpty
    obtain ⟨h3, hltB⟩ := Bool.and_eq_true_iff.mp h2
    obtain ⟨hempB, hpifB⟩ := Bool.and_eq_true_iff.mp h3
    have hfNil : f.iters = [] := List.isEmpty_iff.mp hempB
    have hgdIter : HoldsIn (iterListEnv (cutThreadEnv cuts L cid tS) []) M₀ f.guard := by
      unfold HoldsIn at hgdAcc ⊢
      rwa [evalVal_emptyIter_eq_accessValEnv L cid M₀ cuts tS pS itS f.guard hpifB]
    have hActF : S.ActiveProxyFence L cid M₀ cuts f tS [] :=
      ⟨hoccS.1, by rw [hfNil]; exact ⟨rfl, fun _ _ _ h => by cases h⟩, hgdIter⟩
    have hPoLt : ProgramOrderLt aSrc.syncPath aSrc.syncOrder itS f.syncPath f.syncOrder [] :=
      Or.inl (by simpa using checkPathPosCmp_sound hltB hLD hkSrc (fun _ h => by cases h))
    have hPosLe : ProgramPosLe f.syncPath [] aFirst.path itF := by
      simpa using checkPathPosCmp_sound hleB hLD (fun _ h => by cases h) hkF
    exact ⟨f, hfMem, [], hgEq, hActF, hPoLt, hPosLe⟩

private theorem checkSyncChainForPair_sound
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta} {anchors : Array LoopAnchorSpec}
    {LD : LinDom3} {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessCaseInfo}
    {r₁ r₂ : Nat} {hc₁ hc₂ : Bool} {dir : Bool} {ch : LoopSyncChain}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {x : ℤ} {q : Nat} {v₁ v₂ : ℤ}
    {t₁ p₁ t₂ p₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {g₁ g₂ : SyncGroupSummary}
    (hnoSym : checkNoSymGroups S.sync = true)
    (hew : S.sync.explicitWarpSync = false)
    (hdisj : checkGroupsDisjoint S.sync = true)
    (hD0 : D.Holds x q 0)
    (hLD : LD.Holds q v₁ v₂)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atomsTop)
    (hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → gMetas[gi]? = some gm →
      checkGroupLoopMeta D tmapVals atomsTop fuel g gm = true)
    (hancAll : ∀ (id : Nat) a, anchors[id]? = some a →
      checkAnchorSpec S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (hRP : ∀ (id : Nat) a g t (htNum : t < S.sync.numSyncThreads L cid M₀ cuts),
      anchors[id]? = some a → a.isWait = true → a.isCopy = false → a.objId % 5 = 1 →
      S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
      (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, htNum⟩)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    (hg₁ : S.sync.groups[info₁.grpIdx]? = some g₁) (ht₁ : t₁ ∈ g₁.threads)
    (hg₂ : S.sync.groups[info₂.grpIdx]? = some g₂) (ht₂ : t₂ ∈ g₂.threads)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂)
    (hit₁ : if info₁.hasLoop then 0 ≤ v₁ ∧ iters₁ = [(0, info₁.phaseMod * v₁.toNat + r₁)] else iters₁ = [])
    (hit₂ : if info₂.hasLoop then 0 ≤ v₂ ∧ iters₂ = [(0, info₂.phaseMod * v₂.toNat + r₂)] else iters₂ = [])
    (hhc₁ : hc₁ = (a₁.engine && !a₁.donePath.isEmpty && S.sync.hasCopyOpAt a₁.group a₁.syncPath))
    (hhc₂ : hc₂ = (a₂.engine && !a₂.donePath.isEmpty && S.sync.hasCopyOpAt a₂.group a₂.syncPath))
    (hchk : checkSyncChainForPair S gMetas anchors LD a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ dir ch = true) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ := by
  have helper : ∀ (aS aD : SharedAccessSummary) (iS iD : AccessCaseInfo) (rS rD : Nat) (hcS : Bool)
      (gS gD : SyncGroupSummary) (tS pS tD : Nat) (itS itD : List (Nat × Nat))
      (vS vD : LinExpr3) (vSv vDv : ℤ),
      hcS = (aS.engine && !aS.donePath.isEmpty && S.sync.hasCopyOpAt aS.group aS.syncPath) →
      vS.eval q v₁ v₂ = vSv → vD.eval q v₁ v₂ = vDv →
      S.sync.groups[iS.grpIdx]? = some gS → tS ∈ gS.threads →
      S.sync.groups[iD.grpIdx]? = some gD → tD ∈ gD.threads →
      S.ActiveSharedOcc L cid M₀ cuts aS tS pS itS →
      (if iS.hasLoop then 0 ≤ vSv ∧ itS = [(0, iS.phaseMod * vSv.toNat + rS)] else itS = []) →
      (if iD.hasLoop then 0 ≤ vDv ∧ itD = [(0, iD.phaseMod * vDv.toNat + rD)] else itD = []) →
      (checkLoopSyncChain S.sync gMetas anchors LD ch &&
        match ch.hops.head?, ch.hops.getLast? with
        | some hFirst, some hLast =>
          match anchors[hFirst.srcId]?, anchors[hLast.dstId]? with
          | some aFirst, some aLast =>
            match gMetas[aFirst.grpIdx]?, gMetas[aLast.grpIdx]? with
            | some gmF, some gmL =>
              aFirst.grpIdx == iS.grpIdx && aLast.grpIdx == iD.grpIdx &&
              let kSrc? : Option LinExpr3 :=
                if iS.hasLoop then some ((vS.mulC (iS.phaseMod : ℤ)).add (LinExpr3.const (rS : ℤ))) else none
              let kDst? : Option LinExpr3 :=
                if iD.hasLoop then some ((vD.mulC (iD.phaseMod : ℤ)).add (LinExpr3.const (rD : ℤ))) else none
              let kF? : Option LinExpr3 :=
                if aFirst.sec == 1 then some ((hFirst.srcJRef.toLinExpr3.mulC (gmF.unrollP : ℤ)).add (LinExpr3.const (aFirst.phase : ℤ))) else none
              let kL? : Option LinExpr3 :=
                if aLast.sec == 1 then some ((hLast.dstJRef.toLinExpr3.mulC (gmL.unrollP : ℤ)).add (LinExpr3.const (aLast.phase : ℤ))) else none
              let doneOk : Bool :=
                if aS.engine then
                  if aFirst.isCopy then
                    aFirst.path == aS.syncPath &&
                    (if iS.hasLoop then
                      aFirst.sec == 1 &&
                      match kSrc?, kF? with
                      | some ks, some kf => ks.leOn kf LD && kf.leOn ks LD
                      | _, _ => false
                     else aFirst.sec != 1)
                  else
                    !aS.donePath.isEmpty && !hcS &&
                    checkPathPosCmp false LD aS.donePath (kSrc?.map (fun e => e.add (LinExpr3.const (aS.doneDelta : ℤ)))) aFirst.path kF?
                else
                  !aFirst.isCopy && checkPathPosCmp false LD aS.syncPath kSrc? aFirst.path kF?
              let startOk : Bool :=
                !aLast.isCopy && checkPathPosCmp true LD aLast.path kL? aD.syncPath kDst?
              doneOk && startOk && checkProxyFenceForChain S LD aS aD kSrc? aFirst kF?
            | _, _ => false
          | _, _ => false
        | _, _ => false) = true →
      S.SyncBefore L cid M₀ cuts aS tS itS aD tD itD := by
    intro aS aD iS iD rS rD hcS gS gD tS pS tD itS itD vS vD vSv vDv hhcS hvS hvD hgS htS hgD htD hoccS hitS hitD hB
    obtain ⟨hchChk, hrest⟩ := Bool.and_eq_true_iff.mp hB
    cases hF : ch.hops.head? with | none => rw [hF] at hrest; cases hrest | some hFirst =>
    cases hL : ch.hops.getLast? with | none => rw [hF, hL] at hrest; cases hrest | some hLast =>
    rw [hF, hL] at hrest; dsimp only at hrest
    cases haF : anchors[hFirst.srcId]? with | none => rw [haF] at hrest; cases hrest | some aFirst =>
    cases haL : anchors[hLast.dstId]? with | none => rw [haF, haL] at hrest; cases hrest | some aLast =>
    rw [haF, haL] at hrest; dsimp only at hrest
    cases hgmF : gMetas[aFirst.grpIdx]? with | none => rw [hgmF] at hrest; cases hrest | some gmF =>
    cases hgmL : gMetas[aLast.grpIdx]? with | none => rw [hgmF, hgmL] at hrest; cases hrest | some gmL =>
    rw [hgmF, hgmL] at hrest; dsimp only at hrest
    obtain ⟨hgrps, hdsp⟩ := Bool.and_eq_true_iff.mp hrest
    obtain ⟨hgFB, hgLB⟩ := Bool.and_eq_true_iff.mp hgrps
    obtain ⟨hds, hproxyB⟩ := Bool.and_eq_true_iff.mp hdsp
    obtain ⟨hdoneB, hstartB⟩ := Bool.and_eq_true_iff.mp hds
    have hgFEq : aFirst.grpIdx = iS.grpIdx := beq_iff_eq.mp hgFB
    have hgLEq : aLast.grpIdx = iD.grpIdx := beq_iff_eq.mp hgLB
    -- Helper: extract `checkAnchorInBounds` for `hFirst.srcId` and `hLast.dstId` from `checkLoopSyncChain`
    have hFirstBounds : checkAnchorInBounds gMetas LD aFirst hFirst.srcJRef = true := by
      unfold checkLoopSyncChain at hchChk
      cases hh : ch.hops with
      | nil => rw [hh] at hF; cases hF
      | cons h1 rest =>
        rw [hh] at hF; injection hF with h1Eq; subst h1Eq
        cases rest with
        | nil =>
          cases hm : ch.midTids with
          | nil =>
            rw [hh, hm] at hchChk; unfold checkLoopSyncChain.go at hchChk
            rw [haF] at hchChk
            cases hd1 : anchors[h1.dstId]? with
            | none => rw [hd1] at hchChk; cases hchChk
            | some aD1 =>
              rw [hd1] at hchChk; simp only [Bool.and_eq_true] at hchChk; exact hchChk.1.1.2
          | cons _ _ => rw [hh, hm] at hchChk; simp [checkLoopSyncChain.go] at hchChk
        | cons h2 tl =>
          cases hm : ch.midTids with
          | nil => rw [hh, hm] at hchChk; simp [checkLoopSyncChain.go] at hchChk
          | cons tm tr =>
            rw [hh, hm] at hchChk; unfold checkLoopSyncChain.go at hchChk
            rw [haF] at hchChk
            cases hd1 : anchors[h1.dstId]? with
            | none => rw [hd1] at hchChk; cases hchChk
            | some aD1 =>
              cases hs2 : anchors[h2.srcId]? with
              | none => rw [hd1, hs2] at hchChk; cases hchChk
              | some aS2 =>
                rw [hd1, hs2] at hchChk; simp only [Bool.and_eq_true] at hchChk; exact hchChk.1.1.1.1.1.2
    have hLastBounds : checkAnchorInBounds gMetas LD aLast hLast.dstJRef = true := by
      have hgoLast : ∀ (hs : List LoopSyncHop) (ms : List Nat),
          checkLoopSyncChain.go S.sync gMetas anchors LD hs ms = true →
          hs.getLast? = some hLast →
          checkAnchorInBounds gMetas LD aLast hLast.dstJRef = true := by
        intro hs
        induction hs with
        | nil => intro _ _ h; cases h
        | cons h1 rest ih =>
          intro ms hchk hgl
          cases rest with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hgl; subst hgl
            cases ms with
            | nil =>
              unfold checkLoopSyncChain.go at hchk
              cases hs1 : anchors[h1.srcId]? with
              | none => rw [hs1] at hchk; cases hchk
              | some aS1 =>
                rw [hs1, haL] at hchk; simp only [Bool.and_eq_true] at hchk; exact hchk.1.2
            | cons _ _ => simp [checkLoopSyncChain.go] at hchk
          | cons h2 tl =>
            cases ms with
            | nil => simp [checkLoopSyncChain.go] at hchk
            | cons tm tr =>
              unfold checkLoopSyncChain.go at hchk
              cases hs1 : anchors[h1.srcId]? with
              | none => rw [hs1] at hchk; cases hchk
              | some _ =>
                cases hd1 : anchors[h1.dstId]? with
                | none => rw [hs1, hd1] at hchk; cases hchk
                | some _ =>
                  cases hs2 : anchors[h2.srcId]? with
                  | none => rw [hs1, hd1, hs2] at hchk; cases hchk
                  | some _ =>
                    rw [hs1, hd1, hs2] at hchk
                    obtain ⟨_, hrec⟩ := Bool.and_eq_true_iff.mp hchk
                    exact ih tr hrec (by simpa [List.getLast?_cons_cons] using hgl)
      exact hgoLast ch.hops ch.midTids hchChk hL
    have hjFnn : aFirst.sec = 1 → ((hFirst.srcJRef.eval q v₁ v₂).toNat : ℤ) = hFirst.srcJRef.eval q v₁ v₂ := by
      intro hs1; unfold checkAnchorInBounds at hFirstBounds; rw [hs1] at hFirstBounds
      simp only [beq_self_eq_true, ↓reduceIte, hgmF, Bool.and_eq_true] at hFirstBounds
      have hge := LinExpr3.nonnegOn_sound hFirstBounds.1 hLD
      exact Int.toNat_of_nonneg (by simpa [JRef.eval] using hge)
    have hjLnn : aLast.sec = 1 → ((hLast.dstJRef.eval q v₁ v₂).toNat : ℤ) = hLast.dstJRef.eval q v₁ v₂ := by
      intro hs1; unfold checkAnchorInBounds at hLastBounds; rw [hs1] at hLastBounds
      simp only [beq_self_eq_true, ↓reduceIte, hgmL, Bool.and_eq_true] at hLastBounds
      have hge := LinExpr3.nonnegOn_sound hLastBounds.1 hLD
      exact Int.toNat_of_nonneg (by simpa [JRef.eval] using hge)
    -- `kSrc`, `kDst`, `kF`, `kL` lookup equations
    let itF : List (Nat × Nat) :=
      if aFirst.sec = 1 then [(0, gmF.unrollP * (hFirst.srcJRef.eval q v₁ v₂).toNat + aFirst.phase)] else []
    let itL : List (Nat × Nat) :=
      if aLast.sec = 1 then [(0, gmL.unrollP * (hLast.dstJRef.eval q v₁ v₂).toNat + aLast.phase)] else []
    have hkSrc : ∀ e, (if iS.hasLoop then some ((vS.mulC (iS.phaseMod : ℤ)).add (LinExpr3.const (rS : ℤ))) else none) = some e →
        ((itS.lookup 0).getD 0 : ℤ) = e.eval q v₁ v₂ := by
      intro e he
      cases hlp : iS.hasLoop with
      | false => rw [hlp] at he; cases he
      | true =>
        rw [hlp] at he hitS; injection he with he'; subst he'
        obtain ⟨hnn, hitEq⟩ := hitS; subst hitEq
        simp only [List.lookup, BEq.rfl, Option.getD_some, LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const]
        push_cast; rw [Int.toNat_of_nonneg hnn, ← hvS]; unfold LinExpr3.eval; ring
    have hkSrcShift : ∀ e, ((if iS.hasLoop then some ((vS.mulC (iS.phaseMod : ℤ)).add (LinExpr3.const (rS : ℤ))) else none).map
        (fun e' => e'.add (LinExpr3.const (aS.doneDelta : ℤ)))) = some e →
        (((DlfSummary.shiftDoneIters aS.doneDelta itS).lookup 0).getD 0 : ℤ) = e.eval q v₁ v₂ := by
      intro e he
      cases hlp : iS.hasLoop with
      | false => rw [hlp] at he; cases he
      | true =>
        rw [hlp] at he hitS; simp only [↓reduceIte, Option.map_some, Option.some.injEq] at he; subst he
        obtain ⟨hnn, hitEq⟩ := hitS; subst hitEq
        simp only [DlfSummary.shiftDoneIters, BEq.rfl, ↓reduceIte, List.lookup, Option.getD_some,
          LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const]
        push_cast; rw [Int.toNat_of_nonneg hnn, ← hvS]; unfold LinExpr3.eval; ring
    have hkDst : ∀ e, (if iD.hasLoop then some ((vD.mulC (iD.phaseMod : ℤ)).add (LinExpr3.const (rD : ℤ))) else none) = some e →
        ((itD.lookup 0).getD 0 : ℤ) = e.eval q v₁ v₂ := by
      intro e he
      cases hlp : iD.hasLoop with
      | false => rw [hlp] at he; cases he
      | true =>
        rw [hlp] at he hitD; injection he with he'; subst he'
        obtain ⟨hnn, hitEq⟩ := hitD; subst hitEq
        simp only [List.lookup, BEq.rfl, Option.getD_some, LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const]
        push_cast; rw [Int.toNat_of_nonneg hnn, ← hvD]; unfold LinExpr3.eval; ring
    have hkF : ∀ e, (if aFirst.sec == 1 then some ((hFirst.srcJRef.toLinExpr3.mulC (gmF.unrollP : ℤ)).add (LinExpr3.const (aFirst.phase : ℤ))) else none) = some e →
        ((itF.lookup 0).getD 0 : ℤ) = e.eval q v₁ v₂ := by
      intro e he
      by_cases hs1 : aFirst.sec = 1
      · simp only [hs1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at he; subst he
        dsimp only [itF]; rw [if_pos hs1]
        simp only [List.lookup, BEq.rfl, Option.getD_some, LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const]
        push_cast; rw [hjFnn hs1]; unfold JRef.eval LinExpr3.eval; ring
      · have hs1F : (aFirst.sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
        rw [hs1F] at he; cases he
    have hkL : ∀ e, (if aLast.sec == 1 then some ((hLast.dstJRef.toLinExpr3.mulC (gmL.unrollP : ℤ)).add (LinExpr3.const (aLast.phase : ℤ))) else none) = some e →
        ((itL.lookup 0).getD 0 : ℤ) = e.eval q v₁ v₂ := by
      intro e he
      by_cases hs1 : aLast.sec = 1
      · simp only [hs1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at he; subst he
        dsimp only [itL]; rw [if_pos hs1]
        simp only [List.lookup, BEq.rfl, Option.getD_some, LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const]
        push_cast; rw [hjLnn hs1]; unfold JRef.eval LinExpr3.eval; ring
      · have hs1F : (aLast.sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
        rw [hs1F] at he; cases he
    refine syncBefore_of_loopSyncChain hnoSym hew hdisj hD0 hLD htmaps huniTop hatomsTop0 hgmAll hancAll hRP hchChk hE hW hF hL haF haL (hgFEq ▸ hgS) htS (hgLEq ▸ hgD) htD ?_ ?_ ?_
    · -- hDone
      dsimp only
      have hitFEq : (if aFirst.sec = 1 then [(0, (gMetas[aFirst.grpIdx]?.map (·.unrollP)).getD 1 * (hFirst.srcJRef.eval q v₁ v₂).toNat + aFirst.phase)] else []) = itF := by
        simp [itF, hgmF]
      rw [hitFEq]
      cases heng : aS.engine with
      | false =>
        rw [heng] at hdoneB; simp only [Bool.false_eq_true, ↓reduceIte] at hdoneB ⊢
        obtain ⟨hncB, hcmpB⟩ := Bool.and_eq_true_iff.mp hdoneB
        exact ⟨of_not_true hncB, by simpa using checkPathPosCmp_sound hcmpB hLD hkSrc hkF⟩
      | true =>
        rw [heng] at hdoneB; simp only [↓reduceIte] at hdoneB ⊢
        cases hcp : aFirst.isCopy with
        | true =>
          rw [hcp] at hdoneB; simp only [↓reduceIte] at hdoneB
          obtain ⟨hpathB, hitB⟩ := Bool.and_eq_true_iff.mp hdoneB
          left; refine ⟨rfl, beq_iff_eq.mp hpathB, ?_⟩
          cases hlp : iS.hasLoop with
          | false =>
            rw [hlp] at hitB hitS; simp only [Bool.false_eq_true, ↓reduceIte] at hitB
            have hne1 : aFirst.sec ≠ 1 := by
              intro h1; rw [h1] at hitB; simp at hitB
            dsimp only [itF]; rw [if_neg hne1, hitS]
          | true =>
            rw [hlp] at hitB hitS; simp only [↓reduceIte] at hitB
            obtain ⟨hs1B, hleB⟩ := Bool.and_eq_true_iff.mp hitB
            have hs1 : aFirst.sec = 1 := beq_iff_eq.mp hs1B
            simp only [hs1, beq_self_eq_true, ↓reduceIte] at hleB
            obtain ⟨hle1, hle2⟩ := Bool.and_eq_true_iff.mp hleB
            have h1 := LinExpr3.leOn_sound hle1 hLD
            have h2 := LinExpr3.leOn_sound hle2 hLD
            have he1 := hkSrc ((vS.mulC (iS.phaseMod : ℤ)).add (LinExpr3.const (rS : ℤ))) (by simp [hlp])
            have he2 := hkF ((hFirst.srcJRef.toLinExpr3.mulC (gmF.unrollP : ℤ)).add (LinExpr3.const (aFirst.phase : ℤ))) (by simp [hs1])
            obtain ⟨_, hitEq⟩ := hitS
            dsimp only [itF]; rw [if_pos hs1, hitEq]
            have hvalEq : gmF.unrollP * (hFirst.srcJRef.eval q v₁ v₂).toNat + aFirst.phase = iS.phaseMod * vSv.toNat + rS := by
              have hA : ((itS.lookup 0).getD 0 : ℤ) = ((iS.phaseMod * vSv.toNat + rS : Nat) : ℤ) := by rw [hitEq]; rfl
              have hB' : ((itF.lookup 0).getD 0 : ℤ) = ((gmF.unrollP * (hFirst.srcJRef.eval q v₁ v₂).toNat + aFirst.phase : Nat) : ℤ) := by
                dsimp only [itF]; rw [if_pos hs1]; rfl
              omega
            rw [hvalEq]
        | false =>
          rw [hcp] at hdoneB; simp only [Bool.false_eq_true, ↓reduceIte] at hdoneB
          obtain ⟨hnd, hcmpB⟩ := Bool.and_eq_true_iff.mp hdoneB
          obtain ⟨hneEmpty, hnoCp⟩ := Bool.and_eq_true_iff.mp hnd
          have hnoCopyOp : S.sync.hasCopyOpAt aS.group aS.syncPath = false := by
            have hhcF : hcS = false := of_not_true hnoCp
            rw [hhcS, heng, hneEmpty, Bool.true_and, Bool.true_and] at hhcF
            exact hhcF
          right
          refine ⟨by intro h; rw [h] at hneEmpty; simp at hneEmpty, hnoCopyOp, rfl,
            by simpa using checkPathPosCmp_sound hcmpB hLD hkSrcShift hkF⟩
    · -- hStart
      dsimp only
      have hitLEq : (if aLast.sec = 1 then [(0, (gMetas[aLast.grpIdx]?.map (·.unrollP)).getD 1 * (hLast.dstJRef.eval q v₁ v₂).toNat + aLast.phase)] else []) = itL := by
        simp [itL, hgmL]
      rw [hitLEq]
      obtain ⟨hncB, hcmpB⟩ := Bool.and_eq_true_iff.mp hstartB
      exact ⟨of_not_true hncB, by simpa using checkPathPosCmp_sound hcmpB hLD hkL hkDst⟩
    · -- hProxy
      intro has1 has2
      dsimp only
      have hitFEq : (if aFirst.sec = 1 then [(0, (gMetas[aFirst.grpIdx]?.map (·.unrollP)).getD 1 * (hFirst.srcJRef.eval q v₁ v₂).toNat + aFirst.phase)] else []) = itF := by
        simp [itF, hgmF]
      rw [hitFEq]
      exact checkProxyFenceForChain_sound hLD hoccS hkSrc hkF hproxyB has1 has2
  cases hdir : dir with
  | false =>
    rw [hdir] at hchk; unfold checkSyncChainForPair at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    exact Or.inl (helper a₁ a₂ info₁ info₂ r₁ r₂ hc₁ g₁ g₂ t₁ p₁ t₂ iters₁ iters₂ ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ v₁ v₂
      hhc₁ (by simp [LinExpr3.eval]) (by simp [LinExpr3.eval]) hg₁ ht₁ hg₂ ht₂ hocc₁ hit₁ hit₂ hchk)
  | true =>
    rw [hdir] at hchk; unfold checkSyncChainForPair at hchk; simp only [↓reduceIte] at hchk
    exact Or.inr (helper a₂ a₁ info₂ info₁ r₂ r₁ hc₂ g₂ g₁ t₂ p₂ t₁ iters₂ iters₁ ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ v₂ v₁
      hhc₂ (by simp [LinExpr3.eval]) (by simp [LinExpr3.eval]) hg₂ ht₂ hg₁ ht₁ hocc₂ hit₂ hit₁ hchk)

private theorem checkExactDisjHeader_sound
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {i j : Nat} {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessCaseInfo}
    {r₁ r₂ : Nat} {prof₁ prof₂ : AddrProfile}
    {skipSameTid skipSameTP sameTidPo itersKnownDiff : Bool}
    {t₁ p₁ t₂ p₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    (hHdr : checkExactDisjHeader i j a₁ a₂ info₁ info₂ r₁ r₂ skipSameTid skipSameTP sameTidPo itersKnownDiff = true)
    (hDisjProf : ∀ addr₁ addr₂,
      prof₁.Contains t₁ p₁ addr₁ → prof₂.Contains t₂ p₂ addr₂ →
      (skipSameTid = true → t₁ ≠ t₂) →
      (skipSameTP = true → (t₁, p₁) ≠ (t₂, p₂)) →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes)
    (hne : (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂))
    (hp₁ : p₁ < a₁.parts) (hp₂ : p₂ < a₂.parts)
    (hitDiff : itersKnownDiff = true → iters₁ ≠ iters₂)
    (hitShape₁ : if info₁.hasLoop then ∃ k₁, iters₁ = [(0, k₁)] ∧ k₁ % info₁.phaseMod = r₁ else iters₁ = [])
    (hitShape₂ : if info₂.hasLoop then ∃ k₂, iters₂ = [(0, k₂)] ∧ k₂ % info₂.phaseMod = r₂ else iters₂ = [])
    (hprof₁ : ∀ addr₁, evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ → prof₁.Contains t₁ p₁ addr₁)
    (hprof₂ : ∀ addr₂, evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ → prof₂.Contains t₂ p₂ addr₂)
    (hEqInfo : i = j → a₁ = a₂ ∧ info₁ = info₂) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  unfold checkExactDisjHeader at hHdr
  by_cases hbadTP : (skipSameTP && !(i == j && !itersKnownDiff &&
      (!info₁.hasLoop || (!a₁.engine && decide (a₁.syncPath.length = 2))))) = true
  · rw [if_pos hbadTP] at hHdr; cases hHdr
  · rw [if_neg hbadTP] at hHdr
    have hsameOk := hHdr
    by_cases hst : skipSameTid = true ∧ t₁ = t₂
    · obtain ⟨hskipT, htEq⟩ := hst
      rw [hskipT] at hsameOk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsameOk
      cases hpo : sameTidPo with
      | false => rw [hpo] at hsameOk; simp at hsameOk
      | true =>
        rw [hpo] at hsameOk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsameOk
        obtain ⟨h1, hcond⟩ := Bool.and_eq_true_iff.mp hsameOk
        obtain ⟨h1a, hgB⟩ := Bool.and_eq_true_iff.mp h1
        obtain ⟨h2, hasyncB⟩ := Bool.and_eq_true_iff.mp h1a
        obtain ⟨he1B, he2B⟩ := Bool.and_eq_true_iff.mp h2
        have he₁ : a₁.engine = false := of_not_true he1B
        have he₂ : a₂.engine = false := of_not_true he2B
        have haAsync : a₁.async = a₂.async := beq_iff_eq.mp hasyncB
        have hg : a₁.group = a₂.group := beq_iff_eq.mp hgB
        left
        rcases Bool.or_eq_true_iff.mp hcond with hpo12 | hself
        · rcases Bool.or_eq_true_iff.mp hpo12 with hpNe | hoNe
          · exact syncHbOrdered_of_sameTid_trichotomy he₁ he₂ haAsync hg htEq
              (Or.inl (programPosCmp_ne_eq_of_path_ne 0 a₁.syncPath iters₁ a₂.syncPath iters₂ (bne_iff_ne.mp hpNe)))
          · exact syncHbOrdered_of_sameTid_trichotomy he₁ he₂ haAsync hg htEq (Or.inr (bne_iff_ne.mp hoNe))
        · obtain ⟨hijB, hsub⟩ := Bool.and_eq_true_iff.mp hself
          have hij : i = j := beq_iff_eq.mp hijB
          obtain ⟨haEq, hiEq⟩ := hEqInfo hij
          subst hij; subst haEq; subst hiEq
          by_cases hikd : itersKnownDiff = true
          · rw [hikd] at hsub; simp only [↓reduceIte, decide_eq_true_eq] at hsub
            have hitNe := hitDiff hikd
            cases hlp : info₁.hasLoop with
            | false => rw [hlp] at hitShape₁ hitShape₂; exact absurd (hitShape₁.trans hitShape₂.symm) hitNe
            | true =>
              rw [hlp] at hitShape₁ hitShape₂
              obtain ⟨k₁, h1e, _⟩ := hitShape₁; obtain ⟨k₂, h2e, _⟩ := hitShape₂
              subst h1e; subst h2e
              have hkNe : k₁ ≠ k₂ := fun h => hitNe (by rw [h])
              exact syncHbOrdered_of_sameTid_trichotomy he₁ he₂ rfl rfl htEq
                (Or.inl (programPosCmp_ne_eq_of_iter0_ne hsub hkNe))
          · have hikdF : itersKnownDiff = false := Bool.eq_false_iff.mpr hikd
            rw [hikdF] at hsub; simp only [Bool.false_eq_true, ↓reduceIte] at hsub
            cases hlp : info₁.hasLoop with
            | false =>
              rw [hlp] at hsub hitShape₁ hitShape₂; simp only [Bool.false_eq_true, ↓reduceIte] at hsub
              have hp1 : a₁.parts = 1 := beq_iff_eq.mp hsub
              have hpEq : p₁ = p₂ := by omega
              exact absurd (by rw [htEq, hpEq, hitShape₁, hitShape₂]) hne
            | true =>
              rw [hlp] at hsub hitShape₁ hitShape₂; simp only [↓reduceIte] at hsub
              obtain ⟨hlenB, hrOrP⟩ := Bool.and_eq_true_iff.mp hsub
              have hlen2 : a₁.syncPath.length = 2 := decide_eq_true_eq.mp hlenB
              obtain ⟨k₁, h1e, hm1⟩ := hitShape₁; obtain ⟨k₂, h2e, hm2⟩ := hitShape₂
              subst h1e; subst h2e
              by_cases hkEq : k₁ = k₂
              · subst hkEq
                rcases Bool.or_eq_true_iff.mp hrOrP with hrNe | hp1B
                · exact absurd (hm1.symm.trans hm2) (bne_iff_ne.mp hrNe)
                · have hp1 : a₁.parts = 1 := beq_iff_eq.mp hp1B
                  have hpEq : p₁ = p₂ := by omega
                  exact absurd (by rw [htEq, hpEq]) hne
              · exact syncHbOrdered_of_sameTid_trichotomy he₁ he₂ rfl rfl htEq
                  (Or.inl (programPosCmp_ne_eq_of_iter0_ne hlen2 hkEq))
    · by_cases hstp : skipSameTP = true ∧ t₁ = t₂ ∧ p₁ = p₂
      · obtain ⟨hskTP, htEq, hpEq⟩ := hstp
        rw [hskTP] at hbadTP; simp only [Bool.true_and] at hbadTP
        have hokTP : (i == j && !itersKnownDiff && (!info₁.hasLoop || (!a₁.engine && decide (a₁.syncPath.length = 2)))) = true := by
          cases hb : (i == j && !itersKnownDiff && (!info₁.hasLoop || (!a₁.engine && decide (a₁.syncPath.length = 2))))
          · rw [hb] at hbadTP; simp at hbadTP
          · rfl
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hokTP
        obtain ⟨⟨rfl, _⟩, hlpOr⟩ := hokTP
        obtain ⟨haEq, hiEq⟩ := hEqInfo rfl; subst haEq; subst hiEq
        cases hlp : info₁.hasLoop with
        | false =>
          rw [hlp] at hitShape₁ hitShape₂
          exact absurd (by rw [htEq, hpEq, hitShape₁, hitShape₂]) hne
        | true =>
          rw [hlp] at hlpOr hitShape₁ hitShape₂
          simp only [Bool.not_true, Bool.false_eq_true, false_or] at hlpOr
          obtain ⟨heB, hlen2⟩ := hlpOr
          obtain ⟨k₁, h1e, _⟩ := hitShape₁; obtain ⟨k₂, h2e, _⟩ := hitShape₂
          subst h1e; subst h2e
          have hkNe : k₁ ≠ k₂ := fun h => hne (by rw [htEq, hpEq, h])
          left
          exact syncHbOrdered_of_sameTid_trichotomy (of_not_true heB) (of_not_true heB) rfl rfl htEq
            (Or.inl (programPosCmp_ne_eq_of_iter0_ne hlen2 hkNe))
      · right
        intro addr₁ addr₂ hev₁ hev₂
        refine hDisjProf addr₁ addr₂ (hprof₁ addr₁ hev₁) (hprof₂ addr₂ hev₂) ?_ ?_
        · intro hsk htEq; exact hst ⟨hsk, htEq⟩
        · intro hskTP htpEq
          exact hstp ⟨hskTP, (Prod.mk.inj htpEq).1, (Prod.mk.inj htpEq).2⟩

private theorem checkExactDisjRule_sound
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {i j : Nat} {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessCaseInfo}
    {r₁ r₂ : Nat} {prof₁ prof₂ : AddrProfile}
    {skipSameTid skipSameTP sameTidPo itersKnownDiff : Bool}
    {t₁ p₁ t₂ p₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    (hchk : checkExactDisjRule i j a₁ a₂ info₁ info₂ r₁ r₂ prof₁ prof₂ skipSameTid skipSameTP sameTidPo itersKnownDiff = true)
    (hne : (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂))
    (hp₁ : p₁ < a₁.parts) (hp₂ : p₂ < a₂.parts)
    (hitDiff : itersKnownDiff = true → iters₁ ≠ iters₂)
    (hitShape₁ : if info₁.hasLoop then ∃ k₁, iters₁ = [(0, k₁)] ∧ k₁ % info₁.phaseMod = r₁ else iters₁ = [])
    (hitShape₂ : if info₂.hasLoop then ∃ k₂, iters₂ = [(0, k₂)] ∧ k₂ % info₂.phaseMod = r₂ else iters₂ = [])
    (hprof₁ : ∀ addr₁, evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ → prof₁.Contains t₁ p₁ addr₁)
    (hprof₂ : ∀ addr₂, evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ → prof₂.Contains t₂ p₂ addr₂)
    (hEqInfo : i = j → a₁ = a₂ ∧ info₁ = info₂) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  obtain ⟨hHdr, hProf⟩ := Bool.and_eq_true_iff.mp hchk
  exact checkExactDisjHeader_sound hHdr
    (fun _ _ hc₁ hc₂ ht htp => disjointMod_of_checkProfilesDisjoint hProf hc₁ hc₂ ht htp)
    hne hp₁ hp₂ hitDiff hitShape₁ hitShape₂ hprof₁ hprof₂ hEqInfo

private theorem checkLoopEqRule_sound
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta} {anchors : Array LoopAnchorSpec}
    {LD : LinDom3} {i j : Nat} {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessCaseInfo}
    {r₁ r₂ : Nat} {hc₁ hc₂ : Bool} {prof₁ prof₂ : AddrProfile} {isSingletonTid itersKnownDiff itersKnownEq : Bool} {rule : LoopEqRule}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {x : ℤ} {q : Nat} {v₁ v₂ : ℤ}
    {t₁ p₁ t₂ p₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {g₁ g₂ : SyncGroupSummary}
    (hnoSym : checkNoSymGroups S.sync = true)
    (hew : S.sync.explicitWarpSync = false)
    (hdisj : checkGroupsDisjoint S.sync = true)
    (hD0 : D.Holds x q 0)
    (hLD : LD.Holds q v₁ v₂)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atomsTop)
    (hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → gMetas[gi]? = some gm →
      checkGroupLoopMeta D tmapVals atomsTop fuel g gm = true)
    (hancAll : ∀ (id : Nat) a, anchors[id]? = some a →
      checkAnchorSpec S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (hRP : ∀ (id : Nat) a g t (htNum : t < S.sync.numSyncThreads L cid M₀ cuts),
      anchors[id]? = some a → a.isWait = true → a.isCopy = false → a.objId % 5 = 1 →
      S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
      (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, htNum⟩)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    (hg₁ : S.sync.groups[info₁.grpIdx]? = some g₁) (ht₁ : t₁ ∈ g₁.threads)
    (hg₂ : S.sync.groups[info₂.grpIdx]? = some g₂) (ht₂ : t₂ ∈ g₂.threads)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂)
    (hne : (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂))
    (hp₁ : p₁ < a₁.parts) (hp₂ : p₂ < a₂.parts)
    (hsingTid : i = j → isSingletonTid = true → t₁ = t₂)
    (hitDiff : itersKnownDiff = true → iters₁ ≠ iters₂)
    (hitEq : itersKnownEq = true → iters₁ = iters₂)
    (hr₁Lt : r₁ < info₁.phaseMod) (hr₂Lt : r₂ < info₂.phaseMod)
    (hit₁ : if info₁.hasLoop then 0 ≤ v₁ ∧ iters₁ = [(0, info₁.phaseMod * v₁.toNat + r₁)] else iters₁ = [])
    (hit₂ : if info₂.hasLoop then 0 ≤ v₂ ∧ iters₂ = [(0, info₂.phaseMod * v₂.toNat + r₂)] else iters₂ = [])
    (hhc₁ : hc₁ = (a₁.engine && !a₁.donePath.isEmpty && S.sync.hasCopyOpAt a₁.group a₁.syncPath))
    (hhc₂ : hc₂ = (a₂.engine && !a₂.donePath.isEmpty && S.sync.hasCopyOpAt a₂.group a₂.syncPath))
    (hprof₁ : ∀ addr₁, evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ → prof₁.Contains t₁ p₁ addr₁)
    (hprof₂ : ∀ addr₂, evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ → prof₂.Contains t₂ p₂ addr₂)
    (hEqInfo : i = j → a₁ = a₂ ∧ info₁ = info₂)
    (hchk : checkLoopEqRule S gMetas anchors LD i j a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ prof₁ prof₂ isSingletonTid itersKnownDiff itersKnownEq rule = true) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  cases rule with
  | exactDisj skT skTP po =>
    have hsh₁ : if info₁.hasLoop then ∃ k₁, iters₁ = [(0, k₁)] ∧ k₁ % info₁.phaseMod = r₁ else iters₁ = [] := by
      cases hlp : info₁.hasLoop with
      | false => rw [hlp] at hit₁; exact hit₁
      | true =>
        rw [hlp] at hit₁
        refine ⟨info₁.phaseMod * v₁.toNat + r₁, hit₁.2, ?_⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁Lt]
    have hsh₂ : if info₂.hasLoop then ∃ k₂, iters₂ = [(0, k₂)] ∧ k₂ % info₂.phaseMod = r₂ else iters₂ = [] := by
      cases hlp : info₂.hasLoop with
      | false => rw [hlp] at hit₂; exact hit₂
      | true =>
        rw [hlp] at hit₂
        refine ⟨info₂.phaseMod * v₂.toNat + r₂, hit₂.2, ?_⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂Lt]
    exact checkExactDisjRule_sound hchk hne hp₁ hp₂ hitDiff hsh₁ hsh₂ hprof₁ hprof₂ hEqInfo
  | syncChain dir ch =>
    left
    exact checkSyncChainForPair_sound hnoSym hew hdisj hD0 hLD htmaps huniTop hatomsTop0 hgmAll hancAll hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hit₁ hit₂ hhc₁ hhc₂ hchk
  | singletonSelf =>
    unfold checkLoopEqRule at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨hij, hsB⟩, heqB⟩, hp1⟩ := hchk
    have haEq := (hEqInfo hij).1
    have htEq := hsingTid hij hsB
    have hitE := hitEq heqB
    have hpEq : p₁ = p₂ := by rw [← haEq, hp1] at hp₂; omega
    exact absurd (by rw [hij, htEq, hpEq, hitE]) hne

private theorem checkLoopPairRule_sound
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta} {anchors : Array LoopAnchorSpec}
    {i j : Nat} {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessCaseInfo}
    {r₁ r₂ : Nat} {hc₁ hc₂ : Bool} {prof₁ prof₂ : AddrProfile} {isSingletonTid : Bool} {rule : LoopPairRule}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {x : ℤ} {q : Nat} {v₁ v₂ : ℤ}
    {t₁ p₁ t₂ p₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {g₁ g₂ : SyncGroupSummary}
    (hnoSym : checkNoSymGroups S.sync = true)
    (hew : S.sync.explicitWarpSync = false)
    (hdisj : checkGroupsDisjoint S.sync = true)
    (hD0 : D.Holds x q 0)
    (hBase : (basePairDom D.qMax info₁ r₁ info₂ r₂).Holds q v₁ v₂)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atomsTop)
    (hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → gMetas[gi]? = some gm →
      checkGroupLoopMeta D tmapVals atomsTop fuel g gm = true)
    (hancAll : ∀ (id : Nat) a, anchors[id]? = some a →
      checkAnchorSpec S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (hRP : ∀ (id : Nat) a g t (htNum : t < S.sync.numSyncThreads L cid M₀ cuts),
      anchors[id]? = some a → a.isWait = true → a.isCopy = false → a.objId % 5 = 1 →
      S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
      (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, htNum⟩)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    (hg₁ : S.sync.groups[info₁.grpIdx]? = some g₁) (ht₁ : t₁ ∈ g₁.threads)
    (hg₂ : S.sync.groups[info₂.grpIdx]? = some g₂) (ht₂ : t₂ ∈ g₂.threads)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂)
    (hne : (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂))
    (hp₁ : p₁ < a₁.parts) (hp₂ : p₂ < a₂.parts)
    (hsingTid : i = j → isSingletonTid = true → t₁ = t₂)
    (hr₁Lt : r₁ < info₁.phaseMod) (hr₂Lt : r₂ < info₂.phaseMod)
    (hit₁ : if info₁.hasLoop then 0 ≤ v₁ ∧ iters₁ = [(0, info₁.phaseMod * v₁.toNat + r₁)] else iters₁ = [])
    (hit₂ : if info₂.hasLoop then 0 ≤ v₂ ∧ iters₂ = [(0, info₂.phaseMod * v₂.toNat + r₂)] else iters₂ = [])
    (hhc₁ : hc₁ = (a₁.engine && !a₁.donePath.isEmpty && S.sync.hasCopyOpAt a₁.group a₁.syncPath))
    (hhc₂ : hc₂ = (a₂.engine && !a₂.donePath.isEmpty && S.sync.hasCopyOpAt a₂.group a₂.syncPath))
    (hprof₁ : ∀ addr₁, evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ → prof₁.Contains t₁ p₁ addr₁)
    (hprof₂ : ∀ addr₂, evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ → prof₂.Contains t₂ p₂ addr₂)
    (hEqInfo : i = j → a₁ = a₂ ∧ info₁ = info₂)
    (hchk : checkLoopPairRule S D.qMax gMetas anchors i j a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ prof₁ prof₂ isSingletonTid rule = true) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  set base := basePairDom D.qMax info₁ r₁ info₂ r₂
  have hB : base.Holds q v₁ v₂ := hBase
  obtain ⟨hq1, hqM, hlo1, hhi1, hlo2, hhi2⟩ := hB
  cases rule with
  | exactDisj skT skTP po =>
    exact checkLoopEqRule_sound (itersKnownDiff := false) (itersKnownEq := false) (rule := .exactDisj skT skTP po) hnoSym hew hdisj hD0 hBase htmaps huniTop hatomsTop0 hgmAll hancAll
      hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hne hp₁ hp₂ hsingTid (fun h => by cases h) (fun h => by cases h) hr₁Lt hr₂Lt hit₁ hit₂ hhc₁ hhc₂ hprof₁ hprof₂ hEqInfo hchk
  | syncOneDir dir ch =>
    left
    exact checkSyncChainForPair_sound hnoSym hew hdisj hD0 hBase htmaps huniTop hatomsTop0 hgmAll hancAll
      hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hit₁ hit₂ hhc₁ hhc₂ hchk
  | topLoopSplit onSide2 tQ tC ltDir ltCh geDir geCh =>
    unfold checkLoopPairRule at hchk; dsimp only at hchk
    cases onSide2 with
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hchk
      have hltB := hchk.2.1
      have hgeB := hchk.2.2
      by_cases hlt : v₂ < tQ * (q : ℤ) + tC
      · rcases hltB with hemp | hch
        · have := LinExpr3.ltOn_sound hemp hBase
          simp only [LinExpr3.eval, base, basePairDom, zero_mul, zero_add] at this hlo2
          omega
        · left
          refine checkSyncChainForPair_sound hnoSym hew hdisj hD0 ?_ htmaps huniTop hatomsTop0 hgmAll hancAll
            hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hit₁ hit₂ hhc₁ hhc₂ hch
          refine ⟨hq1, hqM, hlo1, hhi1, hlo2, ?_⟩; dsimp only; omega
      · rcases hgeB with hemp | hch
        · have := LinExpr3.ltOn_sound hemp hBase
          simp only [LinExpr3.eval, base, basePairDom, zero_mul, zero_add] at this hhi2
          omega
        · left
          refine checkSyncChainForPair_sound hnoSym hew hdisj hD0 ?_ htmaps huniTop hatomsTop0 hgmAll hancAll
            hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hit₁ hit₂ hhc₁ hhc₂ hch
          refine ⟨hq1, hqM, hlo1, hhi1, ?_, hhi2⟩; dsimp only; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hchk
      have hltB := hchk.2.1
      have hgeB := hchk.2.2
      by_cases hlt : v₁ < tQ * (q : ℤ) + tC
      · rcases hltB with hemp | hch
        · have := LinExpr3.ltOn_sound hemp hBase
          simp only [LinExpr3.eval, base, basePairDom, zero_mul, zero_add] at this hlo1
          omega
        · left
          refine checkSyncChainForPair_sound hnoSym hew hdisj hD0 ?_ htmaps huniTop hatomsTop0 hgmAll hancAll
            hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hit₁ hit₂ hhc₁ hhc₂ hch
          refine ⟨hq1, hqM, hlo1, ?_, hlo2, hhi2⟩; dsimp only; omega
      · rcases hgeB with hemp | hch
        · have := LinExpr3.ltOn_sound hemp hBase
          simp only [LinExpr3.eval, base, basePairDom, zero_mul, zero_add] at this hhi1
          omega
        · left
          refine checkSyncChainForPair_sound hnoSym hew hdisj hD0 ?_ htmaps huniTop hatomsTop0 hgmAll hancAll
            hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hit₁ hit₂ hhc₁ hhc₂ hch
          refine ⟨hq1, hqM, ?_, hhi1, hlo2, hhi2⟩; dsimp only; omega
  | loopSplit dLo dHi fwdCh bwdCh midRules =>
    unfold checkLoopPairRule at hchk; dsimp only at hchk
    obtain ⟨h12, hrestLS⟩ := Bool.and_eq_true_iff.mp hchk
    obtain ⟨hlp1, hlp2⟩ := Bool.and_eq_true_iff.mp h12
    obtain ⟨hfb, hmidB⟩ := Bool.and_eq_true_iff.mp hrestLS
    obtain ⟨hfwdB, hbwdB⟩ := Bool.and_eq_true_iff.mp hfb
    by_cases hgt : v₂ ≥ v₁ + (dHi + 1)
    · rcases Bool.or_eq_true_iff.mp hfwdB with hemp | hch
      · have := LinExpr3.ltOn_sound hemp hBase
        simp only [LinExpr3.eval, base, basePairDom, zero_mul, zero_add] at this hlo1 hhi2
        omega
      · left
        refine checkSyncChainForPair_sound hnoSym hew hdisj hD0 ?_ htmaps huniTop hatomsTop0 hgmAll hancAll
          hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hit₁ hit₂ hhc₁ hhc₂ hch
        refine ⟨hq1, hqM, hlo1, ?_, ?_, hhi2⟩
        · dsimp only; split_ifs with hqEq
          · have hqE : base.hi2Q = base.hi1Q := beq_iff_eq.mp hqEq
            have hv0 : base.hi2V1 = 0 := rfl
            rw [hqE, hv0, zero_mul, add_zero] at hhi2
            simp only [min_def]; split_ifs <;> linarith
          · exact hhi1
        · dsimp only; linarith
    · by_cases hlt : v₂ ≤ v₁ + (dLo - 1)
      · rcases Bool.or_eq_true_iff.mp hbwdB with hemp | hch
        · have := LinExpr3.ltOn_sound hemp hBase
          simp only [LinExpr3.eval, base, basePairDom, zero_mul, zero_add] at this hhi1 hlo2
          omega
        · left
          refine checkSyncChainForPair_sound hnoSym hew hdisj hD0 ?_ htmaps huniTop hatomsTop0 hgmAll hancAll
            hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hit₁ hit₂ hhc₁ hhc₂ hch
          refine ⟨hq1, hqM, ?_, hhi1, hlo2, ?_⟩
          · dsimp only; split_ifs with hqEq
            · have hqE : base.lo2Q = base.lo1Q := beq_iff_eq.mp hqEq
              have hv0 : base.lo2V1 = 0 := rfl
              rw [hqE, hv0, zero_mul, add_zero] at hlo2
              simp only [max_def]; split_ifs <;> linarith
            · exact hlo1
          · dsimp only; linarith
      · -- `dLo ≤ v₂ - v₁ ≤ dHi`
        set d : ℤ := v₂ - v₁
        have hdLo : dLo ≤ d := by omega
        have hdHi : d ≤ dHi := by omega
        have hdLH : dLo ≤ dHi := by omega
        set off : Nat := (d - dLo).toNat
        have hoffLt : off < (if dLo ≤ dHi then (dHi - dLo + 1).toNat else 0) := by
          rw [if_pos hdLH]; omega
        have hmidAt := List.all_eq_true.mp hmidB off (List.mem_range.mpr hoffLt)
        have hdEq : dLo + (off : ℤ) = d := by omega
        rw [hdEq] at hmidAt
        cases hfind : midRules.find? (fun p => p.1 == d) with
        | none => rw [hfind] at hmidAt; cases hmidAt
        | some pr =>
          rw [hfind] at hmidAt
          have hldEq : (LinDom3.mk base.qMax base.lo1Q base.lo1C base.hi1Q base.hi1C
              0 1 d 0 1 d).Holds q v₁ v₂ := ⟨hq1, hqM, hlo1, hhi1, by dsimp only; omega, by dsimp only; omega⟩
          have hitDiff : (decide (info₁.phaseMod = info₂.phaseMod) && (decide (d ≠ 0) || decide (r₁ ≠ r₂))) = true →
              iters₁ ≠ iters₂ := by
            intro hcond
            rw [hlp1] at hit₁; rw [hlp2] at hit₂
            obtain ⟨hnn1, h1e⟩ := hit₁; obtain ⟨hnn2, h2e⟩ := hit₂
            intro hEq; rw [h1e, h2e] at hEq
            injection hEq with hpair; injection hpair with _ hkEq
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨hpmEq, hdOrR⟩ := hcond
            rw [hpmEq] at hkEq hr₁Lt
            have hpmPos : 0 < info₂.phaseMod := by omega
            rcases hdOrR with hdNe | hrNe
            · have hdiv : (info₂.phaseMod * v₁.toNat + r₁) / info₂.phaseMod = (info₂.phaseMod * v₂.toNat + r₂) / info₂.phaseMod :=
                congrArg (· / info₂.phaseMod) hkEq
              rw [Nat.mul_add_div hpmPos, Nat.mul_add_div hpmPos,
                  Nat.div_eq_of_lt hr₁Lt, Nat.div_eq_of_lt hr₂Lt] at hdiv
              omega
            · have hmod := congrArg (· % info₂.phaseMod) hkEq
              rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁Lt, Nat.mod_eq_of_lt hr₂Lt] at hmod
              exact hrNe hmod
          have hitEq : (decide (info₁.phaseMod = info₂.phaseMod) && decide (d = 0) && decide (r₁ = r₂)) = true →
              iters₁ = iters₂ := by
            intro hcond
            rw [hlp1] at hit₁; rw [hlp2] at hit₂
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨⟨hpmEq, hd0⟩, hrEq⟩ := hcond
            have hvEq : v₁.toNat = v₂.toNat := by omega
            rw [hit₁.2, hit₂.2, hpmEq, hvEq, hrEq]
          exact checkLoopEqRule_sound hnoSym hew hdisj hD0 hldEq htmaps huniTop hatomsTop0 hgmAll hancAll
            hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hne hp₁ hp₂ hsingTid hitDiff hitEq hr₁Lt hr₂Lt hit₁ hit₂ hhc₁ hhc₂ hprof₁ hprof₂ hEqInfo hmidAt
  | constIterMatrix n₁ n₂ cells =>
    unfold checkLoopPairRule at hchk; dsimp only at hchk
    obtain ⟨hbndB, hcellsB⟩ := Bool.and_eq_true_iff.mp hchk
    obtain ⟨hh1Q, hh1C, hh2Q, hh2C⟩ := decide_eq_true_eq.mp hbndB
    simp only [base, basePairDom, zero_mul, zero_add] at hh1Q hh1C hh2Q hh2C hlo1 hhi1 hlo2 hhi2
    have hv1Lt : v₁.toNat < n₁ := by rw [hh1Q] at hhi1; omega
    have hv2Lt : v₂.toNat < n₂ := by rw [hh2Q] at hhi2; omega
    have hv1Eq : (v₁.toNat : ℤ) = v₁ := Int.toNat_of_nonneg (by omega)
    have hv2Eq : (v₂.toNat : ℤ) = v₂ := Int.toNat_of_nonneg (by omega)
    have hcell := List.all_eq_true.mp (List.all_eq_true.mp hcellsB v₁.toNat (List.mem_range.mpr hv1Lt))
      v₂.toNat (List.mem_range.mpr hv2Lt)
    cases hfind : cells.find? (fun c => c.1 == v₁.toNat && c.2.1 == v₂.toNat) with
    | none => rw [hfind] at hcell; cases hcell
    | some cell =>
      rw [hfind] at hcell
      have hldPt : (LinDom3.mk D.qMax 0 (v₁.toNat : ℤ) 0 (v₁.toNat : ℤ)
          0 0 (v₂.toNat : ℤ) 0 0 (v₂.toNat : ℤ)).Holds q v₁ v₂ :=
        ⟨hq1, hqM, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      have hitDiff : (if info₁.hasLoop && info₂.hasLoop then
          decide (info₁.phaseMod * v₁.toNat + r₁ ≠ info₂.phaseMod * v₂.toNat + r₂) else false) = true →
          iters₁ ≠ iters₂ := by
        intro hc
        cases h1 : info₁.hasLoop <;> cases h2 : info₂.hasLoop <;> simp only [h1, h2, Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hc
        rw [h1] at hit₁; rw [h2] at hit₂
        rw [hit₁.2, hit₂.2]
        have hneK := decide_eq_true_eq.mp hc
        intro hEq; injection hEq with hp; injection hp with _ hk; exact hneK hk
      have hitEq : (if info₁.hasLoop && info₂.hasLoop then
          decide (info₁.phaseMod * v₁.toNat + r₁ = info₂.phaseMod * v₂.toNat + r₂) else !info₁.hasLoop && !info₂.hasLoop) = true →
          iters₁ = iters₂ := by
        intro hc
        cases h1 : info₁.hasLoop <;> cases h2 : info₂.hasLoop <;> simp only [h1, h2, Bool.and_false, Bool.false_and, Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
        · rw [h1] at hit₁; rw [h2] at hit₂; rw [hit₁, hit₂]
        · rw [h1] at hit₁; rw [h2] at hit₂; rw [hit₁.2, hit₂.2, decide_eq_true_eq.mp hc]
      exact checkLoopEqRule_sound hnoSym hew hdisj hD0 hldPt htmaps huniTop hatomsTop0 hgmAll hancAll
        hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hne hp₁ hp₂ hsingTid hitDiff hitEq hr₁Lt hr₂Lt hit₁ hit₂ hhc₁ hhc₂ hprof₁ hprof₂ hEqInfo hcell

private theorem checkLoopPairRuleCached_sound
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta} {anchors : Array LoopAnchorSpec}
    {stTr caTr : ChunkTable AddrEntry}
    {i j : Nat} {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessCaseInfo}
    {r₁ r₂ : Nat} {hc₁ hc₂ : Bool} {ref₁ ref₂ : Bool × Nat} {ae₁ ae₂ : AddrEntry}
    {m₁? m₂? : Option SimdMaskCache} {isSingletonTid : Bool} {rule : LoopPairRule}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {x : ℤ} {q : Nat} {v₁ v₂ : ℤ}
    {t₁ p₁ t₂ p₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {g₁ g₂ : SyncGroupSummary}
    (hnoSym : checkNoSymGroups S.sync = true)
    (hew : S.sync.explicitWarpSync = false)
    (hdisj : checkGroupsDisjoint S.sync = true)
    (hD0 : D.Holds x q 0)
    (hBase : (basePairDom D.qMax info₁ r₁ info₂ r₂).Holds q v₁ v₂)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atomsTop)
    (hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → gMetas[gi]? = some gm →
      checkGroupLoopMeta D tmapVals atomsTop fuel g gm = true)
    (hancAll : ∀ (id : Nat) a, anchors[id]? = some a →
      checkAnchorSpec S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (hRP : ∀ (id : Nat) a g t (htNum : t < S.sync.numSyncThreads L cid M₀ cuts),
      anchors[id]? = some a → a.isWait = true → a.isCopy = false → a.objId % 5 = 1 →
      S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
      (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, htNum⟩)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    (hg₁ : S.sync.groups[info₁.grpIdx]? = some g₁) (ht₁ : t₁ ∈ g₁.threads)
    (hg₂ : S.sync.groups[info₂.grpIdx]? = some g₂) (ht₂ : t₂ ∈ g₂.threads)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂)
    (hne : (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂))
    (hp₁ : p₁ < a₁.parts) (hp₂ : p₂ < a₂.parts)
    (hsingTid : i = j → isSingletonTid = true → t₁ = t₂)
    (hr₁Lt : r₁ < info₁.phaseMod) (hr₂Lt : r₂ < info₂.phaseMod)
    (hit₁ : if info₁.hasLoop then 0 ≤ v₁ ∧ iters₁ = [(0, info₁.phaseMod * v₁.toNat + r₁)] else iters₁ = [])
    (hit₂ : if info₂.hasLoop then 0 ≤ v₂ ∧ iters₂ = [(0, info₂.phaseMod * v₂.toNat + r₂)] else iters₂ = [])
    (hhc₁ : hc₁ = (a₁.engine && !a₁.donePath.isEmpty && S.sync.hasCopyOpAt a₁.group a₁.syncPath))
    (hhc₂ : hc₂ = (a₂.engine && !a₂.donePath.isEmpty && S.sync.hasCopyOpAt a₂.group a₂.syncPath))
    (href₁ : info₁.addrRefs[r₁]? = some ref₁) (hae₁ : lookupAddrTree stTr caTr ref₁ = some ae₁)
    (href₂ : info₂.addrRefs[r₂]? = some ref₂) (hae₂ : lookupAddrTree stTr caTr ref₂ = some ae₂)
    (hm₁Ok : ∀ c, m₁? = some c → c.Valid stTr caTr a₁ info₁ r₁)
    (hm₂Ok : ∀ c, m₂? = some c → c.Valid stTr caTr a₂ info₂ r₂)
    (hprof₁ : ∀ addr₁, evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ → ae₁.prof.Contains t₁ p₁ addr₁)
    (hprof₂ : ∀ addr₂, evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ → ae₂.prof.Contains t₂ p₂ addr₂)
    (hEqInfo : i = j → a₁ = a₂ ∧ info₁ = info₂)
    (hchk : checkLoopPairRuleCached S D.qMax gMetas anchors i j a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ ae₁.prof ae₂.prof m₁? m₂? isSingletonTid rule = true) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  have hFallback :
      checkLoopPairRule S D.qMax gMetas anchors i j a₁ a₂ info₁ info₂ r₁ r₂ hc₁ hc₂ ae₁.prof ae₂.prof isSingletonTid rule = true →
      S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
      ∀ addr₁ addr₂,
        evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
        evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
        DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes :=
    fun h => checkLoopPairRule_sound hnoSym hew hdisj hD0 hBase htmaps huniTop hatomsTop0 hgmAll hancAll
      hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hne hp₁ hp₂ hsingTid hr₁Lt hr₂Lt hit₁ hit₂ hhc₁ hhc₂ hprof₁ hprof₂ hEqInfo h
  unfold checkLoopPairRuleCached at hchk
  cases rule with
  | syncOneDir _ _ | topLoopSplit _ _ _ _ _ _ _ | loopSplit _ _ _ _ _ | constIterMatrix _ _ _ =>
    exact hFallback hchk
  | exactDisj skT skTP po =>
    cases m₁? with
    | none => exact hFallback hchk
    | some c₁ =>
      cases m₂? with
      | none => exact hFallback hchk
      | some c₂ =>
        dsimp only at hchk
        by_cases hfast : (checkExactDisjHeader i j a₁ a₂ info₁ info₂ r₁ r₂ skT skTP po false &&
            checkCachedSimdDisjoint (i == j && r₁ == r₂) c₁ c₂ a₁.bytes a₂.bytes skT skTP) = true
        · obtain ⟨hHdr, hSimd⟩ := Bool.and_eq_true_iff.mp hfast
          have hsame : (i == j && r₁ == r₂) = true → ae₁.prof = ae₂.prof := by
            intro hs
            obtain ⟨hijB, hrB⟩ := Bool.and_eq_true_iff.mp hs
            have hij : i = j := beq_iff_eq.mp hijB
            have hr : r₁ = r₂ := beq_iff_eq.mp hrB
            obtain ⟨_, hiEq⟩ := hEqInfo hij
            rw [← hiEq, ← hr, href₁, Option.some.injEq] at href₂
            rw [← href₂, hae₁, Option.some.injEq] at hae₂
            rw [hae₂]
          have hsh₁ : if info₁.hasLoop then ∃ k₁, iters₁ = [(0, k₁)] ∧ k₁ % info₁.phaseMod = r₁ else iters₁ = [] := by
            cases h1 : info₁.hasLoop <;> rw [h1] at hit₁
            · exact hit₁
            · exact ⟨info₁.phaseMod * v₁.toNat + r₁, hit₁.2, by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr₁Lt⟩
          have hsh₂ : if info₂.hasLoop then ∃ k₂, iters₂ = [(0, k₂)] ∧ k₂ % info₂.phaseMod = r₂ else iters₂ = [] := by
            cases h2 : info₂.hasLoop <;> rw [h2] at hit₂
            · exact hit₂
            · exact ⟨info₂.phaseMod * v₂.toNat + r₂, hit₂.2, by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr₂Lt⟩
          exact checkExactDisjHeader_sound hHdr
            (fun _ _ hc₁ hc₂ ht htp =>
              disjointMod_of_checkCachedSimdDisjoint href₁ hae₁ href₂ hae₂
                (hm₁Ok c₁ rfl) (hm₂Ok c₂ rfl) hsame hSimd hc₁ hc₂ ht htp)
            hne hp₁ hp₂ (fun h => by cases h) hsh₁ hsh₂ hprof₁ hprof₂ hEqInfo
        · rw [if_neg hfast] at hchk
          exact hFallback hchk

/-- Master per-case theorem: if `checkLoopDrfCase` passes (with globally verified `staticAddrs`)
and `S.sync` holds its `SyncModel` conditions on `(L, cid, M₀, cuts)`, then every shared access
pair `(i, j)` in `S` is safe (`SyncHbOrdered` or byte-disjoint `DisjointMod`). -/
theorem DrfSummary.trackedSharedDRF_of_loopDrfCase
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {baseAtoms : List (SymTerm × SymVal)} {sharedTop sharedLoop : List SymTerm}
    {fuel : Nat} {staticDag : SymDag} {staticSpecs : Array AddrSpec} {staticAddrs : Array AddrEntry} {spec : LoopDrfCaseSpec}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {x : ℤ} {q : Nat}
    (hStatic : buildStaticAddrsDag staticDag tmapVals S.ntid staticSpecs = some staticAddrs)
    (hCase : checkLoopDrfCase S D tmapVals baseAtoms sharedTop sharedLoop fuel staticAddrs spec = true)
    (hD0 : D.Holds x q 0)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hbase : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 baseAtoms)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  -- Unpack `checkLoopDrfCase`
  unfold checkLoopDrfCase at hCase
  obtain ⟨h1, hrest⟩ := Bool.and_eq_true_iff.mp hCase
  obtain ⟨h0, hdisj⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨hewB, hnoSym⟩ := Bool.and_eq_true_iff.mp h0
  have hew : S.sync.explicitWarpSync = false := by cases h : S.sync.explicitWarpSync <;> simp_all
  cases hext : extendAtoms D tmapVals none fuel baseAtoms sharedTop with
  | none => rw [hext] at hrest; cases hrest
  | some atomsTop =>
    rw [hext] at hrest; dsimp only at hrest
    rw [forceAtomsK_eq] at hrest; simp only [List.reverse_nil, List.nil_append] at hrest
    set constAtoms := extractConstAtoms atomsTop
    cases hca : buildCaseGuardsAndAddrsDag spec.caseDag constAtoms spec.caseOverrides tmapVals S.ntid spec.guardSpecs spec.caseSpecs with
    | none => rw [hca] at hrest; cases hrest
    | some pairGA =>
      rcases pairGA with ⟨guardTable, caseAddrs⟩
      rw [hca] at hrest; dsimp only at hrest
      rw [mkSimdConstsK_eq, ChunkTable.ofListK_eq, ChunkTable.ofListK_eq, ChunkTable.ofListK_eq, ChunkTable.ofListK_eq] at hrest
      set stTr := ChunkTable.ofList staticAddrs.toList
      set caTr := ChunkTable.ofList caseAddrs.toList
      set gdTr := ChunkTable.ofList guardTable.toList
      set rlTr := ChunkTable.ofList spec.rulePool.toList
      obtain ⟨hpre, hPairs⟩ := Bool.and_eq_true_iff.mp hrest
      obtain ⟨hpre2, hInfoAll⟩ := Bool.and_eq_true_iff.mp hpre
      obtain ⟨hpre3, hWaitRP⟩ := Bool.and_eq_true_iff.mp hpre2
      obtain ⟨hpre5, hAncChk⟩ := Bool.and_eq_true_iff.mp hpre3
      obtain ⟨hpre6, hGmChk⟩ := Bool.and_eq_true_iff.mp hpre5
      obtain ⟨huniTop, hGmLenB⟩ := Bool.and_eq_true_iff.mp hpre6
      have hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atomsTop :=
        extendAtoms_sound hD0 (by simp [cutThreadEnv, withCutVal, threadEnv]) (fun _ h => by cases h) htmaps sharedTop baseAtoms atomsTop hbase hext
      have hconstAcc : ∀ t p iters, ConstAtomsSound (accessValEnv cuts L cid t p iters) M₀ constAtoms :=
        fun _ _ _ => constAtomsSound_of_atomsSound hatomsTop0
      have htmapsAcc : ∀ t p iters q_ , q_ ∈ tmapVals → accessValEnv cuts L cid t p iters (.tmapBytes q_.1) = some (.int q_.2) := by
        intro t p iters q_ hq
        have := htmaps q_ hq
        simpa [accessValEnv, cutThreadEnv, withCutVal, threadEnv] using this
      have hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → spec.gMetas[gi]? = some gm →
          checkGroupLoopMeta D tmapVals atomsTop fuel g gm = true := by
        intro gi g gm hg hgm
        have hlt : gi < S.sync.groups.length := (List.getElem?_eq_some_iff.mp hg).1
        have h1 := List.all_eq_true.mp hGmChk gi (List.mem_range.mpr hlt)
        rw [hg, hgm] at h1; exact h1
      have hancAll : ∀ (id : Nat) a, spec.anchors[id]? = some a →
          checkAnchorSpec S.sync D tmapVals atomsTop sharedLoop fuel spec.gMetas a = true := by
        intro id a ha
        have hmem : a ∈ spec.anchors.toList := by
          obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp ha
          rw [← heq]; exact Array.getElem_mem_toList hlt
        exact checkAnchorsCached_sound hAncChk (fun _ h => by cases h) a hmem
      have hRP : ∀ (id : Nat) a g t (htNum : t < S.sync.numSyncThreads L cid M₀ cuts),
          spec.anchors[id]? = some a → a.isWait = true → a.isCopy = false → a.objId % 5 = 1 →
          S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
          (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, htNum⟩ := by
        intro id a g t htNum ha hw hnc hmod hg ht
        have hmemA : a ∈ spec.anchors.toList := by
          obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp ha
          rw [← heq]; exact Array.getElem_mem_toList hlt
        have hmemPair : (a.grpIdx, a.objId / 5) ∈ collectWaitBarIdsLd spec.anchors.toList [] :=
          collectWaitBarIdsLd_mem spec.anchors.toList [] (a.grpIdx, a.objId / 5)
            (Or.inr ⟨a, hmemA, hw, hnc, hmod, rfl⟩)
        have hPairChk := List.all_eq_true.mp hWaitRP (a.grpIdx, a.objId / 5) hmemPair
        dsimp only at hPairChk
        rw [hg] at hPairChk
        cases hgm : spec.gMetas[a.grpIdx]? with
        | none => rw [hgm] at hPairChk; cases hPairChk
        | some gm =>
          rw [hgm] at hPairChk
          have hObjEq : barObjId (a.objId / 5) = a.objId := by unfold barObjId; omega
          rw [← hObjEq]
          exact checkGroupBarRoundPrev1D_sound hnoSym hew hdisj hD0 htmaps huniTop hatomsTop0
            hg (hgmAll a.grpIdx g gm hg hgm) hPairChk ht htNum
      obtain ⟨hInfoLen, hInfoEach⟩ := checkAccessListFast_sound (fun _ h => by cases h) hInfoAll
      -- Helper: extract per-access active properties
      have extractOcc : ∀ (idx : Nat) (a : SharedAccessSummary) (t p : Nat) (iters : List (Nat × Nat)),
          idx < S.sharedAccesses.length → S.sharedAccesses[idx]? = some a →
          S.ActiveSharedOcc L cid M₀ cuts a t p iters →
          ∃ (info : AccessCaseInfo) (ge : GuardEntry) (g : SyncGroupSummary) (r : Nat) (v : ℤ),
            spec.accessInfos.toList[idx]? = some info ∧
            ChunkTable.get gdTr info.guardIdx = some ge ∧
            t ∈ ge.activeTids ∧ ge.activeTids.isEmpty = false ∧
            S.sync.groups[info.grpIdx]? = some g ∧ t ∈ g.threads ∧
            r < info.phaseMod ∧ isPhaseDead D.qMax info r = false ∧
            0 ≤ v ∧ v ≤ (superIterHi info r).1 * (q : ℤ) + (superIterHi info r).2 ∧
            (if info.hasLoop then 0 ≤ v ∧ iters = [(0, info.phaseMod * v.toNat + r)] else iters = []) ∧
            ∃ (ref : Bool × Nat) (bb : ℤ × ℤ) (ae : AddrEntry),
              info.addrRefs[r]? = some ref ∧ info.bboxes[r]? = some bb ∧
              lookupAddrTree stTr caTr ref = some ae ∧
              ae.prof.BboxValid a.bytes bb ∧
              (∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr → ae.prof.Contains t p addr) := by
        intro idx a t p iters hidxLt haGet hocc
        obtain ⟨htLt, hpLt, hvalIt, hguard⟩ := hocc
        have hinfoEx : ∃ info, spec.accessInfos.toList[idx]? = some info :=
          ⟨spec.accessInfos.toList[idx]'(by omega), List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨info, hinfoGet⟩ := hinfoEx
        have hinfoChk := hInfoEach idx a info haGet hinfoGet
        unfold checkAccessCaseInfoFast at hinfoChk
        cases hgeTree : ChunkTable.get gdTr info.guardIdx with
        | none => rw [hgeTree] at hinfoChk; cases hinfoChk
        | some ge =>
          rw [hgeTree] at hinfoChk
          obtain ⟨hgEqB, hinfoRest⟩ := Bool.and_eq_true_iff.mp hinfoChk
          have hgEq : a.guard = ge.guard := (symTermEq_iff a.guard ge.guard).mp hgEqB
          have hgeList : guardTable.toList[info.guardIdx]? = some ge := by
            rwa [ChunkTable.get_ofList] at hgeTree
          have hgeMem : ge ∈ guardTable.toList := by
            obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hgeList
            rw [← heq]; exact List.getElem_mem hlt
          have hcaseS := buildCaseGuardsAndAddrsDag_sound
            (env := fun t' => accessValEnv cuts L cid t' p iters) (M₀ := M₀) hca
            (fun t' _ => hconstAcc t' p iters)
            (fun t' _ => by simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv])
            (fun q_ hq t' _ => htmapsAcc t' p iters q_ hq)
          have htMem : t ∈ ge.activeTids := hcaseS.1 ge hgeMem t htLt (hgEq ▸ hguard)
          have hneEmp : ge.activeTids.isEmpty = false := by
            cases hts : ge.activeTids with
            | nil => rw [hts] at htMem; cases htMem
            | cons _ _ => rfl
          rw [hneEmp] at hinfoRest; simp only [Bool.false_eq_true, ↓reduceIte] at hinfoRest
          cases hgGet : S.sync.groups[info.grpIdx]? with
          | none => rw [hgGet] at hinfoRest; cases hinfoRest
          | some g =>
            rw [hgGet] at hinfoRest
            obtain ⟨h1a, hPhaseAll⟩ := Bool.and_eq_true_iff.mp hinfoRest
            obtain ⟨h1b, hbbLenB⟩ := Bool.and_eq_true_iff.mp h1a
            obtain ⟨h1c, hrefLenB⟩ := Bool.and_eq_true_iff.mp h1b
            obtain ⟨h1d, hloopChk⟩ := Bool.and_eq_true_iff.mp h1c
            obtain ⟨hsubG, hpmPosB⟩ := Bool.and_eq_true_iff.mp h1d
            have htInG : t ∈ g.threads := fastSubset_sound hsubG t htMem
            have hpmPos : 0 < info.phaseMod := decide_eq_true_eq.mp hpmPosB
            -- Determine `(r, v)` from `info.hasLoop` and `hvalIt`
            have hrv : ∃ (r : Nat) (v : ℤ),
                r < info.phaseMod ∧ isPhaseDead D.qMax info r = false ∧
                0 ≤ v ∧ v ≤ (superIterHi info r).1 * (q : ℤ) + (superIterHi info r).2 ∧
                (if info.hasLoop then 0 ≤ v ∧ iters = [(0, info.phaseMod * v.toNat + r)] else iters = []) := by
              cases hlp : info.hasLoop with
              | false =>
                rw [hlp] at hloopChk; simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hloopChk
                have hspNil : a.iters = [] := List.isEmpty_iff.mp hloopChk.1
                have hitNil : iters = [] := by
                  have hm := hvalIt.1; rw [hspNil] at hm; exact List.eq_nil_of_map_eq_nil hm
                refine ⟨0, 0, hpmPos, by simp [isPhaseDead, hlp], le_refl _, by simp [superIterHi, hlp], hitNil⟩
              | true =>
                rw [hlp] at hloopChk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hloopChk
                cases hsp : a.iters with
                | nil => rw [hsp] at hloopChk; simp at hloopChk
                | cons p0 rest =>
                  cases rest with
                  | cons _ _ => rw [hsp] at hloopChk; simp at hloopChk
                  | nil =>
                    rcases p0 with ⟨d0, tr⟩
                    cases d0 with
                    | succ _ => rw [hsp] at hloopChk; simp at hloopChk
                    | zero =>
                      rw [hsp] at hloopChk; simp only [Bool.and_eq_true] at hloopChk
                      obtain ⟨⟨htrConst, hdvdB⟩, htrEvB⟩ := hloopChk
                      have hdvd : info.tripsQ % (info.phaseMod : ℤ) = 0 := decide_eq_true_eq.mp hdvdB
                      cases hev : evalSymVal D tmapVals none atomsTop fuel tr with
                      | none => rw [hev] at htrEvB; cases htrEvB
                      | some sv =>
                        cases sv with
                        | aff e =>
                          rw [hev] at htrEvB; simp only [Bool.and_eq_true, beq_iff_eq] at htrEvB
                          obtain ⟨⟨⟨heX, heJ⟩, heQ⟩, heC⟩ := htrEvB
                          -- From `hvalIt`: `iters = [(0, k)]` and `(k : ℤ) < n` where `evalInt ... tr = some n`
                          have hitOne : ∃ k : Nat, iters = [(0, k)] := by
                            have hm := hvalIt.1; rw [hsp] at hm
                            cases iters with
                            | nil => simp at hm
                            | cons q0 rt =>
                              cases rt with
                              | cons _ _ => simp at hm
                              | nil =>
                                rcases q0 with ⟨dq, k⟩; simp at hm; subst hm; exact ⟨k, rfl⟩
                          obtain ⟨k, hkEq⟩ := hitOne
                          obtain ⟨n, hnEv, hkLt⟩ := hvalIt.2 0 tr k (by rw [hsp]; exact List.mem_cons_self) (by rw [hkEq]; exact List.mem_cons_self)
                          have htrSame : evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ tr =
                              evalInt (cutThreadEnv cuts L cid 0) M₀ tr := by
                            have h1 : evalInt (accessValEnv cuts L cid t p iters) M₀ tr =
                                evalInt (cutThreadEnv cuts L cid 0) M₀ tr := evalInt_accessValEnv_of_ctaConst htrConst
                            have h2 : evalInt (accessValEnv cuts L cid t p iters) M₀ tr =
                                evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ tr := by
                              have hgo : ∀ e : SymTerm, isCtaConstAddrTerm e = true →
                                  e.evalVal (accessValEnv cuts L cid t p iters) M₀ =
                                  e.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ := by
                                intro e; induction e with
                                | const _ | unknown => intro _; rfl
                                | var vr =>
                                  intro h; cases vr with
                                  | tid | accessPart | iter _ | srcIter _ | bound _ => simp [isCtaConstAddrTerm] at h
                                  | sreg s =>
                                    cases s <;> (try (simp [isCtaConstAddrTerm, isCtaUniformSReg] at h; done))
                                    all_goals rfl
                                  | _ => rfl
                                | app1 f a ih => intro h; simp [SymTerm.evalVal, ih h]
                                | app2 f a b iha ihb =>
                                  intro h; simp only [isCtaConstAddrTerm, Bool.and_eq_true] at h
                                  simp only [SymTerm.evalVal, iha h.1.2, ihb h.2]
                                  cases a.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ with
                                  | none => rfl
                                  | some va =>
                                    cases b.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ with
                                    | none => rfl
                                    | some vb => cases f <;> (try (simp [isCtaUniformFn2] at h; done)) <;> cases va <;> cases vb <;> rfl
                                | app3 f a b c iha ihb ihc =>
                                  intro h; simp only [isCtaConstAddrTerm, Bool.and_eq_true] at h
                                  cases f <;> (try (simp [isCtaUniformFn3] at h; done)) <;> simp [SymTerm.evalVal, iha h.1.1.2, ihb h.1.2, ihc h.2]
                              unfold evalInt; rw [hgo tr htrConst]
                            rw [← h2, h1]
                          obtain ⟨z, hzEv, hzM⟩ := evalSymVal_sound hD0 (by simp [cutThreadEnv, withCutVal, threadEnv]) (by simp) htmaps hatomsTop0 fuel tr (.aff e) hev
                          rw [htrSame, hzEv, Option.some.injEq] at hnEv; subst hnEv
                          simp only [SymVal.Matches, Aff3.eval, heX, heJ, heQ, heC, zero_mul, zero_add, add_zero] at hzM
                          subst hzM
                          set j := k / info.phaseMod
                          set r := k % info.phaseMod
                          have hrLt : r < info.phaseMod := Nat.mod_lt k hpmPos
                          have hkDecomp : info.phaseMod * j + r = k := Nat.div_add_mod k info.phaseMod
                          have hjLe : (j : ℤ) ≤ (superIterHi info r).1 * (q : ℤ) + (superIterHi info r).2 := by
                            simp only [superIterHi, hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            exact j_le_of_ediv hpmPos hdvd (by rw [hkDecomp]; exact hkLt)
                          have hnotDead : isPhaseDead D.qMax info r = false := by
                            unfold isPhaseDead; simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            obtain ⟨_, _, hq1', hqM', _⟩ := hD0
                            have hqZ1 : (1 : ℤ) ≤ (q : ℤ) := by omega
                            have hqZM : (q : ℤ) ≤ D.qMax := by omega
                            have hhiGe0 : 0 ≤ (superIterHi info r).1 * (q : ℤ) + (superIterHi info r).2 :=
                              le_trans (Int.natCast_nonneg j) hjLe
                            simp only [decide_eq_false_iff_not, not_lt]
                            split_ifs with hnn
                            · nlinarith
                            · nlinarith
                          refine ⟨r, (j : ℤ), hrLt, hnotDead, Int.natCast_nonneg j, hjLe, ?_⟩
                          exact ⟨Int.natCast_nonneg j, by simp only [Int.toNat_natCast, hkDecomp, hkEq]⟩
                        | _ => rw [hev] at htrEvB; cases htrEvB
            obtain ⟨r, v, hrLt, hnotDead, hv0, hvHi, hitShape⟩ := hrv
            have hrChk := List.all_eq_true.mp hPhaseAll r (List.mem_range.mpr hrLt)
            cases hrefGet : info.addrRefs[r]? with | none => rw [hrefGet] at hrChk; cases hrChk | some ref =>
            cases hbbGet : info.bboxes[r]? with | none => rw [hrefGet, hbbGet] at hrChk; cases hrChk | some bb =>
            rw [hrefGet, hbbGet] at hrChk; dsimp only at hrChk
            cases haeTree : lookupAddrTree stTr caTr ref with
            | none => rw [haeTree] at hrChk; cases hrChk
            | some ae =>
              rw [haeTree] at hrChk
              simp only [Bool.and_eq_true, beq_iff_eq] at hrChk
              obtain ⟨⟨⟨⟨haEqB, hpEq⟩, htInAe⟩, hparChk⟩, hbbChk⟩ := hrChk
              have haEq : a.addr = ae.addr := (symTermEq_iff a.addr ae.addr).mp haEqB
              have htAeMem : t ∈ ae.tids := fastSubset_sound htInAe t htMem
              have hiterPar : ∀ pr, ae.par? = some pr →
                  ∃ k : Nat, accessValEnv cuts L cid t p iters (.iter 0) = some (.int (k : ℤ)) ∧ k % 2 = pr := by
                intro pr hpr
                rw [hpr] at hparChk
                simp only [Bool.and_eq_true, beq_iff_eq] at hparChk
                obtain ⟨⟨hlpT, hmod2⟩, hrmod⟩ := hparChk
                rw [hlpT] at hitShape
                obtain ⟨_, hitEq⟩ := hitShape
                refine ⟨info.phaseMod * v.toNat + r, by simp [accessValEnv, hitEq], ?_⟩
                have h2d : 2 ∣ info.phaseMod := Nat.dvd_of_mod_eq_zero hmod2
                obtain ⟨m, hm⟩ := h2d
                rw [hm, Nat.mul_assoc, Nat.mul_add_mod]; exact hrmod
              have hbbEq : ae.prof.BboxValid a.bytes bb := AddrProfile.checkBboxFast_sound hbbChk
              have hprofSound : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
                  ae.prof.Contains t p addr := by
                intro addr hev
                rw [haEq] at hev
                cases hrc : ref.1 with
                | false =>
                  unfold lookupAddrTree at haeTree; rw [hrc] at haeTree; simp only [Bool.false_eq_true, ↓reduceIte] at haeTree
                  have haeList : staticAddrs.toList[ref.2]? = some ae := by
                    rwa [ChunkTable.get_ofList] at haeTree
                  have haeMem : ae ∈ staticAddrs.toList := by
                    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp haeList
                    rw [← heq]; exact List.getElem_mem hlt
                  exact buildStaticAddrsDag_sound (env := fun t' => accessValEnv cuts L cid t' p iters)
                    hStatic haeMem htLt htAeMem (hpEq ▸ hpLt)
                    (fun t' _ => by simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv])
                    (fun _ _ => by simp [accessValEnv])
                    (fun pr hpr t' _ => by
                      obtain ⟨k, hk, hkm⟩ := hiterPar pr hpr
                      exact ⟨k, by simpa [accessValEnv] using hk, hkm⟩)
                    (fun q_ hq t' _ => htmapsAcc t' p iters q_ hq) hev
                | true =>
                  unfold lookupAddrTree at haeTree; rw [hrc] at haeTree; simp only [↓reduceIte] at haeTree
                  have haeList : caseAddrs.toList[ref.2]? = some ae := by
                    rwa [ChunkTable.get_ofList] at haeTree
                  have haeMem : ae ∈ caseAddrs.toList := by
                    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp haeList
                    rw [← heq]; exact List.getElem_mem hlt
                  exact hcaseS.2 ae haeMem t htLt p (hpEq ▸ hpLt) addr htAeMem
                    (fun _ _ => by simp [accessValEnv])
                    (fun pr hpr t' _ => by
                      obtain ⟨k, hk, hkm⟩ := hiterPar pr hpr
                      exact ⟨k, by simpa [accessValEnv] using hk, hkm⟩) hev
              exact ⟨info, ge, g, r, v, hinfoGet, hgeTree, htMem, hneEmp, hgGet, htInG,
                hrLt, hnotDead, hv0, hvHi, hitShape, ref, bb, ae, hrefGet, hbbGet, haeTree, hbbEq, hprofSound⟩
      -- Main proof for any upper-triangular pair `(i, j)`
      intro i hi j hj hij a₁ a₂ ha₁ ha₂ hwr t₁ p₁ iters₁ t₂ p₂ iters₂ hocc₁ hocc₂ hne
      obtain ⟨info₁, ge₁, g₁, r₁, v₁, hinfo₁, hge₁, ht₁G, hneEmp₁, hg₁, ht₁, hr₁Lt, hnd₁, hv₁0, hv₁Hi, hit₁,
        ref₁, bb₁, ae₁, href₁, hbb₁, hae₁, hbbEq₁, hprof₁⟩ := extractOcc i a₁ t₁ p₁ iters₁ hi ha₁ hocc₁
      obtain ⟨info₂, ge₂, g₂, r₂, v₂, hinfo₂, hge₂, ht₂G, hneEmp₂, hg₂, ht₂, hr₂Lt, hnd₂, hv₂0, hv₂Hi, hit₂,
        ref₂, bb₂, ae₂, href₂, hbb₂, hae₂, hbbEq₂, hprof₂⟩ := extractOcc j a₂ t₂ p₂ iters₂ hj ha₂ hocc₂
      -- Extract the pair check from `hPairs` (`checkPairsSweep`)
      unfold checkPairsSweep at hPairs
      dsimp only at hPairs
      set exactMask := collectExactMaskAux rlTr 0 spec.rulesByI.toList 0
      cases hcol : collectPhaseItemsAux S.sync D.qMax gdTr stTr caTr exactMask 0 S.sharedAccesses spec.accessInfos.toList spec.rulesByI.toList [] with
      | none => rw [hcol] at hPairs; cases hPairs
      | some items =>
        rw [hcol] at hPairs; dsimp only at hPairs
        rw [forcePhasesK_eq] at hPairs; simp only [List.reverse_nil, List.nil_append] at hPairs
        obtain ⟨bkt₁, m₁?, hm₁Ok, hmem₁⟩ := collectPhaseItemsAux_get hcol (Nat.zero_le i) (by simpa using ha₁) (by simpa using hinfo₁) hge₁ hneEmp₁ hbb₁ hnd₁
        obtain ⟨bkt₂, m₂?, hm₂Ok, hmem₂⟩ := collectPhaseItemsAux_get hcol (Nat.zero_le j) (by simpa using ha₂) (by simpa using hinfo₂) hge₂ hneEmp₂ hbb₂ hnd₂
        set e₁ : PhaseItem := { idx := i, phase := r₁, a := a₁, info := info₁, ge := ge₁, hasCopyOp := a₁.engine && !a₁.donePath.isEmpty && S.sync.hasCopyOpAt a₁.group a₁.syncPath, bbLo := bb₁.1, bbHi := bb₁.2, bucket := bkt₁, mask? := m₁? }
        set e₂ : PhaseItem := { idx := j, phase := r₂, a := a₂, info := info₂, ge := ge₂, hasCopyOp := a₂.engine && !a₂.donePath.isEmpty && S.sync.hasCopyOpAt a₂.group a₂.syncPath, bbLo := bb₂.1, bbHi := bb₂.2, bucket := bkt₂, mask? := m₂? }
        have hs₁ : e₁ ∈ sortPhasesAux 12 items := mem_sortPhasesAux 12 items hmem₁
        have hs₂ : e₂ ∈ sortPhasesAux 12 items := mem_sortPhasesAux 12 items hmem₂
        have hEqInfo : i = j → a₁ = a₂ ∧ info₁ = info₂ := by
          intro hEq; subst hEq
          rw [ha₁, Option.some.injEq] at ha₂; rw [hinfo₁, Option.some.injEq] at hinfo₂
          exact ⟨ha₂, hinfo₂⟩
        have hsingTid : i = j → (ge₁.activeTids.length == 1) = true → t₁ = t₂ := by
          intro hEq hlen1
          have hlen : ge₁.activeTids.length = 1 := beq_iff_eq.mp hlen1
          have hiEq : info₁ = info₂ := (hEqInfo hEq).2
          rw [← hiEq, hge₁, Option.some.injEq] at hge₂; subst hge₂
          cases hts : ge₁.activeTids with
          | nil => rw [hts] at hlen; simp at hlen
          | cons t0 rest =>
            cases rest with
            | cons _ _ => rw [hts] at hlen; simp at hlen
            | nil =>
              rw [hts] at ht₁G ht₂G
              simp only [List.mem_singleton] at ht₁G ht₂G
              exact ht₁G.trans ht₂G.symm
        have hwrB : (!(a₁.write || a₂.write)) = false := by rcases hwr with h | h <;> simp [h]
        have hwrB' : (!(a₂.write || a₁.write)) = false := by rcases hwr with h | h <;> simp [h]
        -- Helper: discharge given `checkOnePhasePair ... e₁ e₂ = true` (canonical `i ≤ j`)
        have hFromFwd : checkOnePhasePair S D.qMax spec.gMetas spec.anchors stTr caTr rlTr e₁ e₂ = true →
            S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
            ∀ addr₁ addr₂,
              evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
              evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
              (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
               DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
                 (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
          intro hp
          unfold checkOnePhasePair at hp; dsimp only [e₁, e₂] at hp
          rw [hwrB] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
          by_cases hbbDisj : checkBboxDisjoint (bb₁.1, bb₁.2) (bb₂.1, bb₂.2) = true
          · right
            intro addr₁ addr₂ hev₁ hev₂
            exact Or.inl (disjointMod_of_bboxValid hbbEq₁ hbbEq₂ (hprof₁ addr₁ hev₁) (hprof₂ addr₂ hev₂) (by simpa using hbbDisj))
          · rw [if_neg hbbDisj] at hp
            have hble : Nat.ble i j = true := Nat.ble_eq.mpr hij
            rw [if_pos hble] at hp; dsimp only at hp
            by_cases hsingSelf : (i == j && !info₁.hasLoop && ge₁.activeTids.length == 1 && a₁.parts == 1) = true
            · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsingSelf
              obtain ⟨⟨⟨hij', hlpF⟩, hlen1⟩, hp1⟩ := hsingSelf
              obtain ⟨haEq, hiEq⟩ := hEqInfo hij'
              have htEq := hsingTid hij' (beq_iff_eq.mpr hlen1)
              have hpEq : p₁ = p₂ := by have h1 := hocc₁.2.1; have h2 := hocc₂.2.1; rw [← haEq, hp1] at h2; omega
              rw [hlpF] at hit₁; rw [← hiEq, hlpF] at hit₂
              exact absurd (by rw [hij', htEq, hpEq, hit₁, hit₂]) hne
            · rw [if_neg hsingSelf] at hp
              cases hfind : bkt₁.find? (fun code => code % 65536 == r₁ + 4 * (r₂ + 4 * j)) with
              | none => rw [hfind] at hp; cases hp
              | some code =>
                rw [hfind] at hp; dsimp only at hp
                cases hrl : ChunkTable.get rlTr (code / 65536) with
                | none => rw [hrl] at hp; cases hp
                | some rule =>
                  rw [hrl] at hp; dsimp only at hp
                  rw [href₁, href₂] at hp; dsimp only at hp
                  rw [hae₁, hae₂] at hp; dsimp only at hp
                  have hBase : (basePairDom D.qMax info₁ r₁ info₂ r₂).Holds q v₁ v₂ := by
                    obtain ⟨_, _, hq1, hqM, _⟩ := hD0
                    refine ⟨hq1, by dsimp only [basePairDom]; omega, by simp [basePairDom]; exact hv₁0, ?_, by simp [basePairDom]; exact hv₂0, ?_⟩
                    · simpa [basePairDom] using hv₁Hi
                    · simpa [basePairDom] using hv₂Hi
                  rcases checkLoopPairRuleCached_sound hnoSym hew hdisj hD0 hBase htmaps huniTop hatomsTop0 hgmAll hancAll
                      hRP hE hW hg₁ ht₁ hg₂ ht₂ hocc₁ hocc₂ hne hocc₁.2.1 hocc₂.2.1 hsingTid hr₁Lt hr₂Lt hit₁ hit₂ rfl rfl
                      href₁ hae₁ href₂ hae₂ hm₁Ok hm₂Ok hprof₁ hprof₂ hEqInfo hp with hord | hdisjA
                  · exact Or.inl hord
                  · exact Or.inr fun addr₁ addr₂ hev₁ hev₂ => Or.inl (hdisjA addr₁ addr₂ hev₁ hev₂)
        rcases checkSweepOuter_pair hPairs hs₁ hs₂ with hbbDisj | hpFwd | hpRev
        · right
          intro addr₁ addr₂ hev₁ hev₂
          exact Or.inl (disjointMod_of_bboxValid hbbEq₁ hbbEq₂ (hprof₁ addr₁ hev₁) (hprof₂ addr₂ hev₂) (by simpa [e₁, e₂] using hbbDisj))
        · exact hFromFwd hpFwd
        · by_cases hlt : i < j
          · have hbleF : Nat.ble j i = false := by
              cases h : Nat.ble j i; rfl; exact absurd (Nat.ble_eq.mp h) (by omega)
            apply hFromFwd
            unfold checkOnePhasePair at hpRev ⊢; dsimp only [e₁, e₂] at hpRev ⊢
            rw [hwrB'] at hpRev; rw [hwrB]; simp only [Bool.false_eq_true, ↓reduceIte] at hpRev ⊢
            by_cases hbbDisj : checkBboxDisjoint (bb₂.1, bb₂.2) (bb₁.1, bb₁.2) = true
            · have hbbS : checkBboxDisjoint (bb₁.1, bb₁.2) (bb₂.1, bb₂.2) = true := by
                unfold checkBboxDisjoint at hbbDisj ⊢; exact decide_eq_true_eq.mpr (decide_eq_true_eq.mp hbbDisj).symm
              rw [if_pos hbbS]
            · have hbbS : checkBboxDisjoint (bb₁.1, bb₁.2) (bb₂.1, bb₂.2) = false := by
                cases h : checkBboxDisjoint (bb₁.1, bb₁.2) (bb₂.1, bb₂.2); rfl
                exact absurd (by unfold checkBboxDisjoint at h ⊢; exact decide_eq_true_eq.mpr (decide_eq_true_eq.mp h).symm) hbbDisj
              rw [if_neg hbbDisj] at hpRev; rw [hbbS]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hbleF] at hpRev; rw [if_pos (Nat.ble_eq.mpr hij)]
              simpa using hpRev
          · have hijEq : i = j := by omega
            subst hijEq
            obtain ⟨haEq, hiEq⟩ := hEqInfo rfl
            subst haEq; subst hiEq
            rw [hge₁, Option.some.injEq] at hge₂; subst hge₂
            unfold checkOnePhasePair at hpRev; dsimp only [e₁, e₂] at hpRev
            rw [hwrB'] at hpRev; simp only [Bool.false_eq_true, ↓reduceIte] at hpRev
            by_cases hbbDisj : checkBboxDisjoint (bb₂.1, bb₂.2) (bb₁.1, bb₁.2) = true
            · right
              intro addr₁ addr₂ hev₁ hev₂
              have hbbS : checkBboxDisjoint bb₁ bb₂ = true := by
                unfold checkBboxDisjoint at hbbDisj ⊢; exact decide_eq_true_eq.mpr (decide_eq_true_eq.mp hbbDisj).symm
              exact Or.inl (disjointMod_of_bboxValid hbbEq₁ hbbEq₂ (hprof₁ addr₁ hev₁) (hprof₂ addr₂ hev₂) hbbS)
            · rw [if_neg hbbDisj] at hpRev
              rw [if_pos (Nat.ble_eq.mpr (le_refl i))] at hpRev; dsimp only at hpRev
              by_cases hsingSelf : (i == i && !info₁.hasLoop && ge₁.activeTids.length == 1 && a₁.parts == 1) = true
              · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsingSelf
                obtain ⟨⟨⟨_, hlpF⟩, hlen1⟩, hp1⟩ := hsingSelf
                have htEq := hsingTid rfl (beq_iff_eq.mpr hlen1)
                have hpEq : p₁ = p₂ := by have h1 := hocc₁.2.1; have h2 := hocc₂.2.1; rw [hp1] at h1 h2; omega
                rw [hlpF] at hit₁ hit₂
                exact absurd (by rw [htEq, hpEq, hit₁, hit₂]) hne
              · rw [if_neg hsingSelf] at hpRev
                cases hfind : bkt₂.find? (fun code => code % 65536 == r₂ + 4 * (r₁ + 4 * i)) with
                | none => rw [hfind] at hpRev; cases hpRev
                | some code =>
                  rw [hfind] at hpRev; dsimp only at hpRev
                  cases hrl : ChunkTable.get rlTr (code / 65536) with
                  | none => rw [hrl] at hpRev; cases hpRev
                  | some rule =>
                    rw [hrl] at hpRev; dsimp only at hpRev
                    rw [href₂, href₁] at hpRev; dsimp only at hpRev
                    rw [hae₂, hae₁] at hpRev; dsimp only at hpRev
                    have hBase' : (basePairDom D.qMax info₁ r₂ info₁ r₁).Holds q v₂ v₁ := by
                      obtain ⟨_, _, hq1, hqM, _⟩ := hD0
                      refine ⟨hq1, by dsimp only [basePairDom]; omega, by simp [basePairDom]; exact hv₂0, ?_, by simp [basePairDom]; exact hv₁0, ?_⟩
                      · simpa [basePairDom] using hv₂Hi
                      · simpa [basePairDom] using hv₁Hi
                    have hne' : (i, t₂, p₂, iters₂) ≠ (i, t₁, p₁, iters₁) := Ne.symm hne
                    have hsingTid' : i = i → (ge₁.activeTids.length == 1) = true → t₂ = t₁ :=
                      fun h1 h2 => (hsingTid h1 h2).symm
                    rcases checkLoopPairRuleCached_sound hnoSym hew hdisj hD0 hBase' htmaps huniTop hatomsTop0 hgmAll hancAll
                        hRP hE hW hg₂ ht₂ hg₁ ht₁ hocc₂ hocc₁ hne' hocc₂.2.1 hocc₁.2.1 hsingTid' hr₂Lt hr₁Lt hit₂ hit₁ rfl rfl
                        href₂ hae₂ href₁ hae₁ hm₂Ok hm₁Ok hprof₂ hprof₁
                        (fun _ => ⟨rfl, rfl⟩) hpRev with hord | hdisjA
                    · exact Or.inl hord.symm
                    · right
                      intro addr₁ addr₂ hev₁ hev₂
                      exact Or.inl (disjointMod_symm (hdisjA addr₂ addr₁ hev₂ hev₁))

/-! ## 9. Schedule-Family Dispatchers for `TrackedSharedDRF` -/

private theorem toSigned_w32_of_range_ld {z : ℤ} (hlo : -2147483648 ≤ z) (hhi : z < 2147483648) :
    toSigned .w32 z = z := by
  unfold toSigned Width.bits; norm_num only
  split_ifs <;> omega

private theorem evalInt_app2_pure_ld {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {f : Fn2} {a b : SymTerm} {za zb zr : ℤ}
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

private theorem evalVal_of_evalInt_ld {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : evalInt env M₀ t = some z) : t.evalVal env M₀ = some (.int z) := by
  unfold evalInt at h
  cases hv : t.evalVal env M₀ with
  | none => rw [hv] at h; cases h
  | some v =>
    cases v with
    | int z' => rw [hv] at h; injection h with hz; subst hz; rfl
    | _ => rw [hv] at h; cases h

private theorem evalInt_const_ld {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (c : ℤ) :
    evalInt env M₀ (.const c) = some c := rfl

def ld_nc_tNeg : SymTerm := .app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.sreg .ctaidZ)) (.const 0)
def ld_nc_tAct : SymTerm := .app1 .pnot ld_nc_tNeg
def ld_nc_tLt1 : SymTerm := .app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 1)
def ld_nc_tGt0 : SymTerm := .app2 (.setp .gt { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 0)
def ld_nc_tLt81 : SymTerm := .app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 81)
def ld_nc_tLt161 : SymTerm := .app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 161)
def ld_nc_t7 : SymTerm := .app2 (.ibin .mulHi { basic := .s, width := .w32 })
  (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 79))
  (.const 1717986919)
def ld_nc_tN : SymTerm := .app2 (.ibin .add { basic := .s, width := .w32 })
  (.app2 (.shr { basic := .s, width := .w32 }) ld_nc_t7 (.const 5))
  (.app2 (.shr { basic := .u, width := .w32 }) ld_nc_t7 (.const 31))

/-- Transfer `AllCtasConditionsHold` between two `DlfSummary`s sharing all operational fields
(ignoring diagnostic `cutLines`). -/
theorem DlfSummary.allCtasConditionsHold_of_syncEq {S₁ S₂ : DlfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    (hntid : S₁.ntid = S₂.ntid) (hparams : S₁.params = S₂.params)
    (hgrps : S₁.groups = S₂.groups) (hobjs : S₁.objects = S₂.objects)
    (hcf : S₁.cutFacts = S₂.cutFacts) (hdyn : S₁.hasDynamicObjects = S₂.hasDynamicObjects)
    (hdwg : S₁.dynamicCopyWg = S₂.dynamicCopyWg)
    (h : S₂.AllCtasConditionsHold ms params binding Safe)
    (hcfolds : S₁.carriedFolds = S₂.carriedFolds := by rfl)
    (hred : S₁.hasIntReduce = S₂.hasIntReduce := by rfl)
    (hew : S₁.explicitWarpSync = S₂.explicitWarpSync := by rfl) :
    S₁.AllCtasConditionsHold ms params binding Safe := by
  cases S₁; cases S₂
  simp only at hntid hparams hgrps hobjs hcf hdyn hdwg hcfolds hred hew
  subst hntid hparams hgrps hobjs hcf hdyn hdwg hcfolds hred hew
  intro L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  exact h L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid

/-- Transfer `AllCtasConditionsHoldHB` between two `DlfSummary`s sharing all operational fields
(ignoring diagnostic `cutLines`). -/
theorem DlfSummary.allCtasConditionsHoldHB_of_syncEq {S₁ S₂ : DlfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    (hntid : S₁.ntid = S₂.ntid) (hparams : S₁.params = S₂.params)
    (hgrps : S₁.groups = S₂.groups) (hobjs : S₁.objects = S₂.objects)
    (hcf : S₁.cutFacts = S₂.cutFacts) (hdyn : S₁.hasDynamicObjects = S₂.hasDynamicObjects)
    (hdwg : S₁.dynamicCopyWg = S₂.dynamicCopyWg)
    (hcfolds : S₁.carriedFolds = S₂.carriedFolds)
    (hred : S₁.hasIntReduce = S₂.hasIntReduce)
    (h : S₂.AllCtasConditionsHoldHB ms params binding Safe)
    (hew : S₁.explicitWarpSync = S₂.explicitWarpSync := by rfl) :
    S₁.AllCtasConditionsHoldHB ms params binding Safe := by
  cases S₁; cases S₂
  simp only at hntid hparams hgrps hobjs hcf hdyn hdwg hcfolds hred hew
  subst hntid hparams hgrps hobjs hcf hdyn hdwg hcfolds hred hew
  intro L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  exact h L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid

/-- Shared combinator for `buildStaticAddrsDag` results so certificates and master theorems share one
constant instead of per-declaration `match_1` auxiliaries. -/
@[inline] def withStaticAddrs {α : Type} (opt : Option α) (f : α → Bool) : Bool :=
  match opt with
  | none => false
  | some sa => f sa

/-- Schedule-family dispatcher for `causalMaxShr` (`TrackedSharedDRF` per-CTA), building `staticAddrs` ONCE. -/
theorem causalMaxShr_trackedSharedDRF_at
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {tNeg tHi tLo : SymTerm}
    {staticDag : SymDag} {staticSpecs : Array AddrSpec} {fuel : Nat}
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hNeg : ∃ z, evalInt (cutThreadEnv cuts L cid 0) M₀ tNeg = some z ∧ (z = 0 ∨ z = 1))
    (hHi : ∃ z, evalInt (cutThreadEnv cuts L cid 0) M₀ tHi = some z ∧
      0 ≤ z ∧ z < 4294967296 ∧ -33554432 ≤ toSigned .w32 z ∧ toSigned .w32 z < 33554432)
    (hLo : ∃ z, evalInt (cutThreadEnv cuts L cid 0) M₀ tLo = some z ∧ 0 ≤ z ∧ z < 33554432)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    {spNeg spEmp spN1 spN2 spN3 spEv spOd : LoopDrfCaseSpec}
    {stNeg stEmp stN1 stN2 stN3 stEv stOd : List SymTerm}
    {slNeg slEmp slN1 slN2 slN3 slEv slOd : List SymTerm}
    (hAll : withStaticAddrs (buildStaticAddrsDag staticDag tmapVals S.ntid staticSpecs) (fun staticAddrs =>
        checkLoopDrfCase S { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
          [(tNeg, .aff (Aff3.const 1)), (.app1 .pnot tNeg, .aff (Aff3.const 0)),
           (.app2 (.setp .le { basic := .s, width := .w32 }) tHi tLo, .anyInt), (tHi, .anyInt), (tLo, .anyInt)]
          stNeg slNeg fuel staticAddrs spNeg &&
        checkLoopDrfCase S { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
          [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
           (.app2 (.setp .le { basic := .s, width := .w32 }) tHi tLo, .aff (Aff3.const 1)), (tHi, .anyInt), (tLo, .anyInt)]
          stEmp slEmp fuel staticAddrs spEmp &&
        checkLoopDrfCase S { xMax := 33554431, qMax := 1, nQ := 0, nC := 1, sumMax := 33554432 } tmapVals
          [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
           (tLo, .aff ⟨1, 0, 0, 0⟩), (tHi, .aff ⟨1, 0, 0, 1⟩)]
          stN1 slN1 fuel staticAddrs spN1 &&
        checkLoopDrfCase S { xMax := 33554430, qMax := 1, nQ := 0, nC := 2, sumMax := 33554432 } tmapVals
          [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
           (tLo, .aff ⟨1, 0, 0, 0⟩), (tHi, .aff ⟨1, 0, 0, 2⟩)]
          stN2 slN2 fuel staticAddrs spN2 &&
        checkLoopDrfCase S { xMax := 33554429, qMax := 1, nQ := 0, nC := 3, sumMax := 33554432 } tmapVals
          [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
           (tLo, .aff ⟨1, 0, 0, 0⟩), (tHi, .aff ⟨1, 0, 0, 3⟩)]
          stN3 slN3 fuel staticAddrs spN3 &&
        checkLoopDrfCase S { xMax := 33554432, qMax := 16777215, nQ := 2, nC := 2, sumMax := 33554432 } tmapVals
          [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
           (tLo, .aff ⟨1, 0, 0, 0⟩), (tHi, .aff ⟨1, 2, 0, 2⟩)]
          stEv slEv fuel staticAddrs spEv &&
        checkLoopDrfCase S { xMax := 33554432, qMax := 16777214, nQ := 2, nC := 3, sumMax := 33554432 } tmapVals
          [(tNeg, .aff (Aff3.const 0)), (.app1 .pnot tNeg, .aff (Aff3.const 1)),
           (tLo, .aff ⟨1, 0, 0, 0⟩), (tHi, .aff ⟨1, 2, 0, 3⟩)]
          stOd slOd fuel staticAddrs spOd) = true) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  unfold withStaticAddrs at hAll
  cases hStatic : buildStaticAddrsDag staticDag tmapVals S.ntid staticSpecs with
  | none => rw [hStatic] at hAll; cases hAll
  | some staticAddrs =>
    rw [hStatic] at hAll; dsimp only at hAll
    simp only [Bool.and_eq_true] at hAll
    obtain ⟨⟨⟨⟨⟨⟨hNegC, hEmpC⟩, hN1C⟩, hN2C⟩, hN3C⟩, hEvC⟩, hOdC⟩ := hAll
    set env0 := cutThreadEnv cuts L cid 0
    obtain ⟨zNeg, hNegEv, hNegBit⟩ := hNeg
    obtain ⟨zHi, hHiEv, hHi0, hHi1, hHiSlo, hHiShi⟩ := hHi
    obtain ⟨zLo, hLoEv, hLo0, hLo1⟩ := hLo
    have htsLo : toSigned .w32 zLo = zLo := toSigned_w32_of_range_ld (by omega) (by omega)
    have hLeEv : evalInt env0 M₀ (.app2 (.setp .le { basic := .s, width := .w32 }) tHi tLo) =
        some (if toSigned .w32 zHi ≤ zLo then 1 else 0) :=
      evalInt_app2_pure_ld hHiEv hLoEv (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, ITy.read, htsLo])
    rcases hNegBit with hN0 | hN1
    · subst hN0
      have hActEv : evalInt env0 M₀ (.app1 .pnot tNeg) = some 1 := by
        have hv := evalVal_of_evalInt_ld hNegEv
        simp [evalInt, SymTerm.evalVal, hv, Fn1.evalVal, Fn1.isData, Fn1.eval]
      by_cases hEmpty : toSigned .w32 zHi ≤ zLo
      · have hLe1 : evalInt env0 M₀ (.app2 (.setp .le { basic := .s, width := .w32 }) tHi tLo) = some 1 := by
          rw [hLeEv, if_pos hEmpty]
        refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := 1) hStatic hEmpC
          (by simp [AffDom.Holds]) htmaps ?_ hE hW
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
        by_cases hN1c : N = 1
        · refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := zLo) (q := 1) hStatic hN1C
            (by simp [AffDom.Holds]; omega) htmaps ?_ hE hW
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨zLo, hLoEv, by simp [SymVal.Matches, Aff3.eval]⟩
          · exact ⟨zHi, hHiEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
        · by_cases hN2c : N = 2
          · refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := zLo) (q := 1) hStatic hN2C
              (by simp [AffDom.Holds]; omega) htmaps ?_ hE hW
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨zLo, hLoEv, by simp [SymVal.Matches, Aff3.eval]⟩
            · exact ⟨zHi, hHiEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
          · by_cases hN3c : N = 3
            · refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := zLo) (q := 1) hStatic hN3C
                (by simp [AffDom.Holds]; omega) htmaps ?_ hE hW
              intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl
              · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
              · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
              · exact ⟨zLo, hLoEv, by simp [SymVal.Matches, Aff3.eval]⟩
              · exact ⟨zHi, hHiEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
            · by_cases hPar : N % 2 = 0
              · refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := zLo) (q := (N - 2) / 2) hStatic hEvC
                  (by simp [AffDom.Holds]; omega) htmaps ?_ hE hW
                intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl
                · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
                · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
                · exact ⟨zLo, hLoEv, by simp [SymVal.Matches, Aff3.eval]⟩
                · exact ⟨zHi, hHiEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
              · refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := zLo) (q := (N - 3) / 2) hStatic hOdC
                  (by simp [AffDom.Holds]; omega) htmaps ?_ hE hW
                intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl
                · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
                · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
                · exact ⟨zLo, hLoEv, by simp [SymVal.Matches, Aff3.eval]⟩
                · exact ⟨zHi, hHiEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
    · subst hN1
      have hActEv : evalInt env0 M₀ (.app1 .pnot tNeg) = some 0 := by
        have hv := evalVal_of_evalInt_ld hNegEv
        simp [evalInt, SymTerm.evalVal, hv, Fn1.evalVal, Fn1.isData, Fn1.eval]
      refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := 1) hStatic hNegC
        (by simp [AffDom.Holds]) htmaps ?_ hE hW
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨0, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
      · exact ⟨_, hLeEv, trivial⟩
      · exact ⟨zHi, hHiEv, trivial⟩
      · exact ⟨zLo, hLoEv, trivial⟩

/-- Schedule-family dispatcher for `nonCausalMagicDiv80` (`TrackedSharedDRF` per-CTA), building `staticAddrs` ONCE. -/
theorem nonCausalMagicDiv80_trackedSharedDRF_at
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {staticDag : SymDag} {staticSpecs : Array AddrSpec} {fuel : Nat}
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hcidZ : cid.z < 2 ^ 16)
    (hParam0 : ∃ p, MemRead.load L.param 0 .w32 = some (.int p) ∧ 1 ≤ p ∧ p ≤ 33554432)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    {spN1 spN2 spN3 spEv spOd : LoopDrfCaseSpec}
    {stN1 stN2 stN3 stEv stOd : List SymTerm}
    {slN1 slN2 slN3 slEv slOd : List SymTerm}
    (hAll : withStaticAddrs (buildStaticAddrsDag staticDag tmapVals S.ntid staticSpecs) (fun staticAddrs =>
        checkLoopDrfCase S { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1 } tmapVals
          [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)),
           (ld_nc_tLt81, .aff (Aff3.const 1)), (ld_nc_tLt161, .aff (Aff3.const 1)), (ld_nc_tN, .aff (Aff3.const 1))]
          stN1 slN1 fuel staticAddrs spN1 &&
        checkLoopDrfCase S { xMax := 0, qMax := 1, nQ := 0, nC := 2, sumMax := 2 } tmapVals
          [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)),
           (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 1)), (ld_nc_tN, .aff (Aff3.const 2))]
          stN2 slN2 fuel staticAddrs spN2 &&
        checkLoopDrfCase S { xMax := 0, qMax := 1, nQ := 0, nC := 3, sumMax := 3 } tmapVals
          [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)),
           (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 0)), (ld_nc_tN, .aff (Aff3.const 3))]
          stN3 slN3 fuel staticAddrs spN3 &&
        checkLoopDrfCase S { xMax := 0, qMax := 209715, nQ := 2, nC := 2, sumMax := 419432 } tmapVals
          [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)),
           (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 0)), (ld_nc_tN, .aff ⟨0, 2, 0, 2⟩)]
          stEv slEv fuel staticAddrs spEv &&
        checkLoopDrfCase S { xMax := 0, qMax := 209714, nQ := 2, nC := 3, sumMax := 419432 } tmapVals
          [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)),
           (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 0)), (ld_nc_tN, .aff ⟨0, 2, 0, 3⟩)]
          stOd slOd fuel staticAddrs spOd) = true) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  unfold withStaticAddrs at hAll
  cases hStatic : buildStaticAddrsDag staticDag tmapVals S.ntid staticSpecs with
  | none => rw [hStatic] at hAll; cases hAll
  | some staticAddrs =>
    rw [hStatic] at hAll; dsimp only at hAll
    simp only [Bool.and_eq_true] at hAll
    obtain ⟨⟨⟨⟨hN1C, hN2C⟩, hN3C⟩, hEvC⟩, hOdC⟩ := hAll
    set env0 := cutThreadEnv cuts L cid 0
    obtain ⟨p, hpLoad, hp1, hpHi⟩ := hParam0
    have hczEv : evalInt env0 M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv]
    have hpEv : evalInt env0 M₀ (.var (.param 0 .w32)) = some p := by
      simp [env0, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, hpLoad]
    have htsZ : toSigned .w32 (cid.z : ℤ) = (cid.z : ℤ) := toSigned_w32_of_range_ld (by omega) (by omega)
    have hts0 : toSigned .w32 0 = 0 := toSigned_w32_of_range_ld (by omega) (by omega)
    have htsP : toSigned .w32 p = p := toSigned_w32_of_range_ld (by omega) (by omega)
    have hts1 : toSigned .w32 1 = 1 := toSigned_w32_of_range_ld (by omega) (by omega)
    have hts79 : toSigned .w32 79 = 79 := toSigned_w32_of_range_ld (by omega) (by omega)
    have hts81 : toSigned .w32 81 = 81 := toSigned_w32_of_range_ld (by omega) (by omega)
    have hts161 : toSigned .w32 161 = 161 := toSigned_w32_of_range_ld (by omega) (by omega)
    have htsM : toSigned .w32 1717986919 = 1717986919 := toSigned_w32_of_range_ld (by omega) (by omega)
    have hNegEv : evalInt env0 M₀ ld_nc_tNeg = some 0 := by
      have hn : ¬ ((cid.z : ℤ) < 0) := by omega
      exact evalInt_app2_pure_ld (f := .setp .lt { basic := .s, width := .w32 }) hczEv (evalInt_const_ld (env := env0) (M₀ := M₀) 0)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsZ, hts0, hn])
    have hActEv : evalInt env0 M₀ ld_nc_tAct = some 1 := by
      have hv := evalVal_of_evalInt_ld hNegEv
      simp [ld_nc_tAct, evalInt, SymTerm.evalVal, hv, Fn1.evalVal, Fn1.isData, Fn1.eval]
    have hLt1Ev : evalInt env0 M₀ ld_nc_tLt1 = some 0 := by
      have hn : ¬ (p < 1) := by omega
      exact evalInt_app2_pure_ld (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const_ld (env := env0) (M₀ := M₀) 1)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts1, hn])
    have hLt81Ev : evalInt env0 M₀ ld_nc_tLt81 = some (if p < 81 then 1 else 0) :=
      evalInt_app2_pure_ld (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const_ld (env := env0) (M₀ := M₀) 81)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts81])
    have hLt161Ev : evalInt env0 M₀ ld_nc_tLt161 = some (if p < 161 then 1 else 0) :=
      evalInt_app2_pure_ld (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const_ld (env := env0) (M₀ := M₀) 161)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts161])
    have htsP79 : toSigned .w32 (p + 79) = p + 79 := toSigned_w32_of_range_ld (by omega) (by omega)
    have hAddEv : evalInt env0 M₀ (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 79)) =
        some (p + 79) :=
      evalInt_app2_pure_ld (f := .ibin .add { basic := .s, width := .w32 }) hpEv (evalInt_const_ld (env := env0) (M₀ := M₀) 79)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, htsP, hts79]; omega)
    set t7Val : ℤ := ((p + 79) * 1717986919 / 2 ^ 32) % 2 ^ 32
    have ht7Ev : evalInt env0 M₀ ld_nc_t7 = some t7Val :=
      evalInt_app2_pure_ld (f := .ibin .mulHi { basic := .s, width := .w32 }) hAddEv (evalInt_const_ld (env := env0) (M₀ := M₀) 1717986919)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, htsP79, htsM, t7Val])
    have hsh5Ev : evalInt env0 M₀ (.app2 (.shr { basic := .s, width := .w32 }) ld_nc_t7 (.const 5)) =
        some (toSigned .w32 t7Val / 2 ^ 5 % 2 ^ 32) :=
      evalInt_app2_pure_ld (f := .shr { basic := .s, width := .w32 }) ht7Ev (evalInt_const_ld (env := env0) (M₀ := M₀) 5)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits])
    have hsh31Ev : evalInt env0 M₀ (.app2 (.shr { basic := .u, width := .w32 }) ld_nc_t7 (.const 31)) =
        some (t7Val / 2 ^ 31 % 2 ^ 32) :=
      evalInt_app2_pure_ld (f := .shr { basic := .u, width := .w32 }) ht7Ev (evalInt_const_ld (env := env0) (M₀ := M₀) 31)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits])
    have ht7Mod : t7Val % 2 ^ 32 = t7Val := Int.emod_eq_of_lt (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))
    have htNEv : evalInt env0 M₀ ld_nc_tN = some ((p + 79) / 80) := by
      have hmag := magic_div80_eq (p := p) (by omega) hpHi
      dsimp only at hmag; rw [ht7Mod] at hmag
      exact evalInt_app2_pure_ld (f := .ibin .add { basic := .s, width := .w32 }) hsh5Ev hsh31Ev
        (by simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Width.bits,
              Option.map_some, Option.some.injEq, Val.int.injEq]; exact hmag)
    set N : Nat := ((p + 79) / 80).toNat
    by_cases hp81 : p < 81
    · have hN1 : (p + 79) / 80 = 1 := by omega
      refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := 1) hStatic hN1C
        (by simp [AffDom.Holds]) htmaps ?_ hE hW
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
        refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := 1) hStatic hN2C
          (by simp [AffDom.Holds]) htmaps ?_ hE hW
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
          refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := 1) hStatic hN3C
            (by simp [AffDom.Holds]) htmaps ?_ hE hW
          intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨0, by rw [hLt161Ev, if_neg hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
          · exact ⟨3, by rw [htNEv, hN3], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
        · by_cases hPar : N % 2 = 0
          · refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := (N - 2) / 2) hStatic hEvC
              (by simp [AffDom.Holds]; omega) htmaps ?_ hE hW
            intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, by rw [hLt161Ev, if_neg hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨(p + 79) / 80, htNEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
          · refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := (N - 3) / 2) hStatic hOdC
              (by simp [AffDom.Holds]; omega) htmaps ?_ hE hW
            intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, by rw [hLt161Ev, if_neg hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨(p + 79) / 80, htNEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩

/-- Schedule-family dispatcher for `nonCausalMagicDiv80_gt0` (`TrackedSharedDRF` per-CTA), building `staticAddrs` ONCE. -/
theorem nonCausalMagicDiv80_gt0_trackedSharedDRF_at
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {staticDag : SymDag} {staticSpecs : Array AddrSpec} {fuel : Nat}
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hcidZ : cid.z < 2 ^ 16)
    (hParam0 : ∃ p, MemRead.load L.param 0 .w32 = some (.int p) ∧ 1 ≤ p ∧ p ≤ 33554432)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    {spN1 spN2 spN3 spEv spOd : LoopDrfCaseSpec}
    {stN1 stN2 stN3 stEv stOd : List SymTerm}
    {slN1 slN2 slN3 slEv slOd : List SymTerm}
    (hAll : withStaticAddrs (buildStaticAddrsDag staticDag tmapVals S.ntid staticSpecs) (fun staticAddrs =>
        checkLoopDrfCase S { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1 } tmapVals
          [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)),
           (ld_nc_tGt0, .aff (Aff3.const 1)),
           (ld_nc_tLt81, .aff (Aff3.const 1)), (ld_nc_tLt161, .aff (Aff3.const 1)), (ld_nc_tN, .aff (Aff3.const 1))]
          stN1 slN1 fuel staticAddrs spN1 &&
        checkLoopDrfCase S { xMax := 0, qMax := 1, nQ := 0, nC := 2, sumMax := 2 } tmapVals
          [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)),
           (ld_nc_tGt0, .aff (Aff3.const 1)),
           (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 1)), (ld_nc_tN, .aff (Aff3.const 2))]
          stN2 slN2 fuel staticAddrs spN2 &&
        checkLoopDrfCase S { xMax := 0, qMax := 1, nQ := 0, nC := 3, sumMax := 3 } tmapVals
          [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)),
           (ld_nc_tGt0, .aff (Aff3.const 1)),
           (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 0)), (ld_nc_tN, .aff (Aff3.const 3))]
          stN3 slN3 fuel staticAddrs spN3 &&
        checkLoopDrfCase S { xMax := 0, qMax := 209715, nQ := 2, nC := 2, sumMax := 419432 } tmapVals
          [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)),
           (ld_nc_tGt0, .aff (Aff3.const 1)),
           (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 0)), (ld_nc_tN, .aff ⟨0, 2, 0, 2⟩)]
          stEv slEv fuel staticAddrs spEv &&
        checkLoopDrfCase S { xMax := 0, qMax := 209714, nQ := 2, nC := 3, sumMax := 419432 } tmapVals
          [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)),
           (ld_nc_tGt0, .aff (Aff3.const 1)),
           (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 0)), (ld_nc_tN, .aff ⟨0, 2, 0, 3⟩)]
          stOd slOd fuel staticAddrs spOd) = true) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  unfold withStaticAddrs at hAll
  cases hStatic : buildStaticAddrsDag staticDag tmapVals S.ntid staticSpecs with
  | none => rw [hStatic] at hAll; cases hAll
  | some staticAddrs =>
    rw [hStatic] at hAll; dsimp only at hAll
    simp only [Bool.and_eq_true] at hAll
    obtain ⟨⟨⟨⟨hN1C, hN2C⟩, hN3C⟩, hEvC⟩, hOdC⟩ := hAll
    set env0 := cutThreadEnv cuts L cid 0
    obtain ⟨p, hpLoad, hp1, hpHi⟩ := hParam0
    have hczEv : evalInt env0 M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv]
    have hpEv : evalInt env0 M₀ (.var (.param 0 .w32)) = some p := by
      simp [env0, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, hpLoad]
    have htsZ : toSigned .w32 (cid.z : ℤ) = (cid.z : ℤ) := toSigned_w32_of_range_ld (by omega) (by omega)
    have hts0 : toSigned .w32 0 = 0 := toSigned_w32_of_range_ld (by omega) (by omega)
    have htsP : toSigned .w32 p = p := toSigned_w32_of_range_ld (by omega) (by omega)
    have hts1 : toSigned .w32 1 = 1 := toSigned_w32_of_range_ld (by omega) (by omega)
    have hts79 : toSigned .w32 79 = 79 := toSigned_w32_of_range_ld (by omega) (by omega)
    have hts81 : toSigned .w32 81 = 81 := toSigned_w32_of_range_ld (by omega) (by omega)
    have hts161 : toSigned .w32 161 = 161 := toSigned_w32_of_range_ld (by omega) (by omega)
    have htsM : toSigned .w32 1717986919 = 1717986919 := toSigned_w32_of_range_ld (by omega) (by omega)
    have hNegEv : evalInt env0 M₀ ld_nc_tNeg = some 0 := by
      have hn : ¬ ((cid.z : ℤ) < 0) := by omega
      exact evalInt_app2_pure_ld (f := .setp .lt { basic := .s, width := .w32 }) hczEv (evalInt_const_ld (env := env0) (M₀ := M₀) 0)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsZ, hts0, hn])
    have hActEv : evalInt env0 M₀ ld_nc_tAct = some 1 := by
      have hv := evalVal_of_evalInt_ld hNegEv
      simp [ld_nc_tAct, evalInt, SymTerm.evalVal, hv, Fn1.evalVal, Fn1.isData, Fn1.eval]
    have hLt1Ev : evalInt env0 M₀ ld_nc_tLt1 = some 0 := by
      have hn : ¬ (p < 1) := by omega
      exact evalInt_app2_pure_ld (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const_ld (env := env0) (M₀ := M₀) 1)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts1, hn])
    have hGt0Ev : evalInt env0 M₀ ld_nc_tGt0 = some 1 := by
      have hpPos : p > 0 := by omega
      exact evalInt_app2_pure_ld (f := .setp .gt { basic := .s, width := .w32 }) hpEv (evalInt_const_ld (env := env0) (M₀ := M₀) 0)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts0, hpPos])
    have hLt81Ev : evalInt env0 M₀ ld_nc_tLt81 = some (if p < 81 then 1 else 0) :=
      evalInt_app2_pure_ld (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const_ld (env := env0) (M₀ := M₀) 81)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts81])
    have hLt161Ev : evalInt env0 M₀ ld_nc_tLt161 = some (if p < 161 then 1 else 0) :=
      evalInt_app2_pure_ld (f := .setp .lt { basic := .s, width := .w32 }) hpEv (evalInt_const_ld (env := env0) (M₀ := M₀) 161)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, htsP, hts161])
    have htsP79 : toSigned .w32 (p + 79) = p + 79 := toSigned_w32_of_range_ld (by omega) (by omega)
    have hAddEv : evalInt env0 M₀ (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 79)) =
        some (p + 79) :=
      evalInt_app2_pure_ld (f := .ibin .add { basic := .s, width := .w32 }) hpEv (evalInt_const_ld (env := env0) (M₀ := M₀) 79)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, htsP, hts79]; omega)
    set t7Val : ℤ := ((p + 79) * 1717986919 / 2 ^ 32) % 2 ^ 32
    have ht7Ev : evalInt env0 M₀ ld_nc_t7 = some t7Val :=
      evalInt_app2_pure_ld (f := .ibin .mulHi { basic := .s, width := .w32 }) hAddEv (evalInt_const_ld (env := env0) (M₀ := M₀) 1717986919)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits, htsP79, htsM, t7Val])
    have hsh5Ev : evalInt env0 M₀ (.app2 (.shr { basic := .s, width := .w32 }) ld_nc_t7 (.const 5)) =
        some (toSigned .w32 t7Val / 2 ^ 5 % 2 ^ 32) :=
      evalInt_app2_pure_ld (f := .shr { basic := .s, width := .w32 }) ht7Ev (evalInt_const_ld (env := env0) (M₀ := M₀) 5)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits])
    have hsh31Ev : evalInt env0 M₀ (.app2 (.shr { basic := .u, width := .w32 }) ld_nc_t7 (.const 31)) =
        some (t7Val / 2 ^ 31 % 2 ^ 32) :=
      evalInt_app2_pure_ld (f := .shr { basic := .u, width := .w32 }) ht7Ev (evalInt_const_ld (env := env0) (M₀ := M₀) 31)
        (by simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits])
    have ht7Mod : t7Val % 2 ^ 32 = t7Val := Int.emod_eq_of_lt (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))
    have htNEv : evalInt env0 M₀ ld_nc_tN = some ((p + 79) / 80) := by
      have hmag := magic_div80_eq (p := p) (by omega) hpHi
      dsimp only at hmag; rw [ht7Mod] at hmag
      exact evalInt_app2_pure_ld (f := .ibin .add { basic := .s, width := .w32 }) hsh5Ev hsh31Ev
        (by simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Width.bits,
              Option.map_some, Option.some.injEq, Val.int.injEq]; exact hmag)
    set N : Nat := ((p + 79) / 80).toNat
    by_cases hp81 : p < 81
    · have hN1 : (p + 79) / 80 = 1 := by omega
      refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := 1) hStatic hN1C
        (by simp [AffDom.Holds]) htmaps ?_ hE hW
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
        refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := 1) hStatic hN2C
          (by simp [AffDom.Holds]) htmaps ?_ hE hW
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
          refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := 1) hStatic hN3C
            (by simp [AffDom.Holds]) htmaps ?_ hE hW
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
          · refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := (N - 2) / 2) hStatic hEvC
              (by simp [AffDom.Holds]; omega) htmaps ?_ hE hW
            intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨1, hGt0Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, by rw [hLt161Ev, if_neg hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨(p + 79) / 80, htNEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩
          · refine DrfSummary.trackedSharedDRF_of_loopDrfCase (x := 0) (q := (N - 3) / 2) hStatic hOdC
              (by simp [AffDom.Holds]; omega) htmaps ?_ hE hW
            intro q_ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, hNegEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨1, hActEv, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, hLt1Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨1, hGt0Ev, by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, by rw [hLt81Ev, if_neg hp81], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨0, by rw [hLt161Ev, if_neg hp161], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
            · exact ⟨(p + 79) / 80, htNEv, by simp [SymVal.Matches, Aff3.eval]; omega⟩

/-! ## 10. Multi-Mode Disjoint-Guard `GlobalOneWriterUnder` Lemma -/

private theorem aligned_run_idx_eq_ld {span bytes k₁ k₂ : ℕ} {p : ℤ} {wt : Width}
    (hk₁ : k₁ < span) (hk₂ : k₂ < span)
    (hmul : span * wt.bytes = bytes)
    (haln₁ : span = 1 ∨ (p - (k₁ : ℤ) * wt.bytes) % bytes = 0)
    (haln₂ : span = 1 ∨ (p - (k₂ : ℤ) * wt.bytes) % bytes = 0) :
    k₁ = k₂ := by
  rcases haln₁ with hsp1 | hmod₁
  · omega
  · rcases haln₂ with hsp2 | hmod₂
    · omega
    · rw [← hmul] at hmod₁ hmod₂
      push_cast at hmod₁ hmod₂
      have hdiff_dvd : ((span : ℤ) * (wt.bytes : ℤ)) ∣ ((p - k₁ * wt.bytes) - (p - k₂ * wt.bytes)) :=
        dvd_sub (Int.dvd_of_emod_eq_zero hmod₁) (Int.dvd_of_emod_eq_zero hmod₂)
      have hsimp : (p - (k₁ : ℤ) * wt.bytes) - (p - (k₂ : ℤ) * wt.bytes) = ((k₂ : ℤ) - k₁) * wt.bytes := by ring
      rw [hsimp] at hdiff_dvd
      obtain ⟨q, hq⟩ := hdiff_dvd
      have hwb_pos : (0 : ℤ) < wt.bytes := by exact_mod_cast Width.bytes_pos wt
      have hmul_q : (k₂ : ℤ) - k₁ = (span : ℤ) * q :=
        mul_right_cancel₀ (ne_of_gt hwb_pos) (by linarith)
      by_cases hq0 : q = 0
      · subst hq0; omega
      · by_cases hqp : 0 < q
        · have : (span : ℤ) * 1 ≤ (span : ℤ) * q := mul_le_mul_of_nonneg_left hqp (by omega)
          omega
        · have hqn : q ≤ -1 := by omega
          have : (span : ℤ) * q ≤ (span : ℤ) * (-1) := mul_le_mul_of_nonneg_left hqn (by omega)
          omega

private theorem bumpLast_ne_nil_ld : ∀ (x : ℤ) (xs : List ℤ) (k : ℕ), bumpLast (x :: xs) k ≠ []
  | _, [], _ => by simp [bumpLast]
  | _, _ :: _, _ => by simp [bumpLast]

private theorem bumpLast_inj_left_ld : ∀ (xs ys : List ℤ) (k : ℕ), bumpLast xs k = bumpLast ys k → xs = ys
  | [], [], _, _ => rfl
  | [], [_], _, h => by simp [bumpLast] at h
  | [], _ :: _ :: _, _, h => by simp [bumpLast] at h
  | [_], [], _, h => by simp [bumpLast] at h
  | _ :: _ :: _, [], _, h => by simp [bumpLast] at h
  | [x], [y], k, h => by simp [bumpLast] at h; exact congrArg (· :: []) (by omega)
  | [x], _ :: y' :: ys, k, h => by simp [bumpLast] at h; exact absurd h.2 (bumpLast_ne_nil_ld y' ys k)
  | _ :: x' :: xs, [y], k, h => by simp [bumpLast] at h; exact absurd h.2 (bumpLast_ne_nil_ld x' xs k)
  | x :: x' :: xs, y :: y' :: ys, k, h => by
    simp only [bumpLast, List.cons.injEq] at h
    exact congrArg₂ List.cons h.1 (bumpLast_inj_left_ld (x' :: xs) (y' :: ys) k h.2)

/-- General `GlobalOneWriterUnder` supporting multiple write modes `(span, bytes)` per output view
(e.g. `store_zero` vectorized writes vs TMA store writes on `dK`/`dV` in causal `FlashAttnBwdSm90`),
where at most one output view uses `TensorLayout.allocated` (`buffer = none`) and any two writes on
the same output view with differing `(span, bytes)` are discharged by `hModeOrEq`. -/
theorem DrfSummary.globalOneWriter_of_disjointModes_allocOnly {S : DrfSummary} {ms : MemSpec 𝕜}
    {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    (hlayout : ∀ sz, ∃ layout, (ms.spec sz).Layout = some layout)
    (hbuf : ∀ sz layout, (ms.spec sz).Layout = some layout →
      ∀ (k₁ k₂ : ℕ) (o₁ o₂ : TensorLayout (Outcome (ms.State sz) (ms.In sz) (ms.Out sz))),
        layout.outputs[k₁]? = some o₁ → layout.outputs[k₂]? = some o₂ →
        ∀ (L : Launch 𝕜),
          (o₁.hasBuffer ms.binding ms.params L = true → o₁.buffer = none) ∧
          (o₁.hasBuffer ms.binding ms.params L = true → o₂.hasBuffer ms.binding ms.params L = true → k₁ = k₂))
    (hModeOrEq : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (i : ms.In sz) (cuts : CutVal),
      Safe L M₀ sz → S.structuralView.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
      (LoweredSpec.of (ms.spec sz) ms.params ms.binding L).pre s i M₀ →
      S.structuralView.CutValSatisfies L M₀ cuts →
      ∀ (w₁ w₂ : WriteEventSummary) (cid cid' : Dim3) (t t' : ℕ) (iter₁ iter₂ : ℕ)
        layout
        (o : TensorLayout (Outcome (ms.State sz) (ms.In sz) (ms.Out sz)))
        (idx₁ idx₂ : List ℤ) (k₁ k₂ : ℕ),
        w₁ ∈ S.globalWrites → w₂ ∈ S.globalWrites →
        w₁.elem.view = w₂.elem.view →
        (ms.spec sz).Layout = some layout →
        layout.outputs[w₁.elem.view]? = some o →
        cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
        cid'.x < L.nctaid.x ∧ cid'.y < L.nctaid.y ∧ cid'.z < L.nctaid.z →
        t < S.ntid → t' < S.ntid →
        HoldsIn (cutIterEnv cuts L cid t w₁.loop iter₁) M₀ w₁.guard →
        HoldsIn (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ w₂.guard →
        w₁.elem.indicesAt (cutIterEnv cuts L cid t w₁.loop iter₁) M₀ = some idx₁ →
        w₂.elem.indicesAt (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ = some idx₂ →
        k₁ < w₁.span → k₂ < w₂.span →
        (bumpLast idx₁ k₁ = bumpLast idx₂ k₂ ∨
          (o.hasBuffer ms.binding ms.params L = true ∧ ¬ o.shape.InShape (bumpLast idx₁ k₁) ∧ ¬ o.shape.InShape (bumpLast idx₂ k₂))) →
        w₁.span = w₂.span ∧ w₁.bytes = w₂.bytes) :
    S.GlobalOneWriterUnder ms Safe := by
  intro L M₀ sz s i cuts hSafe hL hM hSpec hpre hcuts hplaced w₁ hw₁ w₂ hw₂ cid cid' t t' iter₁ iter₂ a₁ a₂
    hg hg' hit₁ hit₂ hg₁ hg₂ ha₁ ha₂ hmeet
  obtain ⟨hmem, hapart, houtBuf, hwl⟩ := hplaced
  obtain ⟨layout, hl⟩ := hlayout sz
  obtain ⟨-, hland₁⟩ := hwl w₁ hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hwl w₂ hw₂ cid' t' hg'
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hidx₁, s₁, hs₁, hspan₁, -, hrun₁⟩ := hland₁ iter₁ hit₁ hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hidx₂, s₂, hs₂, hspan₂, -, hrun₂⟩ := hland₂ iter₂ hit₂ hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁
  rw [ha₂, Option.some.injEq] at hs₂
  subst hs₁ hs₂
  have pickElem : ∀ {span bytes : ℕ} {a m : ℤ} {C : ℕ → ℤ → Width → Prop},
      (∀ j < span, ∃ p wt, C j p wt ∧ span * wt.bytes = bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧
        0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64) →
      0 < span → a ≤ m → m < a + bytes → m < 2 ^ 64 →
      ∃ j < span, ∃ p wt, C j p wt ∧ p ≤ m ∧ m < p + wt.bytes := by
    intro span bytes a m C hc hsp hlo hhi hm2
    obtain ⟨-, W, -, hW, -, -, -⟩ := hc 0 hsp
    have hWpos := Width.bytes_pos W
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = m - a := ⟨(m - a).toNat, by omega⟩
    have hj_lt : d / W.bytes < span := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hW]; omega)
    have h4 := Nat.div_mul_le_self d W.bytes
    have h5 := Nat.lt_div_mul_add (a := d) hWpos
    set j := d / W.bytes
    obtain ⟨p, wt, hcj, hwt, ha_eq, hp0, hp1⟩ := hc j hj_lt
    have hwW : wt.bytes = W.bytes := Nat.eq_of_mul_eq_mul_left hsp (hwt.trans hW.symm)
    refine ⟨j, hj_lt, p, wt, hcj, ?_⟩
    rw [hwW] at ha_eq hp1 ⊢
    have hjl : (j : ℤ) * W.bytes ≤ m - a := by omega
    have hjr : m - a < (j : ℤ) * W.bytes + W.bytes := by omega
    generalize (j : ℤ) * W.bytes = Q at ha_eq hjl hjr
    omega
  have mkRange : ∀ {span bytes : ℕ} {a : ℤ} {C : ℕ → ℤ → Width → Prop},
      (∀ j < span, ∃ p wt, C j p wt ∧ span * wt.bytes = bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧
        0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64) →
      0 < span → 0 ≤ a ∧ a < 2 ^ 64 ∧ 0 < bytes := by
    intro span bytes a C hc hsp
    obtain ⟨p, wt, -, hw, ha, -, -⟩ := hc 0 hsp
    simp only [Nat.cast_zero, zero_mul, sub_zero] at ha
    exact ⟨by omega, by omega, hw ▸ Nat.mul_pos hsp (Width.bytes_pos wt)⟩
  have hmem_in : ∀ {w : WriteEventSummary} {o : TensorLayout _} {f : _} {idx : List ℤ} {a : ℤ},
      layout.outputs[w.elem.view]? = some o → o.f_layout = some f →
      (∀ k < w.span, o.shape.InShape (bumpLast idx k) ∧
        ∀ e : o.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval ms.binding ms.params L M₀ (o.var[e] + f[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧
            a = (p - k * w_t.bytes) % 2 ^ 64 ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) →
      ∀ j < w.span, ∃ p wt, (∃ e : o.shape.Index, e.toInts = bumpLast idx j ∧
          o.CellAt ms.params ms.binding L M₀ e p wt) ∧
          w.span * wt.bytes = w.bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
    intro w o f idx a ho hf hr j hj
    have hin := (hmem layout hl).2 o (List.mem_of_getElem? ho)
    obtain ⟨e, he⟩ := (hr j hj).1.exists_toInts
    obtain ⟨p, target, wt, hev, ht, hw, ha, -⟩ := (hr j hj).2 e he
    obtain ⟨h0, h1⟩ := hin f hf e p target wt hev ht
    exact ⟨p, wt, ⟨e, he, f, hf, target, hev, ht⟩, hw, ha, h0, h1⟩
  have hmem_buf : ∀ {w : WriteEventSummary} {o : TensorLayout _} {idx : List ℤ} {a : ℤ},
      layout.outputs[w.elem.view]? = some o →
      (∀ k < w.span, ¬ o.shape.InShape (bumpLast idx k) ∧
        ∃ p w_t, o.BufferCell ms.params ms.binding L p w_t ∧ w.span * w_t.bytes = w.bytes ∧
          a = (p - k * w_t.bytes) % 2 ^ 64 ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
          ∀ (k' : ℕ) (o' : TensorLayout _), layout.outputs[k']? = some o' →
            ∀ (e : o'.shape.Index) (q : ℤ) (wo : Width), o'.CellAt ms.params ms.binding L M₀ e q wo →
              p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p) →
      ∀ j < w.span, ∃ p wt, (o.BufferCell ms.params ms.binding L p wt ∧
          (w.span = 1 ∨ (p - j * wt.bytes) % w.bytes = 0) ∧
          a = (p - j * wt.bytes) % 2 ^ 64 ∧ w.span * wt.bytes = w.bytes ∧
          ∀ (k' : ℕ) (o' : TensorLayout _), layout.outputs[k']? = some o' →
            ∀ (e : o'.shape.Index) (q : ℤ) (wo : Width), o'.CellAt ms.params ms.binding L M₀ e q wo →
              p + wt.bytes ≤ q ∨ q + wo.bytes ≤ p) ∧
          w.span * wt.bytes = w.bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
    intro w o idx a ho hr j hj
    obtain ⟨_, p, wt, hbc, hw, ha, haln, hdisj⟩ := hr j hj
    obtain ⟨⟨h0, h1⟩, _⟩ := (houtBuf layout hl w.elem.view o ho).1 p wt hbc
    exact ⟨p, wt, ⟨hbc, haln, ha, hw, hdisj⟩, hw, ha, h0, h1⟩
  rcases hrun₁ with hrun₁ | ⟨hbuf₁, hrun₁⟩ <;> rcases hrun₂ with hrun₂ | ⟨hbuf₂, hrun₂⟩
  · -- Both in-shape
    have hcell₁ := hmem_in ho₁ hf₁ hrun₁
    have hcell₂ := hmem_in ho₂ hf₂ hrun₂
    have ha₁_rng := mkRange hcell₁ hspan₁
    have ha₂_rng := mkRange hcell₂ hspan₂
    set m := max a₁ a₂
    have hm_lo₁ : a₁ ≤ m := le_max_left _ _
    have hm_lo₂ : a₂ ≤ m := le_max_right _ _
    have hm_hi₁ : m < a₁ + w₁.bytes := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    have hm_hi₂ : m < a₂ + w₂.bytes := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    have hm_lt : m < 2 ^ 64 := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    obtain ⟨k₁, hk₁, p_c, wv, ⟨e₁, he₁, hcv⟩, hp_m⟩ := pickElem hcell₁ hspan₁ hm_lo₁ hm_hi₁ hm_lt
    obtain ⟨k₂, hk₂, q_c, wo, ⟨e₂, he₂, hco⟩, hq_m⟩ := pickElem hcell₂ hspan₂ hm_lo₂ hm_hi₂ hm_lt
    have hone : w₁.elem.view = w₂.elem.view ∧ HEq e₁ e₂ := by
      by_contra hne
      have := (hapart layout hl w₁.elem.view o₁ ho₁ e₁ p_c wv hcv).2.1 w₂.elem.view o₂ ho₂ e₂ q_c wo hco
        (fun hk hh => hne ⟨hk, hh⟩)
      omega
    obtain ⟨hview, hheq⟩ := hone
    rw [← hview, ho₁, Option.some.injEq] at ho₂; subst ho₂
    rw [hf₁, Option.some.injEq] at hf₂; subst hf₂
    have he_eq : e₁ = e₂ := eq_of_heq hheq; subst he_eq
    have hbumpEq : bumpLast idx₁ k₁ = bumpLast idx₂ k₂ := he₁.symm.trans he₂
    obtain ⟨hsp_eq, hbytes_eq⟩ := hModeOrEq L M₀ sz s i cuts hSafe hL hM hSpec hpre hcuts
      w₁ w₂ cid cid' t t' iter₁ iter₂ layout o₁ idx₁ idx₂ k₁ k₂ hw₁ hw₂ hview hl ho₁
      ⟨hg.1, hg.2.1, hg.2.2.1⟩ ⟨hg'.1, hg'.2.1, hg'.2.2.1⟩ hg.2.2.2 hg'.2.2.2 hg₁ hg₂ hidx₁ hidx₂ hk₁ hk₂ (Or.inl hbumpEq)
    obtain ⟨p₁, target₁, wt₁, hev₁, ht₁, hmul₁, hstart₁, haln₁⟩ := (hrun₁ k₁ hk₁).2 e₁ he₁
    obtain ⟨p₂, target₂, wt₂, hev₂, ht₂, hmul₂, hstart₂, haln₂⟩ := (hrun₂ k₂ hk₂).2 e₁ he₂
    rw [hev₁, Option.some.injEq] at hev₂
    injection hev₂ with hp_eq htg_eq; subst hp_eq htg_eq
    rw [ht₁, Option.some.injEq] at ht₂; subst ht₂
    have hk_eq : k₁ = k₂ :=
      aligned_run_idx_eq_ld hk₁ (hsp_eq ▸ hk₂) hmul₁ haln₁ (hsp_eq ▸ hbytes_eq ▸ haln₂)
    subst hk_eq
    have ha_eq : a₂ = a₁ := hstart₂.trans hstart₁.symm
    have hidx_eq : idx₂ = idx₁ := (bumpLast_inj_left_ld idx₁ idx₂ k₁ hbumpEq).symm
    refine ⟨congrArg Int.toNat ha_eq, hbytes_eq.symm, Or.inl ⟨hsp_eq.symm, hview.symm, ?_⟩⟩
    change w₂.elem.indicesAt (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ =
      w₁.elem.indicesAt (cutIterEnv cuts L cid t w₁.loop iter₁) M₀
    rw [hidx₁, hidx₂, hidx_eq]
  · -- w₁ in-shape, w₂ buffer padding → disjoint by `hrun₂`
    have hcell₁ := hmem_in ho₁ hf₁ hrun₁
    have hcell₂ := hmem_buf ho₂ hrun₂
    have ha₁_rng := mkRange hcell₁ hspan₁
    have ha₂_rng := mkRange hcell₂ hspan₂
    set m := max a₁ a₂
    have hm_lo₁ : a₁ ≤ m := le_max_left _ _
    have hm_lo₂ : a₂ ≤ m := le_max_right _ _
    have hm_hi₁ : m < a₁ + w₁.bytes := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    have hm_hi₂ : m < a₂ + w₂.bytes := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    have hm_lt : m < 2 ^ 64 := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    obtain ⟨_, _, p_c, wv, ⟨e₁, _, hcv⟩, hp_m⟩ := pickElem hcell₁ hspan₁ hm_lo₁ hm_hi₁ hm_lt
    obtain ⟨_, _, q_c, wo, ⟨_, _, _, _, hdisj⟩, hq_m⟩ := pickElem hcell₂ hspan₂ hm_lo₂ hm_hi₂ hm_lt
    have := hdisj w₁.elem.view o₁ ho₁ e₁ p_c wv hcv
    omega
  · -- w₁ buffer padding, w₂ in-shape → disjoint by `hrun₁`
    have hcell₁ := hmem_buf ho₁ hrun₁
    have hcell₂ := hmem_in ho₂ hf₂ hrun₂
    have ha₁_rng := mkRange hcell₁ hspan₁
    have ha₂_rng := mkRange hcell₂ hspan₂
    set m := max a₁ a₂
    have hm_lo₁ : a₁ ≤ m := le_max_left _ _
    have hm_lo₂ : a₂ ≤ m := le_max_right _ _
    have hm_hi₁ : m < a₁ + w₁.bytes := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    have hm_hi₂ : m < a₂ + w₂.bytes := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    have hm_lt : m < 2 ^ 64 := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    obtain ⟨_, _, p_c, wv, ⟨_, _, _, _, hdisj⟩, hp_m⟩ := pickElem hcell₁ hspan₁ hm_lo₁ hm_hi₁ hm_lt
    obtain ⟨_, _, q_c, wo, ⟨e₂, _, hco⟩, hq_m⟩ := pickElem hcell₂ hspan₂ hm_lo₂ hm_hi₂ hm_lt
    have := hdisj w₂.elem.view o₂ ho₂ e₂ q_c wo hco
    omega
  · -- Both buffer padding: at most one output has a buffer (`hbuf`), and it is `allocated` (`buffer = none`)
    have hview : w₁.elem.view = w₂.elem.view :=
      (hbuf sz layout hl w₁.elem.view w₂.elem.view o₁ o₂ ho₁ ho₂ L).2 hbuf₁ hbuf₂
    have hbufNone : o₁.buffer = none :=
      (hbuf sz layout hl w₁.elem.view w₂.elem.view o₁ o₂ ho₁ ho₂ L).1 hbuf₁
    rw [← hview, ho₁, Option.some.injEq] at ho₂; subst ho₂
    have hcell₁ := hmem_buf ho₁ hrun₁
    have hcell₂ := hmem_buf (hview ▸ ho₁) hrun₂
    have ha₁_rng := mkRange hcell₁ hspan₁
    have ha₂_rng := mkRange hcell₂ hspan₂
    set m := max a₁ a₂
    have hm_lo₁ : a₁ ≤ m := le_max_left _ _
    have hm_lo₂ : a₂ ≤ m := le_max_right _ _
    have hm_hi₁ : m < a₁ + w₁.bytes := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    have hm_hi₂ : m < a₂ + w₂.bytes := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    have hm_lt : m < 2 ^ 64 := by rcases max_choice a₁ a₂ with hm | hm <;> omega
    obtain ⟨k₁, hk₁, p_c, wv, ⟨hbc₁, haln₁, hstart₁, hmul₁, _⟩, hp_m⟩ := pickElem hcell₁ hspan₁ hm_lo₁ hm_hi₁ hm_lt
    obtain ⟨k₂, hk₂, q_c, wo, ⟨hbc₂, haln₂, hstart₂, hmul₂, _⟩, hq_m⟩ := pickElem hcell₂ hspan₂ hm_lo₂ hm_hi₂ hm_lt
    obtain ⟨hsp_eq, hbytes_eq⟩ := hModeOrEq L M₀ sz s i cuts hSafe hL hM hSpec hpre hcuts
      w₁ w₂ cid cid' t t' iter₁ iter₂ layout o₁ idx₁ idx₂ k₁ k₂ hw₁ hw₂ hview hl ho₁
      ⟨hg.1, hg.2.1, hg.2.2.1⟩ ⟨hg'.1, hg'.2.1, hg'.2.2.1⟩ hg.2.2.2 hg'.2.2.2 hg₁ hg₂ hidx₁ hidx₂ hk₁ hk₂ (Or.inr ⟨hbuf₁, (hrun₁ k₁ hk₁).1, (hrun₂ k₂ hk₂).1⟩)
    rcases hbc₁ with ⟨_, hb1, _⟩ | ⟨b1, t1, n1, ha1, hw1, c1, hc10, hc1n, hp1⟩
    · rw [hbufNone] at hb1; cases hb1
    rcases hbc₂ with ⟨_, hb2, _⟩ | ⟨b2, t2, n2, ha2, hw2, c2, hc20, hc2n, hp2⟩
    · rw [hbufNone] at hb2; cases hb2
    rw [ha1, Option.some.injEq] at ha2
    simp only [Prod.mk.injEq] at ha2
    obtain ⟨rfl, rfl, rfl⟩ := ha2
    rw [hw1, Option.some.injEq] at hw2; subst hw2
    have hba₁ : o₁.BufferCellAt ms.params ms.binding L [c1] p_c wv :=
      Or.inr ⟨b1, t1, n1, ha1, hw1, c1, rfl, hc10, hc1n, hp1⟩
    have hba₂ : o₁.BufferCellAt ms.params ms.binding L [c2] q_c wv :=
      Or.inr ⟨b1, t1, n1, ha1, hw1, c2, rfl, hc20, hc2n, hp2⟩
    have hc_eq : c1 = c2 := by
      by_contra hnc
      have hdisj := (houtBuf layout hl w₁.elem.view o₁ ho₁).2 [c1] [c2] p_c q_c wv hba₁ hba₂ (by simp [hnc])
      omega
    subst hc_eq
    have hp_eq : p_c = q_c := hp1.trans hp2.symm
    subst hp_eq
    have hk_eq : k₁ = k₂ :=
      aligned_run_idx_eq_ld hk₁ (hsp_eq ▸ hk₂) hmul₁ haln₁ (hsp_eq ▸ hbytes_eq ▸ haln₂)
    subst hk_eq
    have ha_eq : a₂ = a₁ := hstart₂.trans hstart₁.symm
    refine ⟨congrArg Int.toNat ha_eq, hbytes_eq.symm, Or.inr ⟨?_, ?_⟩⟩
    · intro lay hlay o ho idx hidx k hk
      rw [hl, Option.some.injEq] at hlay; subst hlay
      rw [ho₁, Option.some.injEq] at ho; subst ho
      rw [hidx₁, Option.some.injEq] at hidx; subst hidx
      exact (hrun₁ k hk).1
    · intro lay hlay o ho idx hidx k hk
      rw [hl, Option.some.injEq] at hlay; subst hlay
      rw [← hview, ho₁, Option.some.injEq] at ho; subst ho
      rw [hidx₂, Option.some.injEq] at hidx; subst hidx
      exact (hrun₂ k hk).1

end LoopDrfCore
end PtxSem.Symbolic.Reconstruct.DlfDrf
