import Reconstruct.Numerics.GemmReplay

/-!
# ProofCore-Only Blackwell SM100 (`tcgen05.mma` & `f32x2`) Numerics Replay

Extends `Reconstruct.Numerics.GemmReplay` with sound, zero-TCB replay rules for:
1. Sound non-negative integer interval bounds (`intBoundB` / `checkRaddTripBound`) for symbolic
   Blackwell `radd` trip counts such as `sm100_bmn_bnk_mn`'s `max(min(..., 8), 1)`.
2. Blackwell `tcgen05.mma` TMEM loop reductions (`.app3 (.reduce .radd k) lo hi body`), where each
   iteration executes a `mmaSum` chain of `.reduce .msum` dot products accumulated sequentially via
   `unspecified.mma` (`hwTmemStep`), checked in O(log(N_max · j)) via `checkMmaAccFoldDyMag`.
3. Packed `f32x2` lane replay (`pack .b64`, `ffma .f32x2`, 1-step `carried` unfold, and
   `lo/hi .b64` extraction) for Blackwell dual-FP32 norm accumulators (`sm100_tf32_hc_prenorm`).
-/

namespace PtxSem.Symbolic.Reconstruct.Numerics.Gemm

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound
open PtxSem.Symbolic.Reconstruct.Numerics

section

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Bound-Variable Environment Helpers & Multi-Level Non-Bound Calls -/

/-- Bind a reduction variable `.bound k` to integer `z`. -/
def bindBound (env : Var → Option (Val 𝕜)) (k : Nat) (z : ℤ) : Var → Option (Val 𝕜) :=
  fun v => if v == .bound k then some (.int z) else env v

/-- Agreement with `env0` on all global, non-`.bound` variables (preserved across arbitrary
nested `bindBound` binders such as `radd` + `msum`). -/
def EnvGlobalAgreeNonBound (env0 env : Var → Option (Val 𝕜)) : Prop :=
  ∀ v, isLocalVar v = false → (∀ k, v ≠ .bound k) → env v = env0 v

theorem EnvGlobalAgree.toNonBound {env0 env : Var → Option (Val 𝕜)}
    (hag : EnvGlobalAgree env0 env) : EnvGlobalAgreeNonBound env0 env :=
  fun v hv _ => hag v hv

theorem EnvGlobalAgreeNonBound.setBound {env0 env : Var → Option (Val 𝕜)}
    (hag : EnvGlobalAgreeNonBound env0 env) (k : Nat) (z : ℤ) :
    EnvGlobalAgreeNonBound env0 (bindBound env k z) := by
  intro v hv hnb
  have hne : (v == .bound k) = false := beq_false_of_ne (hnb k)
  simp only [bindBound, hne, Bool.false_eq_true, ↓reduceIte]
  exact hag v hv hnb

theorem EnvShiftAgree.setBound' {envS envHw : Var → Option (Val 𝕜)}
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (z : ℤ) :
    EnvShiftAgree (bindBound envS k z) (bindBound envHw k z) :=
  EnvShiftAgree.setBound hsh k z

/-- Hoisted `wgElemOf` call under arbitrary nested `bindBound` environments. -/
theorem rule_shift_wgCall_nb {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgreeNonBound envS0 envS) (hagH : EnvGlobalAgreeNonBound envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs) {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    {tArg kArg nArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hnNoR : nArg.noRounding = true) (hnNe : noExactCallVars nArg = true)
    (hbody : ∀ tv kv nv : ℤ,
      ShiftDyHolds S.shiftSites e unspecified (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 F d.body ∧
      ShiftMagHolds S.shiftSites m unspecified (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) ∧
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) := by
  have h0 := hbody 0 0 0
  have hEval : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0 (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) = some vE →
      ∃ tv kv nv : ℤ,
        shiftVal S.shiftSites unspecified (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 d.body = some vE ∧
        (SymTerm.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg).hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAtElem envHw0 d.depth tv kv nv) M0 := by
    intro vE hvE
    have hrm : readsMath (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) = false := by
      simp [readsMath, readsMath_of_noRounding htNoR, readsMath_of_noRounding hkNoR, readsMath_of_noRounding hnNoR]
    have hre := readExpShift_of_readsMath_false (sites := S.shiftSites) hrm rfl
    simp only [shiftVal, hre, readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
    have hnEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hnNoR hnNe
    rw [show shiftEvalVal S.shiftSites unspecified envS envHw M0 (readExpShift S.shiftSites tArg) = tArg.evalVal envHw M0 from htEq,
        show shiftEvalVal S.shiftSites unspecified envS envHw M0 (readExpShift S.shiftSites kArg) = kArg.evalVal envHw M0 from hkEq,
        show shiftEvalVal S.shiftSites unspecified envS envHw M0 (readExpShift S.shiftSites nArg) = nArg.evalVal envHw M0 from hnEq] at hvE
    cases ht : tArg.evalVal envHw M0 with
    | none => simp [ht] at hvE
    | some vt =>
      cases vt with
      | int tv =>
        cases hk : kArg.evalVal envHw M0 with
        | none => simp [ht, hk] at hvE
        | some vk =>
          cases vk with
          | int kv =>
            cases hn : nArg.evalVal envHw M0 with
            | none => simp [ht, hk, hn] at hvE
            | some vn =>
              cases vn with
              | int nv =>
                simp only [ht, hk, hn, Option.bind_some] at hvE
                rw [hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl (fun _ h => by cases h)] at hvE
                have hrunS := hshRuns.2.2.1 d hd tv kv nv
                have hrunH := (hruns.2.2.2.1 d hd tv kv nv).2
                refine ⟨tv, kv, nv, by rw [← hrunS]; exact hvE, ?_⟩
                simp only [SymTerm.hwVal, hwVal_eq_evalVal unspecified envHw M0 tArg htNoR,
                  hwVal_eq_evalVal unspecified envHw M0 kArg hkNoR,
                  hwVal_eq_evalVal unspecified envHw M0 nArg hnNoR, ht, hk, hn,
                  Option.bind_eq_bind, Option.bind_some]
                rw [hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl (fun _ h => by cases h)]
                exact hrunH
              | _ => simp [ht, hk, hn] at hvE
          | _ => simp [ht, hk] at hvE
      | _ => simp [ht] at hvE
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, nv, hvB, hHwEq⟩ := hEval vE hvE
    obtain ⟨x, xH, vH, hvH, rest⟩ := (hbody tv kv nv).1.2.2 vE hvB
    exact ⟨x, xH, vH, by rw [hHwEq]; exact hvH, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, nv, hvB, hHwEq⟩ := hEval vE hvE
    obtain ⟨x, xH, M, vH, hvH, rest⟩ := (hbody tv kv nv).2.2.2.2 vE hvB
    exact ⟨x, xH, M, vH, by rw [hHwEq]; exact hvH, rest⟩

/-- Hoisted `readOf` call under arbitrary nested `bindBound` environments. -/
theorem rule_shift_readCall_nb {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgreeNonBound envS0 envS) (hagH : EnvGlobalAgreeNonBound envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs) {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    {tArg kArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hbody : ∀ tv kv : ℤ,
      ShiftDyHolds S.shiftSites e unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 F d.body ∧
      ShiftMagHolds S.shiftSites m unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F (.app2 (.readOf d.group d.site d.part) tArg kArg) ∧
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  have h0 := hbody 0 0
  have hEval : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0 (.app2 (.readOf d.group d.site d.part) tArg kArg) = some vE →
      ∃ tv kv : ℤ,
        shiftVal S.shiftSites unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 d.body = some vE ∧
        (SymTerm.app2 (.readOf d.group d.site d.part) tArg kArg).hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAt envHw0 d.depth tv kv) M0 := by
    intro vE hvE
    obtain ⟨vt, vk, hvt, hvk, hfn⟩ := shiftVal_app2_some (sites := S.shiftSites) rfl hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
    rw [htEq] at hvt; rw [hkEq] at hvk
    cases vt with
    | int tv =>
      cases vk with
      | int kv =>
        have hfnS : envS (.readAt d.group d.site d.part tv kv) = some vE := by simpa [Fn2.evalVal] using hfn
        rw [hagS (.readAt d.group d.site d.part tv kv) rfl (fun _ h => by cases h)] at hfnS
        have hrunS := hshRuns.1 d hd tv kv
        have hrunH := (hruns.1 d hd tv kv).2
        refine ⟨tv, kv, by rw [← hrunS]; exact hfnS, ?_⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal unspecified envHw M0 tArg htNoR,
          hwVal_eq_evalVal unspecified envHw M0 kArg hkNoR, hvt, hvk,
          Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond]
        rw [hagH (.readHwAt d.group d.site d.part tv kv) rfl (fun _ h => by cases h), hrunH]
        cases SymTerm.hwVal unspecified (envAt envHw0 d.depth tv kv) M0 d.body <;> rfl
      | _ => simp [Fn2.evalVal] at hfn
    | _ => simp [Fn2.evalVal] at hfn
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, hvB, hHwEq⟩ := hEval vE hvE
    obtain ⟨x, xH, vH, hvH, rest⟩ := (hbody tv kv).1.2.2 vE hvB
    exact ⟨x, xH, vH, by rw [hHwEq]; exact hvH, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, hvB, hHwEq⟩ := hEval vE hvE
    obtain ⟨x, xH, M, vH, hvH, rest⟩ := (hbody tv kv).2.2.2.2 vE hvB
    exact ⟨x, xH, M, vH, by rw [hHwEq]; exact hvH, rest⟩

/-! ## 2. Sound `radd` Trip-Count Bound Helpers -/

/-- Constant `radd` bounds `[l0, h0)` with `(h0 - l0).toNat ≤ N_max`. -/
theorem raddTripBound_const {envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {l0 h0 : ℤ} {N_max : Nat} (hle : (h0 - l0).toNat ≤ N_max) :
    ∀ l h : ℤ, (SymTerm.const l0).evalVal envHw M0 = some (.int l) →
      (SymTerm.const h0).evalVal envHw M0 = some (.int h) → (h - l).toNat ≤ N_max := by
  intro l h hl hh
  simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hl hh
  subst hl; subst hh; exact hle

/-- Symbolic 64-bit `radd` upper bound `hi` with `lo = 0`, bounded via `evalIntIv_nonneg64_sound`. -/
theorem raddTripBound_iv64 {S : KernelNumericsSummary} {envHw0 envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw)
    {hi : SymTerm} {N_max : Nat}
    (hpure : isPureIntW S .w64 hi = true)
    (hchk : decide (0 ≤ (evalIntIv S .w64 true hi).1 ∧ (evalIntIv S .w64 true hi).2 ≤ (N_max : ℤ) ∧
      (N_max : ℤ) < 2 ^ 63) = true) :
    ∀ l h : ℤ, (SymTerm.const 0).evalVal envHw M0 = some (.int l) →
      hi.evalVal envHw M0 = some (.int h) → (h - l).toNat ≤ N_max := by
  intro l h hl hh
  simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hl
  subst hl
  simp only [decide_eq_true_eq] at hchk
  have h0n := evalIntIv_nonneg64_sound hparams hint hagH hpure
    (by simp only [decide_eq_true_eq]; exact ⟨hchk.1, hchk.2.1, le_refl 0, hchk.2.2⟩) hh
  omega

/-! ## 3. Blackwell `tcgen05.mma` TMEM Reduction (`RedOp.radd`) Replay -/

/-- Element type of a Blackwell `tcgen05.mma` dot-product multiplicand, matching
`SymTerm.hwProducts.widened` in `FloatSemantics.lean`. -/
def widenedTmemElem? : SymTerm → Option FTy
  | .app1 (.cvtData none m (.flt .f32) (.flt ty) _ _) _ =>
    if m = {} ∧ (ty = .bf16 ∨ ty = .f16) then some ty else none
  | .app3 (.wgElemOf ..) _ _ _ => some .f32
  | .app2 (.fbin .mul m .f32) (.app1 (.decodeFloat fmt) _) (.app1 (.fun1 .ex2 m' .f32) _) =>
    if m = {} ∧ m' = {} ∧ (fmt = .e4m3fn ∨ fmt = .e5m2) then some .bf16 else none
  | _ => none

theorem hwProducts_widened_of_widenedTmemElem {x : SymTerm} {ty : FTy}
    (h : widenedTmemElem? x = some ty) :
    SymTerm.hwProducts.widened x = some ty := by
  cases x with
  | app1 f a =>
    cases f with
    | cvtData irnd m dt st dw sw =>
      cases irnd <;> cases dt <;> cases st <;> simp [widenedTmemElem?] at h
      rename_i tf sf
      cases tf <;> simp [widenedTmemElem?] at h
      obtain ⟨⟨rfl, hty⟩, rfl⟩ := h
      simp [SymTerm.hwProducts.widened]
    | _ => simp [widenedTmemElem?] at h
  | app3 f a b c =>
    cases f with
    | wgElemOf g s w =>
      simp [widenedTmemElem?] at h; subst h; rfl
    | _ => simp [widenedTmemElem?] at h
  | app2 f a b =>
    cases f with
    | fbin op m ft =>
      cases op <;> cases ft <;> try (simp [widenedTmemElem?] at h; done)
      cases a with
      | app1 fa _ =>
        cases fa with
        | decodeFloat fmt =>
          cases b with
          | app1 fb _ =>
            cases fb with
            | fun1 fop m' ft' =>
              cases fop <;> cases ft' <;> try (simp [widenedTmemElem?] at h; done)
              by_cases hfmt : (m = {} ∧ m' = {} ∧ (fmt = .e4m3fn ∨ fmt = .e5m2))
              · simp [widenedTmemElem?, hfmt] at h
                obtain ⟨rfl, rfl, hf⟩ := hfmt
                subst h
                simp [SymTerm.hwProducts.widened, hf]
              · simp [widenedTmemElem?, hfmt] at h
            | _ => simp [widenedTmemElem?] at h
          | _ => simp [widenedTmemElem?] at h
        | _ => simp [widenedTmemElem?] at h
      | _ => simp [widenedTmemElem?] at h
    | _ => simp [widenedTmemElem?] at h
  | _ => simp [widenedTmemElem?] at h

private theorem list_bind_pure_cast (l : List ℕ) :
    (do let a ← l; pure (a : ℤ)) = l.map (Nat.cast : ℕ → ℤ) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    change ([(a : ℤ)] ++ (do let x ← tl; pure (x : ℤ))) = (a : ℤ) :: tl.map (Nat.cast : ℕ → ℤ)
    rw [ih]; rfl

private theorem list_mapM_map {α β γ : Type*} (f : α → β) (g : β → Option γ) (l : List α) :
    (l.map f).mapM g = l.mapM (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.mapM_cons, ih]

private theorem list_foldlM_map {α β γ : Type*} (f : α → β) (g : γ → β → Option γ) (init : γ) (l : List α) :
    (l.map f).foldlM g init = l.foldlM (fun acc a => g acc (f a)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.foldlM_cons, Option.bind_eq_bind]
    cases g init (f a) <;> simp [ih]

private theorem readsMath_mul_of_widened {x y : SymTerm} {ty : FTy}
    (hxW : widenedTmemElem? x = some ty) (hyW : widenedTmemElem? y = some ty) :
    readsMath (.app2 (.fbin .mul {} .f32) x y) = false := by
  cases x with
  | app1 f _ =>
    cases f <;> simp [widenedTmemElem?] at hxW
    cases y <;> simp [widenedTmemElem?] at hyW
    all_goals rfl
  | app2 f _ _ =>
    cases f <;> simp [widenedTmemElem?] at hxW
    cases y <;> simp [widenedTmemElem?] at hyW
    all_goals rfl
  | app3 f _ _ _ =>
    cases f <;> simp [widenedTmemElem?] at hxW
    cases y <;> simp [widenedTmemElem?] at hyW
    all_goals rfl
  | _ => simp [widenedTmemElem?] at hxW

/-- Split a Blackwell `tcgen05.mma` per-iteration dot-product chain (`mmaSum` of `reduce .msum`). -/
def tmemDotList : SymTerm → Option (List SymTerm)
  | .app2 .mmaSum a b => do
    let la ← tmemDotList a
    let lb ← tmemDotList b
    pure (la ++ lb)
  | d@(.app3 (.reduce .msum _) (.const _) (.const _) _) => some [d]
  | _ => none

private theorem msumOf_fadd_list {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ∀ {vs : List (Option (Val 𝕜))} {vD : Val 𝕜},
      msumOf (fun a b => Fn2.mmaSum.evalVal env M0 a b) vs = some vD →
      (∀ o ∈ vs, ∀ vj, o = some vj → ∃ r : 𝕜, FP.ofVal .fp32 vj = some (r : ExtReal 𝕜)) →
      ∃ rs : List 𝕜, ∃ _ : rs.length = vs.length,
        FP.ofVal .fp32 vD = some ((rs.sum : 𝕜) : ExtReal 𝕜) ∧
        ∀ j (hj : j < vs.length), ∃ vj : Val 𝕜, vs[j]'hj = some vj ∧
          FP.ofVal .fp32 vj = some ((rs[j]'(by omega) : 𝕜) : ExtReal 𝕜) := by
  intro vs
  cases vs with
  | nil => intro vD h _; simp [msumOf] at h
  | cons v0 rest =>
    intro vD h hfin
    simp only [msumOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u0, hu0, hfold⟩ := h
    subst hu0
    obtain ⟨r0, hr0⟩ := hfin (some u0) (List.mem_cons_self ..) u0 rfl
    have hgen : ∀ (l : List (Option (Val 𝕜))) (acc vOut : Val 𝕜) (rAcc : 𝕜),
        FP.ofVal .fp32 acc = some (rAcc : ExtReal 𝕜) →
        (∀ o ∈ l, ∀ vj, o = some vj → ∃ r : 𝕜, FP.ofVal .fp32 vj = some (r : ExtReal 𝕜)) →
        l.foldlM (fun a o => o.bind (Fn2.mmaSum.evalVal env M0 a)) acc = some vOut →
        ∃ rs : List 𝕜, ∃ _ : rs.length = l.length,
          FP.ofVal .fp32 vOut = some (((rAcc + rs.sum) : 𝕜) : ExtReal 𝕜) ∧
          ∀ j (hj : j < l.length), ∃ vj : Val 𝕜, l[j]'hj = some vj ∧
            FP.ofVal .fp32 vj = some ((rs[j]'(by omega) : 𝕜) : ExtReal 𝕜) := by
      intro l
      induction l with
      | nil =>
        intro acc vOut rAcc hacc _ hf
        simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hf
        subst hf
        exact ⟨[], rfl, by simpa using hacc, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      | cons o tl ih =>
        intro acc vOut rAcc hacc hfinL hf
        simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
        obtain ⟨v1, hv1, hrest⟩ := hf
        cases o with
        | none => simp at hv1
        | some vo =>
          obtain ⟨_, hvo, hv1⟩ := hv1
          cases hvo
          obtain ⟨rb, hrb⟩ := hfinL (some vo) (List.mem_cons_self ..) vo rfl
          rw [evalVal_mmaSum_eq_fadd, evalVal_fbin_exact env M0 .add {} rfl .f32 acc vo,
              exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hacc,
              elem_of_ofVal (ty := .f32) rfl hrb, Option.bind_some, Option.bind_some] at hv1
          simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hv1
          subst hv1
          obtain ⟨rs, hlen, hvOut, hitem⟩ :=
            ih _ vOut (rAcc + rb) (show FP.ofVal .fp32 (.num .fp32 (rAcc + rb)) = some ((rAcc + rb : 𝕜) : ExtReal 𝕜) by rfl)
              (fun o' ho' => hfinL o' (List.mem_cons_of_mem _ ho')) hrest
          refine ⟨rb :: rs, by simp [hlen], ?_, fun j hj => ?_⟩
          · rw [hvOut, List.sum_cons]; congr 1; congr 1; congr 1; ring
          · cases j with
            | zero => exact ⟨vo, rfl, hrb⟩
            | succ j' => exact hitem j' (by simp only [List.length_cons] at hj; omega)
    obtain ⟨rs, hlen, hvOut, hitem⟩ :=
      hgen rest u0 vD r0 hr0 (fun o' ho' => hfin o' (List.mem_cons_of_mem _ ho')) hfold
    refine ⟨r0 :: rs, by simp [hlen], by simpa [List.sum_cons] using hvOut, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨u0, rfl, hr0⟩
    | succ j' => exact hitem j' (by simpa using hj)

/-- Direct `UniformDotDyMagHolds` for a `.reduce .msum kDot (.const loD) (.const hiD) (mul x y)`
dot product under `bindBound`, requiring no syntactic substitution (`isSubstSafe`). -/
theorem uniformDot_of_reduceMsum {sites : List Nat} {ty : FTy} {kDot : Nat} {loD hiD : ℤ}
    {x y : SymTerm} {eA eB : DyEst} {mA mB : MagDyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hn : 0 < (hiD - loD).toNat)
    (hty : ty = .bf16 ∨ ty = .f16 ∨ ty = .f32)
    (hxW : widenedTmemElem? x = some ty) (hyW : widenedTmemElem? y = some ty)
    (hx : ∀ i : ℕ, i < (hiD - loD).toNat →
      ShiftDyHolds sites eA unspecified (bindBound envS kDot (loD + i)) (bindBound envHw kDot (loD + i)) M0 .fp32 x ∧
      ShiftMagHolds sites mA unspecified (bindBound envS kDot (loD + i)) (bindBound envHw kDot (loD + i)) M0 .fp32 x)
    (hy : ∀ i : ℕ, i < (hiD - loD).toNat →
      ShiftDyHolds sites eB unspecified (bindBound envS kDot (loD + i)) (bindBound envHw kDot (loD + i)) M0 .fp32 y ∧
      ShiftMagHolds sites mB unspecified (bindBound envS kDot (loD + i)) (bindBound envHw kDot (loD + i)) M0 .fp32 y) :
    UniformDotDyMagHolds sites ty (hiD - loD).toNat eA eB mA mB unspecified envS envHw M0
      (.app3 (.reduce .msum kDot) (.const loD) (.const hiD) (.app2 (.fbin .mul {} .f32) x y)) := by
  have hx0 := hx 0 hn
  have hy0 := hy 0 hn
  refine ⟨hty, hx0.1.1, hx0.1.2.1, hy0.1.1, hy0.1.2.1,
    hx0.2.1, hx0.2.2.1, hx0.2.2.2.1, hy0.2.1, hy0.2.2.1, hy0.2.2.2.1, fun vD hvD => ?_⟩
  set n := (hiD - loD).toNat
  have hrmBody : readsMath (.app2 (.fbin .mul {} .f32) x y) = false :=
    readsMath_mul_of_widened hxW hyW
  have hrmRoot : readsMath (.app3 (.reduce .msum kDot) (.const loD) (.const hiD)
      (.app2 (.fbin .mul {} .f32) x y)) = false := rfl
  have hreRoot : readExpShift sites (.app3 (.reduce .msum kDot) (.const loD) (.const hiD)
      (.app2 (.fbin .mul {} .f32) x y)) =
      .app3 (.reduce .msum kDot) (.const loD) (.const hiD)
        (.app2 (.fbin .mul {} .f32) (readExpShift sites x) (readExpShift sites y)) := by
    rw [readExpShift_of_readsMath_false (sites := sites) hrmRoot rfl]
    simp only [readExpShiftChildren, readExpShift_of_readsMath_false (sites := sites) hrmBody rfl]
    rfl
  simp only [shiftVal, hreRoot] at hvD
  unfold shiftEvalVal at hvD
  simp only [shiftEvalVal, Option.bind_eq_bind, Option.bind_some] at hvD
  rw [show (hiD - loD).toNat = n from rfl, list_bind_pure_cast, List.map_map] at hvD
  set vs : List (Option (Val 𝕜)) := (List.range n).map fun (i : ℕ) =>
    shiftEvalVal sites unspecified (bindBound envS kDot (loD + (i : ℤ))) (bindBound envHw kDot (loD + (i : ℤ))) M0
      (.app2 (.fbin .mul {} .f32) (readExpShift sites x) (readExpShift sites y))
  have hvD' : msumOf (fun a b => Fn2.mmaSum.evalVal envS M0 a b) vs = some vD := hvD
  have hterm : ∀ i (hi : i < n) (vj : Val 𝕜),
      shiftEvalVal sites unspecified (bindBound envS kDot (loD + (i : ℤ))) (bindBound envHw kDot (loD + (i : ℤ))) M0
        (.app2 (.fbin .mul {} .f32) (readExpShift sites x) (readExpShift sites y)) = some vj →
      ∃ (ax ahx mx by_ bhy my : 𝕜) (vah vbh : Val 𝕜),
        x.hwVal unspecified (bindBound envHw kDot (loD + (i : ℤ))) M0 = some vah ∧
        FP.ofVal .fp32 vah = some (ahx : ExtReal 𝕜) ∧
        y.hwVal unspecified (bindBound envHw kDot (loD + (i : ℤ))) M0 = some vbh ∧
        FP.ofVal .fp32 vbh = some (bhy : ExtReal 𝕜) ∧
        FP.ofVal .fp32 vj = some ((ax * by_ : 𝕜) : ExtReal 𝕜) ∧
        eA.lo.toField ≤ ax ∧ ax ≤ eA.hi.toField ∧ |ahx - ax| ≤ eA.rel.toField * |ax| + eA.abs.toField ∧
        |ax| ≤ mx ∧ mx ≤ mA.magHi.toField ∧ |ahx - ax| ≤ mA.mag.toField * mx + mA.abs.toField ∧
        eB.lo.toField ≤ by_ ∧ by_ ≤ eB.hi.toField ∧ |bhy - by_| ≤ eB.rel.toField * |by_| + eB.abs.toField ∧
        |by_| ≤ my ∧ my ≤ mB.magHi.toField ∧ |bhy - by_| ≤ mB.mag.toField * my + mB.abs.toField := by
    intro i hi vj hvj
    simp only [shiftEvalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvj
    obtain ⟨vx, hvx, vy, hvy, hmul⟩ := hvj
    have hvxS : shiftVal sites unspecified (bindBound envS kDot (loD + (i : ℤ))) (bindBound envHw kDot (loD + (i : ℤ))) M0 x = some vx := hvx
    have hvyS : shiftVal sites unspecified (bindBound envS kDot (loD + (i : ℤ))) (bindBound envHw kDot (loD + (i : ℤ))) M0 y = some vy := hvy
    obtain ⟨ax, ahx, vah, hvah, hofAx, hofAhx, hloA, hhiA, herrA⟩ := (hx i hi).1.2.2 vx hvxS
    obtain ⟨ax', ahx', mx, vah', hvah', hofAx', hofAhx', haxMx, hmxHi, herrMx⟩ := (hx i hi).2.2.2.2 vx hvxS
    have h1 := Option.some.inj (hvah.symm.trans hvah'); subst h1
    have h2 : ax = ax' := by
      have := Option.some.inj (hofAx.symm.trans hofAx'); exact ExtReal.coe_injective this
    have h3 : ahx = ahx' := by
      have := Option.some.inj (hofAhx.symm.trans hofAhx'); exact ExtReal.coe_injective this
    subst h2; subst h3
    obtain ⟨by_, bhy, vbh, hvbh, hofBy, hofBhy, hloB, hhiB, herrB⟩ := (hy i hi).1.2.2 vy hvyS
    obtain ⟨by_', bhy', my, vbh', hvbh', hofBy', hofBhy', hbyMy, hmyHi, herrMy⟩ := (hy i hi).2.2.2.2 vy hvyS
    have h4 := Option.some.inj (hvbh.symm.trans hvbh'); subst h4
    have h5 : by_ = by_' := by
      have := Option.some.inj (hofBy.symm.trans hofBy'); exact ExtReal.coe_injective this
    have h6 : bhy = bhy' := by
      have := Option.some.inj (hofBhy.symm.trans hofBhy'); exact ExtReal.coe_injective this
    subst h5; subst h6
    rw [evalVal_fbin_exact _ M0 .mul {} rfl .f32 vx vy, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofAx, elem_of_ofVal (ty := .f32) rfl hofBy,
        Option.bind_some, Option.bind_some] at hmul
    simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hmul
    subst hmul
    exact ⟨ax, ahx, mx, by_, bhy, my, vah, vbh, hvah, hofAhx, hvbh, hofBhy, by simp [FP.ofVal, FTy.fmt],
      hloA, hhiA, herrA, haxMx, hmxHi, herrMx, hloB, hhiB, herrB, hbyMy, hmyHi, herrMy⟩
  have hfinVs : ∀ o ∈ vs, ∀ vj, o = some vj → ∃ r : 𝕜, FP.ofVal .fp32 vj = some (r : ExtReal 𝕜) := by
    intro o ho vj hvj
    simp only [vs, List.mem_map, List.mem_range] at ho
    obtain ⟨i, hi, rfl⟩ := ho
    obtain ⟨ax, _, _, by_, _, _, _, _, _, _, _, _, hof, _⟩ := hterm i hi vj hvj
    exact ⟨ax * by_, hof⟩
  obtain ⟨rs, hlenRs, hofD, hitem⟩ := msumOf_fadd_list (vs := vs) hvD' hfinVs
  have hvsLen : vs.length = n := by simp [vs]
  have hchoice : ∀ i : Fin n, ∃ (ax ahx mx by_ bhy my : 𝕜),
      (SymTerm.app2 (.fbin .mul {} .f32) x y).hwProducts unspecified (bindBound envHw kDot (loD + (i.1 : ℤ))) M0 =
        some (ty, [(ahx, bhy)]) ∧
      rs[i.1]'(by omega) = ax * by_ ∧
      eA.lo.toField ≤ ax ∧ ax ≤ eA.hi.toField ∧ |ahx - ax| ≤ eA.rel.toField * |ax| + eA.abs.toField ∧
      |ax| ≤ mx ∧ mx ≤ mA.magHi.toField ∧ |ahx - ax| ≤ mA.mag.toField * mx + mA.abs.toField ∧
      eB.lo.toField ≤ by_ ∧ by_ ≤ eB.hi.toField ∧ |bhy - by_| ≤ eB.rel.toField * |by_| + eB.abs.toField ∧
      |by_| ≤ my ∧ my ≤ mB.magHi.toField ∧ |bhy - by_| ≤ mB.mag.toField * my + mB.abs.toField := by
    intro ⟨i, hi⟩
    obtain ⟨vj, hvjEq, hofVj⟩ := hitem i (by omega)
    simp only [vs, List.getElem_map, List.getElem_range] at hvjEq
    obtain ⟨ax, ahx, mx, by_, bhy, my, vah, vbh, hvah, hofAhx, hvbh, hofBhy, hofMul, hrest⟩ :=
      hterm i hi vj hvjEq
    have hrsEq : rs[i]'(by omega) = ax * by_ := by
      have := Option.some.inj (hofVj.symm.trans hofMul)
      exact ExtReal.coe_injective this
    have hprod : (SymTerm.app2 (.fbin .mul {} .f32) x y).hwProducts unspecified
        (bindBound envHw kDot (loD + (i : ℤ))) M0 = some (ty, [(ahx, bhy)]) := by
      simp only [SymTerm.hwProducts, hwProducts_widened_of_widenedTmemElem hxW,
        hwProducts_widened_of_widenedTmemElem hyW, hvah, hofAhx, hvbh, hofBhy,
        ExtReal.toReal?_coe, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        bne_self_eq_false, ↓reduceIte, ne_eq, not_true_eq_false]
    exact ⟨ax, ahx, mx, by_, bhy, my, hprod, hrsEq, hrest⟩
  choose ax ahx mx by_ bhy my hprod hrsEq hrest using hchoice
  let psEx : List (𝕜 × 𝕜) := List.ofFn fun i : Fin n => (ax i, by_ i)
  let psHw : List (𝕜 × 𝕜) := List.ofFn fun i : Fin n => (ahx i, bhy i)
  let ms : List (𝕜 × 𝕜) := List.ofFn fun i : Fin n => (mx i, my i)
  have hMapParts :
      (List.range n).mapM (fun (i : ℕ) => (SymTerm.app2 (.fbin .mul {} .f32) x y).hwProducts unspecified
        (bindBound envHw kDot (loD + (i : ℤ))) M0) =
      some (List.ofFn fun i : Fin n => (ty, [(ahx i, bhy i)])) := by
    have haux : ∀ (m : ℕ) (hm : m ≤ n),
        (List.range m).mapM (fun (i : ℕ) => (SymTerm.app2 (.fbin .mul {} .f32) x y).hwProducts unspecified
          (bindBound envHw kDot (loD + (i : ℤ))) M0) =
        some ((List.ofFn fun i : Fin n => (ty, [(ahx i, bhy i)])).take m) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.mapM_append, ih (by omega)]
        simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, hprod ⟨m, by omega⟩]
        congr 1
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
    simpa [List.take_of_length_le] using haux n le_rfl
  have hHwProds :
      (SymTerm.app3 (.reduce .msum kDot) (.const loD) (.const hiD)
        (.app2 (.fbin .mul {} .f32) x y)).hwProducts unspecified envHw M0 = some (ty, psHw) := by
    unfold SymTerm.hwProducts
    simp only [Option.bind_eq_bind]
    rw [show (hiD - loD).toNat = n from rfl, list_bind_pure_cast, list_mapM_map]
    change ((List.range n).mapM (fun (i : ℕ) => (SymTerm.app2 (.fbin .mul {} .f32) x y).hwProducts unspecified
      (bindBound envHw kDot (loD + (i : ℤ))) M0)).bind _ = _
    rw [hMapParts, Option.bind_some]
    cases hnEq : List.ofFn (fun i : Fin n => (ty, [(ahx i, bhy i)])) with
    | nil =>
      have := congrArg List.length hnEq; simp at this; omega
    | cons hd tl =>
      have hhd : hd.1 = ty := by
        have h0 : (List.ofFn (fun i : Fin n => (ty, [(ahx i, bhy i)])))[0]'(by simp; omega) = hd := by
          simp [hnEq]
        rw [← h0]; simp
      have hany : (hd :: tl).any (fun x => decide (x.1 ≠ hd.1)) = false := by
        rw [← hnEq, List.any_eq_false]
        intro p hp
        simp only [List.mem_ofFn] at hp
        obtain ⟨i, rfl⟩ := hp
        simp [hhd]
      simp only [List.head?_cons, Option.bind_some, hany, Bool.false_eq_true, ↓reduceIte,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq]
      refine ⟨hhd, ?_⟩
      rw [← hnEq]
      have hflat : (List.ofFn fun i : Fin n => (ty, [(ahx i, bhy i)])).flatMap (·.2) = psHw := by
        have : ∀ (l : List (𝕜 × 𝕜)), (l.map fun p => (ty, [p])).flatMap (·.2) = l := by
          intro l; induction l with | nil => rfl | cons a as ihl => simp [ihl]
        have heq : (List.ofFn fun i : Fin n => (ty, [(ahx i, bhy i)])) = psHw.map fun p => (ty, [p]) := by
          apply List.ext_getElem <;> simp [psHw]
        rw [heq, this]
      exact hflat
  have hSumEq : rs = psEx.map fun p => p.1 * p.2 := by
    apply List.ext_getElem (by simp [psEx]; omega)
    intro j hj1 hj2
    simp only [psEx, List.getElem_map, List.getElem_ofFn]
    exact hrsEq ⟨j, by omega⟩
  rw [hSumEq] at hofD
  refine ⟨psEx, psHw, ms, by simp [psEx], by simp [psHw], by simp [ms], hHwProds, hofD, fun j hj => ?_⟩
  simpa [psEx, psHw, ms] using hrest ⟨j, hj⟩

set_option maxHeartbeats 800000 in
/-- Single FDA(25) `unspecified.mma` step on raw `acc : 𝕜` (no intermediate `FP.fit .f32`),
producing the exact same recurrence as `mmaAcc_mag_step` with an extra `2^(-149)` slack reserved
for the final `FP.fit .f32` at the end of `.reduce .radd`. -/
theorem tmemSingleStep_mag {sites : List Nat} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} {n : Nat} {eA eB : DyEst} {mA mB : MagDyEst} {d : SymTerm}
    {kDot : Nat} {loD hiD : ℤ} {bodyD : SymTerm}
    (hdEq : d = .app3 (.reduce .msum kDot) (.const loD) (.const hiD) bodyD)
    (hd : UniformDotDyMagHolds sites ty n eA eB mA mB unspecified envS envHw M0 d)
    {cEx cHw Mc cMag cAbs cHi : 𝕜}
    (hcMag0 : 0 ≤ cMag) (hcAbs0 : 0 ≤ cAbs)
    (hcM : |cEx| ≤ Mc) (hcHi : Mc ≤ cHi)
    (hcErr : |cHw - cEx| ≤ cMag * Mc + cAbs)
    {vd : Val 𝕜} (hvd : shiftVal sites unspecified envS envHw M0 d = some vd) :
    ∃ (dEx : 𝕜) (accHw' Mnext : 𝕜),
      d.hwTmemStep unspecified envHw M0 cHw = some accHw' ∧
      FP.ofVal .fp32 vd = some (dEx : ExtReal 𝕜) ∧
      |cEx + dEx| ≤ Mnext ∧
      Mnext ≤ cHi + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) ∧
      |accHw' - (cEx + dEx)| + (2 : 𝕜) ^ (-149 : ℤ) ≤
        ((1 + (mmaStepRelDy n).toField) *
          max cMag (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField +
          (mmaStepRelDy n).toField) * Mnext +
        ((1 + (mmaStepRelDy n).toField) *
          (cAbs + (n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) +
          (mmaStepAbsDy ty n eA eB).toField) := by
  obtain ⟨hty, heAR0, heAA0, heBR0, heBA0, hmAM0, hmAA0, hmAH0, hmBM0, hmBA0, hmBH0, hdots⟩ := hd
  obtain ⟨psEx, psHw, ms, hLE, hLH, hLM, hdHw, hdOfE, hpair⟩ := hdots vd hvd
  have hTmem : d.hwTmemStep unspecified envHw M0 cHw = some (unspecified.mma ty cHw psHw) := by
    subst hdEq
    unfold SymTerm.hwProducts at hdHw
    unfold SymTerm.hwTmemStep
    simp only [Option.bind_eq_bind] at hdHw ⊢
    rw [list_bind_pure_cast, list_mapM_map] at hdHw ⊢
    cases hmp : (List.range (hiD - loD).toNat).mapM
        (fun (i : ℕ) => bodyD.hwProducts unspecified (fun v => if v == .bound kDot then some (.int (loD + (i : ℤ))) else envHw v) M0) with
    | none => rw [hmp] at hdHw; simp at hdHw
    | some parts =>
      rw [hmp] at hdHw
      simp only [Option.bind_some] at hdHw ⊢
      cases hhd : parts.head? with
      | none => rw [hhd] at hdHw; simp at hdHw
      | some p0 =>
        rw [hhd] at hdHw
        simp only [Option.bind_some] at hdHw ⊢
        split_ifs at hdHw with hany
        · simp at hdHw
        · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hdHw
          obtain ⟨rfl, rfl⟩ := hdHw
          rw [if_neg hany]; rfl
  -- Reuse the exact FDA(25) algebra from `mmaAcc_mag_step` via `abs_fusedDotAdd_sub_le`
  set mAe := mmaEffMag ty mA
  set mBe := mmaEffMag ty mB
  set mProd : 𝕜 := (mmaProdMagDy mAe mBe).toField
  set aProd : 𝕜 := (mmaProdAbsDy mAe mBe).toField
  set hwSzA : 𝕜 := (eA.size.add ((eA.rel.mul eA.size).add eA.abs)).toField
  set hwSzB : 𝕜 := (eB.size.add ((eB.rel.mul eB.size).add eB.abs)).toField
  obtain ⟨hmAeM0, hmAeA0, hmAeH0⟩ := mmaEffMag_nonneg (𝕜 := 𝕜) (ty := ty) hmAM0 hmAA0 hmAH0
  obtain ⟨hmBeM0, hmBeA0, hmBeH0⟩ := mmaEffMag_nonneg (𝕜 := 𝕜) (ty := ty) hmBM0 hmBA0 hmBH0
  have hmAeHi : (mAe.magHi.toField : 𝕜) = mA.magHi.toField := by simp [mAe, mmaEffMag_magHi]
  have hmBeHi : (mBe.magHi.toField : 𝕜) = mB.magHi.toField := by simp [mBe, mmaEffMag_magHi]
  set psHw' : List (𝕜 × 𝕜) := if ty = .f32 then psHw.map fun (a, b) => (tf32Trunc a, tf32Trunc b) else psHw
  have hFdaEq : fusedDotAddFor 25 ty cHw psHw = fusedDotAdd 25 ty cHw psHw' := by
    cases ty <;> simp [fusedDotAddFor, psHw']
  have hLH' : psHw'.length = n := by
    simp only [psHw']; split_ifs <;> simp [hLH]
  have hEach : ∀ j (hj : j < n),
      |(psHw'[j]'(by omega)).1| ≤ hwSzA ∧ |(psHw'[j]'(by omega)).2| ≤ hwSzB ∧
      |(psEx[j]'(by omega)).1 * (psEx[j]'(by omega)).2| ≤ (ms[j]'(by omega)).1 * (ms[j]'(by omega)).2 ∧
      (ms[j]'(by omega)).1 * (ms[j]'(by omega)).2 ≤ mA.magHi.toField * mB.magHi.toField ∧
      0 ≤ (ms[j]'(by omega)).1 * (ms[j]'(by omega)).2 ∧
      |(psHw'[j]'(by omega)).1 * (psHw'[j]'(by omega)).2 - (psEx[j]'(by omega)).1 * (psEx[j]'(by omega)).2| ≤
        mProd * ((ms[j]'(by omega)).1 * (ms[j]'(by omega)).2) + aProd ∧
      |(psHw'[j]'(by omega)).1 * (psHw'[j]'(by omega)).2| ≤
        (1 + mProd) * ((ms[j]'(by omega)).1 * (ms[j]'(by omega)).2) + aProd := by
    intro j hj
    obtain ⟨hloA, hhiA, herrA, haxM, hmAHi, herrMA, hloB, hhiB, herrB, hbyM, hmBHi, herrMB⟩ := hpair j hj
    set xa := (psEx[j]'(by omega)).1
    set xh0 := (psHw[j]'(by omega)).1
    set ma := (ms[j]'(by omega)).1
    set yb := (psEx[j]'(by omega)).2
    set yh0 := (psHw[j]'(by omega)).2
    set mb := (ms[j]'(by omega)).2
    set xh := (psHw'[j]'(by omega)).1
    set yh := (psHw'[j]'(by omega)).2
    have hma0 : 0 ≤ ma := le_trans (abs_nonneg _) haxM
    have hmb0 : 0 ≤ mb := le_trans (abs_nonneg _) hbyM
    have hAbsXa : |xa| ≤ eA.size.toField := DyEst.abs_le_size hloA hhiA
    have hAbsYb : |yb| ≤ eB.size.toField := DyEst.abs_le_size hloB hhiB
    have hXh0Sz : |xh0| ≤ hwSzA := by
      have htri := abs_sub_abs_le_abs_sub xh0 xa
      have hmul := mul_le_mul_of_nonneg_left hAbsXa heAR0
      simp only [hwSzA, Dy.toField_add, Dy.toField_mul]; linarith
    have hYh0Sz : |yh0| ≤ hwSzB := by
      have htri := abs_sub_abs_le_abs_sub yh0 yb
      have hmul := mul_le_mul_of_nonneg_left hAbsYb heBR0
      simp only [hwSzB, Dy.toField_add, Dy.toField_mul]; linarith
    have hXhSz : |xh| ≤ hwSzA := by
      simp only [xh, psHw']; split_ifs
      · simpa using (abs_tf32Trunc_le xh0).trans hXh0Sz
      · exact hXh0Sz
    have hYhSz : |yh| ≤ hwSzB := by
      simp only [yh, psHw']; split_ifs
      · simpa using (abs_tf32Trunc_le yh0).trans hYh0Sz
      · exact hYh0Sz
    have hEffA : |xh - xa| ≤ mAe.mag.toField * ma + mAe.abs.toField := by
      by_cases hty32 : ty = .f32
      · have hxhEq : xh = tf32Trunc xh0 := by simp [xh, xh0, psHw', hty32]
        rw [hxhEq]
        have htr := abs_tf32Trunc_sub_le xh0
        have htri := abs_sub_le (tf32Trunc xh0) xh0 xa
        have hxh0Le : |xh0| ≤ (1 + mA.mag.toField) * ma + mA.abs.toField := by
          have := abs_sub_abs_le_abs_sub xh0 xa; linarith
        have hmulU : (2 : 𝕜) ^ (-10 : ℤ) * |xh0| ≤ (2 : 𝕜) ^ (-10 : ℤ) * ((1 + mA.mag.toField) * ma + mA.abs.toField) :=
          mul_le_mul_of_nonneg_left hxh0Le (by positivity)
        simp only [mAe, mmaEffMag, hty32, beq_self_eq_true, ↓reduceIte,
          Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2]
        linarith
      · have hxhEq : xh = xh0 := by simp [xh, xh0, psHw', hty32]
        have hmEq : mAe = mA := by simp [mAe, mmaEffMag, hty32]
        rw [hxhEq, hmEq]; exact herrMA
    have hEffB : |yh - yb| ≤ mBe.mag.toField * mb + mBe.abs.toField := by
      by_cases hty32 : ty = .f32
      · have hyhEq : yh = tf32Trunc yh0 := by simp [yh, yh0, psHw', hty32]
        rw [hyhEq]
        have htr := abs_tf32Trunc_sub_le yh0
        have htri := abs_sub_le (tf32Trunc yh0) yh0 yb
        have hyh0Le : |yh0| ≤ (1 + mB.mag.toField) * mb + mB.abs.toField := by
          have := abs_sub_abs_le_abs_sub yh0 yb; linarith
        have hmulU : (2 : 𝕜) ^ (-10 : ℤ) * |yh0| ≤ (2 : 𝕜) ^ (-10 : ℤ) * ((1 + mB.mag.toField) * mb + mB.abs.toField) :=
          mul_le_mul_of_nonneg_left hyh0Le (by positivity)
        simp only [mBe, mmaEffMag, hty32, beq_self_eq_true, ↓reduceIte,
          Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2]
        linarith
      · have hyhEq : yh = yh0 := by simp [yh, yh0, psHw', hty32]
        have hmEq : mBe = mB := by simp [mBe, mmaEffMag, hty32]
        rw [hyhEq, hmEq]; exact herrMB
    have hProdDiff : |xh * yh - xa * yb| ≤ mProd * (ma * mb) + aProd := by
      simp only [mProd, aProd, mmaProdMagDy, mmaProdAbsDy, hmAeHi, hmBeHi, Dy.toField_add, Dy.toField_mul]
      have hbase := abs_mul_sub_mul_le xa yb xh yh
      have h1 : |yb| * |xh - xa| ≤ mb * (mAe.mag.toField * ma + mAe.abs.toField) := mul_le_mul hbyM hEffA (abs_nonneg _) hmb0
      have h2 : |xa| * |yh - yb| ≤ ma * (mBe.mag.toField * mb + mBe.abs.toField) := mul_le_mul haxM hEffB (abs_nonneg _) hma0
      have h3 : |xh - xa| * |yh - yb| ≤ (mAe.mag.toField * ma + mAe.abs.toField) * (mBe.mag.toField * mb + mBe.abs.toField) :=
        mul_le_mul hEffA hEffB (abs_nonneg _) (by positivity)
      have h4 : mAe.abs.toField * mb ≤ mAe.abs.toField * mB.magHi.toField := mul_le_mul_of_nonneg_left hmBHi hmAeA0
      have h5 : mBe.abs.toField * ma ≤ mBe.abs.toField * mA.magHi.toField := mul_le_mul_of_nonneg_left hmAHi hmBeA0
      have h6 : mAe.mag.toField * mBe.abs.toField * ma ≤ mAe.mag.toField * mBe.abs.toField * mA.magHi.toField :=
        mul_le_mul_of_nonneg_left hmAHi (mul_nonneg hmAeM0 hmBeA0)
      have h7 : mBe.mag.toField * mAe.abs.toField * mb ≤ mBe.mag.toField * mAe.abs.toField * mB.magHi.toField :=
        mul_le_mul_of_nonneg_left hmBHi (mul_nonneg hmBeM0 hmAeA0)
      have hexp :
          mb * (mAe.mag.toField * ma + mAe.abs.toField) +
          ma * (mBe.mag.toField * mb + mBe.abs.toField) +
          (mAe.mag.toField * ma + mAe.abs.toField) * (mBe.mag.toField * mb + mBe.abs.toField) =
          (mAe.mag.toField + (mBe.mag.toField + mAe.mag.toField * mBe.mag.toField)) * (ma * mb) +
          mAe.abs.toField * mb + mBe.abs.toField * ma +
          mAe.mag.toField * mBe.abs.toField * ma + mBe.mag.toField * mAe.abs.toField * mb +
          mAe.abs.toField * mBe.abs.toField := by ring
      linarith only [hbase, h1, h2, h3, h4, h5, h6, h7, hexp]
    have hExProd : |xa * yb| ≤ ma * mb := by rw [abs_mul]; exact mul_le_mul haxM hbyM (abs_nonneg _) hma0
    have hHwProd : |xh * yh| ≤ (1 + mProd) * (ma * mb) + aProd := by
      have := abs_sub_abs_le_abs_sub (xh * yh) (xa * yb); linarith
    exact ⟨hXhSz, hYhSz, hExProd, mul_le_mul hmAHi hmBHi hmb0 hmAH0, mul_nonneg hma0 hmb0, hProdDiff, hHwProd⟩
  have hPerSum :
      (∀ p ∈ psHw', |p.1| ≤ hwSzA ∧ |p.2| ≤ hwSzB) ∧
      |(psEx.map fun p => p.1 * p.2).sum| ≤ (ms.map fun p => p.1 * p.2).sum ∧
      (ms.map fun p => p.1 * p.2).sum ≤ (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) ∧
      0 ≤ (ms.map fun p => p.1 * p.2).sum ∧
      |(psHw'.map fun p => p.1 * p.2).sum - (psEx.map fun p => p.1 * p.2).sum| ≤
        mProd * (ms.map fun p => p.1 * p.2).sum + (n : 𝕜) * aProd ∧
      (psHw'.map fun p => |p.1 * p.2|).sum ≤
        (1 + mProd) * (ms.map fun p => p.1 * p.2).sum + (n : 𝕜) * aProd := by
    have hInd : ∀ k, k ≤ n →
        |((psEx.take k).map fun p => p.1 * p.2).sum| ≤ ((ms.take k).map fun p => p.1 * p.2).sum ∧
        ((ms.take k).map fun p => p.1 * p.2).sum ≤ (k : 𝕜) * (mA.magHi.toField * mB.magHi.toField) ∧
        0 ≤ ((ms.take k).map fun p => p.1 * p.2).sum ∧
        |((psHw'.take k).map fun p => p.1 * p.2).sum - ((psEx.take k).map fun p => p.1 * p.2).sum| ≤
          mProd * ((ms.take k).map fun p => p.1 * p.2).sum + (k : 𝕜) * aProd ∧
        ((psHw'.take k).map fun p => |p.1 * p.2|).sum ≤
          (1 + mProd) * ((ms.take k).map fun p => p.1 * p.2).sum + (k : 𝕜) * aProd := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
        obtain ⟨_, _, hexk, hmhik, hm0k, hdiffk, hhwk⟩ := hEach k (by omega)
        rw [List.take_succ_eq_append_getElem (by omega : k < psEx.length),
            List.take_succ_eq_append_getElem (by omega : k < ms.length),
            List.take_succ_eq_append_getElem (by omega : k < psHw'.length)]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero, Nat.cast_add, Nat.cast_one]
        refine ⟨(abs_add_le _ _).trans (by linarith), by linarith, by linarith, ?_, by linarith⟩
        have htri :
            |(((psHw'.take k).map fun p => p.1 * p.2).sum + (psHw'[k]'(by omega)).1 * (psHw'[k]'(by omega)).2) -
             (((psEx.take k).map fun p => p.1 * p.2).sum + (psEx[k]'(by omega)).1 * (psEx[k]'(by omega)).2)| ≤
            |((psHw'.take k).map fun p => p.1 * p.2).sum - ((psEx.take k).map fun p => p.1 * p.2).sum| +
            |(psHw'[k]'(by omega)).1 * (psHw'[k]'(by omega)).2 - (psEx[k]'(by omega)).1 * (psEx[k]'(by omega)).2| := by
          have heq :
              (((psHw'.take k).map fun p => p.1 * p.2).sum + (psHw'[k]'(by omega)).1 * (psHw'[k]'(by omega)).2) -
              (((psEx.take k).map fun p => p.1 * p.2).sum + (psEx[k]'(by omega)).1 * (psEx[k]'(by omega)).2) =
              (((psHw'.take k).map fun p => p.1 * p.2).sum - ((psEx.take k).map fun p => p.1 * p.2).sum) +
              ((psHw'[k]'(by omega)).1 * (psHw'[k]'(by omega)).2 - (psEx[k]'(by omega)).1 * (psEx[k]'(by omega)).2) := by
            ring
          rw [heq]; exact abs_add_le _ _
        linarith
    have hFull := hInd n le_rfl
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hFull
    refine ⟨fun p hp => ?_, hFull⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨(hEach j (by omega)).1, (hEach j (by omega)).2.1⟩
  obtain ⟨hHwAB, hExSumM, hMsHi, hMs0, hOpDiff, hHwAbsSum⟩ := hPerSum
  set dEx : 𝕜 := (psEx.map fun p => p.1 * p.2).sum
  set Ms : 𝕜 := (ms.map fun p => p.1 * p.2).sum
  set Mnext : 𝕜 := Mc + Ms
  have hMc0 : 0 ≤ Mc := le_trans (abs_nonneg cEx) hcM
  have hMnext0 : 0 ≤ Mnext := add_nonneg hMc0 hMs0
  set pad : 𝕜 := max ((2 : 𝕜) ^ FloatFormat.fp32.emin)
    ((2 : 𝕜) ^ ty.fmt.emin * (hwSzA + hwSzB) + (2 : 𝕜) ^ ty.fmt.emin * (2 : 𝕜) ^ ty.fmt.emin)
  have hFda := abs_fusedDotAdd_sub_le 25 ty cHw psHw' hwSzA hwSzB pad
    (fun p hp => (hHwAB p hp).1) (fun p hp => (hHwAB p hp).2) (le_max_left _ _) (le_max_right _ _)
  rw [hLH'] at hFda
  have hFp32P : (FloatFormat.fp32.p : ℤ) = 24 := by decide
  have hFp32Emin : FloatFormat.fp32.emin = -126 := by decide
  rw [hFp32P, hFp32Emin] at hFda
  set sRel : 𝕜 := (mmaStepRelDy n).toField
  set sAbs : 𝕜 := (mmaStepAbsDy ty n eA eB).toField
  have hsRelEq : sRel = ((n : 𝕜) + 1) * (2 : 𝕜) ^ (-25 : ℤ) * (1 + (2 : 𝕜) ^ (-23 : ℤ)) + (2 : 𝕜) ^ (-23 : ℤ) := by
    simp only [sRel, mmaStepRelDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hsAbsEq : sAbs = ((n : 𝕜) + 1) * (2 : 𝕜) ^ (-25 : ℤ) * (1 + (2 : 𝕜) ^ (-23 : ℤ)) * pad + (2 : 𝕜) ^ (-148 : ℤ) := by
    simp only [sAbs, mmaStepAbsDy, pad, hwSzA, hwSzB, Dy.toField_add, Dy.toField_mul, Dy.toField_one,
      Dy.toField_pow2, Dy.toField_ofInt, Dy.toField_max, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hsRel0 : 0 ≤ sRel := by rw [hsRelEq]; positivity
  set fdaVal : 𝕜 := fusedDotAdd 25 ty cHw psHw'
  set exSum : 𝕜 := cEx + dEx
  set hwSum : 𝕜 := cHw + (psHw'.map fun p => p.1 * p.2).sum
  have hcHwAbs : |cHw| ≤ (1 + cMag) * Mc + cAbs := by
    have := abs_sub_abs_le_abs_sub cHw cEx; linarith
  have hSub2 : (2 : 𝕜) ^ (-149 : ℤ) + (2 : 𝕜) ^ (-149 : ℤ) = (2 : 𝕜) ^ (-148 : ℤ) := by norm_num
  have hFdaDiff : |fdaVal - exSum| + (2 : 𝕜) ^ (-149 : ℤ) ≤
      ((1 + sRel) * max cMag mProd + sRel) * Mnext +
      ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) := by
    have hTri1 : |fdaVal - exSum| ≤ |fdaVal - hwSum| + |hwSum - exSum| := by
      have := abs_add_le (fdaVal - hwSum) (hwSum - exSum); rwa [sub_add_sub_cancel] at this
    have hOp : |hwSum - exSum| ≤ cMag * Mc + mProd * Ms + (cAbs + (n : 𝕜) * aProd) := by
      have heq : hwSum - exSum = (cHw - cEx) + ((psHw'.map fun p => p.1 * p.2).sum - dEx) := by
        simp [hwSum, exSum, dEx]; ring
      rw [heq]; exact (abs_add_le _ _).trans (by linarith)
    have hSizeLe : |cHw| + (psHw'.map fun p => |p.1 * p.2|).sum ≤
        (1 + cMag) * Mc + (1 + mProd) * Ms + (cAbs + (n : 𝕜) * aProd) := by linarith
    have hMul := mul_le_mul_of_nonneg_left hSizeLe hsRel0
    have h1 : cMag * Mc ≤ max cMag mProd * Mc := mul_le_mul_of_nonneg_right (le_max_left _ _) hMc0
    have h2 : mProd * Ms ≤ max cMag mProd * Ms := mul_le_mul_of_nonneg_right (le_max_right _ _) hMs0
    have hFda' : |fdaVal - hwSum| + (2 : 𝕜) ^ (-149 : ℤ) ≤
        sRel * (|cHw| + (psHw'.map fun p => |p.1 * p.2|).sum) + sAbs := by
      rw [hsRelEq, hsAbsEq]; norm_num at hFda ⊢; linarith [hFda, hSub2]
    have hExp : (1 + sRel) * (cMag * Mc + mProd * Ms) ≤ (1 + sRel) * (max cMag mProd * Mnext) := by
      have : cMag * Mc + mProd * Ms ≤ max cMag mProd * Mnext := by simp only [Mnext]; linarith only [h1, h2]
      exact mul_le_mul_of_nonneg_left this (by linarith only [hsRel0])
    have hAlg :
        sRel * ((1 + cMag) * Mc + (1 + mProd) * Ms + (cAbs + (n : 𝕜) * aProd)) + sAbs +
        (cMag * Mc + mProd * Ms + (cAbs + (n : 𝕜) * aProd)) =
        (1 + sRel) * (cMag * Mc + mProd * Ms) + sRel * Mnext +
        ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) := by simp only [Mnext]; ring
    have hAlg2 :
        (1 + sRel) * (max cMag mProd * Mnext) + sRel * Mnext +
        ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) =
        ((1 + sRel) * max cMag mProd + sRel) * Mnext +
        ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) := by ring
    linarith only [hTri1, hOp, hFda', hMul, hExp, hAlg, hAlg2]
  have hAccEq : unspecified.mma ty cHw psHw = fdaVal := by
    rw [htc.1 ty cHw psHw hty, hFdaEq]
  refine ⟨dEx, fdaVal, Mnext, by rwa [hAccEq] at hTmem, hdOfE,
    (abs_add_le _ _).trans (by linarith), by linarith, hFdaDiff⟩

/-- Structural induction over a `mmaSum` tree `body` (`tmemDotList body = some ds`), stepping
the raw accumulator `(cEx, cHw, Mc)` across all `ds.length` sequential `unspecified.mma` calls. -/
theorem tmemStep_mag_ind {sites : List Nat} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} {n : Nat} {eA eB : DyEst} {mA mB : MagDyEst}
    (hsRel0 : (0 : 𝕜) ≤ (mmaStepRelDy n).toField)
    (hmProd0 : (0 : 𝕜) ≤ (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField)
    (hAstep0 : (0 : 𝕜) ≤ (1 + (mmaStepRelDy n).toField) *
      ((n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) +
      (mmaStepAbsDy ty n eA eB).toField) :
    ∀ (body : SymTerm) (ds : List SymTerm),
      tmemDotList body = some ds →
      (∀ d ∈ ds, UniformDotDyMagHolds sites ty n eA eB mA mB unspecified envS envHw M0 d) →
      ∀ (r : ℕ) (cEx cHw Mc : 𝕜),
        |cEx| ≤ Mc →
        Mc ≤ (r : 𝕜) * ((n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) →
        |cHw - cEx| ≤ ((1 + (mmaStepRelDy n).toField) ^ r *
          (1 + (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) - 1) * Mc +
          (r : 𝕜) * (1 + (mmaStepRelDy n).toField) ^ r *
            ((1 + (mmaStepRelDy n).toField) *
              ((n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) +
              (mmaStepAbsDy ty n eA eB).toField) →
        ∀ vB : Val 𝕜, shiftVal sites unspecified envS envHw M0 body = some vB →
          ∃ (bEx accHw' Mnext : 𝕜),
            body.hwTmemStep unspecified envHw M0 cHw = some accHw' ∧
            FP.ofVal .fp32 vB = some (bEx : ExtReal 𝕜) ∧
            |cEx + bEx| ≤ Mnext ∧
            Mnext ≤ ((r + ds.length : ℕ) : 𝕜) * ((n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) ∧
            |accHw' - (cEx + bEx)| + (2 : 𝕜) ^ (-149 : ℤ) ≤
              ((1 + (mmaStepRelDy n).toField) ^ (r + ds.length) *
                (1 + (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) - 1) * Mnext +
              ((r + ds.length : ℕ) : 𝕜) * (1 + (mmaStepRelDy n).toField) ^ (r + ds.length) *
                ((1 + (mmaStepRelDy n).toField) *
                  ((n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) +
                  (mmaStepAbsDy ty n eA eB).toField) := by
  set sRel : 𝕜 := (mmaStepRelDy n).toField
  set sAbs : 𝕜 := (mmaStepAbsDy ty n eA eB).toField
  set g : 𝕜 := 1 + sRel
  set mProd : 𝕜 := (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField
  set aProd : 𝕜 := (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField
  set Astep : 𝕜 := g * ((n : 𝕜) * aProd) + sAbs
  set stepHi : 𝕜 := (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)
  have hg1 : (1 : 𝕜) ≤ g := by linarith
  intro body
  induction body with
  | app2 f a b iha ihb =>
    cases f with
    | mmaSum =>
      intro ds hlist hdots r cEx cHw Mc hcM hcHi hcErr vB hvB
      simp only [tmemDotList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hlist
      obtain ⟨la, hla, lb, hlb, rfl⟩ := hlist
      obtain ⟨va, vb, hva, hvb, hadd⟩ := shiftVal_app2_some (sites := sites) rfl hvB
      obtain ⟨aEx, acc1, M1, hstep1, hofA, hM1, hM1hi, herr1⟩ :=
        iha la hla (fun d hd => hdots d (List.mem_append_left _ hd)) r cEx cHw Mc hcM hcHi hcErr va hva
      have h2pos : (0 : 𝕜) ≤ (2 : 𝕜) ^ (-149 : ℤ) := by positivity
      obtain ⟨bEx, acc2, M2, hstep2, hofB, hM2, hM2hi, herr2⟩ :=
        ihb lb hlb (fun d hd => hdots d (List.mem_append_right _ hd)) (r + la.length) (cEx + aEx) acc1 M1
          hM1 hM1hi (by linarith) vb hvb
      rw [evalVal_mmaSum_eq_fadd, evalVal_fbin_exact envS M0 .add {} rfl .f32 va vb,
          exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofA,
          elem_of_ofVal (ty := .f32) rfl hofB, Option.bind_some, Option.bind_some] at hadd
      simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hadd
      subst hadd
      have hlenEq : r + la.length + lb.length = r + (la ++ lb).length := by simp; omega
      have hsumEq : cEx + (aEx + bEx) = cEx + aEx + bEx := by ring
      refine ⟨aEx + bEx, acc2, M2, ?_, by simp [FP.ofVal, FTy.fmt], by rw [hsumEq]; exact hM2,
        by rw [← hlenEq]; exact hM2hi, by rw [← hlenEq, hsumEq]; exact herr2⟩
      simp [SymTerm.hwTmemStep, hstep1, hstep2]
    | _ => intro ds hlist; simp [tmemDotList] at hlist
  | app3 f a b c _ _ _ =>
    cases f with
    | reduce op kDot =>
      cases op with
      | msum =>
        cases a with
        | const loD =>
          cases b with
          | const hiD =>
            intro ds hlist hdots r cEx cHw Mc hcM hcHi hcErr vB hvB
            simp only [tmemDotList, Option.some.injEq] at hlist
            subst hlist
            have hCmag0 : 0 ≤ g ^ r * (1 + mProd) - 1 := by
              have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mProd)
              linarith
            have hCabs0 : 0 ≤ (r : 𝕜) * g ^ r * Astep :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg (by linarith) r)) hAstep0
            obtain ⟨dEx, acc1, M1, hstep1, hofD, hM1, hM1hi, herr1⟩ :=
              tmemSingleStep_mag htc rfl (hdots _ (List.mem_cons_self ..)) hCmag0 hCabs0 hcM hcHi hcErr hvB
            have hMaxEq : max (g ^ r * (1 + mProd) - 1) mProd = g ^ r * (1 + mProd) - 1 := by
              apply max_eq_left
              have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mProd)
              linarith
            have hMagEq : g * (g ^ r * (1 + mProd) - 1) + sRel = g ^ (r + 1) * (1 + mProd) - 1 := by
              rw [pow_succ']; simp only [g]; ring
            have hAbsLe : g * ((r : 𝕜) * g ^ r * Astep + (n : 𝕜) * aProd) + sAbs ≤
                ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep := by
              have hgR1 : (1 : 𝕜) ≤ g ^ (r + 1) := one_le_pow₀ hg1
              have heq : g * ((r : 𝕜) * g ^ r * Astep + (n : 𝕜) * aProd) + sAbs =
                  (r : 𝕜) * g ^ (r + 1) * Astep + Astep := by rw [pow_succ']; simp only [Astep]; ring
              have hA1 : Astep ≤ g ^ (r + 1) * Astep := by simpa using mul_le_mul_of_nonneg_right hgR1 hAstep0
              rw [heq, Nat.cast_add, Nat.cast_one]; linarith
            simp only [List.length_singleton]
            refine ⟨dEx, acc1, M1, hstep1, hofD, hM1, by push_cast; linarith, ?_⟩
            rw [hMaxEq, hMagEq] at herr1
            linarith
          | _ => intro ds hlist; simp [tmemDotList] at hlist
        | _ => intro ds hlist; simp [tmemDotList] at hlist
      | _ => intro ds hlist; simp [tmemDotList] at hlist
    | _ => intro ds hlist; simp [tmemDotList] at hlist
  | _ => intro ds hlist; simp [tmemDotList] at hlist

set_option maxHeartbeats 800000 in
/-- Rule: closed-form Blackwell `tcgen05.mma` TMEM loop reduction
(`.app3 (.reduce .radd k) lo hi body`) producing BOTH `ShiftDyHolds outDy` and
`ShiftMagHolds outMag` in O(log(N_max · j)), reusing `checkMmaAccFoldDyMag`. -/
theorem rule_shift_radd_dyMag {sites : List Nat} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw)
    {k : Nat} {lo hi body : SymTerm} {ds : List SymTerm}
    {ty : FTy} {n N_max : Nat} {eA eB outDy : DyEst} {mA mB outMag : MagDyEst}
    (hlist : tmemDotList body = some ds)
    (hloNoR : lo.noRounding = true) (hloNe : noExactCallVars lo = true)
    (hhiNoR : hi.noRounding = true) (hhiNe : noExactCallVars hi = true)
    (htrip : ∀ l h : ℤ, lo.evalVal envHw M0 = some (.int l) → hi.evalVal envHw M0 = some (.int h) → (h - l).toNat ≤ N_max)
    (hchk : checkMmaAccFoldDyMag ty n N_max ds.length eA eB mA mB outMag outDy = true)
    (hds : ∀ z : ℤ, ∀ d ∈ ds,
      UniformDotDyMagHolds sites ty n eA eB mA mB unspecified
        (bindBound envS k z) (bindBound envHw k z) M0 d) :
    ShiftDyHolds sites outDy unspecified envS envHw M0 .fp32
      (.app3 (.reduce .radd k) lo hi body) ∧
    ShiftMagHolds sites outMag unspecified envS envHw M0 .fp32
      (.app3 (.reduce .radd k) lo hi body) := by
  have hchk0 := hchk
  unfold checkMmaAccFoldDyMag at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hTlt⟩, _⟩, _⟩, hmAval⟩, hmBval⟩, hMaxB⟩, hWeak⟩, hDyChk⟩ := hchk
  simp only [MagDyEst.valid, Bool.and_eq_true] at hmAval hmBval
  have hmAM0 : (0 : 𝕜) ≤ mA.mag.toField := Dy.nonneg_sound hmAval.1.1
  have hmAA0 : (0 : 𝕜) ≤ mA.abs.toField := Dy.nonneg_sound hmAval.1.2
  have hmAH0 : (0 : 𝕜) ≤ mA.magHi.toField := Dy.nonneg_sound hmAval.2
  have hmBM0 : (0 : 𝕜) ≤ mB.mag.toField := Dy.nonneg_sound hmBval.1.1
  have hmBA0 : (0 : 𝕜) ≤ mB.abs.toField := Dy.nonneg_sound hmBval.1.2
  have hmBH0 : (0 : 𝕜) ≤ mB.magHi.toField := Dy.nonneg_sound hmBval.2
  set T := N_max * ds.length
  set sRel : 𝕜 := (mmaStepRelDy n).toField
  set sAbs : 𝕜 := (mmaStepAbsDy ty n eA eB).toField
  set g : 𝕜 := 1 + sRel
  set mProd : 𝕜 := (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField
  set aProd : 𝕜 := (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField
  set Astep : 𝕜 := g * ((n : 𝕜) * aProd) + sAbs
  set stepHi : 𝕜 := (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)
  obtain ⟨hmAeM0, hmAeA0, hmAeH0⟩ := mmaEffMag_nonneg (𝕜 := 𝕜) (ty := ty) hmAM0 hmAA0 hmAH0
  obtain ⟨hmBeM0, hmBeA0, hmBeH0⟩ := mmaEffMag_nonneg (𝕜 := 𝕜) (ty := ty) hmBM0 hmBA0 hmBH0
  have hsRel0 : 0 ≤ sRel := by
    simp only [sRel, mmaStepRelDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt]; positivity
  have hsAbs0 : 0 ≤ sAbs := by
    simp only [sAbs, mmaStepAbsDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt, Dy.toField_max]
    have h1 : (0 : 𝕜) ≤ max ((2 : 𝕜) ^ FloatFormat.fp32.emin)
        ((2 : 𝕜) ^ ty.fmt.emin *
          ((eA.size.toField + (eA.rel.toField * eA.size.toField + eA.abs.toField)) +
           (eB.size.toField + (eB.rel.toField * eB.size.toField + eB.abs.toField))) +
         (2 : 𝕜) ^ ty.fmt.emin * (2 : 𝕜) ^ ty.fmt.emin) :=
      le_max_of_le_left (by positivity)
    positivity
  have hmProd0 : 0 ≤ mProd := by
    simp only [mProd, mmaProdMagDy, Dy.toField_add, Dy.toField_mul]; positivity
  have haProd0 : 0 ≤ aProd := by
    simp only [aProd, mmaProdAbsDy, Dy.toField_add, Dy.toField_mul]; positivity
  have hAstep0 : 0 ≤ Astep := by simp only [Astep, g]; positivity
  have hStepHi0 : 0 ≤ stepHi := by simp only [stepHi]; positivity
  have hg1 : (1 : 𝕜) ≤ g := by linarith
  set gPowDy := dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T
  have hgPowLe : g ^ T ≤ (gPowDy.toField : 𝕜) := by
    have h1 := dyPowUpFuel_sound (𝕜 := 𝕜) (base := Dy.one.add (mmaStepRelDy n))
      (by simp only [Dy.toField_add, Dy.toField_one]; linarith) 20 T hTlt
    simpa [g, sRel, gPowDy, Dy.toField_add, Dy.toField_one] using h1
  set finalMagDy := (gPowDy.mul (Dy.one.add (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)))).sub Dy.one
  set finalAbsDy := ((Dy.ofInt T).mul gPowDy).mul
    (((Dy.one.add (mmaStepRelDy n)).mul ((Dy.ofInt n).mul (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)))).add
      (mmaStepAbsDy ty n eA eB))
  set finalHiDy := (Dy.ofInt (T * n)).mul (mA.magHi.mul mB.magHi)
  have hMaxFinal : (T : 𝕜) * stepHi +
      ((gPowDy.toField : 𝕜) * (1 + mProd) - 1) * ((T : 𝕜) * stepHi) +
      ((T : 𝕜) * (gPowDy.toField : 𝕜) * Astep) ≤ FloatFormat.fp32.maxFinite := by
    have hle := Dy.le_sound (𝕜 := 𝕜) hMaxB
    rw [Dy.maxFinite_toField] at hle
    have hEqHi : (finalHiDy.toField : 𝕜) = (T : 𝕜) * stepHi := by
      simp only [finalHiDy, stepHi, Dy.toField_mul, Dy.toField_ofInt]; push_cast; ring
    have hEqMag : (finalMagDy.toField : 𝕜) = (gPowDy.toField : 𝕜) * (1 + mProd) - 1 := by
      simp only [finalMagDy, mProd, Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
    have hEqAbs : (finalAbsDy.toField : 𝕜) = (T : 𝕜) * (gPowDy.toField : 𝕜) * Astep := by
      simp only [finalAbsDy, Astep, g, sRel, sAbs, aProd, Dy.toField_mul, Dy.toField_add,
        Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
    have hExpand : ((finalHiDy.add ((finalMagDy.mul finalHiDy).add finalAbsDy)).toField : 𝕜) =
        finalHiDy.toField + (finalMagDy.toField * finalHiDy.toField + finalAbsDy.toField) := by
      simp only [Dy.toField_add, Dy.toField_mul]
    change ((finalHiDy.add ((finalMagDy.mul finalHiDy).add finalAbsDy)).toField : 𝕜) ≤ FloatFormat.fp32.maxFinite at hle
    rw [hExpand, hEqHi, hEqMag, hEqAbs] at hle
    linarith only [hle]
  have hMagMain : ShiftMagHolds sites outMag unspecified envS envHw M0 .fp32
      (.app3 (.reduce .radd k) lo hi body) := by
    have hWeakP : (finalMagDy.toField : 𝕜) ≤ outMag.mag.toField ∧
        (finalAbsDy.toField : 𝕜) ≤ outMag.abs.toField ∧
        (finalHiDy.toField : 𝕜) ≤ outMag.magHi.toField := by
      simp only [MagDyEst.leWeaken, Bool.and_eq_true] at hWeak
      exact ⟨Dy.le_sound hWeak.1.1.2, Dy.le_sound hWeak.1.2, Dy.le_sound hWeak.2⟩
    have hFinalMag0 : (0 : 𝕜) ≤ finalMagDy.toField := by
      have hgP1 : (1 : 𝕜) ≤ gPowDy.toField := le_trans (one_le_pow₀ hg1) hgPowLe
      simp only [finalMagDy, Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
      nlinarith
    have hFinalAbs0 : (0 : 𝕜) ≤ finalAbsDy.toField := by
      have hgP0 : (0 : 𝕜) ≤ gPowDy.toField := le_trans (by positivity) hgPowLe
      have : (finalAbsDy.toField : 𝕜) = (T : 𝕜) * (gPowDy.toField : 𝕜) * Astep := by
        simp only [finalAbsDy, Astep, g, sRel, sAbs, aProd, Dy.toField_mul, Dy.toField_add,
          Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
      rw [this]; positivity
    have hFinalHi0 : (0 : 𝕜) ≤ finalHiDy.toField := by
      simp only [finalHiDy, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast]; positivity
    refine ⟨le_trans hFinalMag0 hWeakP.1, le_trans hFinalAbs0 hWeakP.2.1, le_trans hFinalHi0 hWeakP.2.2,
      fun vE hvE => ?_⟩
    have hrmRoot : readsMath (.app3 (.reduce .radd k) lo hi body) = false := rfl
    have hreRoot : readExpShift sites (.app3 (.reduce .radd k) lo hi body) =
        .app3 (.reduce .radd k) (readExpShift sites lo) (readExpShift sites hi) (readExpShift sites body) := by
      rw [readExpShift_of_readsMath_false (sites := sites) hrmRoot rfl]
      rfl
    simp only [shiftVal, hreRoot, shiftEvalVal, Option.bind_eq_bind] at hvE
    cases hloS : shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites lo) with
    | none => simp [hloS] at hvE
    | some vlo =>
      cases vlo with
      | int l =>
        simp only [hloS, Option.bind_some] at hvE
        cases hhiS : shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites hi) with
        | none => simp [hhiS] at hvE
        | some vhi =>
          cases vhi with
          | int h =>
            simp only [hhiS, Option.bind_some] at hvE
            have hloEq := shiftVal_of_noRounding (sites := sites) (unspecified := unspecified) (M0 := M0) hsh hloNoR hloNe
            have hhiEq := shiftVal_of_noRounding (sites := sites) (unspecified := unspecified) (M0 := M0) hsh hhiNoR hhiNe
            have hloEv : lo.evalVal envHw M0 = some (.int l) := by
              rw [← hloEq]; exact hloS
            have hhiEv : hi.evalVal envHw M0 = some (.int h) := by
              rw [← hhiEq]; exact hhiS
            have hloHw : lo.hwVal unspecified envHw M0 = some (.int l) := by
              rw [hwVal_eq_evalVal unspecified envHw M0 lo hloNoR]; exact hloEv
            have hhiHw : hi.hwVal unspecified envHw M0 = some (.int h) := by
              rw [hwVal_eq_evalVal unspecified envHw M0 hi hhiNoR]; exact hhiEv
            set N := (h - l).toNat
            have hNle : N ≤ N_max := htrip l h hloEv hhiEv
            have hNpos : 0 < N := by
              by_contra h0
              have hN0 : N = 0 := by omega
              simp [N, hN0, msumOf] at hvE
            have hlt : ¬(h ≤ l) := by omega
            -- Induct over `m ∈ 1..N` along `List.range m`
            set vs : List (Option (Val 𝕜)) := (List.range N).map fun (i : ℕ) =>
              shiftEvalVal sites unspecified (bindBound envS k (l + (i : ℤ))) (bindBound envHw k (l + (i : ℤ))) M0
                (readExpShift sites body)
            have hfinVs : ∀ o ∈ vs, ∀ vj, o = some vj → ∃ r : 𝕜, FP.ofVal .fp32 vj = some (r : ExtReal 𝕜) := by
              intro o ho vj hvj
              simp only [vs, List.mem_map, List.mem_range] at ho
              obtain ⟨i, hi', rfl⟩ := ho
              have hvjS : shiftVal sites unspecified (bindBound envS k (l + (i : ℤ))) (bindBound envHw k (l + (i : ℤ))) M0 body = some vj := hvj
              obtain ⟨bEx, _, _, _, hof, _⟩ := tmemStep_mag_ind htc hsRel0 hmProd0 hAstep0 body ds hlist
                (hds (l + (i : ℤ))) 0 0 0 0 (by simp) (by simp) (by simp) vj hvjS
              exact ⟨bEx, hof⟩
            rw [list_bind_pure_cast, List.map_map] at hvE
            have hvE' : msumOf (fun a b => Fn2.mmaSum.evalVal envS M0 a b) vs = some vE := hvE
            obtain ⟨rs, hlenRs, hofE, hitem⟩ := msumOf_fadd_list (vs := vs) hvE' hfinVs
            have hvsLen : vs.length = N := by simp [vs]
            have hFoldInd : ∀ (m : ℕ) (hm : m ≤ N),
                ∃ (accHw Mcur : 𝕜),
                  (List.range m).foldlM (init := (0 : 𝕜)) (fun acc (i : ℕ) =>
                    body.hwTmemStep unspecified (bindBound envHw k (l + (i : ℤ))) M0 acc) = some accHw ∧
                  |(rs.take m).sum| ≤ Mcur ∧
                  Mcur ≤ ((m * ds.length : ℕ) : 𝕜) * stepHi ∧
                  |accHw - (rs.take m).sum| + (if m = 0 then (0 : 𝕜) else (2 : 𝕜) ^ (-149 : ℤ)) ≤
                    (g ^ (m * ds.length) * (1 + mProd) - 1) * Mcur +
                    ((m * ds.length : ℕ) : 𝕜) * g ^ (m * ds.length) * Astep := by
              intro m
              induction m with
              | zero =>
                intro _
                exact ⟨0, 0, rfl, by simp, by simp, by simp⟩
              | succ m ih =>
                intro hm
                obtain ⟨acc0, M0', hfold0, hM0, hM0hi, herr0⟩ := ih (by omega)
                obtain ⟨vj, hvjEq, hofVj⟩ := hitem m (by omega)
                simp only [vs, List.getElem_map, List.getElem_range] at hvjEq
                have hvjS : shiftVal sites unspecified (bindBound envS k (l + (m : ℤ))) (bindBound envHw k (l + (m : ℤ))) M0 body = some vj := hvjEq
                have herr0' : |acc0 - (rs.take m).sum| ≤
                    (g ^ (m * ds.length) * (1 + mProd) - 1) * M0' +
                    ((m * ds.length : ℕ) : 𝕜) * g ^ (m * ds.length) * Astep := by
                  have h2pos : (0 : 𝕜) ≤ (2 : 𝕜) ^ (-149 : ℤ) := by positivity
                  split_ifs at herr0 <;> linarith
                obtain ⟨bEx, acc1, M1, hstep1, hofB, hM1, hM1hi, herr1⟩ :=
                  tmemStep_mag_ind htc hsRel0 hmProd0 hAstep0 body ds hlist (hds (l + (m : ℤ)))
                    (m * ds.length) (rs.take m).sum acc0 M0' hM0 hM0hi herr0' vj hvjS
                have hrb : rs[m]'(by omega) = bEx := by
                  have := Option.some.inj (hofVj.symm.trans hofB)
                  exact ExtReal.coe_injective this
                have htake : (rs.take (m + 1)).sum = (rs.take m).sum + bEx := by
                  rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton, hrb]
                have hmulEq : (m + 1) * ds.length = m * ds.length + ds.length := by ring
                refine ⟨acc1, M1, ?_, by rw [htake]; exact hM1, by rw [hmulEq]; exact hM1hi, ?_⟩
                · rw [List.range_succ, List.foldlM_append, hfold0]
                  simp [hstep1]
                · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
                  rw [htake, hmulEq]
                  exact herr1
            obtain ⟨accHw, Mfin, hfoldN, hMfin, hMfinHi, herrFin⟩ := hFoldInd N le_rfl
            rw [List.take_of_length_le (by omega)] at hMfin herrFin
            have hNne : N ≠ 0 := by omega
            simp only [hNne, ↓reduceIte] at herrFin
            have hNT : N * ds.length ≤ T := Nat.mul_le_mul_right ds.length hNle
            have hPowLe : g ^ (N * ds.length) ≤ (gPowDy.toField : 𝕜) :=
              (pow_le_pow_right₀ hg1 hNT).trans hgPowLe
            have hCastLe : ((N * ds.length : ℕ) : 𝕜) ≤ (T : 𝕜) := Nat.cast_le.mpr hNT
            have hMfinHiT : Mfin ≤ (T : 𝕜) * stepHi :=
              hMfinHi.trans (mul_le_mul_of_nonneg_right hCastLe hStepHi0)
            have hMfin0 : 0 ≤ Mfin := le_trans (abs_nonneg _) hMfin
            have hMagLe : g ^ (N * ds.length) * (1 + mProd) - 1 ≤ (finalMagDy.toField : 𝕜) := by
              simp only [finalMagDy, mProd, Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
              nlinarith
            have hAbsLe : ((N * ds.length : ℕ) : 𝕜) * g ^ (N * ds.length) * Astep ≤ (finalAbsDy.toField : 𝕜) := by
              have hEqAbs : (finalAbsDy.toField : 𝕜) = (T : 𝕜) * (gPowDy.toField : 𝕜) * Astep := by
                simp only [finalAbsDy, Astep, g, sRel, sAbs, aProd, Dy.toField_mul, Dy.toField_add,
                  Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
              rw [hEqAbs]
              have h1 : ((N * ds.length : ℕ) : 𝕜) * g ^ (N * ds.length) ≤ (T : 𝕜) * (gPowDy.toField : 𝕜) :=
                mul_le_mul hCastLe hPowLe (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_right h1 hAstep0
            have hErrWithSub : |accHw - rs.sum| + (2 : 𝕜) ^ (-149 : ℤ) ≤
                (finalMagDy.toField : 𝕜) * Mfin + (finalAbsDy.toField : 𝕜) := by
              have h1 : (g ^ (N * ds.length) * (1 + mProd) - 1) * Mfin ≤ (finalMagDy.toField : 𝕜) * Mfin :=
                mul_le_mul_of_nonneg_right hMagLe hMfin0
              linarith
            have hAccMax : |accHw| ≤ FloatFormat.fp32.maxFinite := by
              have htri := abs_sub_abs_le_abs_sub accHw rs.sum
              have hEqMag : (finalMagDy.toField : 𝕜) = (gPowDy.toField : 𝕜) * (1 + mProd) - 1 := by
                simp only [finalMagDy, mProd, Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
              have hEqAbs : (finalAbsDy.toField : 𝕜) = (T : 𝕜) * (gPowDy.toField : 𝕜) * Astep := by
                simp only [finalAbsDy, Astep, g, sRel, sAbs, aProd, Dy.toField_mul, Dy.toField_add,
                  Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
              have hMmul : (finalMagDy.toField : 𝕜) * Mfin ≤ (finalMagDy.toField : 𝕜) * ((T : 𝕜) * stepHi) :=
                mul_le_mul_of_nonneg_left hMfinHiT hFinalMag0
              have h2pos : (0 : 𝕜) ≤ (2 : 𝕜) ^ (-149 : ℤ) := by positivity
              have hMfinB : |rs.sum| ≤ (T : 𝕜) * stepHi := le_trans hMfin hMfinHiT
              have hErrB : |accHw - rs.sum| ≤ (finalMagDy.toField : 𝕜) * ((T : 𝕜) * stepHi) + (finalAbsDy.toField : 𝕜) := by
                linarith only [hErrWithSub, hMmul, h2pos]
              rw [hEqMag, hEqAbs] at hErrB
              linarith only [htri, hMfinB, hErrB, hMaxFinal]
            obtain ⟨rHw, hrHw⟩ := fit_some_of_abs_le .f32 false hAccMax
            have hFitErr := fit_exact_le .f32 false hAccMax hrHw
            have hSubEq : ((Dy.flushEta .fp32 false).toField : 𝕜) = (2 : 𝕜) ^ (-149 : ℤ) := by
              rw [Dy.flushEta_toField]; simp [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p]
            rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hSubEq] at hFitErr
            have hHwRoot : (SymTerm.app3 (.reduce .radd k) lo hi body).hwVal unspecified envHw M0 =
                some (.num .fp32 rHw) := by
              simp only [SymTerm.hwVal, hloHw, hhiHw, Option.bind_eq_bind, Option.bind_some, hlt, ↓reduceIte]
              rw [show (h - l).toNat = N from rfl, list_bind_pure_cast, list_foldlM_map]
              change ((List.range N).foldlM (init := (0 : 𝕜)) fun acc (i : ℕ) =>
                body.hwTmemStep unspecified (bindBound envHw k (l + (i : ℤ))) M0 acc).bind _ = _
              rw [hfoldN, Option.bind_some]
              have hrHw' : FP.fit .f32 {} (accHw : ExtReal 𝕜) = some (rHw : ExtReal 𝕜) := by
                simpa [show ({ ftz := false } : FMods) = {} from rfl] using hrHw
              rw [hrHw']; rfl
            have hEqHi : (finalHiDy.toField : 𝕜) = (T : 𝕜) * stepHi := by
              simp only [finalHiDy, stepHi, Dy.toField_mul, Dy.toField_ofInt]; push_cast; ring
            refine ⟨rs.sum, rHw, Mfin, .num .fp32 rHw, hHwRoot, hofE, by rfl, hMfin,
              by linarith [hMfinHiT, hEqHi, hWeakP.2.2], ?_⟩
            have htri := abs_sub_le rHw accHw rs.sum
            have hmw : (finalMagDy.toField : 𝕜) * Mfin ≤ outMag.mag.toField * Mfin :=
              mul_le_mul_of_nonneg_right hWeakP.1 hMfin0
            linarith
          | _ => simp [hhiS] at hvE
      | _ => simp [hloS] at hvE
  exact ⟨rule_shift_dyOfMag hDyChk hMagMain, hMagMain⟩

/-! ## 4. Packed `f32x2` Lane Replay (`pack .b64`, `ffma .f32x2`, 1-step `carried`, `lo/hi .b64`) -/

/-- Rule: pack two scalar `.fp32` terms into `.f32x2` via `Fn2.pack .b64` (`ShiftLaneHolds` & `ShiftMagLaneHolds`). -/
theorem rule_shift_lane_pack_b64 {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {a b : SymTerm} {eL eH : DyEst} {mL mH : MagDyEst}
    (haD : ShiftDyHolds sites eL unspecified envS envHw M0 .fp32 a)
    (hbD : ShiftDyHolds sites eH unspecified envS envHw M0 .fp32 b)
    (haM : ShiftMagHolds sites mL unspecified envS envHw M0 .fp32 a)
    (hbM : ShiftMagHolds sites mH unspecified envS envHw M0 .fp32 b) :
    ShiftLaneHolds sites (eL, eH) unspecified envS envHw M0 .f32x2 (.app2 (.pack .b64) a b) ∧
    ShiftMagLaneHolds sites mL mH unspecified envS envHw M0 .f32x2 (.app2 (.pack .b64) a b) := by
  have hElemPack : ∀ (env : Var → Option (Val 𝕜)) (u w vp : Val 𝕜),
      Fn2.evalVal env M0 (.pack .b64) u w = some vp →
      FP.elem (𝕜 := 𝕜) .f32x2 false vp = FP.ofVal .fp32 u ∧
      FP.elem (𝕜 := 𝕜) .f32x2 true vp = FP.ofVal .fp32 w := by
    intro env u w vp hpk
    constructor
    · rw [elem_f32x2_eq_half64 M0 false vp]
      obtain ⟨r, hr, hof⟩ := ofVal_lo_pack_b64 env M0 u w
      rw [hpk, Option.bind_some] at hr
      simp only [half64Op, Bool.false_eq_true, ↓reduceIte, hr, Option.bind_some]
      exact hof
    · rw [elem_f32x2_eq_half64 M0 true vp]
      obtain ⟨r, hr, hof⟩ := ofVal_hi_pack_b64 env M0 u w
      rw [hpk, Option.bind_some] at hr
      simp only [half64Op, ↓reduceIte, hr, Option.bind_some]
      exact hof
  have hPackSome : ∀ (u w : Val 𝕜), ∃ vp, Fn2.evalVal envHw M0 (.pack .b64) u w = some vp := by
    intro u w
    obtain ⟨r, hr, _⟩ := ofVal_lo_pack_b64 envHw M0 u w
    cases hpk : Fn2.evalVal envHw M0 (.pack .b64) u w with
    | none => simp [hpk] at hr
    | some vp => exact ⟨vp, rfl⟩
  constructor
  · refine ⟨fun hi => by cases hi <;> [exact ⟨haD.1, haD.2.1⟩; exact ⟨hbD.1, hbD.2.1⟩], fun vE hvE => ?_⟩
    obtain ⟨va, vb, hva, hvb, hpkE⟩ := shiftVal_app2_some (sites := sites) rfl hvE
    obtain ⟨exA, hwA, vaH, hvaH, hofEA, hofHA, hloA, hhiA, herrA⟩ := haD.2.2 va hva
    obtain ⟨exB, hwB, vbH, hvbH, hofEB, hofHB, hloB, hhiB, herrB⟩ := hbD.2.2 vb hvb
    obtain ⟨vpH, hpkH⟩ := hPackSome vaH vbH
    have hHw : (SymTerm.app2 (.pack .b64) a b).hwVal unspecified envHw M0 = some vpH := by
      simp only [SymTerm.hwVal, hvaH, hvbH, Option.bind_eq_bind, Option.bind_some]
      rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b64) rfl, hpkH]
    obtain ⟨heEL, heEH⟩ := hElemPack envS va vb vE hpkE
    obtain ⟨heHL, heHH⟩ := hElemPack envHw vaH vbH vpH hpkH
    refine ⟨vpH, hHw, fun hi => ?_⟩
    cases hi with
    | false => exact ⟨exA, hwA, by rwa [heEL], by rwa [heHL], hloA, hhiA, herrA⟩
    | true => exact ⟨exB, hwB, by rwa [heEH], by rwa [heHH], hloB, hhiB, herrB⟩
  · refine ⟨haM.1, haM.2.1, haM.2.2.1, hbM.1, hbM.2.1, hbM.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨va, vb, hva, hvb, hpkE⟩ := shiftVal_app2_some (sites := sites) rfl hvE
    obtain ⟨exA, hwA, mA', vaH, hvaH, hofEA, hofHA, haxM, hmAHi, herrMA⟩ := haM.2.2.2 va hva
    obtain ⟨exB, hwB, mB', vbH, hvbH, hofEB, hofHB, hbxM, hmBHi, herrMB⟩ := hbM.2.2.2 vb hvb
    obtain ⟨vpH, hpkH⟩ := hPackSome vaH vbH
    have hHw : (SymTerm.app2 (.pack .b64) a b).hwVal unspecified envHw M0 = some vpH := by
      simp only [SymTerm.hwVal, hvaH, hvbH, Option.bind_eq_bind, Option.bind_some]
      rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b64) rfl, hpkH]
    obtain ⟨heEL, heEH⟩ := hElemPack envS va vb vE hpkE
    obtain ⟨heHL, heHH⟩ := hElemPack envHw vaH vbH vpH hpkH
    refine ⟨vpH, hHw, fun hi => ?_⟩
    cases hi with
    | false => exact ⟨exA, hwA, mA', by rwa [heEL], by rwa [heHL], haxM, hmAHi, herrMA⟩
    | true => exact ⟨exB, hwB, mB', by rwa [heEH], by rwa [heHH], hbxM, hmBHi, herrMB⟩

/-- Rule: packed `fma.rn{.ftz}.f32x2` preserving BOTH `ShiftLaneHolds` and `ShiftMagLaneHolds`. -/
theorem rule_shift_lane_ffma_f32x2 {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} (hrnd : m.rnd = none) (hsat : m.sat = false)
    {a b c : SymTerm} {aL aH bL bH cL cH oL oH : DyEst}
    {mAL mAH mBL mBH mCL mCH mOutL mOutH : MagDyEst}
    (hchkDL : checkFfma .fp32 m.ftz false aL bL cL oL = true)
    (hchkDH : checkFfma .fp32 m.ftz false aH bH cH oH = true)
    (hchkML : checkMagFfma .fp32 m.ftz mAL mBL mCL mOutL = true)
    (hchkMH : checkMagFfma .fp32 m.ftz mAH mBH mCH mOutH = true)
    (haD : ShiftLaneHolds sites (aL, aH) unspecified envS envHw M0 .f32x2 a)
    (hbD : ShiftLaneHolds sites (bL, bH) unspecified envS envHw M0 .f32x2 b)
    (hcD : ShiftLaneHolds sites (cL, cH) unspecified envS envHw M0 .f32x2 c)
    (haM : ShiftMagLaneHolds sites mAL mAH unspecified envS envHw M0 .f32x2 a)
    (hbM : ShiftMagLaneHolds sites mBL mBH unspecified envS envHw M0 .f32x2 b)
    (hcM : ShiftMagLaneHolds sites mCL mCH unspecified envS envHw M0 .f32x2 c) :
    ShiftLaneHolds sites (oL, oH) unspecified envS envHw M0 .f32x2 (.app3 (.ffma m .f32x2) a b c) ∧
    ShiftMagLaneHolds sites mOutL mOutH unspecified envS envHw M0 .f32x2 (.app3 (.ffma m .f32x2) a b c) := by
  have hnm : readsMath (.app3 (.ffma m .f32x2) a b c) = false := rfl
  have hCheckFfmaNN : ∀ {ea eb ec eo : DyEst}, checkFfma .fp32 m.ftz false ea eb ec eo = true →
      (0 : 𝕜) ≤ eo.rel.toField ∧ (0 : 𝕜) ≤ eo.abs.toField := by
    intro ea eb ec eo hck
    unfold checkFfma at hck; dsimp only at hck
    cases hp : propagateArithDy .mul false (ea.flush .fp32 m.ftz) (eb.flush .fp32 m.ftz) with
    | none => simp [hp] at hck
    | some qp =>
      obtain ⟨relP, absP, loP, hiP⟩ := qp
      rw [hp] at hck; dsimp only at hck
      cases ha' : propagateArithDy .add false ⟨relP, absP, loP, hiP⟩ (ec.flush .fp32 m.ftz) with
      | none => simp [ha'] at hck
      | some qa =>
        obtain ⟨rel, abs, lo, hi⟩ := qa
        rw [ha'] at hck
        unfold checkFit at hck
        dsimp only at hck
        cases hz : (lo.m == 0 && hi.m == 0 && abs.m == 0)
        · simp only [hz, Bool.false_eq_true, ↓reduceIte, DyEst.leWeaken, Bool.and_eq_true] at hck
          exact ⟨Dy.nonneg_sound hck.2.1.1.1.1.1, Dy.nonneg_sound hck.2.1.1.1.1.2⟩
        · simp only [hz, ↓reduceIte, DyEst.leWeaken, Bool.and_eq_true] at hck
          exact ⟨Dy.nonneg_sound hck.1.1.1.1.1, Dy.nonneg_sound hck.1.1.1.1.2⟩
  have hCheckMagNN : ∀ {ma mb mc mo : MagDyEst}, checkMagFfma .fp32 m.ftz ma mb mc mo = true →
      (0 : 𝕜) ≤ mo.mag.toField ∧ (0 : 𝕜) ≤ mo.abs.toField ∧ (0 : 𝕜) ≤ mo.magHi.toField := by
    intro ma mb mc mo hck
    unfold checkMagFfma checkMagFit at hck
    simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hck
    exact ⟨Dy.nonneg_sound hck.2.1.1.1.1.1, Dy.nonneg_sound hck.2.1.1.1.1.2, Dy.nonneg_sound hck.2.1.1.1.2⟩
  have hchkL0 := hCheckFfmaNN hchkDL
  have hchkH0 := hCheckFfmaNN hchkDH
  have hmL0 := hCheckMagNN hchkML
  have hmH0 := hCheckMagNN hchkMH
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal sites unspecified envS envHw M0 (.app3 (.ffma m .f32x2) a b c) = some vE →
      ∃ va vb vc : Val 𝕜,
        shiftVal sites unspecified envS envHw M0 a = some va ∧
        shiftVal sites unspecified envS envHw M0 b = some vb ∧
        shiftVal sites unspecified envS envHw M0 c = some vc ∧
        Fn3.evalVal (.ffma m .f32x2) va vb vc = some vE := by
    intro vE hvE
    exact shiftVal_ffma_some hnm hvE
  have hExactLanes : ∀ va vb vc vE : Val 𝕜,
      Fn3.evalVal (.ffma m .f32x2) va vb vc = some vE →
      ∀ (hi : Bool) (xa xb xc : 𝕜),
        FP.elem .f32x2 hi va = some (xa : ExtReal 𝕜) →
        FP.elem .f32x2 hi vb = some (xb : ExtReal 𝕜) →
        FP.elem .f32x2 hi vc = some (xc : ExtReal 𝕜) →
        FP.elem .f32x2 hi vE = some ((xa * xb + xc : 𝕜) : ExtReal 𝕜) := by
    intro va vb vc vE hfn hi xa xb xc hfa hfb hfc
    rw [evalVal_ffma_exact m hsat .f32x2 va vb vc] at hfn
    unfold FP.exactLanes at hfn
    simp only [FTy.packed, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hfn
    obtain ⟨elL, helL, elH, helH, rfl⟩ := hfn
    cases hi with
    | false =>
      obtain ⟨_, h1, _, h2, _, h3, helL⟩ := helL
      rw [hfa, Option.some.injEq] at h1; rw [hfb, Option.some.injEq] at h2; rw [hfc, Option.some.injEq] at h3
      subst h1; subst h2; subst h3
      simp only [FP.fma, FP.mul, FP.add] at helL
      injection helL with helL
      rw [← helL]; simp [FP.elem, FTy.packed, FTy.fmt, Val.half, FP.ofVal]
    | true =>
      obtain ⟨_, h1, _, h2, _, h3, helH⟩ := helH
      rw [hfa, Option.some.injEq] at h1; rw [hfb, Option.some.injEq] at h2; rw [hfc, Option.some.injEq] at h3
      subst h1; subst h2; subst h3
      simp only [FP.fma, FP.mul, FP.add] at helH
      injection helH with helH
      rw [← helH]; simp [FP.elem, FTy.packed, FTy.fmt, Val.half, FP.ofVal]
  have hHwFma : ∀ (vaH vbH vcH : Val 𝕜) (rL rH : 𝕜)
      (aL bL cL aH bH cH : 𝕜),
      a.hwVal unspecified envHw M0 = some vaH →
      b.hwVal unspecified envHw M0 = some vbH →
      c.hwVal unspecified envHw M0 = some vcH →
      FP.elem .f32x2 false vaH = some (aL : ExtReal 𝕜) →
      FP.elem .f32x2 false vbH = some (bL : ExtReal 𝕜) →
      FP.elem .f32x2 false vcH = some (cL : ExtReal 𝕜) →
      FP.elem .f32x2 true vaH = some (aH : ExtReal 𝕜) →
      FP.elem .f32x2 true vbH = some (bH : ExtReal 𝕜) →
      FP.elem .f32x2 true vcH = some (cH : ExtReal 𝕜) →
      FP.fit .f32x2 { ftz := m.ftz }
        (ExtReal.map (roundBy .fp32 none) ((flushVal .fp32 m.ftz aL * flushVal .fp32 m.ftz bL + flushVal .fp32 m.ftz cL : 𝕜) : ExtReal 𝕜)) =
        some (rL : ExtReal 𝕜) →
      FP.fit .f32x2 { ftz := m.ftz }
        (ExtReal.map (roundBy .fp32 none) ((flushVal .fp32 m.ftz aH * flushVal .fp32 m.ftz bH + flushVal .fp32 m.ftz cH : 𝕜) : ExtReal 𝕜)) =
        some (rH : ExtReal 𝕜) →
      (SymTerm.app3 (.ffma m .f32x2) a b c).hwVal unspecified envHw M0 =
        some (.pair (.num .fp32 rL) (.num .fp32 rH)) := by
    intro vaH vbH vcH rL rH aL bL cL aH bH cH hvaH hvbH hvcH haL hbL hcL haH hbH hcH hfitL hfitH
    simp only [SymTerm.hwVal, hvaH, hvbH, hvcH, Option.bind_eq_bind, Option.bind_some]
    apply fn3_hwEvalWithInf_of_some
    simp only [Fn3.hwEval, hwLanes_packed .f32x2 m _ rfl, hsat, Bool.false_eq_true, ↓reduceIte,
      haL, hbL, hcL, haH, hbH, hcH, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Option.pure_def, flushIn_coe, FP.fma, FP.mul, FP.add]
    rw [hwFit_eq_ftz_nearest .f32x2 (Or.inl hrnd)]
    unfold hwFit
    dsimp only [FTy.fmt]
    rw [hfitL, Option.bind_some, hfitH, Option.map_some]
  have hLaneDy : ∀ {ea eb ec eo : DyEst} {x xHw y yHw z zHw : 𝕜},
      checkFfma .fp32 m.ftz false ea eb ec eo = true →
      (0 : 𝕜) ≤ ea.rel.toField → (0 : 𝕜) ≤ ea.abs.toField →
      (0 : 𝕜) ≤ eb.rel.toField → (0 : 𝕜) ≤ eb.abs.toField →
      (0 : 𝕜) ≤ ec.rel.toField → (0 : 𝕜) ≤ ec.abs.toField →
      ea.lo.toField ≤ x → x ≤ ea.hi.toField → |xHw - x| ≤ ea.rel.toField * |x| + ea.abs.toField →
      eb.lo.toField ≤ y → y ≤ eb.hi.toField → |yHw - y| ≤ eb.rel.toField * |y| + eb.abs.toField →
      ec.lo.toField ≤ z → z ≤ ec.hi.toField → |zHw - z| ≤ ec.rel.toField * |z| + ec.abs.toField →
      ∃ rHw : 𝕜,
        FP.fit .f32x2 { ftz := m.ftz }
          (ExtReal.map (roundBy .fp32 none) ((flushVal .fp32 m.ftz xHw * flushVal .fp32 m.ftz yHw + flushVal .fp32 m.ftz zHw : 𝕜) : ExtReal 𝕜)) =
          some (rHw : ExtReal 𝕜) ∧
        eo.lo.toField ≤ x * y + z ∧ x * y + z ≤ eo.hi.toField ∧
        |rHw - (x * y + z)| ≤ eo.rel.toField * |x * y + z| + eo.abs.toField := by
    intro ea eb ec eo x xHw y yHw z zHw hck haR haA hbR hbA hcR hcA hxLo hxHi hxE hyLo hyHi hyE hzLo hzHi hzE
    unfold checkFfma at hck; dsimp only at hck
    cases hp : propagateArithDy .mul false (ea.flush .fp32 m.ftz) (eb.flush .fp32 m.ftz) with
    | none => simp [hp] at hck
    | some qp =>
      obtain ⟨relP, absP, loP, hiP⟩ := qp
      rw [hp] at hck; dsimp only at hck
      cases ha' : propagateArithDy .add false ⟨relP, absP, loP, hiP⟩ (ec.flush .fp32 m.ftz) with
      | none => simp [ha'] at hck
      | some qa =>
        obtain ⟨rel, abs, lo, hi⟩ := qa
        rw [ha'] at hck
        have hflX := DyEst.flush_sound .fp32 m.ftz haR haA hxLo hxHi hxE
        have hflY := DyEst.flush_sound .fp32 m.ftz hbR hbA hyLo hyHi hyE
        have hflZ := DyEst.flush_sound .fp32 m.ftz hcR hcA hzLo hzHi hzE
        obtain ⟨p, pHw, hmulE, hmulH, hpLo, hpHi, hpE⟩ :=
          propagateArithDy_sound hp hflX.1 hflX.2.1 hflY.1 hflY.2.1 hflX.2.2.1 hflX.2.2.2.1
            hflY.2.2.1 hflY.2.2.2.1 hflX.2.2.2.2 hflY.2.2.2.2 (by intro h; cases h)
        have hpR0 : (0 : 𝕜) ≤ relP.toField := by
          simp only [propagateArithDy, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, -, -, -⟩ := hp
          simp only [Dy.toField_add, Dy.toField_mul]; positivity [hflX.1, hflY.1]
        have hpA0 : (0 : 𝕜) ≤ absP.toField := by
          simp only [propagateArithDy, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, rfl, -, -⟩ := hp
          have hs1 : (0 : 𝕜) ≤ (ea.flush .fp32 m.ftz).size.toField :=
            le_trans (abs_nonneg x) (DyEst.abs_le_size hflX.2.2.1 hflX.2.2.2.1)
          have hs2 : (0 : 𝕜) ≤ (eb.flush .fp32 m.ftz).size.toField :=
            le_trans (abs_nonneg y) (DyEst.abs_le_size hflY.2.2.1 hflY.2.2.2.1)
          simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one]; positivity [hflX.1, hflX.2.1, hflY.1, hflY.2.1]
        obtain ⟨s, sHw, haddE, haddH, hsLo, hsHi, hsE⟩ :=
          propagateArithDy_sound ha' hpR0 hpA0 hflZ.1 hflZ.2.1 hpLo hpHi hflZ.2.2.1 hflZ.2.2.2.1
            hpE hflZ.2.2.2.2 (by intro h; cases h)
        have hpEq : p = x * y := by
          simp only [FP.bin, FP.mul, Option.some.injEq] at hmulE
          exact (ExtReal.coe_injective hmulE).symm
        have hpHwEq : pHw = flushVal .fp32 m.ftz xHw * flushVal .fp32 m.ftz yHw := by
          simp only [FP.bin, FP.mul, Option.some.injEq] at hmulH
          exact (ExtReal.coe_injective hmulH).symm
        have hsEq : s = x * y + z := by
          simp only [FP.bin, FP.add, Option.some.injEq] at haddE
          rw [← ExtReal.coe_injective haddE, hpEq]
        have hsHwEq : sHw = flushVal .fp32 m.ftz xHw * flushVal .fp32 m.ftz yHw + flushVal .fp32 m.ftz zHw := by
          simp only [FP.bin, FP.add, Option.some.injEq] at haddH
          rw [← ExtReal.coe_injective haddH, hpHwEq]
        obtain ⟨_, _, rHw, hrHw, hoLo, hoHi, hoE⟩ := checkFit_sound .f32x2 hck hsLo hsHi hsE
        rw [hsEq] at hoLo hoHi hoE
        rw [hsHwEq] at hrHw
        exact ⟨rHw, hrHw, hoLo, hoHi, hoE⟩
  constructor
  · refine ⟨fun hi => by cases hi <;> [exact hchkL0; exact hchkH0], fun vE hvE => ?_⟩
    obtain ⟨va, vb, vc, hva, hvb, hvc, hfn⟩ := hCommon vE hvE
    obtain ⟨vaH, hvaH, hlA⟩ := haD.2 va hva
    obtain ⟨vbH, hvbH, hlB⟩ := hbD.2 vb hvb
    obtain ⟨vcH, hvcH, hlC⟩ := hcD.2 vc hvc
    obtain ⟨xAL, hAL, hEA_L, hHA_L, hloAL, hhiAL, herrAL⟩ := hlA false
    obtain ⟨xBL, hBL, hEB_L, hHB_L, hloBL, hhiBL, herrBL⟩ := hlB false
    obtain ⟨xCL, hCL, hEC_L, hHC_L, hloCL, hhiCL, herrCL⟩ := hlC false
    obtain ⟨xAH, hAH, hEA_H, hHA_H, hloAH, hhiAH, herrAH⟩ := hlA true
    obtain ⟨xBH, hBH, hEB_H, hHB_H, hloBH, hhiBH, herrBH⟩ := hlB true
    obtain ⟨xCH, hCH, hEC_H, hHC_H, hloCH, hhiCH, herrCH⟩ := hlC true
    obtain ⟨rL, hfitL, hloOL, hhiOL, herrOL⟩ := hLaneDy hchkDL
      (haD.1 false).1 (haD.1 false).2 (hbD.1 false).1 (hbD.1 false).2 (hcD.1 false).1 (hcD.1 false).2
      hloAL hhiAL herrAL hloBL hhiBL herrBL hloCL hhiCL herrCL
    obtain ⟨rH, hfitH, hloOH, hhiOH, herrOH⟩ := hLaneDy hchkDH
      (haD.1 true).1 (haD.1 true).2 (hbD.1 true).1 (hbD.1 true).2 (hcD.1 true).1 (hcD.1 true).2
      hloAH hhiAH herrAH hloBH hhiBH herrBH hloCH hhiCH herrCH
    refine ⟨.pair (.num .fp32 rL) (.num .fp32 rH),
      hHwFma vaH vbH vcH rL rH hAL hBL hCL hAH hBH hCH hvaH hvbH hvcH
        hHA_L hHB_L hHC_L hHA_H hHB_H hHC_H hfitL hfitH,
      fun hi => ?_⟩
    cases hi with
    | false =>
      exact ⟨xAL * xBL + xCL, rL, hExactLanes va vb vc vE hfn false xAL xBL xCL hEA_L hEB_L hEC_L,
        by simp [FP.elem, FTy.packed, FTy.fmt, Val.half, FP.ofVal], hloOL, hhiOL, herrOL⟩
    | true =>
      exact ⟨xAH * xBH + xCH, rH, hExactLanes va vb vc vE hfn true xAH xBH xCH hEA_H hEB_H hEC_H,
        by simp [FP.elem, FTy.packed, FTy.fmt, Val.half, FP.ofVal], hloOH, hhiOH, herrOH⟩
  · refine ⟨hmL0.1, hmL0.2.1, hmL0.2.2, hmH0.1, hmH0.2.1, hmH0.2.2, fun vE hvE => ?_⟩
    obtain ⟨va, vb, vc, hva, hvb, hvc, hfn⟩ := hCommon vE hvE
    obtain ⟨vaH, hvaH, hlA⟩ := haM.2.2.2.2.2.2 va hva
    obtain ⟨vbH, hvbH, hlB⟩ := hbM.2.2.2.2.2.2 vb hvb
    obtain ⟨vcH, hvcH, hlC⟩ := hcM.2.2.2.2.2.2 vc hvc
    obtain ⟨xAL, hAL, mAL', hEA_L, hHA_L, haxML, hmAHiL, herrML⟩ := hlA false
    obtain ⟨xBL, hBL, mBL', hEB_L, hHB_L, hbxML, hmBHiL, herrMBL⟩ := hlB false
    obtain ⟨xCL, hCL, mCL', hEC_L, hHC_L, hcxML, hmCHiL, herrMCL⟩ := hlC false
    obtain ⟨xAH, hAH, mAH', hEA_H, hHA_H, haxMH, hmAHiH, herrMH⟩ := hlA true
    obtain ⟨xBH, hBH, mBH', hEB_H, hHB_H, hbxMH, hmBHiH, herrMBH⟩ := hlB true
    obtain ⟨xCH, hCH, mCH', hEC_H, hHC_H, hcxMH, hmCHiH, herrMCH⟩ := hlC true
    have hLaneMag : ∀ {mA mB mC mO : MagDyEst} {xA hA mA' xB hB mB' xC hC mC' : 𝕜},
        checkMagFfma .fp32 m.ftz mA mB mC mO = true →
        (0 : 𝕜) ≤ mA.mag.toField → (0 : 𝕜) ≤ mA.abs.toField → (0 : 𝕜) ≤ mA.magHi.toField →
        (0 : 𝕜) ≤ mB.mag.toField → (0 : 𝕜) ≤ mB.abs.toField → (0 : 𝕜) ≤ mB.magHi.toField →
        (0 : 𝕜) ≤ mC.mag.toField → (0 : 𝕜) ≤ mC.abs.toField → (0 : 𝕜) ≤ mC.magHi.toField →
        |xA| ≤ mA' → mA' ≤ mA.magHi.toField → |hA - xA| ≤ mA.mag.toField * mA' + mA.abs.toField →
        |xB| ≤ mB' → mB' ≤ mB.magHi.toField → |hB - xB| ≤ mB.mag.toField * mB' + mB.abs.toField →
        |xC| ≤ mC' → mC' ≤ mC.magHi.toField → |hC - xC| ≤ mC.mag.toField * mC' + mC.abs.toField →
        ∃ (rHw M : 𝕜),
          FP.fit .f32x2 { ftz := m.ftz }
            (ExtReal.map (roundBy .fp32 none) ((flushVal .fp32 m.ftz hA * flushVal .fp32 m.ftz hB + flushVal .fp32 m.ftz hC : 𝕜) : ExtReal 𝕜)) =
            some (rHw : ExtReal 𝕜) ∧
          |xA * xB + xC| ≤ M ∧ M ≤ mO.magHi.toField ∧
          |rHw - (xA * xB + xC)| ≤ mO.mag.toField * M + mO.abs.toField := by
      intro mA mB mC mO xA hA mA' xB hB mB' xC hC mC' hck
        hAm hAa hAh hBm hBa hBh hCm hCa hCh
        hxM hMA hxE hyM hMB hyE hzM hMC hzE
      unfold checkMagFfma at hck
      obtain ⟨hfxM, hfxA, hMxHi', hfxE⟩ := magFlush_sound .fp32 m.ftz hAm hAa hMA hxE
      obtain ⟨hfyM, hfyA, hMyHi', hfyE⟩ := magFlush_sound .fp32 m.ftz hBm hBa hMB hyE
      obtain ⟨hfzM, hfzA, hMzHi', hfzE⟩ := magFlush_sound .fp32 m.ftz hCm hCa hMC hzE
      have hMx0 : 0 ≤ mA' := le_trans (abs_nonneg _) hxM
      have hMy0 : 0 ≤ mB' := le_trans (abs_nonneg _) hyM
      have hMz0 : 0 ≤ mC' := le_trans (abs_nonneg _) hzM
      set af := mA.flush .fp32 m.ftz
      set bf := mB.flush .fp32 m.ftz
      set cf := mC.flush .fp32 m.ftz
      set m1 := af.mag.add (bf.mag.add (af.mag.mul bf.mag))
      set a1 := (af.abs.mul bf.magHi).add ((bf.abs.mul af.magHi).add
        (((af.mag.mul bf.abs).mul af.magHi).add (((bf.mag.mul af.abs).mul bf.magHi).add (af.abs.mul bf.abs))))
      have hmulCar : |(flushVal .fp32 m.ftz hA * flushVal .fp32 m.ftz hB) - (xA * xB)| ≤
          m1.toField * (mA' * mB') + a1.toField := by
        simp only [m1, a1, Dy.toField_add, Dy.toField_mul]
        have hbase := abs_mul_sub_mul_le xA xB (flushVal .fp32 m.ftz hA) (flushVal .fp32 m.ftz hB)
        have h1 : |xB| * |flushVal .fp32 m.ftz hA - xA| ≤ mB' * (af.mag.toField * mA' + af.abs.toField) :=
          mul_le_mul hyM hfxE (abs_nonneg _) hMy0
        have h2 : |xA| * |flushVal .fp32 m.ftz hB - xB| ≤ mA' * (bf.mag.toField * mB' + bf.abs.toField) :=
          mul_le_mul hxM hfyE (abs_nonneg _) hMx0
        have h3 : |flushVal .fp32 m.ftz hA - xA| * |flushVal .fp32 m.ftz hB - xB| ≤
            (af.mag.toField * mA' + af.abs.toField) * (bf.mag.toField * mB' + bf.abs.toField) :=
          mul_le_mul hfxE hfyE (abs_nonneg _) (by positivity)
        have h4 : af.abs.toField * mB' ≤ af.abs.toField * bf.magHi.toField := mul_le_mul_of_nonneg_left hMyHi' hfxA
        have h5 : bf.abs.toField * mA' ≤ bf.abs.toField * af.magHi.toField := mul_le_mul_of_nonneg_left hMxHi' hfyA
        have h6 : af.mag.toField * bf.abs.toField * mA' ≤ af.mag.toField * bf.abs.toField * af.magHi.toField :=
          mul_le_mul_of_nonneg_left hMxHi' (mul_nonneg hfxM hfyA)
        have h7 : bf.mag.toField * af.abs.toField * mB' ≤ bf.mag.toField * af.abs.toField * bf.magHi.toField :=
          mul_le_mul_of_nonneg_left hMyHi' (mul_nonneg hfyM hfxA)
        have hexp :
            mB' * (af.mag.toField * mA' + af.abs.toField) +
            mA' * (bf.mag.toField * mB' + bf.abs.toField) +
            (af.mag.toField * mA' + af.abs.toField) * (bf.mag.toField * mB' + bf.abs.toField) =
            (af.mag.toField + (bf.mag.toField + af.mag.toField * bf.mag.toField)) * (mA' * mB') +
            af.abs.toField * mB' + bf.abs.toField * mA' +
            af.mag.toField * bf.abs.toField * mA' + bf.mag.toField * af.abs.toField * mB' +
            af.abs.toField * bf.abs.toField := by ring
        linarith only [hbase, h1, h2, h3, h4, h5, h6, h7, hexp]
      have hcar : |(flushVal .fp32 m.ftz hA * flushVal .fp32 m.ftz hB + flushVal .fp32 m.ftz hC) - (xA * xB + xC)| ≤
          (m1.max cf.mag).toField * (mA' * mB' + mC') + (a1.add cf.abs).toField := by
        have htri : |(flushVal .fp32 m.ftz hA * flushVal .fp32 m.ftz hB + flushVal .fp32 m.ftz hC) - (xA * xB + xC)| ≤
            |flushVal .fp32 m.ftz hA * flushVal .fp32 m.ftz hB - xA * xB| + |flushVal .fp32 m.ftz hC - xC| := by
          rw [show (flushVal .fp32 m.ftz hA * flushVal .fp32 m.ftz hB + flushVal .fp32 m.ftz hC) - (xA * xB + xC) =
              (flushVal .fp32 m.ftz hA * flushVal .fp32 m.ftz hB - xA * xB) + (flushVal .fp32 m.ftz hC - xC) by ring]
          exact abs_add_le _ _
        have h1 := mul_le_mul_of_nonneg_right (le_max_left (m1.toField : 𝕜) cf.mag.toField) (mul_nonneg hMx0 hMy0)
        have h2 := mul_le_mul_of_nonneg_right (le_max_right (m1.toField : 𝕜) cf.mag.toField) hMz0
        have hEnd : max m1.toField cf.mag.toField * (mA' * mB' + mC') + (a1.toField + cf.abs.toField) =
            (m1.max cf.mag).toField * (mA' * mB' + mC') + (a1.add cf.abs).toField :=
          congrArg₂ (· + ·) (congrArg (· * _) (Dy.toField_max m1 cf.mag).symm) (Dy.toField_add a1 cf.abs).symm
        linarith only [htri, hmulCar, hfzE, h1, h2, hEnd]
      have hMprod : |xA * xB + xC| ≤ mA' * mB' + mC' := by
        have := abs_add_le (xA * xB) xC
        have hxy : |xA * xB| ≤ mA' * mB' := by rw [abs_mul]; exact mul_le_mul hxM hyM (abs_nonneg xB) hMx0
        linarith
      have hMhiProd : mA' * mB' + mC' ≤ ((af.magHi.mul bf.magHi).add cf.magHi).toField := by
        rw [Dy.toField_add, Dy.toField_mul]
        have := mul_le_mul hMxHi' hMyHi' hMy0 (hMx0.trans hMxHi')
        linarith
      obtain ⟨_, _, _, rHw, hrHw, hwM, hMle, hrE⟩ := checkMagFit_sound .f32x2 hck hMprod hMhiProd hcar
      exact ⟨rHw, mA' * mB' + mC', hrHw, hwM, hMle, hrE⟩
    obtain ⟨rL, ML, hfitL, hExML, hMhiL, herrOL⟩ := hLaneMag hchkML
      haM.1 haM.2.1 haM.2.2.1 hbM.1 hbM.2.1 hbM.2.2.1 hcM.1 hcM.2.1 hcM.2.2.1
      haxML hmAHiL herrML hbxML hmBHiL herrMBL hcxML hmCHiL herrMCL
    obtain ⟨rH, MH, hfitH, hExMH, hMhiH, herrOH⟩ := hLaneMag hchkMH
      haM.2.2.2.1 haM.2.2.2.2.1 haM.2.2.2.2.2.1
      hbM.2.2.2.1 hbM.2.2.2.2.1 hbM.2.2.2.2.2.1
      hcM.2.2.2.1 hcM.2.2.2.2.1 hcM.2.2.2.2.2.1
      haxMH hmAHiH herrMH hbxMH hmBHiH herrMBH hcxMH hmCHiH herrMCH
    refine ⟨.pair (.num .fp32 rL) (.num .fp32 rH),
      hHwFma vaH vbH vcH rL rH hAL hBL hCL hAH hBH hCH hvaH hvbH hvcH
        hHA_L hHB_L hHC_L hHA_H hHB_H hHC_H hfitL hfitH,
      fun hi => ?_⟩
    cases hi with
    | false =>
      exact ⟨xAL * xBL + xCL, rL, ML, hExactLanes va vb vc vE hfn false xAL xBL xCL hEA_L hEB_L hEC_L,
        by simp [FP.elem, FTy.packed, FTy.fmt, Val.half, FP.ofVal], hExML, hMhiL, herrOL⟩
    | true =>
      exact ⟨xAH * xBH + xCH, rH, MH, hExactLanes va vb vc vE hfn true xAH xBH xCH hEA_H hEB_H hEC_H,
        by simp [FP.elem, FTy.packed, FTy.fmt, Val.half, FP.ofVal], hExMH, hMhiH, herrOH⟩

/-- Rule: 1-step unfold of a non-recursive packed `f32x2` fold call
`carried site c r tArg (.const (n + 1))` into `f.update` at iteration `n`, for `d = 0`. -/
theorem rule_shift_lane_carried_step1 {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {f : FoldSummary} (hf : f ∈ S.folds)
    (hth : f.thread = .var .tid) (hdep : f.depth = 0)
    {n : Nat}
    (htrips : ∀ tv : ℤ, ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 0 tv n) M0) = some (.int m) → (n : ℤ) < m)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    {lanes : DyEst × DyEst} {mL mH : MagDyEst}
    (hupd : ∀ tv : ℤ,
      ShiftLaneHolds S.shiftSites lanes unspecified (envAt envS0 0 tv n) (envAt envHw0 0 tv n) M0 .f32x2 f.update ∧
      ShiftMagLaneHolds S.shiftSites mL mH unspecified (envAt envS0 0 tv n) (envAt envHw0 0 tv n) M0 .f32x2 f.update) :
    ShiftLaneHolds S.shiftSites lanes unspecified envS envHw M0 .f32x2
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (.const ((n : ℤ) + 1))) ∧
    ShiftMagLaneHolds S.shiftSites mL mH unspecified envS envHw M0 .f32x2
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (.const ((n : ℤ) + 1))) := by
  have h0 := hupd 0
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0
        (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (.const ((n : ℤ) + 1))) = some vE →
      ∃ tv : ℤ,
        shiftVal S.shiftSites unspecified (envAt envS0 0 tv n) (envAt envHw0 0 tv n) M0 f.update = some vE ∧
        (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg (.const ((n : ℤ) + 1))).hwVal unspecified envHw M0 =
          f.update.hwVal unspecified (envAt envHw0 0 tv n) M0 := by
    intro vE hvE
    obtain ⟨vt, vk, hvt, hvk, hfn⟩ := shiftVal_app2_some (sites := S.shiftSites) rfl hvE
    have hvkEq : vk = .int ((n : ℤ) + 1) := by
      simp [shiftVal, readExpShift, shiftEvalVal] at hvk; exact hvk.symm
    subst hvkEq
    cases vt with
    | int tv =>
      have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
      have htHw : tArg.hwVal unspecified envHw M0 = some (.int tv) := by
        rw [hwVal_eq_evalVal unspecified envHw M0 tArg htNoR, ← htEq]; exact hvt
      have hfnS : envS (.carriedAt f.site f.reg.1 f.reg.2 tv ((n : ℤ) + 1)) = some vE := by
        simpa [Fn2.evalVal, Fn2.isData] using hfn
      rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv ((n : ℤ) + 1)) rfl] at hfnS
      have hfrS := (hshRuns.2.2.2 f hf hth tv).2 (n : ℤ) (Nat.cast_nonneg n) (by simpa [hdep] using htrips tv)
      have hfrH := ((hruns.2.2.1 f hf hth tv).2.2 (n : ℤ) (Nat.cast_nonneg n) (by simpa [hdep] using htrips tv)).2
      simp only [hdep, foldKey] at hfrS hfrH
      refine ⟨tv, by rw [← hfrS]; exact hfnS, ?_⟩
      simp only [SymTerm.hwVal, htHw, Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond]
      rw [hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv ((n : ℤ) + 1)) rfl, hfrH]
      cases SymTerm.hwVal unspecified (envAt envHw0 0 tv ↑n) M0 f.update <;> rfl
    | _ => simp [Fn2.evalVal] at hfn
  constructor
  · refine ⟨h0.1.1, fun vE hvE => ?_⟩
    obtain ⟨tv, hvUpd, hHwEq⟩ := hCommon vE hvE
    obtain ⟨vH, hvH, hlanes⟩ := (hupd tv).1.2 vE hvUpd
    exact ⟨vH, by rw [hHwEq]; exact hvH, hlanes⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, hvUpd, hHwEq⟩ := hCommon vE hvE
    obtain ⟨vH, hvH, hlanes⟩ := (hupd tv).2.2.2.2.2.2.2 vE hvUpd
    exact ⟨vH, by rw [hHwEq]; exact hvH, hlanes⟩

/-- Rule: extract low (`false`) or high (`true`) 32-bit `.fp32` lane from `.f32x2`
`ShiftLaneHolds` + `ShiftMagLaneHolds` via `Fn1.lo .b64` / `Fn1.hi .b64`. -/
theorem rule_shift_half64_of_lane {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (isHi : Bool) {u : SymTerm} {lanes : DyEst × DyEst} {mL mH : MagDyEst}
    (huD : ShiftLaneHolds sites lanes unspecified envS envHw M0 .f32x2 u)
    (huM : ShiftMagLaneHolds sites mL mH unspecified envS envHw M0 .f32x2 u) :
    ShiftDyHolds sites (if isHi then lanes.2 else lanes.1) unspecified envS envHw M0 .fp32
      (.app1 (half64Op isHi) u) ∧
    ShiftMagHolds sites (if isHi then mH else mL) unspecified envS envHw M0 .fp32
      (.app1 (half64Op isHi) u) := by
  have hhalfNm : readsMath (.app1 (half64Op isHi) u) = false := by cases isHi <;> rfl
  have hhalfNs : isShiftSiteNode sites (.app1 (half64Op isHi) u) = false := by cases isHi <;> rfl
  have hElemHalf : ∀ (w r : Val 𝕜),
      Fn1.evalVal M0 (half64Op isHi) w = some r →
      FP.ofVal (𝕜 := 𝕜) .fp32 r = FP.elem .f32x2 isHi w := by
    intro w r hr
    rw [elem_f32x2_eq_half64 M0 isHi w, hr, Option.bind_some]
  have hHwHalf : ∀ (wH : Val 𝕜) (hw : 𝕜),
      u.hwVal unspecified envHw M0 = some wH →
      FP.elem .f32x2 isHi wH = some (hw : ExtReal 𝕜) →
      ∃ rH : Val 𝕜, (SymTerm.app1 (half64Op isHi) u).hwVal unspecified envHw M0 = some rH ∧
        FP.ofVal .fp32 rH = some (hw : ExtReal 𝕜) := by
    intro wH hw hwH hofH
    rw [elem_f32x2_eq_half64 M0 isHi wH] at hofH
    cases hfn : Fn1.evalVal M0 (half64Op isHi) wH with
    | none => simp [hfn] at hofH
    | some rH =>
      simp only [hfn, Option.bind_some] at hofH
      refine ⟨rH, ?_, hofH⟩
      simp only [SymTerm.hwVal, hwH, Option.bind_eq_bind, Option.bind_some]
      rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (half64Op isHi) (half64Op_rounds isHi), hfn]
  constructor
  · have hnn := huD.1 isHi
    simp only [LaneDyEst.lane] at hnn
    refine ⟨hnn.1, hnn.2, fun vE hvE => ?_⟩
    obtain ⟨vu, hvu, hfn⟩ := shiftVal_app1_some hhalfNm hhalfNs hvE
    obtain ⟨vuH, hvuH, hls⟩ := huD.2 vu hvu
    obtain ⟨ex, hw, hofE, hofH, hlo, hhi, herr⟩ := hls isHi
    simp only [LaneDyEst.lane] at hlo hhi herr
    obtain ⟨rH, hrH, hofRH⟩ := hHwHalf vuH hw hvuH hofH
    exact ⟨ex, hw, rH, hrH, by rw [hElemHalf vu vE hfn, hofE], hofRH, hlo, hhi, herr⟩
  · have hmNN : (0 : 𝕜) ≤ (if isHi then mH else mL).mag.toField ∧
        (0 : 𝕜) ≤ (if isHi then mH else mL).abs.toField ∧
        (0 : 𝕜) ≤ (if isHi then mH else mL).magHi.toField := by
      cases isHi
      · exact ⟨huM.1, huM.2.1, huM.2.2.1⟩
      · exact ⟨huM.2.2.2.1, huM.2.2.2.2.1, huM.2.2.2.2.2.1⟩
    refine ⟨hmNN.1, hmNN.2.1, hmNN.2.2, fun vE hvE => ?_⟩
    obtain ⟨vu, hvu, hfn⟩ := shiftVal_app1_some hhalfNm hhalfNs hvE
    obtain ⟨vuH, hvuH, hls⟩ := huM.2.2.2.2.2.2 vu hvu
    obtain ⟨ex, hw, M, hofE, hofH, hExM, hMhi, herr⟩ := hls isHi
    obtain ⟨rH, hrH, hofRH⟩ := hHwHalf vuH hw hvuH hofH
    exact ⟨ex, hw, M, rH, hrH, by rw [hElemHalf vu vE hfn, hofE], hofRH, hExM, hMhi, herr⟩

/-- Rule: calling a packed-lane `familyDef` (`bf16x2`/`f16x2`/`f32x2`) for BOTH `ShiftLaneHolds`
and `ShiftMagLaneHolds`. -/
theorem rule_shift_lane_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {ty : FTy}
    {lanes : DyEst × DyEst} {mL mH : MagDyEst}
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftLaneHolds S.shiftSites lanes unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 ty d.body ∧
      ShiftMagLaneHolds S.shiftSites mL mH unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 ty d.body) :
    ShiftLaneHolds S.shiftSites lanes unspecified envS envHw M0 ty
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) ∧
    ShiftMagLaneHolds S.shiftSites mL mH unspecified envS envHw M0 ty
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  have h0 := hbody 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..)
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0
        (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) = some vE →
      ∃ (tv kv : ℤ) (isv : List ℤ) (_ : isv.length = d.indices.length),
        shiftVal S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
    intro vE hvE
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
    simp only [shiftVal] at htEq hkEq
    rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvE
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : kArg.evalVal envHw M0 with
      | none => simp [htE, hkE] at hvE
      | some vk =>
        cases hiE : iArg.indexInts envS with
        | none => simp [htE, hkE, hiE] at hvE
        | some isv =>
          simp only [htE, hkE, hiE, Option.bind_some] at hvE
          cases vt <;> try (simp at hvE)
          cases vk <;> try (simp at hvE)
          rename_i tv kv
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
          refine ⟨tv, kv, isv, hlen, hvE, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
  constructor
  · refine ⟨h0.1.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, isv, hlen, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨vH, hvH, hlanes⟩ := (hbody tv kv isv hlen).1.2 vE hvB
    exact ⟨vH, by rw [hHwEq]; exact hvH, hlanes⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, isv, hlen, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨vH, hvH, hlanes⟩ := (hbody tv kv isv hlen).2.2.2.2.2.2.2 vE hvB
    exact ⟨vH, by rw [hHwEq]; exact hvH, hlanes⟩

/-! ## 5. Blackwell MXFP8 UE8M0 Scale-Word & `ex2` Replay -/

/-- Every byte `j : Fin 4` of the unsigned 32-bit packed UE8M0 scale word `w` lies in `[loB, hiB]`
under both exact (`shiftVal`) and hardware (`hwVal`) evaluations, with identical integer values. -/
def ShiftScaleWordHolds (sites : List Nat) (loB hiB : Nat) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (w : SymTerm) : Prop :=
  ∀ vExact, shiftVal sites unspecified envS envHw M0 w = some vExact →
    ∃ z : ℤ, vExact = .int z ∧ w.hwVal unspecified envHw M0 = some (.int z) ∧
      0 ≤ z ∧ z < 2 ^ 32 ∧
      ∀ j : Fin 4, (loB : ℤ) ≤ (z / 256 ^ (j : ℕ)) % 256 ∧
        (z / 256 ^ (j : ℕ)) % 256 ≤ (hiB : ℤ)

/-- Decidable check that constant `z` is a 32-bit unsigned word whose 4 bytes all lie in `[loB, hiB]`. -/
def checkConstScaleWord (loB hiB : Nat) (z : ℤ) : Bool :=
  decide (0 ≤ z) && decide (z < 2 ^ 32) &&
  decide ((loB : ℤ) ≤ z % 256) && decide (z % 256 ≤ (hiB : ℤ)) &&
  decide ((loB : ℤ) ≤ (z / 256) % 256) && decide ((z / 256) % 256 ≤ (hiB : ℤ)) &&
  decide ((loB : ℤ) ≤ (z / 65536) % 256) && decide ((z / 65536) % 256 ≤ (hiB : ℤ)) &&
  decide ((loB : ℤ) ≤ (z / 16777216) % 256) && decide ((z / 16777216) % 256 ≤ (hiB : ℤ))

/-- Decidable check that byte input range `ρ` lies inside `[loB, hiB]`. -/
def checkByteRangeIn (loB hiB : Nat) (ρ : Numerics.InputRange) : Bool :=
  !ρ.negInf && decide ((loB : ℚ) ≤ ρ.lo) && decide (ρ.hi ≤ (hiB : ℚ))

/-- Decidable check for widening `[loB, hiB]` to `[loB', hiB']`. -/
def checkScaleWordWeaken (loB hiB loB' hiB' : Nat) : Bool :=
  decide (loB' ≤ loB) && decide (hiB ≤ hiB')

/-- Rule: opaque term (`unknown` / `initShared`) trivially satisfies `ShiftScaleWordHolds`
since `shiftVal` is unconditionally `none`. -/
theorem rule_shift_scaleWord_opaque {sites : List Nat} {loB hiB : Nat}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {t : SymTerm} (hop : isOpaqueTerm t = true) :
    ShiftScaleWordHolds sites loB hiB unspecified envS envHw M0 t := by
  intro vExact hv
  cases t with
  | unknown =>
    simp [shiftVal, readExpShift, shiftEvalVal] at hv
  | app1 f a =>
    cases f <;> simp only [isOpaqueTerm, Bool.false_eq_true] at hop
    rename_i wd
    have hEq : readExpShift sites (.app1 (.initShared wd) a) = .app1 (.initShared wd) (readExpShift sites a) :=
      readExpShift_of_readsMath_false rfl rfl
    simp only [shiftVal, hEq, shiftEvalVal, Option.bind_eq_bind] at hv
    cases hA : shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a) with
    | none => simp [hA] at hv
    | some va =>
      rw [hA, Option.bind_some] at hv
      cases va <;> simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Fn1.instr] at hv
  | _ => simp [isOpaqueTerm] at hop

/-- Rule: constant 32-bit scale word whose 4 bytes all lie in `[loB, hiB]`. -/
theorem rule_shift_scaleWord_const {sites : List Nat} {loB hiB : Nat}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {z : ℤ} (hchk : checkConstScaleWord loB hiB z = true) :
    ShiftScaleWordHolds sites loB hiB unspecified envS envHw M0 (.const z) := by
  simp only [checkConstScaleWord, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hz0, hz32⟩, h0l⟩, h0h⟩, h1l⟩, h1h⟩, h2l⟩, h2h⟩, h3l⟩, h3h⟩ := hchk
  intro vExact hv
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv
  refine ⟨z, hv.symm, rfl, hz0, hz32, fun j => ?_⟩
  fin_cases j <;> simp [h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h]

/-- Rule: read of a packed 32-bit unsigned scale word whose view has `inputByteRange`. -/
theorem rule_shift_scaleWord_read {S : KernelNumericsSummary} {reads : List ReadSummary}
    {loB hiB : Nat} {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads envHw M0) (hsh : EnvShiftAgree envS envHw)
    {r : ReadSummary} (hr : r ∈ reads) {s : SymTerm} (hs : s ∈ readElements r)
    {ρ : Numerics.InputRange} (hρ : S.inputByteRange r.view = some ρ)
    (hse : ShiftExact s) (hchk : checkByteRangeIn loB hiB ρ = true) :
    ShiftScaleWordHolds S.shiftSites loB hiB unspecified envS envHw M0 s := by
  simp only [checkByteRangeIn, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
  obtain ⟨⟨_, hloQ⟩, hhiQ⟩ := hchk
  intro vExact hv
  rw [shiftVal_of_noRounding hsh hse.1 hse.2] at hv
  obtain ⟨z, rfl, hz0, hz32, hbytes⟩ := hreads.2.2.2 r hr s hs ρ hρ vExact hv
  refine ⟨z, rfl, by rw [hwVal_eq_evalVal unspecified envHw M0 s hse.1, hv], hz0, hz32, fun j => ?_⟩
  obtain ⟨hbl, hbh⟩ := hbytes j
  have hloK : ((loB : ℤ) : 𝕜) ≤ (ρ.lo : 𝕜) := by
    have h := Rat.cast_le (K := 𝕜).mpr hloQ
    simpa using h
  have hhiK : (ρ.hi : 𝕜) ≤ ((hiB : ℤ) : 𝕜) := by
    have h := Rat.cast_le (K := 𝕜).mpr hhiQ
    simpa using h
  exact ⟨Int.cast_le.mp (hloK.trans hbl), Int.cast_le.mp (hbh.trans hhiK)⟩

/-- Rule: `selp` with `ShiftExact` condition over two scale-word branches with identical `[loB, hiB]`. -/
theorem rule_shift_scaleWord_selp {sites : List Nat} {loB hiB : Nat}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {c a b : SymTerm} (hse : ShiftExact c)
    (ha : ShiftScaleWordHolds sites loB hiB unspecified envS envHw M0 a)
    (hb : ShiftScaleWordHolds sites loB hiB unspecified envS envHw M0 b) :
    ShiftScaleWordHolds sites loB hiB unspecified envS envHw M0 (.app3 .selp c a b) := by
  intro vExact hv
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hv
  rw [shiftVal_of_noRounding hsh hse.1 hse.2] at hcv
  have hcvHw : c.hwVal unspecified envHw M0 = some cv := by
    rw [hwVal_eq_evalVal unspecified envHw M0 c hse.1, hcv]
  split_ifs at hbr with h1
  · obtain ⟨z, rfl, hhw, hz0, hz32, hbytes⟩ := ha vExact hbr
    exact ⟨z, rfl, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hz0, hz32, hbytes⟩
  · obtain ⟨z, rfl, hhw, hz0, hz32, hbytes⟩ := hb vExact hbr
    exact ⟨z, rfl, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hz0, hz32, hbytes⟩

/-- Rule: widen `[loB, hiB]` to `[loB', hiB']` for `ShiftScaleWordHolds`. -/
theorem rule_shift_scaleWord_weaken {sites : List Nat} {loB hiB loB' hiB' : Nat}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {w : SymTerm}
    (hchk : checkScaleWordWeaken loB hiB loB' hiB' = true)
    (hw : ShiftScaleWordHolds sites loB hiB unspecified envS envHw M0 w) :
    ShiftScaleWordHolds sites loB' hiB' unspecified envS envHw M0 w := by
  simp only [checkScaleWordWeaken, Bool.and_eq_true, decide_eq_true_eq] at hchk
  intro vExact hv
  obtain ⟨z, rfl, hhw, hz0, hz32, hbytes⟩ := hw vExact hv
  refine ⟨z, rfl, hhw, hz0, hz32, fun j => ?_⟩
  obtain ⟨hl, hh⟩ := hbytes j
  omega

/-- Rule: hoisted scale-word `wgElemOf` call under arbitrary nested `bindBound` environments. -/
theorem rule_shift_scaleWord_wgCall_nb {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgreeNonBound envS0 envS) (hagH : EnvGlobalAgreeNonBound envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs) {loB hiB : Nat}
    {tArg kArg nArg : SymTerm}
    (ht : ShiftExact tArg) (hk : ShiftExact kArg) (hn : ShiftExact nArg)
    (hbody : ∀ tv kv nv : ℤ,
      ShiftScaleWordHolds S.shiftSites loB hiB unspecified
        (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 d.body) :
    ShiftScaleWordHolds S.shiftSites loB hiB unspecified envS envHw M0
      (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) := by
  intro vExact hvE
  have hrm : readsMath (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) = false := by
    simp [readsMath, readsMath_of_noRounding ht.1, readsMath_of_noRounding hk.1, readsMath_of_noRounding hn.1]
  have hre := readExpShift_of_readsMath_false (sites := S.shiftSites) hrm rfl
  simp only [shiftVal, hre, readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh ht.1 ht.2
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hk.1 hk.2
  have hnEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hn.1 hn.2
  simp only [shiftVal] at htEq hkEq hnEq
  rw [htEq, hkEq, hnEq] at hvE
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hvE
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hvE
    | some vk =>
      cases hnE : nArg.evalVal envHw M0 with
      | none => simp [htE, hkE, hnE] at hvE
      | some vn =>
        simp only [htE, hkE, hnE, Option.bind_some] at hvE
        cases vt <;> try (simp at hvE)
        cases vk <;> try (simp at hvE)
        cases vn <;> try (simp at hvE)
        rename_i tv kv nv
        rw [hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl (fun _ => by simp),
            hshRuns.2.2.1 d hd tv kv nv] at hvE
        obtain ⟨z, rfl, hhwB, hz0, hz32, hbytes⟩ := hbody tv kv nv vExact hvE
        refine ⟨z, rfl, ?_, hz0, hz32, hbytes⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ ht.1, htE,
          hwVal_eq_evalVal _ _ _ _ hk.1, hkE, hwVal_eq_evalVal _ _ _ _ hn.1, hnE,
          Option.bind_eq_bind, Option.bind_some]
        rw [hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl (fun _ => by simp),
            (hruns.2.2.2.1 d hd tv kv nv).2]
        exact hhwB

/-- Rule: hoisted scale-word `readOf` call under arbitrary nested `bindBound` environments. -/
theorem rule_shift_scaleWord_readCall_nb {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgreeNonBound envS0 envS) (hagH : EnvGlobalAgreeNonBound envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs) {loB hiB : Nat}
    {tArg kArg : SymTerm}
    (ht : ShiftExact tArg) (hk : ShiftExact kArg)
    (hbody : ∀ tv kv : ℤ,
      ShiftScaleWordHolds S.shiftSites loB hiB unspecified
        (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 d.body) :
    ShiftScaleWordHolds S.shiftSites loB hiB unspecified envS envHw M0
      (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  intro vExact hvE
  have hrm : readsMath (.app2 (.readOf d.group d.site d.part) tArg kArg) = false := by
    simp [readsMath, readsMath_of_noRounding ht.1, readsMath_of_noRounding hk.1]
  have hre := readExpShift_of_readsMath_false (sites := S.shiftSites) hrm rfl
  simp only [shiftVal, hre, readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh ht.1 ht.2
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hk.1 hk.2
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq] at hvE
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hvE
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hvE
    | some vk =>
      simp only [htE, hkE, Option.bind_some] at hvE
      cases vt <;> try (simp [Fn2.evalVal] at hvE)
      cases vk <;> try (simp [Fn2.evalVal] at hvE)
      rename_i tv kv
      change envS (.readAt d.group d.site d.part tv kv) = some vExact at hvE
      rw [hagS (.readAt d.group d.site d.part tv kv) rfl (fun _ => by simp),
          hshRuns.1 d hd tv kv] at hvE
      obtain ⟨z, rfl, hhwB, hz0, hz32, hbytes⟩ := hbody tv kv vExact hvE
      refine ⟨z, rfl, ?_, hz0, hz32, hbytes⟩
      simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ ht.1, htE,
        hwVal_eq_evalVal _ _ _ _ hk.1, hkE, Option.bind_eq_bind, Option.bind_some,
        Fn2.hwEvalWithInf, Fn2.hwEval]
      rw [hagH (.readHwAt d.group d.site d.part tv kv) rfl (fun _ => by simp),
          (hruns.1 d hd tv kv).2, hhwB]

/-- Rule: hoisted scale-word `familyReadOf` call under arbitrary nested `bindBound` environments. -/
theorem rule_shift_scaleWord_famCall_nb {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgreeNonBound envS0 envS) (hagH : EnvGlobalAgreeNonBound envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {loB hiB : Nat}
    {tArg kArg iArg : SymTerm}
    (ht : ShiftExact tArg) (hk : ShiftExact kArg) (hi : ShiftExact iArg)
    (hiLen : idxListLen iArg = some d.indices.length)
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftScaleWordHolds S.shiftSites loB hiB unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body) :
    ShiftScaleWordHolds S.shiftSites loB hiB unspecified envS envHw M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  intro vExact hvE
  have hrm : readsMath (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) = false := by
    simp [readsMath, readsMath_of_noRounding ht.1, readsMath_of_noRounding hk.1, readsMath_of_noRounding hi.1]
  have hre := readExpShift_of_readsMath_false (sites := S.shiftSites) hrm rfl
  simp only [shiftVal, hre, readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh ht.1 ht.2
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hk.1 hk.2
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hi.1] at hvE
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hvE
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hvE
    | some vk =>
      cases hiE : iArg.indexInts envS with
      | none => simp [htE, hkE, hiE] at hvE
      | some isv =>
        simp only [htE, hkE, hiE, Option.bind_some] at hvE
        cases vt <;> try (simp at hvE)
        cases vk <;> try (simp at hvE)
        rename_i tv kv
        have hlen := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hi.2]
        rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl (fun _ => by simp),
            hshRuns.2.1 d hd tv kv isv hlen] at hvE
        obtain ⟨z, rfl, hhwB, hz0, hz32, hbytes⟩ := hbody tv kv isv hlen vExact hvE
        refine ⟨z, rfl, ?_, hz0, hz32, hbytes⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ ht.1, htE,
          hwVal_eq_evalVal _ _ _ _ hk.1, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
        rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl (fun _ => by simp),
            (hruns.2.1 d hd tv kv isv hlen).2]
        exact hhwB

end

section Ue8m0ScaleReal

/-- Decidable certificate check for a Blackwell UE8M0 scale factor
`ex2.f32(cvt.f32.s32(sub.s32(byte, 127)))` with `byte ∈ [loB, hiB] ⊆ [0, 254]`.
Because `exact = 2^(byte - 127) ≥ 2^-127`, the 2-ULP subnormal absolute error (`≤ 3 · 2^-149`)
is absorbed completely into the relative term (`69 · 2^-26 ≈ 1.03e-6`), leaving `abs = 0`. -/
def checkUe8m0Scale (loB hiB : Nat) (e : DyEst) (m : MagDyEst) : Bool :=
  let relMin : Dy := Dy.mk 69 (-26)
  let loDy : Dy := Dy.mk 1 ((loB : ℤ) - 127)
  let hiDy : Dy := Dy.mk 1 ((hiB : ℤ) - 127)
  decide (loB ≤ hiB) && decide (hiB ≤ 254) &&
  e.valid && m.valid &&
  relMin.le e.rel && Dy.zero.le e.abs && e.lo.le loDy && hiDy.le e.hi &&
  relMin.le m.mag && Dy.zero.le m.abs && hiDy.le m.magHi

private theorem roundEven_intCast_real (k : ℤ) : roundEven (k : ℝ) = k := by
  unfold roundEven
  simp [Int.floor_intCast]

private theorem roundTo_fp32_small_int {n : ℤ} (hn : |n| ≤ 127) :
    roundTo FloatFormat.fp32.p FloatFormat.fp32.emin (n : ℝ) = (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hne
  · simp [roundTo_zero]
  · have hpos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hne)
    have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      exact_mod_cast this
    have hlt128 : |(n : ℝ)| < (2 : ℝ) ^ (7 : ℤ) := by
      have h1 : |(n : ℝ)| ≤ (127 : ℝ) := by exact_mod_cast hn
      linarith
    have hlogGe : (0 : ℤ) ≤ Int.log 2 |(n : ℝ)| := by
      by_contra hlt
      have hle : Int.log 2 |(n : ℝ)| + 1 ≤ 0 := by omega
      have h1 : |(n : ℝ)| < ((2 : ℕ) : ℝ) ^ (Int.log 2 |(n : ℝ)| + 1) :=
        Int.lt_zpow_succ_log_self (by norm_num) |(n : ℝ)|
      simp only [Nat.cast_ofNat] at h1
      have h2 : (2 : ℝ) ^ (Int.log 2 |(n : ℝ)| + 1) ≤ (2 : ℝ) ^ (0 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) hle
      rw [zpow_zero] at h2
      linarith
    have hlogLt : Int.log 2 |(n : ℝ)| < 7 := by
      by_contra hge
      have h1 : ((2 : ℕ) : ℝ) ^ Int.log 2 |(n : ℝ)| ≤ |(n : ℝ)| :=
        Int.zpow_log_le_self (b := 2) (by norm_num) hpos
      simp only [Nat.cast_ofNat] at h1
      have h2 : (2 : ℝ) ^ (7 : ℤ) ≤ (2 : ℝ) ^ Int.log 2 |(n : ℝ)| :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    set e : ℤ := Int.log 2 |(n : ℝ)|
    have hmax : max e FloatFormat.fp32.emin = e := by
      have : FloatFormat.fp32.emin = -126 := by decide
      omega
    have hp : (FloatFormat.fp32.p : ℤ) - 1 = 23 := by decide
    have hulp : ulp FloatFormat.fp32.p FloatFormat.fp32.emin (n : ℝ) = (2 : ℝ) ^ (e - 23) := by
      unfold ulp; rw [hmax, hp]
    set k : ℕ := (23 - e).toNat
    have hk : (k : ℤ) = 23 - e := by omega
    have hulpPos : (0 : ℝ) < (2 : ℝ) ^ (e - 23) := zpow_pos (by norm_num) _
    have hdiv : (n : ℝ) / (2 : ℝ) ^ (e - 23) = ((n * (2 : ℤ) ^ k : ℤ) : ℝ) := by
      rw [div_eq_iff hulpPos.ne']
      push_cast
      rw [mul_assoc, ← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hk]
      simp
    unfold roundTo
    rw [hulp, hdiv, roundEven_intCast_real]
    push_cast
    rw [mul_comm, mul_assoc, ← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hk]
    simp

private theorem ulpAbs_fp32_two_le_three :
    ((ulpAbs .fp32 2 : ℚ) : ℝ) ≤ 3 * (2 : ℝ) ^ (-149 : ℤ) := by
  have hq : ulpAbs .fp32 2 ≤ (3 : ℚ) * (2 : ℚ) ^ (-149 : ℤ) := by
    norm_num [ulpAbs, FloatFormat.fp32, FloatFormat.p, FloatFormat.emin]
  have h := Rat.cast_le (K := ℝ).mpr hq
  push_cast at h
  exact h

private theorem rule_shift_ue8m0_scale_core {sites : List Nat} {loB hiB : Nat}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {e : DyEst} {m : MagDyEst} (hchk : checkUe8m0Scale loB hiB e m = true)
    {byteTerm : SymTerm}
    (hbyte : ∀ vExact, shiftVal sites unspecified envS envHw M0 byteTerm = some vExact →
      ∃ b : ℤ, vExact = .int b ∧ byteTerm.hwVal unspecified envHw M0 = some (.int b) ∧
        (loB : ℤ) ≤ b ∧ b ≤ (hiB : ℤ)) :
    let ex2Term := SymTerm.app1 (.fun1 .ex2 {} .f32)
      (.app1 (.cvtData none {} (.flt .f32) (.int true .w32) .w32 .w32)
        (.app2 (.ibin .sub ⟨.s, .w32⟩) byteTerm (.const 127)))
    ShiftDyHolds sites e unspecified envS envHw M0 .fp32 ex2Term ∧
    ShiftMagHolds sites m unspecified envS envHw M0 .fp32 ex2Term := by
  simp only [checkUe8m0Scale, DyEst.valid, MagDyEst.valid, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hloHi, hhi254⟩, ⟨⟨heR0, heA0⟩, _⟩⟩, ⟨⟨hmM0, hmA0⟩, hmH0⟩⟩,
    hrelE⟩, _⟩, hloE⟩, hhiE⟩, hrelM⟩, _⟩, hhiM⟩ := hchk
  set subTerm := SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩) byteTerm (.const 127)
  set cvtTerm := SymTerm.app1 (.cvtData none {} (.flt .f32) (.int true .w32) .w32 .w32) subTerm
  set ex2Term := SymTerm.app1 (.fun1 .ex2 {} .f32) cvtTerm
  have hSubNm : readsMath subTerm = false := by simp [subTerm, readsMath]
  have hCvtNm : readsMath cvtTerm = false := by simp [cvtTerm, readsMath]
  have hEx2Nm : readsMath ex2Term = false := by simp [ex2Term, cvtTerm, readsMath, SymTerm.log2eMultiple]
  have hEx2Ns : isShiftSiteNode sites ex2Term = false := by simp [ex2Term, isShiftSiteNode]
  have hCvtNs : isShiftSiteNode sites cvtTerm = false := by simp [cvtTerm, isShiftSiteNode]
  have hCore : ∀ vExact, shiftVal sites unspecified envS envHw M0 ex2Term = some vExact →
      ∃ (ex hw : ℝ) (vHw : Val ℝ),
        ex2Term.hwVal unspecified envHw M0 = some vHw ∧
        FP.ofVal .fp32 vExact = some (ex : ExtReal ℝ) ∧
        FP.ofVal .fp32 vHw = some (hw : ExtReal ℝ) ∧
        (2 : ℝ) ^ ((loB : ℤ) - 127) ≤ ex ∧ ex ≤ (2 : ℝ) ^ ((hiB : ℤ) - 127) ∧
        0 < ex ∧
        |hw - ex| ≤ (Dy.mk 69 (-26)).toField * ex := by
    intro vExact hvEx
    obtain ⟨vCvt, hvCvt, hfnEx2⟩ := shiftVal_app1_some hEx2Nm hEx2Ns hvEx
    obtain ⟨vSub, hvSub, hfnCvt⟩ := shiftVal_app1_some hCvtNm hCvtNs hvCvt
    obtain ⟨vB, v127, hvB, hv127, hfnSub⟩ := shiftVal_app2_some hSubNm hvSub
    simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv127
    subst hv127
    obtain ⟨b, rfl, hbyteHw, hbLo, hbHi⟩ := hbyte vB hvB
    have hsubVal : Fn2.evalVal envS M0 (.ibin .sub ⟨.s, .w32⟩) (.int b) (.int 127) =
        some (.int ((b - 127) % 2 ^ 32)) := by
      have hbS : toSigned .w32 b = b := by
        unfold toSigned Width.bits; simp; omega
      have h127S : toSigned .w32 127 = 127 := by decide
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, IBin.eval, Width.bits, hbS, h127S]
    have hsubEq : vSub = .int ((b - 127) % 2 ^ 32) := Option.some.inj (hfnSub.symm.trans hsubVal)
    subst hsubEq
    set n : ℤ := b - 127
    have hnBound : |n| ≤ 127 := by
      rcases le_or_gt 0 n with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    have htoS : toSigned .w32 (n % 2 ^ 32) = n := by
      unfold toSigned Width.bits
      have : (n % (2 ^ 32 : ℤ)) % (2 ^ 32 : ℤ) = n % (2 ^ 32 : ℤ) := Int.emod_emod _ _
      simp only [Nat.reducePow, Nat.reduceSub, this]
      split_ifs with h <;> omega
    have hnInRange : FloatFormat.fp32.InRange (n : ℝ) := by
      rcases eq_or_ne n 0 with hn0 | hne
      · left; exact_mod_cast hn0
      · right
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          have : (1 : ℤ) ≤ |n| := by
            rcases lt_or_gt_of_ne hne with h | h
            · rw [abs_of_neg h]; omega
            · rw [abs_of_pos h]; omega
          exact_mod_cast this
        have h2 : |(n : ℝ)| ≤ (127 : ℝ) := by exact_mod_cast hnBound
        constructor <;> [norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p] at *;
          norm_num [FloatFormat.fp32, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.p] at *] <;> linarith
    have hfitN : FP.fit .f32 {} ((n : ℝ) : ExtReal ℝ) = some ((n : ℝ) : ExtReal ℝ) :=
      FP.fit_of_inRange hnInRange (Or.inl rfl) rfl
    have hchop : ∀ z : ℤ, Val.chop .w32 .w32 (Val.int z : Val ℝ) = some (.int z) := by
      intro z
      unfold Val.chop
      have hfil : Width.w32.halves.filter (Width.w32.bits ≤ ·.bits) = [] := by decide
      simp [hfil]
    have htoS' : toSigned .w32 (n % 4294967296) = n := htoS
    have hcvtEx : Fn1.evalVal M0 (.cvtData none {} (.flt .f32) (.int true .w32) .w32 .w32)
        (.int (n % 2 ^ 32)) = some (.num .fp32 ((n : ℝ) : ExtReal ℝ)) := by
      simp [Fn1.evalVal, Fn1.isData, Fn1.instr, Scratch.run, exec,
        Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, RegFile.get, Thread.next,
        Thread.set, RegFile.set, PtxSem.Semantics.upd,
        FTy.packed, CTy.width, hchop, Val.bits?, htoS', hfitN, CTy.ity, ITy.widen, withSome, FTy.fmt]
    have hcvtEq : vCvt = .num .fp32 ((n : ℝ) : ExtReal ℝ) := Option.some.inj (hfnCvt.symm.trans hcvtEx)
    subst hcvtEq
    have hcvtHw : Fn1.hwEvalWithInf unspecified M0
        (.cvtData none {} (.flt .f32) (.int true .w32) .w32 .w32) (.int (n % 2 ^ 32)) =
        some (.num .fp32 ((n : ℝ) : ExtReal ℝ)) := by
      have hhwFitN : hwFit .f32 {} ((n : ℝ) : ExtReal ℝ) = some ((n : ℝ) : ExtReal ℝ) := by
        unfold hwFit
        simp only [FTy.fmt, roundBy, ExtReal.map_coe, roundTo_fp32_small_int hnBound]
        exact hfitN
      simp [Fn1.hwEvalWithInf, Fn1.hwEval, hwCvtToFloat, FTy.packed,
        CTy.width, hchop, Val.bits?, htoS', hhwFitN, CTy.ity, ITy.widen, FTy.fmt]
    set ex : ℝ := (2 : ℝ) ^ n
    have hexEq : Real.exp ((n : ℝ) * Real.log 2) = ex := by
      rw [← Real.log_zpow (2 : ℝ) n]
      exact Real.exp_log (zpow_pos (by norm_num) n)
    have hexPos : 0 < ex := zpow_pos (by norm_num) n
    have hfpUn : FP.un .ex2 ((n : ℝ) : ExtReal ℝ) = some (ex : ExtReal ℝ) := by
      change some ((Real.exp ((n : ℝ) * Real.log 2) : ℝ) : ExtReal ℝ) = some (ex : ExtReal ℝ)
      rw [hexEq]
    have hexGeMin : (2 : ℝ) ^ (-127 : ℤ) ≤ ex :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hexLe127 : ex ≤ (2 : ℝ) ^ (127 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hexInRange : FloatFormat.fp32.InRange ex := by
      right
      rw [abs_of_pos hexPos]
      constructor
      · have h1 : (((2 : ℚ) ^ (FloatFormat.fp32.emin - FloatFormat.fp32.p) : ℚ) : ℝ) < (2 : ℝ) ^ (-127 : ℤ) := by
          norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p]
        linarith
      · have h1 : (2 : ℝ) ^ (127 : ℤ) < (((FloatFormat.fp32.maxFinite : ℚ) + (2 : ℚ) ^ (FloatFormat.fp32.emax - FloatFormat.fp32.p) : ℚ) : ℝ) := by
          norm_num [FloatFormat.fp32, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.p]
        linarith
    have hfitEx : FP.fit .f32 {} (ex : ExtReal ℝ) = some (ex : ExtReal ℝ) :=
      FP.fit_of_inRange hexInRange (Or.inl rfl) rfl
    have hex2Ex : Fn1.evalVal M0 (.fun1 .ex2 {} .f32) (.num .fp32 ((n : ℝ) : ExtReal ℝ)) =
        some (.num .fp32 (ex : ExtReal ℝ)) := by
      rw [evalVal_fun1_exact M0 .ex2 {} .f32, exactLanes_scalar _ _ rfl]
      simp [FP.elem, FP.ofVal, FTy.fmt, FTy.packed, hfpUn]
    have hvExactEq : vExact = .num .fp32 (ex : ExtReal ℝ) := Option.some.inj (hfnEx2.symm.trans hex2Ex)
    subst hvExactEq
    set hw : ℝ := unspecified.approx1 .ex2 {} .f32 (n : ℝ)
    have hWithin : withinUlps .fp32 2 ex hw := hisa.1 .ex2 {} .f32 (n : ℝ) ex hfpUn
    have hyErr := abs_sub_le_of_withinUlps .fp32 (k := 2) (by norm_num)
      (by norm_num [FloatFormat.fp32, FloatFormat.p]) hWithin
    rw [abs_of_pos hexPos] at hyErr
    have hAbsToRel : ((ulpAbs .fp32 2 : ℚ) : ℝ) ≤ (12 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ex := by
      have h1 : (3 : ℝ) * (2 : ℝ) ^ (-149 : ℤ) = (12 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-127 : ℤ) := by
        norm_num
      have h2 := mul_le_mul_of_nonneg_left hexGeMin (by positivity : (0 : ℝ) ≤ (12 : ℝ) * (2 : ℝ) ^ (-24 : ℤ))
      exact ulpAbs_fp32_two_le_three.trans (by rw [h1]; exact h2)
    have hRelLe : ((ulpRel .fp32 2 : ℚ) : ℝ) ≤ (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by
      have hq : ulpRel .fp32 2 ≤ (21 / 4 : ℚ) * (2 : ℚ) ^ (-24 : ℤ) := by
        norm_num [ulpRel, FloatFormat.fp32, FloatFormat.p]
      have h := Rat.cast_le (K := ℝ).mpr hq; push_cast at h; exact h
    have hErrDy : |hw - ex| ≤ (Dy.mk 69 (-26)).toField * ex := by
      have hdy : ((Dy.mk 69 (-26)).toField : ℝ) = ((21 / 4 : ℝ) + 12) * (2 : ℝ) ^ (-24 : ℤ) := by
        simp [Dy.toField]; norm_num
      have hmul := mul_le_mul_of_nonneg_right hRelLe hexPos.le
      calc |hw - ex|
          ≤ ((ulpRel .fp32 2 : ℚ) : ℝ) * ex + ((ulpAbs .fp32 2 : ℚ) : ℝ) := hyErr
        _ ≤ (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ex + (12 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ex :=
            add_le_add hmul hAbsToRel
        _ = ((21 / 4 : ℝ) + 12) * (2 : ℝ) ^ (-24 : ℤ) * ex := by ring
        _ = (Dy.mk 69 (-26)).toField * ex := by rw [hdy]
    have hhwInRange : FloatFormat.fp32.InRange hw := by
      have hdyLe : ((Dy.mk 69 (-26)).toField : ℝ) ≤ (1 / 2 : ℝ) := by simp [Dy.toField]; norm_num
      have hprod : (Dy.mk 69 (-26)).toField * ex ≤ (1 / 2 : ℝ) * ex :=
        mul_le_mul_of_nonneg_right hdyLe hexPos.le
      have hhwGe : (1 / 2 : ℝ) * ex ≤ hw := by
        have := (abs_le.mp hErrDy).1; linarith
      have hhwLe : hw ≤ (3 / 2 : ℝ) * ex := by
        have := (abs_le.mp hErrDy).2; linarith
      have hhwPos : 0 < hw := by linarith
      right
      rw [abs_of_pos hhwPos]
      constructor
      · have h1 : (((2 : ℚ) ^ (FloatFormat.fp32.emin - FloatFormat.fp32.p) : ℚ) : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-127 : ℤ) := by
          norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p]
        have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-127 : ℤ) ≤ (1 / 2 : ℝ) * ex :=
          mul_le_mul_of_nonneg_left hexGeMin (by norm_num)
        linarith
      · have h1 : (3 / 2 : ℝ) * (2 : ℝ) ^ (127 : ℤ) < (((FloatFormat.fp32.maxFinite : ℚ) + (2 : ℚ) ^ (FloatFormat.fp32.emax - FloatFormat.fp32.p) : ℚ) : ℝ) := by
          norm_num [FloatFormat.fp32, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.p]
        have h2 : (3 / 2 : ℝ) * ex ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (127 : ℤ) :=
          mul_le_mul_of_nonneg_left hexLe127 (by norm_num)
        linarith
    have hfitHw : FP.fit .f32 {} (hw : ExtReal ℝ) = some (hw : ExtReal ℝ) :=
      FP.fit_of_inRange hhwInRange (Or.inl rfl) rfl
    have hsubHw : subTerm.hwVal unspecified envHw M0 = some (.int (n % 2 ^ 32)) := by
      simp only [subTerm, SymTerm.hwVal, hbyteHw, Option.bind_eq_bind, Option.bind_some,
        Fn2.hwEvalWithInf, Fn2.hwEval]
      have hsubValHw : Fn2.evalVal envHw M0 (.ibin .sub ⟨.s, .w32⟩) (.int b) (.int 127) =
          some (.int (n % 2 ^ 32)) := by
        have hbS : toSigned .w32 b = b := by unfold toSigned Width.bits; simp; omega
        have h127S : toSigned .w32 127 = 127 := by decide
        simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, IBin.eval, Width.bits, hbS, h127S, n]
      rw [hsubValHw]
    have hcvtHwTerm : cvtTerm.hwVal unspecified envHw M0 = some (.num .fp32 ((n : ℝ) : ExtReal ℝ)) := by
      simp only [cvtTerm, SymTerm.hwVal, hsubHw, Option.bind_eq_bind, Option.bind_some, hcvtHw]
    have hex2Hw : ex2Term.hwVal unspecified envHw M0 = some (.num .fp32 (hw : ExtReal ℝ)) := by
      simp [ex2Term, SymTerm.hwVal, hcvtHwTerm, Fn1.hwEvalWithInf, Fn1.hwEval, FUn.fixed,
        FP.lanes, FTy.packed, FP.elem, FP.ofVal, FP.flushIn, FTy.fmt, hfpUn, approxLane]
      rw [show FP.fit .f32 {} ((unspecified.approx1 .ex2 {} .f32 (n : ℝ) : ℝ) : ExtReal ℝ) =
        some (hw : ExtReal ℝ) from hfitHw]
      rfl
    refine ⟨ex, hw, .num .fp32 (hw : ExtReal ℝ), hex2Hw, by simp [FP.ofVal], by simp [FP.ofVal],
      zpow_le_zpow_right₀ (by norm_num) (by omega),
      zpow_le_zpow_right₀ (by norm_num) (by omega), hexPos, hErrDy⟩
  have hloDyEq : ((Dy.mk 1 ((loB : ℤ) - 127)).toField : ℝ) = (2 : ℝ) ^ ((loB : ℤ) - 127) := by
    simp [Dy.toField]
  have hhiDyEq : ((Dy.mk 1 ((hiB : ℤ) - 127)).toField : ℝ) = (2 : ℝ) ^ ((hiB : ℤ) - 127) := by
    simp [Dy.toField]
  constructor
  · refine ⟨Dy.nonneg_sound heR0, Dy.nonneg_sound heA0, fun vExact hvEx => ?_⟩
    obtain ⟨ex, hw, vHw, hhw, hofE, hofH, hexLo, hexHi, hexPos, herr⟩ := hCore vExact hvEx
    refine ⟨ex, hw, vHw, hhw, hofE, hofH,
      (Dy.le_sound hloE).trans (by rw [hloDyEq]; exact hexLo),
      hexHi.trans (by rw [← hhiDyEq]; exact Dy.le_sound hhiE), ?_⟩
    rw [abs_of_pos hexPos]
    have h1 := mul_le_mul_of_nonneg_right (Dy.le_sound hrelE) hexPos.le
    have h2 : (0 : ℝ) ≤ e.abs.toField := Dy.nonneg_sound heA0
    linarith
  · refine ⟨Dy.nonneg_sound hmM0, Dy.nonneg_sound hmA0, Dy.nonneg_sound hmH0, fun vExact hvEx => ?_⟩
    obtain ⟨ex, hw, vHw, hhw, hofE, hofH, _, hexHi, hexPos, herr⟩ := hCore vExact hvEx
    refine ⟨ex, hw, ex, vHw, hhw, hofE, hofH, by rw [abs_of_pos hexPos],
      hexHi.trans (by rw [← hhiDyEq]; exact Dy.le_sound hhiM), ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (Dy.le_sound hrelM) hexPos.le
    have h2 : (0 : ℝ) ≤ m.abs.toField := Dy.nonneg_sound hmA0
    linarith

private theorem u32_and_255_eq_mod {a : ℤ} (ha0 : 0 ≤ a) (ha32 : a < 2 ^ 32) :
    Fn2.eval (.ibin .and ⟨.u, .w32⟩) a 255 = some (a % 256) := by
  have hbitsA : bitsOf .w32 a = a.toNat := by
    unfold bitsOf Width.bits
    rw [Int.emod_eq_of_lt ha0 ha32]
  have hbits255 : bitsOf .w32 255 = 255 := by decide
  have haRead : ITy.read ⟨.u, .w32⟩ a = a := rfl
  have h255Read : ITy.read ⟨.u, .w32⟩ 255 = 255 := rfl
  simp only [Fn2.eval, haRead, h255Read, IBin.eval, hbitsA, hbits255, Option.map_some, Option.some.injEq]
  have hand : a.toNat &&& 255 = a.toNat % 256 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod a.toNat 8
  rw [hand]
  have hlt : ((a.toNat % 256 : ℕ) : ℤ) < 2 ^ 32 := by omega
  have hnn : (0 : ℤ) ≤ ((a.toNat % 256 : ℕ) : ℤ) := by omega
  rw [Width.bits, Int.emod_eq_of_lt hnn hlt]
  omega

/-- Rule: Blackwell MXFP8 UE8M0 byte-0 scale factor (`w & 255`, no right-shift). -/
theorem rule_shift_ue8m0_scale_byte0 {sites : List Nat} {loB hiB : Nat}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {w : SymTerm}
    (hw : ShiftScaleWordHolds sites loB hiB unspecified envS envHw M0 w)
    {e : DyEst} {m : MagDyEst} (hchk : checkUe8m0Scale loB hiB e m = true) :
    let ex2Term := SymTerm.app1 (.fun1 .ex2 {} .f32)
      (.app1 (.cvtData none {} (.flt .f32) (.int true .w32) .w32 .w32)
        (.app2 (.ibin .sub ⟨.s, .w32⟩)
          (.app2 (.ibin .and ⟨.u, .w32⟩) w (.const 255))
          (.const 127)))
    ShiftDyHolds sites e unspecified envS envHw M0 .fp32 ex2Term ∧
    ShiftMagHolds sites m unspecified envS envHw M0 .fp32 ex2Term := by
  have handRm : readsMath (.app2 (.ibin .and ⟨.u, .w32⟩) w (.const 255)) = false := rfl
  apply rule_shift_ue8m0_scale_core hisa hchk
  intro vExact hv
  obtain ⟨vw, v255, hvw, hv255, hfn⟩ := shiftVal_app2_some handRm hv
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv255
  subst hv255
  obtain ⟨z, rfl, hwhw, hz0, hz32, hbytes⟩ := hw vw hvw
  have handEq : Fn2.evalVal envS M0 (.ibin .and ⟨.u, .w32⟩) (.int z) (.int 255) = some (.int (z % 256)) := by
    simp [Fn2.evalVal, Fn2.isData, u32_and_255_eq_mod hz0 hz32]
  have hvEq : vExact = .int (z % 256) := Option.some.inj (hfn.symm.trans handEq)
  subst hvEq
  obtain ⟨hb0l, hb0h⟩ := hbytes ⟨0, by decide⟩
  simp only [pow_zero, Int.ediv_one] at hb0l hb0h
  refine ⟨z % 256, rfl, ?_, hb0l, hb0h⟩
  simp [SymTerm.hwVal, hwhw, Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.evalVal, Fn2.isData,
    u32_and_255_eq_mod hz0 hz32]

/-- Rule: Blackwell MXFP8 UE8M0 shifted byte-`j` scale factor (`(w >> (8 * j)) & 255`, `j : Fin 4`). -/
theorem rule_shift_ue8m0_scale_shr {sites : List Nat} {loB hiB : Nat}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {w : SymTerm}
    (hw : ShiftScaleWordHolds sites loB hiB unspecified envS envHw M0 w)
    (j : Fin 4)
    {e : DyEst} {m : MagDyEst} (hchk : checkUe8m0Scale loB hiB e m = true) :
    let ex2Term := SymTerm.app1 (.fun1 .ex2 {} .f32)
      (.app1 (.cvtData none {} (.flt .f32) (.int true .w32) .w32 .w32)
        (.app2 (.ibin .sub ⟨.s, .w32⟩)
          (.app2 (.ibin .and ⟨.u, .w32⟩)
            (.app2 (.shr ⟨.u, .w32⟩) w (.const (8 * (j : ℕ))))
            (.const 255))
          (.const 127)))
    ShiftDyHolds sites e unspecified envS envHw M0 .fp32 ex2Term ∧
    ShiftMagHolds sites m unspecified envS envHw M0 .fp32 ex2Term := by
  set shrTerm := SymTerm.app2 (.shr ⟨.u, .w32⟩) w (.const (8 * (j : ℕ)))
  have hshrRm : readsMath shrTerm = false := rfl
  have handRm : readsMath (.app2 (.ibin .and ⟨.u, .w32⟩) shrTerm (.const 255)) = false := rfl
  apply rule_shift_ue8m0_scale_core hisa hchk
  intro vExact hv
  obtain ⟨vShr, v255, hvShr, hv255, hfnAnd⟩ := shiftVal_app2_some handRm hv
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv255
  subst hv255
  obtain ⟨vw, vSh, hvw, hvSh, hfnShr⟩ := shiftVal_app2_some hshrRm hvShr
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvSh
  subst hvSh
  obtain ⟨z, rfl, hwhw, hz0, hz32, hbytes⟩ := hw vw hvw
  have hshEval : Fn2.eval (.shr ⟨.u, .w32⟩) z (8 * (j : ℕ)) = some (z / 256 ^ (j : ℕ)) := by
    have hzRead : ITy.read ⟨.u, .w32⟩ z = z := rfl
    have hmin : min (8 * (j : ℕ) : ℤ).toNat 32 = 8 * (j : ℕ) := by omega
    have hpow : (2 : ℤ) ^ (8 * (j : ℕ)) = 256 ^ (j : ℕ) := by
      rw [pow_mul]; norm_num
    have hdivNn : 0 ≤ z / 256 ^ (j : ℕ) := Int.ediv_nonneg hz0 (by positivity)
    have hdivLt : z / 256 ^ (j : ℕ) < 2 ^ 32 := by
      have := Int.ediv_le_self (256 ^ (j : ℕ)) hz0
      omega
    simp only [Fn2.eval, hzRead, Width.bits, hmin, hpow, Int.emod_eq_of_lt hdivNn hdivLt]
  have hvShrEq : vShr = .int (z / 256 ^ (j : ℕ)) := by
    have h : Fn2.evalVal envS M0 (.shr ⟨.u, .w32⟩) (.int z) (.int (8 * (j : ℕ))) =
        some (.int (z / 256 ^ (j : ℕ))) := by
      simp [Fn2.evalVal, Fn2.isData, hshEval]
    exact Option.some.inj (hfnShr.symm.trans h)
  subst hvShrEq
  have hdivNn : 0 ≤ z / 256 ^ (j : ℕ) := Int.ediv_nonneg hz0 (by positivity)
  have hdivLt : z / 256 ^ (j : ℕ) < 2 ^ 32 := by
    have := Int.ediv_le_self (256 ^ (j : ℕ)) hz0; omega
  have handEq : Fn2.evalVal envS M0 (.ibin .and ⟨.u, .w32⟩) (.int (z / 256 ^ (j : ℕ))) (.int 255) =
      some (.int ((z / 256 ^ (j : ℕ)) % 256)) := by
    simp [Fn2.evalVal, Fn2.isData, u32_and_255_eq_mod hdivNn hdivLt]
  have hvEq : vExact = .int ((z / 256 ^ (j : ℕ)) % 256) := Option.some.inj (hfnAnd.symm.trans handEq)
  subst hvEq
  obtain ⟨hbl, hbh⟩ := hbytes j
  refine ⟨(z / 256 ^ (j : ℕ)) % 256, rfl, ?_, hbl, hbh⟩
  have hshrHw : shrTerm.hwVal unspecified envHw M0 = some (.int (z / 256 ^ (j : ℕ))) := by
    simp [shrTerm, SymTerm.hwVal, hwhw, Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.evalVal, Fn2.isData, hshEval]
  simp [SymTerm.hwVal, hshrHw, Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.evalVal, Fn2.isData,
    u32_and_255_eq_mod hdivNn hdivLt]

end Ue8m0ScaleReal

end PtxSem.Symbolic.Reconstruct.Numerics.Gemm

