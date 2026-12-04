import Reconstruct.DlfDrf.Summary

/-!
# Multi-Mode Global Write Disjointness (`Reconstruct.DlfDrf.TileModeDrf`)

Release-clean (`ProofCore`-only) general verifier for `DrfSummary.GlobalOneWriterUnder`
on kernels whose global output views receive multiple disjoint write modes (e.g.
vectorized `store_zero` writes vs TMA epilogue stores on `dK`/`dV` separated by a
CTA-level tile-coordinate predicate).

All term comparisons use kernel-reducible `symTermEq` so `decide +kernel` discharges
`checkGlobalWritesTileModeDisjoint` directly without `native_decide` or SMT.
-/

namespace PtxSem.Symbolic.Reconstruct.DlfDrf.TileModeDrf

set_option linter.unusedSectionVars false

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Specification for an output view written by two disjoint write modes (Mode A vs Mode B)
separated by a CTA-level predicate `modePred` whose value depends only on launch constants
and `tileBase`. -/
structure TileModeSpec where
  view      : Nat
  coord     : Nat
  tileShift : Nat
  modePred  : SymTerm
  tileBase  : SymTerm
  numParam  : Nat
  innerTerm : SymTerm
  tidLo     : Nat
  tidHi     : Nat
  spanA     : Nat
  bytesA    : Nat
  spanB     : Nat
  bytesB    : Nat
  reversed  : Bool := true

/-- Check that `DrfSummary.outputsBuffersDisjoint outs = true` and every view in `noBufViews`
has `hasBuffer = false` statically (either `buffer = some name` with `binding (name ++ ".shape[0]") = none`,
or `buffer = none ∧ allocated = none`). -/
def outputsBuffersDisjointWithNoBufViews {T : Type} (binding : Spec.Lowering.Binding)
    (noBufViews : List Nat) (outs : List (Spec.TensorLayout T)) : Bool :=
  DrfSummary.outputsBuffersDisjoint outs &&
  noBufViews.all fun v =>
    match outs[v]? with
    | some o =>
      match o.buffer with
      | some name => (binding (name ++ ".shape[0]")).isNone
      | none => o.allocated.isNone
    | none => true

/-- True when `target` occurs as a top-level `PBin.and` conjunct of `g` (kernel-reducible via `symTermEq`). -/
def termContainsConjunct (g target : SymTerm) : Bool :=
  if symTermEq g target then true
  else match g with
    | .app2 (.pbin .and) a b => termContainsConjunct a target || termContainsConjunct b target
    | _ => false

/-- Variables whose value under `cutIterEnv cuts L cid t l? iter` depends only on launch `L`. -/
def isLaunchConstVar : Var → Bool
  | .param _ _ | .tmapBase _ | .tmapDim _ _ | .tmapStride _ _ | .tmapBox _ _
  | .tmapElem _ | .tmapSwizzle _ | .tmapRank _ | .tmapBytes _ | .sharedWindowHigh => true
  | _ => false

/-- Pure `Fn2` constructors whose `evalVal` does not inspect `env`. -/
def isEnvIndepFn2 : Fn2 → Bool
  | .ibin _ _ | .shl _ | .shr _ | .setp _ _ | .pbin _ | .mulWide _ | .pack _ | .addx2 _ | .zbin _ _ | .zcmp _ => true
  | _ => false

/-- True when `t` is built purely from launch-constant variables, constants, env-independent ops,
and occurrences of `tileBase` (kernel-reducible via `symTermEq`). -/
def termDependsOnlyOnLaunchOr (tileBase : SymTerm) (t : SymTerm) : Bool :=
  if symTermEq t tileBase then true
  else match t with
    | .const _ => true
    | .var v => isLaunchConstVar v
    | .app1 _ a => termDependsOnlyOnLaunchOr tileBase a
    | .app2 f a b => isEnvIndepFn2 f && termDependsOnlyOnLaunchOr tileBase a && termDependsOnlyOnLaunchOr tileBase b
    | .app3 .selp c a b =>
      termDependsOnlyOnLaunchOr tileBase c && termDependsOnlyOnLaunchOr tileBase a && termDependsOnlyOnLaunchOr tileBase b
    | _ => false

/-- Check `tileBase` shape:
- `reversed = true`: `shl b32 (add s32 (param numParam w32) (not b32 innerTerm)) tileShift`
- `reversed = false`: `shl b32 innerTerm tileShift`. -/
def checkTileBaseShape (reversed : Bool) (numParam : Nat) (innerTerm tileBase : SymTerm) (tileShift : Nat) : Bool :=
  decide (0 < tileShift ∧ tileShift < 8) &&
  if reversed then
    symTermEq tileBase (.app2 (.shl { basic := .b, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.var (.param numParam .w32))
        (.app1 (.iun .not { basic := .b, width := .w32 }) innerTerm))
      (.const (tileShift : ℤ)))
  else
    symTermEq tileBase (.app2 (.shl { basic := .b, width := .w32 })
      innerTerm (.const (tileShift : ℤ)))

/-- Check that `g` has a top-level `PBin.and` conjunct implying `tidLo ≤ tid < tidHi`. -/
def checkGuardTidBounds (g : SymTerm) (tidLo tidHi : Nat) : Bool :=
  match g with
  | .app2 (.pbin .and) a b => checkGuardTidBounds a tidLo tidHi || checkGuardTidBounds b tidLo tidHi
  | .app2 (.setp .eq ty)
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const sh))
        (.const c))
      (.const k) =>
    (ty.basic != .s) &&
    decide (0 < sh ∧ sh < 31 ∧ 0 ≤ c ∧ c ≤ k ∧ k < 2 ^ 31 ∧
      (tidLo : ℤ) ≤ (k - c) * (2 ^ sh.toNat) ∧
      (k - c + 1) * (2 ^ sh.toNat) ≤ (tidHi : ℤ))
  | .app2 (.setp .eq ty)
      (.app2 (.ibin .div { basic := .u, width := .w32 }) (.var .tid) (.const d))
      (.const k) =>
    (ty.basic != .s) &&
    decide (0 < d ∧ d < 4294967296 ∧ 0 ≤ k ∧ k < 4294967296 ∧
      (tidLo : ℤ) ≤ k * d ∧
      (k + 1) * d ≤ (tidHi : ℤ))
  | _ => false

/-- Check Mode A 64-bit affine tile row index:
- `reversed = true`: `c₀ + innerTerm*(-B) + param*B + (tid + tidOff)/divC`
- `reversed = false`: `[c₀ +] innerTerm*B + (tid + tidOff)/divC`. -/
def checkIdxModeA (reversed : Bool) (numParam : Nat) (innerTerm : SymTerm) (tileShift tidLo tidHi : Nat) (idx : SymTerm) : Bool :=
  let B : ℤ := (2 : ℤ) ^ tileShift
  if reversed then
    match idx with
    | .app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.const c₀)
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
              (.app1 (.cvt true .w32 false .w64 .w64) nTerm)
              (.const negB)))
          (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
            (.app1 (.cvt true .w32 false .w64 .w64) (.var (.param pOff .w32)))
            (.const posB)))
        (.app1 (.cvt true .w32 false .w64 .w64)
          (.app2 (.ibin .div { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var .tid) (.const tidOff))
            (.const divC))) =>
      let toffS := toSigned .w32 tidOff
      (pOff == numParam) && symTermEq nTerm innerTerm && (negB == -B) && (posB == B) &&
      decide (0 < divC ∧ divC < 2 ^ 31 ∧
        0 ≤ (tidLo : ℤ) + toffS ∧ (tidHi : ℤ) + toffS < 2 ^ 31 ∧
        0 ≤ c₀ + B ∧ (c₀ + B) + ((tidHi : ℤ) - 1 + toffS) / divC < B)
    | _ => false
  else
    match idx with
    | .app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
          (.app1 (.cvt true .w32 false .w64 .w64) nTerm)
          (.const posB))
        (.app1 (.cvt true .w32 false .w64 .w64)
          (.app2 (.ibin .div { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var .tid) (.const tidOff))
            (.const divC))) =>
      let toffS := toSigned .w32 tidOff
      symTermEq nTerm innerTerm && (posB == B) &&
      decide (0 < divC ∧ divC < 2 ^ 31 ∧
        0 ≤ (tidLo : ℤ) + toffS ∧ (tidHi : ℤ) + toffS < 2 ^ 31 ∧
        ((tidHi : ℤ) - 1 + toffS) / divC < B)
    | .app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.const c₀)
          (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
            (.app1 (.cvt true .w32 false .w64 .w64) nTerm)
            (.const posB)))
        (.app1 (.cvt true .w32 false .w64 .w64)
          (.app2 (.ibin .div { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var .tid) (.const tidOff))
            (.const divC))) =>
      let toffS := toSigned .w32 tidOff
      symTermEq nTerm innerTerm && (posB == B) &&
      decide (0 < divC ∧ divC < 2 ^ 31 ∧
        0 ≤ (tidLo : ℤ) + toffS ∧ (tidHi : ℤ) + toffS < 2 ^ 31 ∧
        0 ≤ c₀ ∧ c₀ + ((tidHi : ℤ) - 1 + toffS) / divC < B)
    | _ => false

/-- Check Mode B 32-bit tile row index: `cvt_s32_s64 (tileBase + (rem u32 (div u32 _ _) B))`. -/
def checkIdxModeB (tileBase : SymTerm) (tileShift : Nat) (idx : SymTerm) : Bool :=
  match idx with
  | .app1 (.cvt true .w32 false .w64 .w64)
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        tb
        (.app2 (.ibin .rem { basic := .u, width := .w32 })
          (.app2 (.ibin .div { basic := .u, width := .w32 }) _ _)
          (.const remB))) =>
    symTermEq tb tileBase && (remB == (2 : ℤ) ^ tileShift)
  | _ => false

/-- Check one `TileModeSpec` against all writes of `E` targeting `sp.view`. -/
def checkOneTileModeSpec (E : StructuralSummary) (sp : TileModeSpec) : Bool :=
  checkTileBaseShape sp.reversed sp.numParam sp.innerTerm sp.tileBase sp.tileShift &&
  termDependsOnlyOnLaunchOr sp.tileBase sp.modePred &&
  E.writes.all fun w =>
    if w.elem.view != sp.view then true
    else
      match w.elem.indices[sp.coord]? with
      | none => false
      | some idxT =>
        decide (sp.coord + 1 < w.elem.indices.length) &&
        ((w.span == sp.spanA && w.bytes == sp.bytesA &&
          termContainsConjunct w.guard sp.modePred &&
          checkGuardTidBounds w.guard sp.tidLo sp.tidHi &&
          checkIdxModeA sp.reversed sp.numParam sp.innerTerm sp.tileShift sp.tidLo sp.tidHi idxT) ||
         (w.span == sp.spanB && w.bytes == sp.bytesB &&
          termContainsConjunct w.guard (.app1 .pnot sp.modePred) &&
          checkIdxModeB sp.tileBase sp.tileShift idxT))

/-- Check that every global write has positive `span`, and every output view either has uniform
`(span, bytes)` or is certified by a `TileModeSpec` in `specs`. -/
def checkGlobalWritesTileModeDisjoint (E : StructuralSummary) (specs : List TileModeSpec) : Bool :=
  decide (E.ntid < 4294967296) &&
  E.writes.all (fun w => decide (0 < w.span)) &&
  specs.all (checkOneTileModeSpec E) &&
  E.writes.all fun w₁ =>
    if specs.any (fun sp => sp.view == w₁.elem.view) then true
    else E.writes.all fun w₂ =>
      if w₁.elem.view == w₂.elem.view then (w₁.span == w₂.span) && (w₁.bytes == w₂.bytes)
      else true

/-! ### Soundness proofs -/

private theorem toSigned_w32_of_range {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2147483648) :
    toSigned .w32 x = x := by
  unfold toSigned Width.bits; norm_num only
  split_ifs <;> omega

private theorem toSigned_mod_2p32 (x : ℤ) : toSigned .w32 x % 4294967296 = x % 4294967296 := by
  unfold toSigned Width.bits; norm_num only
  split_ifs <;> omega

private theorem toSigned_w64_mod_2p32 (x : ℤ) : toSigned .w64 x % 4294967296 = x % 4294967296 := by
  unfold toSigned Width.bits; norm_num only
  split_ifs <;> omega

private theorem mod_2p64_mod_2p32 (x : ℤ) : (x % 18446744073709551616) % 4294967296 = x % 4294967296 :=
  Int.emod_emod_of_dvd x (by decide)

private theorem cutIterEnv_tid (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (it : Nat) :
    cutIterEnv cuts L cid t l? it .tid = some (.int t) := by
  cases l? <;> rfl

private theorem bumpLast_length_tm : ∀ (xs : List ℤ) (k : ℕ), (bumpLast xs k).length = xs.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y :: rest, k => by simp [bumpLast, bumpLast_length_tm (y :: rest) k]

private theorem bumpLast_inj_left_tm : ∀ (xs ys : List ℤ) (k : ℕ), bumpLast xs k = bumpLast ys k → xs = ys
  | [], [], _ => fun _ => rfl
  | [], [_], _ => fun h => by simp [bumpLast] at h
  | [], _ :: _ :: _, _ => fun h => by simp [bumpLast] at h
  | [_], [], _ => fun h => by simp [bumpLast] at h
  | [x], [y], k => fun h => by simp only [bumpLast, List.cons.injEq, and_true] at h; exact congrArg (· :: []) (by omega)
  | [_], _ :: y₂ :: rest, k => fun h => by
    have hl := congrArg List.length h
    simp [bumpLast, bumpLast_length_tm (y₂ :: rest) k] at hl
  | _ :: _ :: _, [], _ => fun h => by simp [bumpLast] at h
  | _ :: x₂ :: rest, [_], k => fun h => by
    have hl := congrArg List.length h
    simp [bumpLast, bumpLast_length_tm (x₂ :: rest) k] at hl
  | x₁ :: x₂ :: rx, y₁ :: y₂ :: ry, k => fun h => by
    simp only [bumpLast, List.cons.injEq] at h
    exact congrArg₂ List.cons h.1 (bumpLast_inj_left_tm (x₂ :: rx) (y₂ :: ry) k h.2)

private theorem bumpLast_getElem?_of_lt : ∀ (xs : List ℤ) (c k : Nat),
    c + 1 < xs.length → (bumpLast xs k)[c]? = xs[c]?
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | _ :: _ :: _, 0, _, _ => rfl
  | _ :: x' :: rest, c + 1, k, h => by
    simp only [bumpLast, List.getElem?_cons_succ]
    exact bumpLast_getElem?_of_lt (x' :: rest) c k (by simp at h ⊢; omega)

private theorem mapM_getElem?_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β} {c : Nat} {x : α},
      xs.mapM f = some ys → xs[c]? = some x → ∃ y, ys[c]? = some y ∧ f x = some y
  | [], _, _, _, _, hx => by cases hx
  | x0 :: xs, ys, c, x, hm, hx => by
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases h0 : f x0 with
    | none => rw [h0] at hm; cases hm
    | some y0 =>
      rw [h0] at hm
      cases hrest : xs.mapM f with
      | none => rw [hrest] at hm; cases hm
      | some ys' =>
        rw [hrest] at hm; simp only [pure, Option.some.injEq] at hm
        subst hm
        cases c with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx ⊢; subst hx; exact ⟨y0, rfl, h0⟩
        | succ c' =>
          simp only [List.getElem?_cons_succ] at hx ⊢
          exact mapM_getElem?_some hrest hx

private theorem mapM_length_eq {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, hm => by simp only [List.mapM_nil, pure, Option.some.injEq] at hm; subst hm; rfl
  | x0 :: xs, ys, hm => by
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases h0 : f x0 with
    | none => rw [h0] at hm; cases hm
    | some y0 =>
      rw [h0] at hm
      cases hrest : xs.mapM f with
      | none => rw [hrest] at hm; cases hm
      | some ys' =>
        rw [hrest] at hm; simp only [pure, Option.some.injEq] at hm; subst hm
        simp [mapM_length_eq hrest]

private theorem hasBuffer_false_of_none {T : Type} {o : Spec.TensorLayout T}
    {b : Binding} {ps : List Param} {L : Launch 𝕜}
    (hb : o.buffer = none) (ha : o.allocated = none) :
    o.hasBuffer b ps L = false := by
  simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.allocation, hb, ha]

private theorem bufferCell_exists_at {T : Type} {o : Spec.TensorLayout T}
    {ps : List Param} {b : Binding} {L : Launch 𝕜} {p : ℤ} {w : Width}
    (h : o.BufferCell ps b L p w) :
    ∃ c, o.BufferCellAt ps b L c p w := by
  rcases h with ⟨name, hbuf, base, target, hsrc, htw, dims, hdims, c, hfa, hp⟩ |
    ⟨base, target, n, halloc, htw, c, hc0, hcn, hp⟩
  · exact ⟨c, Or.inl ⟨name, hbuf, base, target, hsrc, htw, dims, hdims, hfa, hp⟩⟩
  · exact ⟨[c], Or.inr ⟨base, target, n, halloc, htw, c, rfl, hc0, hcn, hp⟩⟩

private theorem bufferCellAt_det {T : Type} {o : Spec.TensorLayout T}
    {ps : List Param} {b : Binding} {L : Launch 𝕜}
    {c₁ c₂ : List ℤ} {p₁ p₂ : ℤ} {w₁ w₂ : Width}
    (hsingle : o.buffer = none ∨ o.allocated = none)
    (h1 : o.BufferCellAt ps b L c₁ p₁ w₁)
    (h2 : o.BufferCellAt ps b L c₂ p₂ w₂) :
    w₁ = w₂ ∧ (c₁ = c₂ → p₁ = p₂) := by
  rcases h1 with ⟨nm1, hb1, b1, t1, hs1, hw1, d1, hd1, -, hp1⟩ | ⟨b1, t1, n1, ha1, hw1, k1, hc1, -, -, hp1⟩
  · rcases h2 with ⟨nm2, hb2, b2, t2, hs2, hw2, d2, hd2, -, hp2⟩ | ⟨b2, t2, n2, ha2, -, -, -, -, -, -⟩
    · rw [hb1, Option.some.injEq] at hb2; subst hb2
      rw [hs1, Option.some.injEq] at hs2; injection hs2 with hbb htt; subst hbb htt
      rw [hw1, Option.some.injEq] at hw2; subst hw2
      rw [hd1, Option.some.injEq] at hd2; subst hd2
      exact ⟨rfl, fun hc => by subst hc; exact hp1.trans hp2.symm⟩
    · rcases hsingle with hbn | han
      · rw [hbn] at hb1; cases hb1
      · simp [Spec.TensorLayout.allocation, han] at ha2
  · rcases h2 with ⟨nm2, hb2, -, -, -, -, -, -, -, -⟩ | ⟨b2, t2, n2, ha2, hw2, k2, hc2, -, -, hp2⟩
    · rcases hsingle with hbn | han
      · rw [hbn] at hb2; cases hb2
      · simp [Spec.TensorLayout.allocation, han] at ha1
    · rw [ha1, Option.some.injEq] at ha2
      simp only [Prod.mk.injEq] at ha2
      obtain ⟨rfl, rfl, rfl⟩ := ha2
      rw [hw1, Option.some.injEq] at hw2; subst hw2
      refine ⟨rfl, fun hc => ?_⟩
      rw [hc1, hc2, List.cons.injEq] at hc
      rw [hc.1] at hp1
      exact hp1.trans hp2.symm

private theorem aligned_run_idx_eq {span bytes k₁ k₂ : ℕ} {p : ℤ} {wt : Width}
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

private theorem holdsIn_pbin_and {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M₀ (.app2 (.pbin .and) a b)) :
    HoldsIn env M₀ a ∧ HoldsIn env M₀ b := by
  simp only [HoldsIn, SymTerm.evalVal, bind, Option.bind] at h ⊢
  cases ha : a.evalVal env M₀ with
  | none => rw [ha] at h; cases h
  | some va =>
    rw [ha] at h
    cases hb : b.evalVal env M₀ with
    | none => rw [hb] at h; cases h
    | some vb =>
      rw [hb] at h
      cases va with
      | int za =>
        cases vb with
        | int zb =>
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at h
          cases hza : (za == 1) <;> cases hzb : (zb == 1) <;> simp [hza, hzb] at h
          exact ⟨by rw [beq_iff_eq.mp hza], by rw [beq_iff_eq.mp hzb]⟩
        | num _ _ | pair _ _ =>
          simp [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r,
            exec, Thread.eval, Thread.set, Thread.next, RegFile.set, RegFile.get, upd] at h
      | num _ _ | pair _ _ =>
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r,
          exec, Thread.eval, Thread.set, Thread.next, RegFile.set, RegFile.get, upd] at h

private theorem termContainsConjunct_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} :
    ∀ {g target : SymTerm},
      HoldsIn env M₀ g → termContainsConjunct g target = true → HoldsIn env M₀ target
  | g, target, hg, hchk => by
    unfold termContainsConjunct at hchk
    by_cases heq : symTermEq g target = true
    · rw [(symTermEq_iff g target).mp heq] at hg; exact hg
    · rw [if_neg heq] at hchk
      split at hchk
      · rename_i a b
        have ⟨ha, hb⟩ := holdsIn_pbin_and hg
        rcases Bool.or_eq_true_iff.mp hchk with hL | hR
        · exact termContainsConjunct_sound ha hL
        · exact termContainsConjunct_sound hb hR
      · cases hchk

private theorem cutIterEnv_launchConst {cuts : CutVal} {L : Launch 𝕜} {cid cid' : Dim3}
    {t t' : Nat} {l₁? l₂? : Option LoopSummary} {it₁ it₂ : Nat} {v : Var}
    (hv : isLaunchConstVar v = true) :
    cutIterEnv cuts L cid t l₁? it₁ v = cutIterEnv cuts L cid' t' l₂? it₂ v := by
  cases v <;> simp [isLaunchConstVar] at hv <;> cases l₁? <;> cases l₂? <;> rfl

private theorem fn2_evalVal_envIndep {env₁ env₂ : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {f : Fn2} {u v : Val 𝕜} (hf : isEnvIndepFn2 f = true) :
    f.evalVal env₁ M₀ u v = f.evalVal env₂ M₀ u v := by
  cases f <;> simp [isEnvIndepFn2] at hf <;> cases u <;> cases v <;> rfl

private theorem termDependsOnlyOnLaunchOr_congr {env₁ env₂ : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tileBase : SymTerm}
    (hLaunch : ∀ v, isLaunchConstVar v = true → env₁ v = env₂ v)
    (hBase : tileBase.evalVal env₁ M₀ = tileBase.evalVal env₂ M₀) :
    ∀ {t : SymTerm}, termDependsOnlyOnLaunchOr tileBase t = true →
      t.evalVal env₁ M₀ = t.evalVal env₂ M₀
  | t, hchk => by
    unfold termDependsOnlyOnLaunchOr at hchk
    by_cases heq : symTermEq t tileBase = true
    · rw [(symTermEq_iff t tileBase).mp heq]; exact hBase
    · rw [if_neg heq] at hchk
      cases t with
      | const z => rfl
      | var v => exact hLaunch v hchk
      | app1 f a =>
        simp only [SymTerm.evalVal, termDependsOnlyOnLaunchOr_congr hLaunch hBase hchk]
      | app2 f a b =>
        obtain ⟨hfa, hb⟩ := Bool.and_eq_true_iff.mp hchk
        obtain ⟨hf, ha⟩ := Bool.and_eq_true_iff.mp hfa
        simp only [SymTerm.evalVal, bind, Option.bind,
          termDependsOnlyOnLaunchOr_congr hLaunch hBase ha,
          termDependsOnlyOnLaunchOr_congr hLaunch hBase hb]
        cases a.evalVal env₂ M₀ with
        | none => rfl
        | some va =>
          cases b.evalVal env₂ M₀ with
          | none => rfl
          | some vb => exact fn2_evalVal_envIndep hf
      | app3 f c a b =>
        cases f with
        | selp =>
          obtain ⟨hca, hb⟩ := Bool.and_eq_true_iff.mp hchk
          obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.mp hca
          simp only [SymTerm.evalVal, bind, Option.bind,
            termDependsOnlyOnLaunchOr_congr hLaunch hBase hc,
            termDependsOnlyOnLaunchOr_congr hLaunch hBase ha,
            termDependsOnlyOnLaunchOr_congr hLaunch hBase hb]
        | _ => cases hchk
      | unknown => cases hchk

private theorem checkGuardTidBounds_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (htBound : (t : ℤ) < 4294967296) :
    ∀ {g : SymTerm} {tidLo tidHi : Nat},
      HoldsIn env M₀ g → checkGuardTidBounds g tidLo tidHi = true →
      tidLo ≤ t ∧ t < tidHi
  | g, tidLo, tidHi, hg, hchk => by
    unfold checkGuardTidBounds at hchk
    split at hchk
    · rename_i a b
      have ⟨ha, hb⟩ := holdsIn_pbin_and hg
      rcases Bool.or_eq_true_iff.mp hchk with hL | hR
      · exact checkGuardTidBounds_sound htid htBound ha hL
      · exact checkGuardTidBounds_sound htid htBound hb hR
    · rename_i ty sh c k
      obtain ⟨hns, hcond⟩ := Bool.and_eq_true_iff.mp hchk
      have htyNs : ty.basic ≠ .s := bne_iff_ne.mp hns
      obtain ⟨hsh0, hsh31, hc0, hck, hk31, hloEq, hhiEq⟩ := decide_eq_true_eq.mp hcond
      have hmin : min sh.toNat 32 = sh.toNat := by omega
      have hpowPos : (0 : ℤ) < (2 : ℤ) ^ sh.toNat := by positivity
      have hdivRange : 0 ≤ (t : ℤ) / (2 : ℤ) ^ sh.toNat ∧ (t : ℤ) / (2 : ℤ) ^ sh.toNat < 2147483648 := by
        constructor
        · exact Int.ediv_nonneg (by omega) (by omega)
        · have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ sh.toNat := by
            have : 2 ≤ 2 ^ sh.toNat := Nat.le_self_pow (by omega) 2
            exact_mod_cast this
          have hdm0 := Int.emod_add_mul_ediv (t : ℤ) ((2 : ℤ) ^ sh.toNat)
          have hrem0' : 0 ≤ (t : ℤ) % (2 : ℤ) ^ sh.toNat := Int.emod_nonneg _ (by omega)
          have hq0 : 0 ≤ (t : ℤ) / (2 : ℤ) ^ sh.toNat := Int.ediv_nonneg (by omega) (by omega)
          nlinarith
      simp only [HoldsIn, SymTerm.evalVal, htid, bind, Option.bind,
        Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        ITy.read, Width.bits, hmin, IBin.eval, Cmp.eval, htyNs, reduceCtorEq,
        Option.map_some, Option.some.injEq, Val.int.injEq] at hg
      norm_num only at hg
      have hqMod : (t : ℤ) / (2 : ℤ) ^ sh.toNat % 4294967296 = (t : ℤ) / (2 : ℤ) ^ sh.toNat :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have hqS : toSigned .w32 ((t : ℤ) / (2 : ℤ) ^ sh.toNat) = (t : ℤ) / (2 : ℤ) ^ sh.toNat :=
        toSigned_w32_of_range (by omega) (by omega)
      have hcS : toSigned .w32 c = c := toSigned_w32_of_range (by omega) (by omega)
      rw [hqMod, hqS, hcS] at hg
      have hsumMod : ((t : ℤ) / (2 : ℤ) ^ sh.toNat + c) % 4294967296 = (t : ℤ) / (2 : ℤ) ^ sh.toNat + c :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hsumMod] at hg
      have hEq : (t : ℤ) / (2 : ℤ) ^ sh.toNat + c = k := by
        by_contra hne; simp [hne] at hg
      have hqEq : (t : ℤ) / (2 : ℤ) ^ sh.toNat = k - c := by omega
      have hdm := Int.emod_add_mul_ediv (t : ℤ) ((2 : ℤ) ^ sh.toNat)
      have hrem0 : 0 ≤ (t : ℤ) % (2 : ℤ) ^ sh.toNat := Int.emod_nonneg _ (by omega)
      have hremLt : (t : ℤ) % (2 : ℤ) ^ sh.toNat < (2 : ℤ) ^ sh.toNat := Int.emod_lt_of_pos _ hpowPos
      rw [hqEq] at hdm
      have hlo : (tidLo : ℤ) ≤ (t : ℤ) := by nlinarith
      have hhi : (t : ℤ) < (tidHi : ℤ) := by nlinarith
      exact ⟨by omega, by omega⟩
    · rename_i ty d k
      obtain ⟨hns, hcond⟩ := Bool.and_eq_true_iff.mp hchk
      have htyNs : ty.basic ≠ .s := bne_iff_ne.mp hns
      obtain ⟨hd0, hd32, hk0, hk32, hloLe, hhiLe⟩ := decide_eq_true_eq.mp hcond
      have hdNe : d ≠ 0 := by omega
      have htdiv : (t : ℤ).tdiv d = (t : ℤ) / d := Int.tdiv_eq_ediv_of_nonneg (by omega)
      have hq0 : 0 ≤ (t : ℤ) / d := Int.ediv_nonneg (by omega) (by omega)
      have hqLt : (t : ℤ) / d < 4294967296 := by
        have hdm := Int.emod_add_mul_ediv (t : ℤ) d
        have hr := Int.emod_nonneg (t : ℤ) (by omega : d ≠ 0)
        nlinarith
      have hqMod : (t : ℤ) / d % 4294967296 = (t : ℤ) / d := Int.emod_eq_of_lt hq0 hqLt
      simp only [HoldsIn, SymTerm.evalVal, htid, bind, Option.bind,
        Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        ITy.read, Width.bits, IBin.eval, Cmp.eval, htyNs, reduceCtorEq,
        false_and, or_false, hdNe, htdiv,
        Option.map_some, Option.some.injEq, Val.int.injEq] at hg
      norm_num only at hg
      rw [hqMod] at hg
      have hEq : (t : ℤ) / d = k := by by_contra hne; simp [hne] at hg
      have hdm := Int.emod_add_mul_ediv (t : ℤ) d
      have hrem0 : 0 ≤ (t : ℤ) % d := Int.emod_nonneg _ (by omega)
      have hremLt : (t : ℤ) % d < d := Int.emod_lt_of_pos _ hd0
      rw [hEq] at hdm
      have hlo : (tidLo : ℤ) ≤ (t : ℤ) := by nlinarith
      have hhi : (t : ℤ) < (tidHi : ℤ) := by nlinarith
      exact ⟨by omega, by omega⟩
    · cases hchk

private theorem evalInt_tileBase_eq {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {numParam tileShift : Nat} {innerTerm tileBase : SymTerm} {zP zN : ℤ}
    (hsh : checkTileBaseShape true numParam innerTerm tileBase tileShift = true)
    (hP : evalInt env M₀ (.var (.param numParam .w32)) = some zP)
    (hN : evalInt env M₀ innerTerm = some zN) :
    evalInt env M₀ tileBase = some (((2 : ℤ) ^ tileShift * (zP - 1 - zN)) % 4294967296) := by
  obtain ⟨hshB, htbB⟩ := Bool.and_eq_true_iff.mp hsh
  obtain ⟨hsh0, hsh16⟩ := decide_eq_true_eq.mp hshB
  simp only [↓reduceIte] at htbB
  have htb : tileBase = .app2 (.shl { basic := .b, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.var (.param numParam .w32))
        (.app1 (.iun .not { basic := .b, width := .w32 }) innerTerm))
      (.const (tileShift : ℤ)) := (symTermEq_iff _ _).mp htbB
  subst htb
  simp only [evalInt, SymTerm.evalVal] at hP hN ⊢
  cases hvP : env (.param numParam .w32) with
  | none => rw [hvP] at hP; cases hP
  | some vP =>
    cases vP with
    | num _ _ | pair _ _ => rw [hvP] at hP; cases hP
    | int zP' =>
      rw [hvP] at hP; injection hP with hzP; subst hzP
      cases hvN : innerTerm.evalVal env M₀ with
      | none => rw [hvN] at hN; cases hN
      | some vN =>
        cases vN with
        | num _ _ | pair _ _ => rw [hvN] at hN; cases hN
        | int zN' =>
          rw [hvN] at hN; injection hN with hzN; subst hzN
          have hmin : min (tileShift : ℤ).toNat 32 = tileShift := by omega
          simp only [bind, Option.bind,
            Fn1.evalVal, Fn1.isData, Fn1.eval, Fn2.evalVal, Fn2.isData, Fn2.eval,
            ITy.read, Width.bits, IBin.eval, Bool.false_eq_true, ↓reduceIte, hmin,
            Option.map_some, Option.some.injEq]
          norm_num only
          have hmod1 : (toSigned .w32 zP' + toSigned .w32 ((-zN' - 1) % 4294967296)) % 4294967296 =
              (zP' - 1 - zN') % 4294967296 := by
            rw [Int.add_emod, toSigned_mod_2p32, toSigned_mod_2p32, Int.emod_emod, ← Int.add_emod]
            congr 1; ring
          rw [hmod1]
          have hmul : ((zP' - 1 - zN') % 4294967296 * (2 : ℤ) ^ tileShift) % 4294967296 =
              ((2 : ℤ) ^ tileShift * (zP' - 1 - zN')) % 4294967296 := by
            rw [Int.mul_comm, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
          exact hmul

private theorem evalInt_tileBase_direct_eq {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {numParam tileShift : Nat} {innerTerm tileBase : SymTerm} {zN : ℤ}
    (hsh : checkTileBaseShape false numParam innerTerm tileBase tileShift = true)
    (hN : evalInt env M₀ innerTerm = some zN) :
    evalInt env M₀ tileBase = some (((2 : ℤ) ^ tileShift * zN) % 4294967296) := by
  obtain ⟨hshB, htbB⟩ := Bool.and_eq_true_iff.mp hsh
  obtain ⟨hsh0, hsh16⟩ := decide_eq_true_eq.mp hshB
  simp only [Bool.false_eq_true, ↓reduceIte] at htbB
  have htb : tileBase = .app2 (.shl { basic := .b, width := .w32 })
      innerTerm (.const (tileShift : ℤ)) := (symTermEq_iff _ _).mp htbB
  subst htb
  simp only [evalInt, SymTerm.evalVal] at hN ⊢
  cases hvN : innerTerm.evalVal env M₀ with
  | none => rw [hvN] at hN; cases hN
  | some vN =>
    cases vN with
    | num _ _ | pair _ _ => rw [hvN] at hN; cases hN
    | int zN' =>
      rw [hvN] at hN; injection hN with hzN; subst hzN
      have hmin : min (tileShift : ℤ).toNat 32 = tileShift := by omega
      simp only [bind, Option.bind,
        Fn2.evalVal, Fn2.isData, Fn2.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, hmin,
        Option.map_some, Option.some.injEq]
      norm_num only
      rw [Int.mul_comm]

private theorem evalInt_tidDiv_eq {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tidLo tidHi t : Nat} {tidOff divC : ℤ}
    (htid : env .tid = some (.int t)) (htLo : tidLo ≤ t) (htHi : t < tidHi)
    (hdiv0 : 0 < divC) (hdiv31 : divC < 2 ^ 31)
    (hloOff : 0 ≤ (tidLo : ℤ) + toSigned .w32 tidOff)
    (hhiOff : (tidHi : ℤ) + toSigned .w32 tidOff < 2 ^ 31) :
    evalInt env M₀ (.app1 (.cvt true .w32 false .w64 .w64)
      (.app2 (.ibin .div { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var .tid) (.const tidOff))
        (.const divC))) =
    some (toSigned .w32 ((((t : ℤ) + toSigned .w32 tidOff) / divC) % 4294967296) % 18446744073709551616) := by
  have htoff_sum : (toSigned .w32 (t : ℤ) + toSigned .w32 tidOff) % 4294967296 = (t : ℤ) + toSigned .w32 tidOff := by
    rw [Int.add_emod, toSigned_mod_2p32, ← Int.add_emod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have htd_nonneg : 0 ≤ (t : ℤ) + toSigned .w32 tidOff := by omega
  have htd_lt : (t : ℤ) + toSigned .w32 tidOff < 2147483648 := by omega
  have htdS : toSigned .w32 ((t : ℤ) + toSigned .w32 tidOff) = (t : ℤ) + toSigned .w32 tidOff :=
    toSigned_w32_of_range (by omega) htd_lt
  have hdivS : toSigned .w32 divC = divC := toSigned_w32_of_range (by omega) hdiv31
  have hdivNe : divC ≠ 0 := by omega
  have hdivNeM1 : divC ≠ -1 := by omega
  have hdiv_eq : ((t : ℤ) + toSigned .w32 tidOff).tdiv divC = ((t : ℤ) + toSigned .w32 tidOff) / divC :=
    Int.tdiv_eq_ediv_of_nonneg htd_nonneg
  simp only [evalInt, SymTerm.evalVal, htid, bind, Option.bind,
    Fn1.evalVal, Fn1.isData, Fn1.eval, Fn2.evalVal, Fn2.isData, Fn2.eval,
    ITy.read, Width.bits, IBin.eval, Bool.false_eq_true, false_and, ↓reduceIte]
  norm_num only
  simp only [htoff_sum, htdS, hdivS, hdivNe, hdivNeM1, hdiv_eq,
    Bool.false_eq_true, false_and, and_false, or_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  norm_num only
  simp only [Int.emod_emod]

private theorem checkIdxModeA_rev_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {numParam tileShift tidLo tidHi t : Nat} {innerTerm tileBase idx : SymTerm} {zi : ℤ}
    (hsh : checkTileBaseShape true numParam innerTerm tileBase tileShift = true)
    (hA : checkIdxModeA true numParam innerTerm tileShift tidLo tidHi idx = true)
    (htid : env .tid = some (.int t)) (htLo : tidLo ≤ t) (htHi : t < tidHi)
    (hzi : evalInt env M₀ idx = some zi) :
    ∃ zb r, evalInt env M₀ tileBase = some zb ∧
      0 ≤ zb ∧ zb < 4294967296 ∧ zb % (2 : ℤ) ^ tileShift = 0 ∧
      0 ≤ r ∧ r < (2 : ℤ) ^ tileShift ∧ zi % 4294967296 = zb + r := by
  unfold checkIdxModeA at hA
  simp only [↓reduceIte] at hA
  split at hA
  · rename_i c₀ nTerm negB pOff posB tidOff divC
    simp only [Bool.and_eq_true, beq_iff_eq, symTermEq_iff, decide_eq_true_eq] at hA
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hdiv0, hdiv31, hloOff, hhiOff, hc0Lo, hc0Hi⟩ := hA
    obtain ⟨hsh0, hsh16⟩ := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hsh).1
    set B : ℤ := (2 : ℤ) ^ tileShift
    have hBpos : 0 < B := by positivity
    have hBdvd : B ∣ (4294967296 : ℤ) := by
      refine ⟨(2 : ℤ) ^ (32 - tileShift), ?_⟩
      show (4294967296 : ℤ) = (2 : ℤ) ^ tileShift * (2 : ℤ) ^ (32 - tileShift)
      rw [← pow_add, show tileShift + (32 - tileShift) = 32 by omega]; norm_num
    have htdEval := evalInt_tidDiv_eq (M₀ := M₀) htid htLo htHi hdiv0 hdiv31 hloOff hhiOff
    unfold evalInt at htdEval hzi
    cases hvN : nTerm.evalVal env M₀ with
    | none => simp [SymTerm.evalVal, hvN] at hzi
    | some vN =>
      cases vN with
      | num _ _ | pair _ _ => simp [SymTerm.evalVal, hvN, Fn1.evalVal, Fn1.instr] at hzi
      | int zN =>
        cases hvP : env (.param pOff .w32) with
        | none => simp [SymTerm.evalVal, hvN, hvP] at hzi
        | some vP =>
          cases vP with
          | num _ _ | pair _ _ => simp [SymTerm.evalVal, hvN, hvP, Fn1.evalVal, Fn1.instr] at hzi
          | int zP =>
            have hP : evalInt env M₀ (.var (.param pOff .w32)) = some zP := by simp [evalInt, SymTerm.evalVal, hvP]
            have hN : evalInt env M₀ nTerm = some zN := by simp [evalInt, hvN]
            have htb := evalInt_tileBase_eq hsh hP hN
            set zb : ℤ := (B * (zP - 1 - zN)) % 4294967296
            have hzb0 : 0 ≤ zb := Int.emod_nonneg _ (by omega)
            have hzbLt : zb < 4294967296 := Int.emod_lt_of_pos _ (by omega)
            have hzbMod : zb % B = 0 := by
              show ((B * (zP - 1 - zN)) % 4294967296) % B = 0
              rw [Int.emod_emod_of_dvd _ hBdvd, Int.mul_emod_right]
            have htd_nonneg : 0 ≤ (t : ℤ) + toSigned .w32 tidOff := by omega
            have hq_nonneg : 0 ≤ ((t : ℤ) + toSigned .w32 tidOff) / divC := Int.ediv_nonneg htd_nonneg (by omega)
            have hq_le : ((t : ℤ) + toSigned .w32 tidOff) / divC ≤ ((tidHi : ℤ) - 1 + toSigned .w32 tidOff) / divC :=
              Int.ediv_le_ediv (by omega) (by omega)
            have htdVal : (SymTerm.app1 (.cvt true .w32 false .w64 .w64)
                (.app2 (.ibin .div { basic := .s, width := .w32 })
                  (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var .tid) (.const tidOff))
                  (.const divC))).evalVal env M₀ =
                some (.int (toSigned .w32 ((((t : ℤ) + toSigned .w32 tidOff) / divC) % 4294967296) % 18446744073709551616)) := by
              cases hvT : (SymTerm.app1 (.cvt true .w32 false .w64 .w64)
                (.app2 (.ibin .div { basic := .s, width := .w32 })
                  (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var .tid) (.const tidOff))
                  (.const divC))).evalVal env M₀ with
              | none => rw [hvT] at htdEval; cases htdEval
              | some vT =>
                cases vT with
                | num _ _ | pair _ _ => rw [hvT] at htdEval; cases htdEval
                | int zT => rw [hvT] at htdEval; injection htdEval with h; rw [h]
            rw [SymTerm.evalVal] at hzi
            rw [htdVal] at hzi
            simp only [SymTerm.evalVal, hvN, hvP, bind, Option.bind,
              Fn1.evalVal, Fn1.isData, Fn1.eval, Fn2.evalVal, Fn2.isData, Fn2.eval,
              ITy.read, Width.bits, IBin.eval, Bool.false_eq_true, false_and, ↓reduceIte,
              Option.map_some, Option.some.injEq] at hzi
            norm_num only at hzi
            set q : ℤ := ((t : ℤ) + toSigned .w32 tidOff) / divC
            set r : ℤ := (c₀ + B) + q
            have hr0 : 0 ≤ r := by omega
            have hrLt : r < B := by omega
            have hziMod : zi % 4294967296 = (B * (zP - 1 - zN) + r) % 4294967296 := by
              rw [← hzi]
              norm_num only
              simp only [mod_2p64_mod_2p32, Int.add_emod, Int.mul_emod,
                toSigned_w64_mod_2p32, toSigned_mod_2p32, Int.emod_emod]
              simp only [← Int.mul_emod, ← Int.add_emod]
              congr 1; ring
            have hzb_plus_r : (zb + r) % 4294967296 = zb + r := by
              have hlt : zb + r < 4294967296 := by
                obtain ⟨kB, hkB⟩ := hBdvd
                have hq1 := Int.emod_add_mul_ediv zb B
                rw [hzbMod, zero_add] at hq1
                have hle : zb ≤ 4294967296 - B := by
                  have hkLt : zb / B < kB := by nlinarith
                  nlinarith
                omega
              exact Int.emod_eq_of_lt (by omega) hlt
            refine ⟨zb, r, htb, hzb0, hzbLt, hzbMod, hr0, hrLt, ?_⟩
            rw [hziMod, Int.add_emod, ← hzb_plus_r, Int.add_emod, Int.emod_eq_of_lt hzb0 hzbLt]
            simp only [Int.emod_emod, Int.add_emod]
  · cases hA

private theorem checkIdxModeA_direct_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {numParam tileShift tidLo tidHi t : Nat} {innerTerm tileBase idx : SymTerm} {zi : ℤ}
    (hsh : checkTileBaseShape false numParam innerTerm tileBase tileShift = true)
    (hA : checkIdxModeA false numParam innerTerm tileShift tidLo tidHi idx = true)
    (htid : env .tid = some (.int t)) (htLo : tidLo ≤ t) (htHi : t < tidHi)
    (hzi : evalInt env M₀ idx = some zi) :
    ∃ zb r, evalInt env M₀ tileBase = some zb ∧
      0 ≤ zb ∧ zb < 4294967296 ∧ zb % (2 : ℤ) ^ tileShift = 0 ∧
      0 ≤ r ∧ r < (2 : ℤ) ^ tileShift ∧ zi % 4294967296 = zb + r := by
  unfold checkIdxModeA at hA
  simp only [Bool.false_eq_true, ↓reduceIte] at hA
  obtain ⟨hsh0, hsh8⟩ := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hsh).1
  set B : ℤ := (2 : ℤ) ^ tileShift
  have hBpos : 0 < B := by positivity
  have hBdvd : B ∣ (4294967296 : ℤ) := by
    refine ⟨(2 : ℤ) ^ (32 - tileShift), ?_⟩
    show (4294967296 : ℤ) = (2 : ℤ) ^ tileShift * (2 : ℤ) ^ (32 - tileShift)
    rw [← pow_add, show tileShift + (32 - tileShift) = 32 by omega]; norm_num
  have hDirectStep : ∀ (c₀ tidOff divC : ℤ) (nTerm : SymTerm),
      nTerm = innerTerm →
      0 < divC → divC < 2 ^ 31 →
      0 ≤ (tidLo : ℤ) + toSigned .w32 tidOff → (tidHi : ℤ) + toSigned .w32 tidOff < 2 ^ 31 →
      0 ≤ c₀ → c₀ + ((tidHi : ℤ) - 1 + toSigned .w32 tidOff) / divC < B →
      ∀ (zN : ℤ), evalInt env M₀ nTerm = some zN →
      zi % 4294967296 = (B * zN + (c₀ + ((t : ℤ) + toSigned .w32 tidOff) / divC)) % 4294967296 →
      ∃ zb r, evalInt env M₀ tileBase = some zb ∧
        0 ≤ zb ∧ zb < 4294967296 ∧ zb % B = 0 ∧
        0 ≤ r ∧ r < B ∧ zi % 4294967296 = zb + r := by
    intro c₀ tidOff divC nTerm hnEq hdiv0 hdiv31 hloOff hhiOff hc0Lo hc0Hi zN hN hziMod
    subst hnEq
    have htb := evalInt_tileBase_direct_eq hsh hN
    set zb : ℤ := (B * zN) % 4294967296
    have hzb0 : 0 ≤ zb := Int.emod_nonneg _ (by omega)
    have hzbLt : zb < 4294967296 := Int.emod_lt_of_pos _ (by omega)
    have hzbMod : zb % B = 0 := by
      show ((B * zN) % 4294967296) % B = 0
      rw [Int.emod_emod_of_dvd _ hBdvd, Int.mul_emod_right]
    have htd_nonneg : 0 ≤ (t : ℤ) + toSigned .w32 tidOff := by omega
    have hq_nonneg : 0 ≤ ((t : ℤ) + toSigned .w32 tidOff) / divC := Int.ediv_nonneg htd_nonneg (by omega)
    have hq_le : ((t : ℤ) + toSigned .w32 tidOff) / divC ≤ ((tidHi : ℤ) - 1 + toSigned .w32 tidOff) / divC :=
      Int.ediv_le_ediv (by omega) (by omega)
    set r : ℤ := c₀ + ((t : ℤ) + toSigned .w32 tidOff) / divC
    have hr0 : 0 ≤ r := by omega
    have hrLt : r < B := by omega
    have hzb_plus_r : (zb + r) % 4294967296 = zb + r := by
      have hlt : zb + r < 4294967296 := by
        obtain ⟨kB, hkB⟩ := hBdvd
        have hq1 := Int.emod_add_mul_ediv zb B
        rw [hzbMod, zero_add] at hq1
        have hle : zb ≤ 4294967296 - B := by
          have hkLt : zb / B < kB := by nlinarith
          nlinarith
        omega
      exact Int.emod_eq_of_lt (by omega) hlt
    refine ⟨zb, r, htb, hzb0, hzbLt, hzbMod, hr0, hrLt, ?_⟩
    rw [hziMod, Int.add_emod, ← hzb_plus_r, Int.add_emod, Int.emod_eq_of_lt hzb0 hzbLt]
    simp only [Int.emod_emod, Int.add_emod]
  have htdValOf : ∀ {tidOff divC : ℤ}, 0 < divC → divC < 2 ^ 31 →
      0 ≤ (tidLo : ℤ) + toSigned .w32 tidOff → (tidHi : ℤ) + toSigned .w32 tidOff < 2 ^ 31 →
      (SymTerm.app1 (.cvt true .w32 false .w64 .w64)
        (.app2 (.ibin .div { basic := .s, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var .tid) (.const tidOff))
          (.const divC))).evalVal env M₀ =
      some (.int (toSigned .w32 ((((t : ℤ) + toSigned .w32 tidOff) / divC) % 4294967296) % 18446744073709551616)) := by
    intro tidOff divC hdiv0 hdiv31 hloOff hhiOff
    have htdEval := evalInt_tidDiv_eq (M₀ := M₀) htid htLo htHi hdiv0 hdiv31 hloOff hhiOff
    unfold evalInt at htdEval
    cases hvT : (SymTerm.app1 (.cvt true .w32 false .w64 .w64)
      (.app2 (.ibin .div { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var .tid) (.const tidOff))
        (.const divC))).evalVal env M₀ with
    | none => rw [hvT] at htdEval; cases htdEval
    | some vT =>
      cases vT with
      | num _ _ | pair _ _ => rw [hvT] at htdEval; cases htdEval
      | int zT => rw [hvT] at htdEval; injection htdEval with h; rw [h]
  split at hA
  · rename_i nTerm posB tidOff divC
    simp only [Bool.and_eq_true, beq_iff_eq, symTermEq_iff, decide_eq_true_eq] at hA
    obtain ⟨⟨hnEq, rfl⟩, hdiv0, hdiv31, hloOff, hhiOff, hc0Hi⟩ := hA
    have htdVal := htdValOf hdiv0 hdiv31 hloOff hhiOff
    unfold evalInt at hzi
    cases hvN : nTerm.evalVal env M₀ with
    | none => simp [SymTerm.evalVal, hvN] at hzi
    | some vN =>
      cases vN with
      | num _ _ | pair _ _ => simp [SymTerm.evalVal, hvN, Fn1.evalVal, Fn1.instr] at hzi
      | int zN =>
        have hN : evalInt env M₀ nTerm = some zN := by simp [evalInt, hvN]
        rw [SymTerm.evalVal] at hzi
        rw [htdVal] at hzi
        simp only [SymTerm.evalVal, hvN, bind, Option.bind,
          Fn1.evalVal, Fn1.isData, Fn1.eval, Fn2.evalVal, Fn2.isData, Fn2.eval,
          ITy.read, Width.bits, IBin.eval, Bool.false_eq_true, false_and, ↓reduceIte,
          Option.map_some, Option.some.injEq] at hzi
        norm_num only at hzi
        have hziMod : zi % 4294967296 = (B * zN + (0 + ((t : ℤ) + toSigned .w32 tidOff) / divC)) % 4294967296 := by
          rw [← hzi]
          norm_num only
          simp only [mod_2p64_mod_2p32, Int.add_emod, Int.mul_emod,
            toSigned_w64_mod_2p32, toSigned_mod_2p32, Int.emod_emod]
          simp only [← Int.mul_emod, ← Int.add_emod]
          congr 1; ring
        exact hDirectStep 0 tidOff divC nTerm hnEq hdiv0 hdiv31 hloOff hhiOff (by omega) (by omega) zN hN hziMod
  · rename_i c₀ nTerm posB tidOff divC
    simp only [Bool.and_eq_true, beq_iff_eq, symTermEq_iff, decide_eq_true_eq] at hA
    obtain ⟨⟨hnEq, rfl⟩, hdiv0, hdiv31, hloOff, hhiOff, hc0Lo, hc0Hi⟩ := hA
    have htdVal := htdValOf hdiv0 hdiv31 hloOff hhiOff
    unfold evalInt at hzi
    cases hvN : nTerm.evalVal env M₀ with
    | none => simp [SymTerm.evalVal, hvN] at hzi
    | some vN =>
      cases vN with
      | num _ _ | pair _ _ => simp [SymTerm.evalVal, hvN, Fn1.evalVal, Fn1.instr] at hzi
      | int zN =>
        have hN : evalInt env M₀ nTerm = some zN := by simp [evalInt, hvN]
        rw [SymTerm.evalVal] at hzi
        rw [htdVal] at hzi
        simp only [SymTerm.evalVal, hvN, bind, Option.bind,
          Fn1.evalVal, Fn1.isData, Fn1.eval, Fn2.evalVal, Fn2.isData, Fn2.eval,
          ITy.read, Width.bits, IBin.eval, Bool.false_eq_true, false_and, ↓reduceIte,
          Option.map_some, Option.some.injEq] at hzi
        norm_num only at hzi
        have hziMod : zi % 4294967296 = (B * zN + (c₀ + ((t : ℤ) + toSigned .w32 tidOff) / divC)) % 4294967296 := by
          rw [← hzi]
          norm_num only
          simp only [mod_2p64_mod_2p32, Int.add_emod, Int.mul_emod,
            toSigned_w64_mod_2p32, toSigned_mod_2p32, Int.emod_emod]
          simp only [← Int.mul_emod, ← Int.add_emod]
          congr 1; ring
        exact hDirectStep c₀ tidOff divC nTerm hnEq hdiv0 hdiv31 hloOff hhiOff hc0Lo hc0Hi zN hN hziMod
  · cases hA

private theorem checkIdxModeA_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {reversed : Bool} {numParam tileShift tidLo tidHi t : Nat} {innerTerm tileBase idx : SymTerm} {zi : ℤ}
    (hsh : checkTileBaseShape reversed numParam innerTerm tileBase tileShift = true)
    (hA : checkIdxModeA reversed numParam innerTerm tileShift tidLo tidHi idx = true)
    (htid : env .tid = some (.int t)) (htLo : tidLo ≤ t) (htHi : t < tidHi)
    (hzi : evalInt env M₀ idx = some zi) :
    ∃ zb r, evalInt env M₀ tileBase = some zb ∧
      0 ≤ zb ∧ zb < 4294967296 ∧ zb % (2 : ℤ) ^ tileShift = 0 ∧
      0 ≤ r ∧ r < (2 : ℤ) ^ tileShift ∧ zi % 4294967296 = zb + r := by
  cases reversed with
  | true => exact checkIdxModeA_rev_sound hsh hA htid htLo htHi hzi
  | false => exact checkIdxModeA_direct_sound hsh hA htid htLo htHi hzi

private theorem scratch_eval_r1 (w : Width) (v1 : Val 𝕜) (rest : List (Val 𝕜)) :
    (Scratch.thread (v1 :: rest)).eval (Scratch.r (τ := .bits w) 1) = v1 := by
  cases w <;> rfl

private theorem scratch_eval_r2 (w : Width) (v1 v2 : Val 𝕜) (rest : List (Val 𝕜)) :
    (Scratch.thread (v1 :: v2 :: rest)).eval (Scratch.r (τ := .bits w) 2) = v2 := by
  cases w <;> rfl

private theorem laneShift_lt8_none {u : Val 𝕜} {k : Nat} (hk0 : 0 < k) (hk8 : k < 8) :
    laneShift true .w32 u k = none := by
  unfold laneShift
  cases hu : u.floatWidth? with
  | none => rfl
  | some g =>
    have hne : k % g.bits ≠ 0 := by cases g <;> simp [Width.bits] <;> omega
    simp [bind, Option.bind, hne]

private theorem lanes_len {g : Width} : ∀ {w : Width} {u : Val 𝕜} {ls : List (Val 𝕜)},
    u.lanes g w = some ls → ls.length = w.bits / g.bits ∧ g.bits ≤ w.bits
  | w, u, ls, h => by
    unfold Val.lanes at h
    by_cases hwg : w = g
    · rw [if_pos hwg] at h; injection h with h; subst h; subst hwg
      have hpos : 0 < w.bits := by cases w <;> decide
      exact ⟨by simp [Nat.div_self hpos], le_refl _⟩
    · rw [if_neg hwg] at h
      cases u with
      | num _ _ => cases h
      | int z =>
        dsimp only at h
        by_cases hle : g.bits ≤ w.bits
        · rw [if_pos hle] at h; injection h with h; subst h; exact ⟨by simp, hle⟩
        · rw [if_neg hle] at h; cases h
      | pair lo hi =>
        cases hh : w.half? with
        | none => simp [hh] at h
        | some h' =>
          simp only [hh, bind, Option.bind] at h
          cases hl : lo.lanes g h' with
          | none => rw [hl] at h; cases h
          | some ls1 =>
            rw [hl] at h
            cases hr : hi.lanes g h' with
            | none => rw [hr] at h; cases h
            | some ls2 =>
              rw [hr] at h; simp only [pure, Option.pure_def, Option.some.injEq] at h; subst h
              have ⟨ih1, hle1⟩ := lanes_len hl
              have ⟨ih2, _⟩ := lanes_len hr
              have hdiv : h'.bits / g.bits + h'.bits / g.bits = w.bits / g.bits ∧ g.bits ≤ w.bits := by
                cases w <;> cases h' <;> simp [Width.half?] at hh <;>
                  cases g <;> simp [Width.bits] at hle1 ⊢
              exact ⟨by simp [ih1, ih2, hdiv.1], hdiv.2⟩

private theorem lanes_has_nonint {g : Width} : ∀ {w : Width} {u : Val 𝕜} {ls : List (Val 𝕜)},
    u.floatWidth? ≠ none → u.lanes g w = some ls → ∃ a ∈ ls, ∀ z, a ≠ Val.int z
  | w, u, ls, hfw, h => by
    unfold Val.lanes at h
    by_cases hwg : w = g
    · rw [if_pos hwg] at h; injection h with h; subst h
      refine ⟨u, List.mem_cons_self, ?_⟩
      intro z hz; subst hz; simp [Val.floatWidth?] at hfw
    · rw [if_neg hwg] at h
      cases u with
      | int _ => simp [Val.floatWidth?] at hfw
      | num _ _ => cases h
      | pair lo hi =>
        cases hh : w.half? with
        | none => simp [hh] at h
        | some h' =>
          simp only [hh, bind, Option.bind] at h
          cases hl : lo.lanes g h' with
          | none => rw [hl] at h; cases h
          | some ls1 =>
            rw [hl] at h
            cases hr : hi.lanes g h' with
            | none => rw [hr] at h; cases h
            | some ls2 =>
              rw [hr] at h; simp only [pure, Option.pure_def, Option.some.injEq] at h; subst h
              simp only [Val.floatWidth?] at hfw
              cases h1 : lo.floatWidth? with
              | some g1 =>
                obtain ⟨a, hmem, hni⟩ := lanes_has_nonint (by rw [h1]; exact fun hc => by cases hc) hl
                exact ⟨a, List.mem_append_left _ hmem, hni⟩
              | none =>
                cases h2 : hi.floatWidth? with
                | some g2 =>
                  obtain ⟨a, hmem, hni⟩ := lanes_has_nonint (by rw [h2]; exact fun hc => by cases hc) hr
                  exact ⟨a, List.mem_append_right _ hmem, hni⟩
                | none => rw [h1, h2] at hfw; exact absurd rfl hfw

private theorem mapM_none_of_mem_none {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, (∃ x ∈ xs, f x = none) → xs.mapM f = none
  | [], ⟨_, h, _⟩ => by cases h
  | x :: xs, ⟨y, hy, hfy⟩ => by
    simp only [List.mapM_cons, bind, Option.bind]
    rcases List.mem_cons.mp hy with rfl | hmem
    · rw [hfy]
    · cases hfx : f x with
      | none => rfl
      | some _ => rw [mapM_none_of_mem_none ⟨y, hmem, hfy⟩]

private theorem laneBin_div_none {u v : Val 𝕜} :
    laneBin .div .w32 u v = none := by
  unfold laneBin
  cases hlw : laneWidth? u v with
  | none => rfl
  | some g =>
    have hfw : u.floatWidth? ≠ none ∨ v.floatWidth? ≠ none := by
      unfold laneWidth? at hlw
      cases h1 : u.floatWidth? with
      | some _ => left; exact fun hc => by cases hc
      | none =>
        cases h2 : v.floatWidth? with
        | some _ => right; exact fun hc => by cases hc
        | none => rw [h1, h2] at hlw; cases hlw
    simp only [bind, Option.bind]
    cases hl : u.lanes g .w32 with
    | none => rfl
    | some ls =>
      cases hm : v.lanes g .w32 with
      | none => rfl
      | some ms =>
        have hlen : ls.length = ms.length := (lanes_len hl).1.trans (lanes_len hm).1.symm
        have hex : ∃ p ∈ ls.zip ms, laneLogic (𝕜 := 𝕜) .div g p.1 p.2 = none := by
          rcases hfw with hfu | hfv
          · obtain ⟨a, haMem, haNi⟩ := lanes_has_nonint hfu hl
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haMem
            refine ⟨(ls[i], ms[i]'(by omega)), ?_, ?_⟩
            · rw [List.mem_iff_getElem]; exact ⟨i, by simp [hlen]; omega, by simp⟩
            · cases ha : ls[i] with
              | int z => exact absurd ha (haNi z)
              | num f x => cases ms[i]'(by omega) <;> simp [laneLogic, floatMask]
              | pair _ _ => cases ms[i]'(by omega) <;> simp [laneLogic]
          · obtain ⟨b, hbMem, hbNi⟩ := lanes_has_nonint hfv hm
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbMem
            refine ⟨(ls[i]'(by omega), ms[i]), ?_, ?_⟩
            · rw [List.mem_iff_getElem]; exact ⟨i, by simp [hlen]; omega, by simp⟩
            · cases hb : ms[i] with
              | int z => exact absurd hb (hbNi z)
              | num f x => cases ls[i]'(by omega) <;> simp [laneLogic, floatMask]
              | pair _ _ => cases ls[i]'(by omega) <;> simp [laneLogic]
        simp [mapM_none_of_mem_none hex]

private theorem shl_w32_always_int {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tileShift : Nat} {v vTB : Val 𝕜} (h0 : 0 < tileShift) (h8 : tileShift < 8)
    (heq : Fn2.evalVal env M₀ (.shl { basic := .b, width := .w32 }) v (.int tileShift) = some vTB) :
    ∃ zx : ℤ, vTB = .int ((zx * (2 : ℤ) ^ tileShift) % 4294967296) := by
  have hmin : min (tileShift : ℤ).toNat 32 = tileShift := by omega
  have htsBits : (Val.int (tileShift : ℤ) : Val 𝕜).bits? .w32 = some (tileShift : ℤ) := rfl
  cases v with
  | int zx =>
    simp only [Fn2.evalVal, Fn2.isData, Fn2.eval, Width.bits, hmin,
      Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at heq
    norm_num only at heq
    exact ⟨zx, heq.symm⟩
  | num f x =>
    simp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec,
      scratch_eval_r1, scratch_eval_r2, withInt, withIntOr, withSome,
      htsBits, Width.half?, Width.bits, show (tileShift : ℤ).toNat = tileShift by omega,
      laneShift_lt8_none h0 h8] at heq
    cases hb : (Val.num f x).bits? .w32 with
    | none => simp [hb] at heq
    | some zx =>
      simp only [hb, Thread.setInt, Thread.set, Thread.next, RegFile.set, RegFile.get, upd,
        Width.bits, show min tileShift 32 = tileShift by omega, Option.some.injEq, ↓reduceIte] at heq
      norm_num only at heq
      exact ⟨zx, heq.symm⟩
  | pair lo hi =>
    have hne16 : (tileShift : ℤ) ≠ ((16 : ℕ) : ℤ) := by omega
    simp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec,
      scratch_eval_r1, scratch_eval_r2, withInt, withIntOr, withSome,
      htsBits, Width.half?, Width.bits, show (tileShift : ℤ).toNat = tileShift by omega,
      laneShift_lt8_none h0 h8] at heq
    have hfinish : (match (match (Val.pair lo hi).bits? .w32 with
        | some x => Outcome.next ((Scratch.thread [Val.pair lo hi, Val.int ↑tileShift]).setInt (⟨0⟩ : Reg (.bits .w32)) (x * 2 ^ min tileShift 32)).next Scratch.shared
        | none => Outcome.wrong "integer operand holds a float without exact bits") with
      | Outcome.next th _ => some (th.regs.get (⟨0⟩ : Reg (.bits .w32)))
      | _ => none) = some vTB := by
      cases lo with
      | int _ | pair _ _ => exact heq
      | num _ _ => simp only [hne16, ↓reduceIte] at heq; exact heq
    cases hb : (Val.pair lo hi).bits? .w32 with
    | none => simp [hb] at hfinish
    | some zx =>
      simp only [hb, Thread.setInt, Thread.set, Thread.next, RegFile.set, RegFile.get, upd,
        Width.bits, show min tileShift 32 = tileShift by omega, Option.some.injEq, ↓reduceIte] at hfinish
      norm_num only at hfinish
      exact ⟨zx, hfinish.symm⟩

private theorem div_u32_always_nonneg_int {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {u v vDiv : Val 𝕜}
    (heq : Fn2.evalVal env M₀ (.ibin .div { basic := .u, width := .w32 }) u v = some vDiv) :
    ∃ za : ℤ, vDiv = .int za ∧ 0 ≤ za ∧ za < 4294967296 := by
  have hFromScratch : ∀ (u' v' : Val 𝕜),
      Scratch.run (.ibin .div { basic := .u, width := .w32 } ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits .w32) 0 [u', v'] = some vDiv →
      ∃ za : ℤ, vDiv = .int za ∧ 0 ≤ za ∧ za < 4294967296 := by
    intro u' v' hs
    simp only [Scratch.run, exec, scratch_eval_r1, scratch_eval_r2,
      laneBin_div_none, withIntOr, withSome, reduceCtorEq, ↓reduceIte] at hs
    cases hu : u'.bits? .w32 with
    | none => cases u' <;> cases v' <;> simp [hu] at hs
    | some xu =>
      cases hv : v'.bits? .w32 with
      | none => cases u' <;> cases v' <;> simp [hu, hv] at hs
      | some xv =>
        cases hdiv : IBin.div.eval { basic := .u, width := .w32 } (ITy.read { basic := .u, width := .w32 } xu) (ITy.read { basic := .u, width := .w32 } xv) with
        | none => cases u' <;> cases v' <;> simp [hu, hv, hdiv] at hs
        | some r =>
          have hres : some (Val.int (r % 4294967296)) = some vDiv := by
            cases u' <;> cases v' <;>
            ( simp only [hu, hv, hdiv, Thread.setInt, Thread.set, Thread.next, RegFile.set, RegFile.get, upd,
                Width.bits, ↓reduceIte] at hs
              norm_num only at hs; exact hs )
          injection hres with hr
          exact ⟨r % 4294967296, hr.symm, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  cases u with
  | int xu =>
    cases v with
    | int xv =>
      simp only [Fn2.evalVal, Fn2.isData, Fn2.eval, Width.bits, Bool.false_eq_true, ↓reduceIte] at heq
      cases hdiv : IBin.div.eval { basic := .u, width := .w32 } (ITy.read { basic := .u, width := .w32 } xu) (ITy.read { basic := .u, width := .w32 } xv) with
      | none => simp [hdiv] at heq
      | some r =>
        simp only [hdiv, Option.map_some, Option.some.injEq] at heq
        norm_num only at heq
        exact ⟨r % 4294967296, heq.symm, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    | num _ _ | pair _ _ => exact hFromScratch _ _ heq
  | num _ _ | pair _ _ => exact hFromScratch _ _ heq

private theorem checkIdxModeB_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {reversed : Bool} {numParam tileShift : Nat} {innerTerm tileBase idx : SymTerm} {zi : ℤ}
    (hsh : checkTileBaseShape reversed numParam innerTerm tileBase tileShift = true)
    (hBchk : checkIdxModeB tileBase tileShift idx = true)
    (hzi : evalInt env M₀ idx = some zi) :
    ∃ zb r, evalInt env M₀ tileBase = some zb ∧
      0 ≤ zb ∧ zb < 4294967296 ∧ zb % (2 : ℤ) ^ tileShift = 0 ∧
      0 ≤ r ∧ r < (2 : ℤ) ^ tileShift ∧ zi % 4294967296 = zb + r := by
  unfold checkIdxModeB at hBchk
  split at hBchk
  · rename_i tb a3a a3b remB
    obtain ⟨htbEqB, hremEqB⟩ := Bool.and_eq_true_iff.mp hBchk
    have htbEq : tb = tileBase := (symTermEq_iff _ _).mp htbEqB
    have hremEq : remB = (2 : ℤ) ^ tileShift := beq_iff_eq.mp hremEqB
    rw [htbEq, hremEq] at hzi
    obtain ⟨hshB, htbShapeB⟩ := Bool.and_eq_true_iff.mp hsh
    obtain ⟨hsh0, hsh8⟩ := decide_eq_true_eq.mp hshB
    have htbShape : ∃ inner : SymTerm,
        tileBase = .app2 (.shl { basic := .b, width := .w32 }) inner (.const (tileShift : ℤ)) := by
      cases reversed with
      | true =>
        simp only [↓reduceIte] at htbShapeB
        exact ⟨_, (symTermEq_iff _ _).mp htbShapeB⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at htbShapeB
        exact ⟨_, (symTermEq_iff _ _).mp htbShapeB⟩
    obtain ⟨shInner, htbEqSh⟩ := htbShape
    set B : ℤ := (2 : ℤ) ^ tileShift
    have hBpos : 0 < B := by positivity
    have hBle : B ≤ 128 := by
      have h1 : (2 : ℤ) ^ tileShift ≤ (2 : ℤ) ^ 7 := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : tileShift ≤ 7)
      exact le_trans h1 (by norm_num)
    have hBdvd : B ∣ (4294967296 : ℤ) := by
      refine ⟨(2 : ℤ) ^ (32 - tileShift), ?_⟩
      show (4294967296 : ℤ) = (2 : ℤ) ^ tileShift * (2 : ℤ) ^ (32 - tileShift)
      rw [← pow_add, show tileShift + (32 - tileShift) = 32 by omega]; norm_num
    unfold evalInt at hzi
    unfold SymTerm.evalVal at hzi
    simp only [bind, Option.bind] at hzi
    cases hadd : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) tileBase
        (.app2 (.ibin .rem { basic := .u, width := .w32 })
          (.app2 (.ibin .div { basic := .u, width := .w32 }) a3a a3b) (.const B))).evalVal env M₀ with
    | none => rw [hadd] at hzi; cases hzi
    | some vAdd =>
      rw [hadd] at hzi
      unfold SymTerm.evalVal at hadd
      simp only [bind, Option.bind] at hadd
      cases hvTB : tileBase.evalVal env M₀ with
      | none => rw [hvTB] at hadd; cases hadd
      | some vTB =>
        rw [hvTB] at hadd
        have htbInt : ∃ zx : ℤ, vTB = .int ((zx * B) % 4294967296) := by
          rw [htbEqSh] at hvTB
          unfold SymTerm.evalVal at hvTB
          simp only [bind, Option.bind] at hvTB
          cases hinner : shInner.evalVal env M₀ with
          | none => rw [hinner] at hvTB; cases hvTB
          | some vi =>
            rw [hinner] at hvTB
            exact shl_w32_always_int hsh0 hsh8 hvTB
        obtain ⟨zx, rfl⟩ := htbInt
        set zb : ℤ := (zx * B) % 4294967296
        have hzb0 : 0 ≤ zb := Int.emod_nonneg _ (by omega)
        have hzbLt : zb < 4294967296 := Int.emod_lt_of_pos _ (by omega)
        have hzbMod : zb % B = 0 := by
          show ((zx * B) % 4294967296) % B = 0
          rw [Int.emod_emod_of_dvd _ hBdvd, Int.mul_emod_left]
        cases hvRem : (SymTerm.app2 (.ibin .rem { basic := .u, width := .w32 })
            (.app2 (.ibin .div { basic := .u, width := .w32 }) a3a a3b) (.const B)).evalVal env M₀ with
        | none => rw [hvRem] at hadd; cases hadd
        | some vRem =>
          rw [hvRem] at hadd
          have hremInt : ∃ za : ℤ, 0 ≤ za ∧ vRem = .int (za % B) := by
            unfold SymTerm.evalVal at hvRem
            simp only [bind, Option.bind] at hvRem
            cases hvDiv : (SymTerm.app2 (.ibin .div { basic := .u, width := .w32 }) a3a a3b).evalVal env M₀ with
            | none => rw [hvDiv] at hvRem; cases hvRem
            | some vDiv =>
              rw [hvDiv] at hvRem
              have hdivInt : ∃ za : ℤ, vDiv = .int za ∧ 0 ≤ za ∧ za < 4294967296 := by
                unfold SymTerm.evalVal at hvDiv
                simp only [bind, Option.bind] at hvDiv
                cases ha : a3a.evalVal env M₀ with
                | none => rw [ha] at hvDiv; cases hvDiv
                | some va =>
                  rw [ha] at hvDiv
                  cases hb : a3b.evalVal env M₀ with
                  | none => rw [hb] at hvDiv; cases hvDiv
                  | some vb =>
                    rw [hb] at hvDiv
                    exact div_u32_always_nonneg_int hvDiv
              obtain ⟨za, rfl, hza0, _⟩ := hdivInt
              have hBne : B ≠ 0 := by omega
              simp only [SymTerm.evalVal, Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits, IBin.eval,
                Bool.false_eq_true, reduceCtorEq, false_and, or_false, hBne, ↓reduceIte,
                Option.map_some, Option.some.injEq] at hvRem
              norm_num only at hvRem
              have htmod : za.tmod B = za % B := Int.tmod_eq_emod_of_nonneg hza0
              have hmod32 : (za % B) % 4294967296 = za % B :=
                Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega)) (lt_trans (Int.emod_lt_of_pos _ hBpos) (by omega))
              rw [htmod, hmod32] at hvRem
              exact ⟨za, hza0, hvRem.symm⟩
          obtain ⟨za, hza0, rfl⟩ := hremInt
          set r : ℤ := za % B
          have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
          have hrLt : r < B := Int.emod_lt_of_pos _ hBpos
          have hrMod : r % 4294967296 = r := Int.emod_eq_of_lt (by omega) (by omega)
          simp only [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits, IBin.eval,
            Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hadd
          norm_num only at hadd
          dsimp only at hzi
          rw [← hadd] at hzi
          simp only [Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits, Bool.false_eq_true,
            false_and, ↓reduceIte, Option.map_some, Option.some.injEq] at hzi
          norm_num only at hzi
          have hzb_plus_r : (zb + r) % 4294967296 = zb + r := by
            have hlt : zb + r < 4294967296 := by
              obtain ⟨kB, hkB⟩ := hBdvd
              have hq1 := Int.emod_add_mul_ediv zb B
              rw [hzbMod, zero_add] at hq1
              have hle : zb ≤ 4294967296 - B := by
                have hkLt : zb / B < kB := by nlinarith
                nlinarith
              omega
            exact Int.emod_eq_of_lt (by omega) hlt
          refine ⟨zb, r, by simp [evalInt, hvTB], hzb0, hzbLt, hzbMod, hr0, hrLt, ?_⟩
          rw [← hzi, mod_2p64_mod_2p32, mod_2p64_mod_2p32, toSigned_mod_2p32, Int.emod_emod, Int.add_emod,
            toSigned_mod_2p32, toSigned_mod_2p32, hrMod, Int.emod_eq_of_lt hzb0 hzbLt, Int.emod_emod, hzb_plus_r]
  · cases hBchk

/-- General `GlobalOneWriterUnder` theorem under `outputsBuffersDisjoint`: handles arbitrary
disjoint output buffers (`.withBuffer` and `allocated`) while discharging pairs on the same
output view with differing `(span, bytes)` via `hModeOrEq`. -/
theorem globalOneWriter_of_disjointModes_distinctBuffers {S : DrfSummary} {ms : MemSpec 𝕜}
    {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    (hlayout : ∀ sz, ∃ layout, (ms.spec sz).Layout = some layout)
    (hbuf : ∀ sz layout, (ms.spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjoint layout.outputs = true)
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
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  obtain ⟨layout, hl⟩ := hlayout sz
  have hbd := hbuf sz layout hl
  unfold DrfSummary.outputsBuffersDisjoint at hbd
  simp only [Bool.and_eq_true] at hbd
  obtain ⟨hsingle_b, hpair_b⟩ := hbd
  have hsingle : ∀ o ∈ layout.outputs, o.buffer = none ∨ o.allocated = none := by
    intro o ho
    have hmem_tag : (o.buffer, o.allocated.isSome) ∈ layout.outputs.map (fun o => (o.buffer, o.allocated.isSome)) :=
      List.mem_map.mpr ⟨o, ho, rfl⟩
    have hp := List.all_eq_true.mp hsingle_b _ hmem_tag
    simp only [Bool.or_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
      Option.isSome_eq_false_iff] at hp
    exact hp
  have hpair_buf : ∀ (k₁ k₂ : ℕ) (o₁ o₂ : TensorLayout (Outcome (ms.State sz) (ms.In sz) (ms.Out sz))),
      layout.outputs[k₁]? = some o₁ → layout.outputs[k₂]? = some o₂ →
      k₁ ≠ k₂ → o₁.buffer ≠ o₂.buffer ∨
        (o₁.buffer = none ∧ o₁.allocated = none) ∨
        (o₂.buffer = none ∧ o₂.allocated = none) := by
    intro k₁ k₂ o₁ o₂ ho₁ ho₂ hne
    have hk₁ : k₁ < layout.outputs.length := (List.getElem?_eq_some_iff.mp ho₁).1
    have hk₂ : k₂ < layout.outputs.length := (List.getElem?_eq_some_iff.mp ho₂).1
    have hp := List.all_eq_true.mp
      (List.all_eq_true.mp hpair_b k₁ (List.mem_range.mpr (by simpa using hk₁)))
      k₂ (List.mem_range.mpr (by simpa using hk₂))
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
      List.getElem?_map, ho₁, ho₂, Option.map_some,
      Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none,
      Bool.not_eq_true', Option.isSome_eq_false_iff] at hp
    rcases hp with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨-, hland₁⟩ := hwl w₁ hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hwl w₂ hw₂ cid' t' hg'
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hidx₁, s₁, hs₁, hspan₁, -, hrun₁⟩ := hland₁ iter₁ hit₁ hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hidx₂, s₂, hs₂, hspan₂, -, hrun₂⟩ := hland₂ iter₂ hit₂ hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁
  rw [ha₂, Option.some.injEq] at hs₂
  subst hs₁ hs₂
  have ha₁_rng : 0 ≤ a₁ ∧ a₁ < 2 ^ 64 ∧ 0 < w₁.bytes := by
    rcases hrun₁ with hsh | ⟨-, hpad⟩
    · obtain ⟨e, he⟩ := (hsh 0 hspan₁).1.exists_toInts
      obtain ⟨p, target, wt, -, -, hw, ha, -⟩ := (hsh 0 hspan₁).2 e he
      simp only [Nat.cast_zero, zero_mul, sub_zero] at ha
      exact ⟨by omega, by omega, hw ▸ Nat.mul_pos hspan₁ (Width.bytes_pos wt)⟩
    · obtain ⟨-, p, wt, -, hw, ha, -, -⟩ := hpad 0 hspan₁
      simp only [Nat.cast_zero, zero_mul, sub_zero] at ha
      exact ⟨by omega, by omega, hw ▸ Nat.mul_pos hspan₁ (Width.bytes_pos wt)⟩
  have ha₂_rng : 0 ≤ a₂ ∧ a₂ < 2 ^ 64 ∧ 0 < w₂.bytes := by
    rcases hrun₂ with hsh | ⟨-, hpad⟩
    · obtain ⟨e, he⟩ := (hsh 0 hspan₂).1.exists_toInts
      obtain ⟨p, target, wt, -, -, hw, ha, -⟩ := (hsh 0 hspan₂).2 e he
      simp only [Nat.cast_zero, zero_mul, sub_zero] at ha
      exact ⟨by omega, by omega, hw ▸ Nat.mul_pos hspan₂ (Width.bytes_pos wt)⟩
    · obtain ⟨-, p, wt, -, hw, ha, -, -⟩ := hpad 0 hspan₂
      simp only [Nat.cast_zero, zero_mul, sub_zero] at ha
      exact ⟨by omega, by omega, hw ▸ Nat.mul_pos hspan₂ (Width.bytes_pos wt)⟩
  set m := max a₁ a₂
  have hm_lo₁ : a₁ ≤ m := le_max_left _ _
  have hm_lo₂ : a₂ ≤ m := le_max_right _ _
  have hm_hi₁ : m < a₁ + w₁.bytes := by rcases max_choice a₁ a₂ with hm | hm <;> omega
  have hm_hi₂ : m < a₂ + w₂.bytes := by rcases max_choice a₁ a₂ with hm | hm <;> omega
  have pickElem : ∀ {span bytes : ℕ} {a : ℤ} {C : ℕ → ℤ → Width → Prop},
      (∀ j < span, ∃ p wt, C j p wt ∧ span * wt.bytes = bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧
        0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64) →
      0 < span → a ≤ m → m < a + bytes →
      ∃ j < span, ∃ p wt, C j p wt ∧ p ≤ m ∧ m < p + wt.bytes := by
    intro span bytes a C hc hsp hlo hhi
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
  rcases hrun₁ with hrun₁ | ⟨hbuf₁, hpad₁⟩
  · have hin₁ := (hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)
    have hcell₁ : ∀ j < w₁.span, ∃ p wt, (∃ e : o₁.shape.Index, e.toInts = bumpLast idx₁ j ∧
        o₁.CellAt ms.params ms.binding L M₀ e p wt) ∧
        w₁.span * wt.bytes = w₁.bytes ∧ a₁ = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
      intro j hj
      obtain ⟨e, he⟩ := (hrun₁ j hj).1.exists_toInts
      obtain ⟨p, target, wt, hev, ht, hw, ha, -⟩ := (hrun₁ j hj).2 e he
      obtain ⟨h0, h1⟩ := hin₁ f₁ hf₁ e p target wt hev ht
      exact ⟨p, wt, ⟨e, he, f₁, hf₁, target, hev, ht⟩, hw, ha, h0, h1⟩
    obtain ⟨k₁, hk₁, p_c, wv, ⟨e₁, he₁, hcv⟩, hp_m⟩ := pickElem hcell₁ hspan₁ hm_lo₁ hm_hi₁
    rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
    · have hin₂ := (hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂)
      have hcell₂ : ∀ j < w₂.span, ∃ p wt, (∃ e : o₂.shape.Index, e.toInts = bumpLast idx₂ j ∧
          o₂.CellAt ms.params ms.binding L M₀ e p wt) ∧
          w₂.span * wt.bytes = w₂.bytes ∧ a₂ = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
        intro j hj
        obtain ⟨e, he⟩ := (hrun₂ j hj).1.exists_toInts
        obtain ⟨p, target, wt, hev, ht, hw, ha, -⟩ := (hrun₂ j hj).2 e he
        obtain ⟨h0, h1⟩ := hin₂ f₂ hf₂ e p target wt hev ht
        exact ⟨p, wt, ⟨e, he, f₂, hf₂, target, hev, ht⟩, hw, ha, h0, h1⟩
      obtain ⟨k₂, hk₂, q_c, wo, ⟨e₂, he₂, hco⟩, hq_m⟩ := pickElem hcell₂ hspan₂ hm_lo₂ hm_hi₂
      have hone : w₁.elem.view = w₂.elem.view ∧ HEq e₁ e₂ := by
        by_contra hne
        have := (hapart layout hl w₁.elem.view o₁ ho₁ e₁ p_c wv hcv).2.1 w₂.elem.view o₂ ho₂ e₂ q_c wo hco
          (fun hk hh => hne ⟨hk, hh⟩)
        omega
      obtain ⟨hview, hheq⟩ := hone
      rw [← hview, ho₁, Option.some.injEq] at ho₂; subst ho₂
      rw [hf₁, Option.some.injEq] at hf₂; subst hf₂
      have he_eq : e₁ = e₂ := eq_of_heq hheq
      subst he_eq
      have hbump_eq : bumpLast idx₁ k₁ = bumpLast idx₂ k₂ := he₁.symm.trans he₂
      obtain ⟨hsp_eq, hbytes_eq⟩ := hModeOrEq L M₀ sz s i cuts hSafe hL hM hSpec hpre hcuts
        w₁ w₂ cid cid' t t' iter₁ iter₂ layout o₁ idx₁ idx₂ k₁ k₂
        hw₁ hw₂ hview hl ho₁ ⟨hg.1, hg.2.1, hg.2.2.1⟩ ⟨hg'.1, hg'.2.1, hg'.2.2.1⟩ hg.2.2.2 hg'.2.2.2
        hg₁ hg₂ hidx₁ hidx₂ hk₁ hk₂ (Or.inl hbump_eq)
      obtain ⟨p₁, target₁, wt₁, hev₁, ht₁, hmul₁, hstart₁, haln₁⟩ := (hrun₁ k₁ hk₁).2 e₁ he₁
      obtain ⟨p₂, target₂, wt₂, hev₂, ht₂, hmul₂, hstart₂, haln₂⟩ := (hrun₂ k₂ hk₂).2 e₁ he₂
      rw [hev₁, Option.some.injEq] at hev₂
      injection hev₂ with hp_eq htg_eq; subst hp_eq htg_eq
      rw [ht₁, Option.some.injEq] at ht₂; subst ht₂
      have hk_eq : k₁ = k₂ :=
        aligned_run_idx_eq hk₁ (hsp_eq ▸ hk₂) hmul₁ haln₁ (hsp_eq ▸ hbytes_eq ▸ haln₂)
      subst hk_eq
      have ha_eq : a₂ = a₁ := hstart₂.trans hstart₁.symm
      have hidx_eq : idx₂ = idx₁ := (bumpLast_inj_left_tm idx₁ idx₂ k₁ (he₁.symm.trans he₂)).symm
      refine ⟨congrArg Int.toNat ha_eq, hbytes_eq.symm, Or.inl ⟨hsp_eq.symm, hview.symm, ?_⟩⟩
      change w₂.elem.indicesAt (cutIterEnv cuts L cid' t' w₂.loop iter₂) M₀ =
        w₁.elem.indicesAt (cutIterEnv cuts L cid t w₁.loop iter₁) M₀
      rw [hidx₁, hidx₂, hidx_eq]
    · have hcell₂ : ∀ j < w₂.span, ∃ (p : ℤ) (wt : Width),
          (∀ (k' : ℕ) (o : TensorLayout (Outcome (ms.State sz) (ms.In sz) (ms.Out sz))),
            layout.outputs[k']? = some o → ∀ (e : o.shape.Index) (q : ℤ) (wo : Width),
            o.CellAt ms.params ms.binding L M₀ e q wo → p + wt.bytes ≤ q ∨ q + wo.bytes ≤ p) ∧
          w₂.span * wt.bytes = w₂.bytes ∧ a₂ = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
        intro j hj
        obtain ⟨-, p, wt, hbc, hw, ha, -, hdisj⟩ := hpad₂ j hj
        obtain ⟨⟨h0, h1⟩, -⟩ := (hobuf layout hl w₂.elem.view o₂ ho₂).1 p wt hbc
        exact ⟨p, wt, hdisj, hw, ha, h0, h1⟩
      obtain ⟨-, -, q_c, wo, hdisj, hq_m⟩ := pickElem hcell₂ hspan₂ hm_lo₂ hm_hi₂
      have := hdisj w₁.elem.view o₁ ho₁ e₁ p_c wv hcv
      omega
  · have hcell₁ : ∀ j < w₁.span, ∃ p wt,
        (o₁.BufferCell ms.params ms.binding L p wt ∧
          (w₁.span = 1 ∨ (p - (j : ℤ) * wt.bytes) % w₁.bytes = 0) ∧
          a₁ = (p - (j : ℤ) * wt.bytes) % 2 ^ 64 ∧
          w₁.span * wt.bytes = w₁.bytes ∧
          ∀ (k' : ℕ) (o : TensorLayout (Outcome (ms.State sz) (ms.In sz) (ms.Out sz))),
            layout.outputs[k']? = some o → ∀ (e : o.shape.Index) (q : ℤ) (wo : Width),
            o.CellAt ms.params ms.binding L M₀ e q wo → p + wt.bytes ≤ q ∨ q + wo.bytes ≤ p) ∧
        w₁.span * wt.bytes = w₁.bytes ∧ a₁ = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
      intro j hj
      obtain ⟨-, p, wt, hbc, hw, ha, haln, hdisj⟩ := hpad₁ j hj
      obtain ⟨⟨h0, h1⟩, -⟩ := (hobuf layout hl w₁.elem.view o₁ ho₁).1 p wt hbc
      exact ⟨p, wt, ⟨hbc, haln, ha, hw, hdisj⟩, hw, ha, h0, h1⟩
    obtain ⟨k₁, hk₁, p_c, wv, ⟨hbc₁, haln₁, hstart₁, hmul₁, hdisj₁⟩, hp_m⟩ :=
      pickElem hcell₁ hspan₁ hm_lo₁ hm_hi₁
    rcases hrun₂ with hrun₂ | ⟨hbuf₂, hpad₂⟩
    · have hin₂ := (hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂)
      have hcell₂ : ∀ j < w₂.span, ∃ p wt, (∃ e : o₂.shape.Index, e.toInts = bumpLast idx₂ j ∧
          o₂.CellAt ms.params ms.binding L M₀ e p wt) ∧
          w₂.span * wt.bytes = w₂.bytes ∧ a₂ = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
        intro j hj
        obtain ⟨e, he⟩ := (hrun₂ j hj).1.exists_toInts
        obtain ⟨p, target, wt, hev, ht, hw, ha, -⟩ := (hrun₂ j hj).2 e he
        obtain ⟨h0, h1⟩ := hin₂ f₂ hf₂ e p target wt hev ht
        exact ⟨p, wt, ⟨e, he, f₂, hf₂, target, hev, ht⟩, hw, ha, h0, h1⟩
      obtain ⟨-, -, q_c, wo, ⟨e₂, -, hco⟩, hq_m⟩ := pickElem hcell₂ hspan₂ hm_lo₂ hm_hi₂
      have := hdisj₁ w₂.elem.view o₂ ho₂ e₂ q_c wo hco
      omega
    · have hcell₂ : ∀ j < w₂.span, ∃ p wt,
          (o₂.BufferCell ms.params ms.binding L p wt ∧
            (w₂.span = 1 ∨ (p - (j : ℤ) * wt.bytes) % w₂.bytes = 0) ∧
            a₂ = (p - (j : ℤ) * wt.bytes) % 2 ^ 64 ∧
            w₂.span * wt.bytes = w₂.bytes) ∧
          w₂.span * wt.bytes = w₂.bytes ∧ a₂ = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
        intro j hj
        obtain ⟨-, p, wt, hbc, hw, ha, haln, -⟩ := hpad₂ j hj
        obtain ⟨⟨h0, h1⟩, -⟩ := (hobuf layout hl w₂.elem.view o₂ ho₂).1 p wt hbc
        exact ⟨p, wt, ⟨hbc, haln, ha, hw⟩, hw, ha, h0, h1⟩
      obtain ⟨k₂, hk₂, q_c, wo, ⟨hbc₂, haln₂, hstart₂, -⟩, hq_m⟩ :=
        pickElem hcell₂ hspan₂ hm_lo₂ hm_hi₂
      have hview : w₁.elem.view = w₂.elem.view := by
        by_contra hne
        have hbuf_ne : o₂.buffer ≠ o₁.buffer := by
          rcases hpair_buf w₁.elem.view w₂.elem.view o₁ o₂ ho₁ ho₂ hne with h | ⟨hb, ha⟩ | ⟨hb, ha⟩
          · exact h.symm
          · rw [hasBuffer_false_of_none (𝕜 := 𝕜) hb ha] at hbuf₁; exact Bool.noConfusion hbuf₁
          · rw [hasBuffer_false_of_none (𝕜 := 𝕜) hb ha] at hbuf₂; exact Bool.noConfusion hbuf₂
        have := ((hobuf layout hl w₁.elem.view o₁ ho₁).1 p_c wv hbc₁).2.2
          w₂.elem.view o₂ ho₂ hbuf_ne |>.2 q_c wo hbc₂
        omega
      rw [← hview, ho₁, Option.some.injEq] at ho₂; subst ho₂
      obtain ⟨c₁, hba₁⟩ := bufferCell_exists_at hbc₁
      obtain ⟨c₂, hba₂⟩ := bufferCell_exists_at hbc₂
      obtain ⟨hw_eq, hp_of_c⟩ := bufferCellAt_det (hsingle o₁ (List.mem_of_getElem? ho₁)) hba₁ hba₂
      subst hw_eq
      have hc_eq : c₁ = c₂ := by
        by_contra hnc
        have := (hobuf layout hl w₁.elem.view o₁ ho₁).2 c₁ c₂ p_c q_c wv hba₁ hba₂ hnc
        omega
      have hp_eq : p_c = q_c := hp_of_c hc_eq
      subst hp_eq
      obtain ⟨hsp_eq, hbytes_eq⟩ := hModeOrEq L M₀ sz s i cuts hSafe hL hM hSpec hpre hcuts
        w₁ w₂ cid cid' t t' iter₁ iter₂ layout o₁ idx₁ idx₂ k₁ k₂
        hw₁ hw₂ hview hl ho₁ ⟨hg.1, hg.2.1, hg.2.2.1⟩ ⟨hg'.1, hg'.2.1, hg'.2.2.1⟩ hg.2.2.2 hg'.2.2.2
        hg₁ hg₂ hidx₁ hidx₂ hk₁ hk₂ (Or.inr ⟨hbuf₁, (hpad₁ k₁ hk₁).1, (hpad₂ k₂ hk₂).1⟩)
      have hk_eq : k₁ = k₂ :=
        aligned_run_idx_eq hk₁ (hsp_eq ▸ hk₂) hmul₁ haln₁ (hsp_eq ▸ hbytes_eq ▸ haln₂)
      subst hk_eq
      have ha_eq : a₂ = a₁ := hstart₂.trans hstart₁.symm
      refine ⟨congrArg Int.toNat ha_eq, hbytes_eq.symm, Or.inr ⟨?_, ?_⟩⟩
      · intro lay hlay o ho idx hidx k hk
        rw [hl, Option.some.injEq] at hlay; subst hlay
        rw [ho₁, Option.some.injEq] at ho; subst ho
        rw [hidx₁, Option.some.injEq] at hidx; subst hidx
        exact (hpad₁ k hk).1
      · intro lay hlay o ho idx hidx k hk
        rw [hl, Option.some.injEq] at hlay; subst hlay
        rw [← hview, ho₁, Option.some.injEq] at ho; subst ho
        rw [hidx₂, Option.some.injEq] at hidx; subst hidx
        exact (hpad₂ k hk).1

/-- Master `GlobalOneWriterUnder` theorem for kernels with multi-mode global writes separated by
a tile-coordinate predicate (`TileModeSpec`), e.g. `store_zero` vectorized writes vs TMA store writes
on `dK`/`dV` in causal `FlashAttnBwdSm90`. -/
theorem globalOneWriter_of_tileModeDisjoint_distinctBuffers {S : DrfSummary} {ms : MemSpec 𝕜}
    {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {specs : List TileModeSpec}
    (hlayout : ∀ sz, ∃ layout, (ms.spec sz).Layout = some layout)
    (hbuf : ∀ sz layout, (ms.spec sz).Layout = some layout →
      outputsBuffersDisjointWithNoBufViews ms.binding (specs.map TileModeSpec.view) layout.outputs = true)
    (hchk : checkGlobalWritesTileModeDisjoint S.structuralView specs = true) :
    S.GlobalOneWriterUnder ms Safe := by
  have hbd : ∀ sz layout, (ms.spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjoint layout.outputs = true := fun sz layout hl =>
    (Bool.and_eq_true_iff.mp (hbuf sz layout hl)).1
  refine globalOneWriter_of_disjointModes_distinctBuffers hlayout hbd ?_
  unfold checkGlobalWritesTileModeDisjoint at hchk
  obtain ⟨h123, hUnif⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨h12, hSpecs⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨hNtidB, _⟩ := Bool.and_eq_true_iff.mp h12
  have hNtidLt : S.ntid < 4294967296 := decide_eq_true_eq.mp hNtidB
  intro L M₀ sz s inp cuts _ hL _ _ _ _ w₁ w₂ cid cid' t t' iter₁ iter₂ layout o idx₁ idx₂ k₁ k₂
    hw₁ hw₂ hview hl ho _ _ ht₁ ht₂ hg₁ hg₂ hidx₁ hidx₂ _ _ hmeet
  by_cases hInSpec : specs.any (fun sp => sp.view == w₁.elem.view) = true
  · obtain ⟨sp, hspMem, hspViewB⟩ := List.any_eq_true.mp hInSpec
    have hspView : sp.view = w₁.elem.view := beq_iff_eq.mp hspViewB
    have hnoBuf : o.hasBuffer ms.binding ms.params L = false := by
      have hnbAll := (Bool.and_eq_true_iff.mp (hbuf sz layout hl)).2
      have hvMem : w₁.elem.view ∈ specs.map TileModeSpec.view :=
        List.mem_map.mpr ⟨sp, hspMem, hspView⟩
      have hvB := List.all_eq_true.mp hnbAll w₁.elem.view hvMem
      rw [ho] at hvB
      dsimp only at hvB
      cases hbn : o.buffer with
      | some name =>
        rw [hbn] at hvB
        dsimp only at hvB
        have hnone : ms.binding (name ++ ".shape[0]") = none := Option.isNone_iff_eq_none.mp hvB
        simp [Spec.TensorLayout.hasBuffer, hbn, hnone]
      | none =>
        rw [hbn] at hvB
        dsimp only at hvB
        have ha : o.allocated = none := Option.isNone_iff_eq_none.mp hvB
        simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.allocation, hbn, ha]
    have hEqBump : bumpLast idx₁ k₁ = bumpLast idx₂ k₂ := by
      rcases hmeet with heq | ⟨hbt, _, _⟩
      · exact heq
      · rw [hnoBuf] at hbt; cases hbt
    have hspOk := List.all_eq_true.mp hSpecs sp hspMem
    unfold checkOneTileModeSpec at hspOk
    obtain ⟨h12s, hallW⟩ := Bool.and_eq_true_iff.mp hspOk
    obtain ⟨hShape, hDep⟩ := Bool.and_eq_true_iff.mp h12s
    have hw1Ok := List.all_eq_true.mp hallW w₁ hw₁
    have hw2Ok := List.all_eq_true.mp hallW w₂ hw₂
    have hv1Ne : (w₁.elem.view != sp.view) = false := by rw [hspView]; simp
    have hv2Ne : (w₂.elem.view != sp.view) = false := by rw [← hview, hspView]; simp
    rw [hv1Ne] at hw1Ok; rw [hv2Ne] at hw2Ok
    simp only [Bool.false_eq_true, ↓reduceIte] at hw1Ok hw2Ok
    cases hci1 : w₁.elem.indices[sp.coord]? with
    | none => rw [hci1] at hw1Ok; cases hw1Ok
    | some it1 =>
      rw [hci1] at hw1Ok
      cases hci2 : w₂.elem.indices[sp.coord]? with
      | none => rw [hci2] at hw2Ok; cases hw2Ok
      | some it2 =>
        rw [hci2] at hw2Ok
        obtain ⟨hlen1B, hmode1⟩ := Bool.and_eq_true_iff.mp hw1Ok
        obtain ⟨hlen2B, hmode2⟩ := Bool.and_eq_true_iff.mp hw2Ok
        have hlen1 : sp.coord + 1 < w₁.elem.indices.length := decide_eq_true_eq.mp hlen1B
        have hlen2 : sp.coord + 1 < w₂.elem.indices.length := decide_eq_true_eq.mp hlen2B
        have hIdx1Len : idx₁.length = w₁.elem.indices.length := mapM_length_eq hidx₁
        have hIdx2Len : idx₂.length = w₂.elem.indices.length := mapM_length_eq hidx₂
        obtain ⟨zi₁, hzi1Get, hzi1Eval⟩ := mapM_getElem?_some hidx₁ hci1
        obtain ⟨zi₂, hzi2Get, hzi2Eval⟩ := mapM_getElem?_some hidx₂ hci2
        have hziEq : zi₁ = zi₂ := by
          have hb1 := bumpLast_getElem?_of_lt idx₁ sp.coord k₁ (by omega)
          have hb2 := bumpLast_getElem?_of_lt idx₂ sp.coord k₂ (by omega)
          have h := congrArg (fun l => l[sp.coord]?) hEqBump
          rw [hb1, hb2, hzi1Get, hzi2Get, Option.some.injEq] at h
          exact h
        have hContra : ∀ {envA envB : Var → Option (Val 𝕜)} {tA : Nat} {gA gB itA itB : SymTerm} {zA zB : ℤ},
            (∀ v, isLaunchConstVar v = true → envA v = envB v) →
            envA .tid = some (.int tA) → (tA : ℤ) < 4294967296 →
            HoldsIn envA M₀ gA → HoldsIn envB M₀ gB →
            evalInt envA M₀ itA = some zA → evalInt envB M₀ itB = some zB → zA = zB →
            termContainsConjunct gA sp.modePred = true →
            checkGuardTidBounds gA sp.tidLo sp.tidHi = true →
            checkIdxModeA sp.reversed sp.numParam sp.innerTerm sp.tileShift sp.tidLo sp.tidHi itA = true →
            termContainsConjunct gB (.app1 .pnot sp.modePred) = true →
            checkIdxModeB sp.tileBase sp.tileShift itB = true → False := by
          intro envA envB tA gA gB itA itB zA zB hLch htidA htABd hgA hgB hzA hzB hzEq hcpA htbA hidxA hcpB hidxB
          have ⟨htLoA, htHiA⟩ := checkGuardTidBounds_sound htidA htABd hgA htbA
          obtain ⟨zbA, rA, htbEvalA, hzbA0, hzbALt, hzbAMod, hrA0, hrALt, hmodA⟩ :=
            checkIdxModeA_sound hShape hidxA htidA htLoA htHiA hzA
          obtain ⟨zbB, rB, htbEvalB, hzbB0, hzbBLt, hzbBMod, hrB0, hrBLt, hmodB⟩ :=
            checkIdxModeB_sound hShape hidxB hzB
          have hzbEq : zbA = zbB := by
            have hsum : zbA + rA = zbB + rB := by rw [← hmodA, hzEq, hmodB]
            set B : ℤ := (2 : ℤ) ^ sp.tileShift
            have hmodEq : (zbA + rA) % B = (zbB + rB) % B := congrArg (· % B) hsum
            rw [Int.add_emod, hzbAMod, zero_add, Int.emod_emod, Int.emod_eq_of_lt hrA0 hrALt,
                Int.add_emod, hzbBMod, zero_add, Int.emod_emod, Int.emod_eq_of_lt hrB0 hrBLt] at hmodEq
            omega
          have hBaseEq : sp.tileBase.evalVal envA M₀ = sp.tileBase.evalVal envB M₀ := by
            unfold evalInt at htbEvalA htbEvalB
            cases h1 : sp.tileBase.evalVal envA M₀ with
            | none => rw [h1] at htbEvalA; cases htbEvalA
            | some v1 =>
              cases v1 with
              | num _ _ | pair _ _ => rw [h1] at htbEvalA; cases htbEvalA
              | int z1 =>
                rw [h1] at htbEvalA; injection htbEvalA with hz1; subst hz1
                cases h2 : sp.tileBase.evalVal envB M₀ with
                | none => rw [h2] at htbEvalB; cases htbEvalB
                | some v2 =>
                  cases v2 with
                  | num _ _ | pair _ _ => rw [h2] at htbEvalB; cases htbEvalB
                  | int z2 =>
                    rw [h2] at htbEvalB; injection htbEvalB with hz2; subst hz2
                    rw [hzbEq]
          have hPredEq := termDependsOnlyOnLaunchOr_congr hLch hBaseEq hDep
          have hP1 : sp.modePred.evalVal envA M₀ = some (.int 1) := termContainsConjunct_sound hgA hcpA
          have hPnot : (SymTerm.app1 .pnot sp.modePred).evalVal envB M₀ = some (.int 1) :=
            termContainsConjunct_sound hgB hcpB
          simp only [SymTerm.evalVal] at hPnot
          rw [← hPredEq, hP1] at hPnot
          simp only [bind, Option.bind, Fn1.evalVal, Fn1.isData, Fn1.eval,
            Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq] at hPnot
          omega
        have ht1Bd : (t : ℤ) < 4294967296 := by omega
        have ht2Bd : (t' : ℤ) < 4294967296 := by omega
        rcases Bool.or_eq_true_iff.mp hmode1 with h1A | h1B <;>
        rcases Bool.or_eq_true_iff.mp hmode2 with h2A | h2B
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1A h2A
          exact ⟨h1A.1.1.1.1.trans h2A.1.1.1.1.symm, h1A.1.1.1.2.trans h2A.1.1.1.2.symm⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1A h2B
          exact absurd (hContra (fun v hv => cutIterEnv_launchConst hv)
            (cutIterEnv_tid cuts L cid t w₁.loop iter₁) ht1Bd
            hg₁ hg₂ hzi1Eval hzi2Eval hziEq
            h1A.1.1.2 h1A.1.2 h1A.2 h2B.1.2 h2B.2) id
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1B h2A
          exact absurd (hContra (fun v hv => cutIterEnv_launchConst hv)
            (cutIterEnv_tid cuts L cid' t' w₂.loop iter₂) ht2Bd
            hg₂ hg₁ hzi2Eval hzi1Eval hziEq.symm
            h2A.1.1.2 h2A.1.2 h2A.2 h1B.1.2 h1B.2) id
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1B h2B
          exact ⟨h1B.1.1.1.trans h2B.1.1.1.symm, h1B.1.1.2.trans h2B.1.1.2.symm⟩
  · have hInSpecF : specs.any (fun sp => sp.view == w₁.elem.view) = false := Bool.eq_false_iff.mpr hInSpec
    have h1 := List.all_eq_true.mp hUnif w₁ hw₁
    rw [hInSpecF] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 w₂ hw₂
    rw [beq_iff_eq.mpr hview] at h2; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2
    exact h2

end PtxSem.Symbolic.Reconstruct.DlfDrf.TileModeDrf
