import PtxSem.Symbolic.MetaTheory.StepSound
import PtxSem.Symbolic.MetaTheory.ValueEval

/-! Value-level soundness of single-step symbolic execution (`SymRegs.step` and `SymRegs.stepGuarded`)
against the PTX operational semantics (`PtxSem.Semantics.exec` / `execG`).

Whereas `StepSound.lean` tracks only integer-evaluable terms (`SymTerm.eval`), leaving all float and
data instructions vacuous (`eval = none`), this module proves non-vacuous soundness over full `Val 𝕜`
values (`SymTerm.evalVal`):
- exact floats (`Val.num`), packed pairs (`Val.pair`), and integers (`Val.int`),
- all float & conversion instructions (`fbin`, `ffma`, `ffmaMix`, `fun1`, `fsetp`, `cvt`, `cvtPack`,
  `cvtToF8x2`, `cvtFromF8x2`), including scalar and packed paths and `SymTerm.mk1`'s lane
  push-through / partial-pack / `truncOfZext` rules,
- polymorphic value movement, choice, and packing (`mov`, `selp`, `pack`, `unpack`),
- global weak loads (`Fn1.initCell`) against initial global memory `M₀`, parameter/shared/strong loads,
- integer/predicate/address instructions,
- compatibility with `StepSound.Reads` (`ReadsVal.to_reads`), guarded steps (`stepGuarded_sound_val`),
  branch merging (`DescribesVal.merge`), and multi-step straight-line execution (`execSeq_sound_val`). -/

set_option linter.unusedSectionVars false

namespace PtxSem.Semantics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## 1. Value-level range and representation agreement (`Val.IntFits`, `Val.Agree`) -/

/-- A `w`-bit value's integer components lie in `[0, 2^w)` (exact floats carry no bit restriction;
pairs fit half-width recursively). -/
def Val.IntFits : Width → Val 𝕜 → Prop
  | w, .int z => 0 ≤ z ∧ z < 2 ^ w.bits
  | _, .num _ _ => True
  | w, .pair lo hi => ∃ h, w.half? = some h ∧ lo.IntFits h ∧ hi.IntFits h

theorem Val.IntFits.of_fits {w : Width} {v : Val 𝕜} (h : v.Fits w) : v.IntFits w := by
  induction v generalizing w with
  | int z => exact h
  | num _ _ => trivial
  | pair lo hi ihlo ihhi =>
    obtain ⟨h0, hh, h1, h2⟩ := h
    exact ⟨h0, hh, ihlo h1, ihhi h2⟩

/-- Two `w`-bit values agree semantically: either identical (`Val`), or the first is the packed
integer representing a pair of integral values (the sole representation difference between
`Fn2.evalVal (.pack _)` returning `.int` and `exec (.pack _)` storing `.pair`). -/
inductive Val.Agree : Width → Val 𝕜 → Val 𝕜 → Prop where
  | refl (w : Width) (v : Val 𝕜) : Val.Agree w v v
  | intPair (w h : Width) (hw : w.half? = some h) {lo hi : Val 𝕜} {a b : ℤ}
      (hl : Val.Agree h (.int a) lo) (hh : Val.Agree h (.int b) hi)
      (ha : 0 ≤ a ∧ a < 2 ^ h.bits) (hb : 0 ≤ b ∧ b < 2 ^ h.bits) :
      Val.Agree w (.int (a + b * 2 ^ h.bits)) (.pair lo hi)

theorem Val.Agree.eq_of_num {w : Width} {f : Spec.Numerics.FloatFormat} {x : ExtReal 𝕜} {v : Val 𝕜}
    (h : Val.Agree w (.num f x) v) : v = .num f x := by
  cases h; rfl

theorem Val.Agree.eq_of_pair {w : Width} {u₀ u₁ v : Val 𝕜}
    (h : Val.Agree w (.pair u₀ u₁) v) : v = .pair u₀ u₁ := by
  cases h; rfl

theorem Val.Agree.intFits_right {w : Width} {u v : Val 𝕜} (ha : Val.Agree w u v) (hu : u.IntFits w) :
    v.IntFits w := by
  induction ha with
  | refl _ _ => exact hu
  | intPair w h hw hl hh ha hb ihl ihh =>
    exact ⟨h, hw, ihl ha, ihh hb⟩

theorem Val.Agree.fits_of_int {w : Width} {u v : Val 𝕜} (ha : Val.Agree w u v) :
    ∀ {z : ℤ}, u = .int z → (0 ≤ z ∧ z < 2 ^ w.bits) → v.Fits w := by
  induction ha with
  | refl _ _ => intro z h hz; subst h; exact hz
  | intPair w h hw hl hh ha hb ihl ihh =>
    intro z _ _
    exact ⟨h, hw, ihl rfl ha, ihh rfl hb⟩

theorem Val.Agree.bits_eq {w : Width} {u v : Val 𝕜} (ha : Val.Agree w u v) :
    u.bits? w = v.bits? w := by
  induction ha with
  | refl _ _ => rfl
  | intPair w h hw hl hh ha hb ihl ihh =>
    simp only [Val.bits?, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at ihl ihh ⊢
    rw [← ihl, ← ihh]
    simp only [Option.bind_some, Int.emod_eq_of_lt ha.1 ha.2, Int.emod_eq_of_lt hb.1 hb.2]

theorem Val.Agree.half_agree {w h : Width} (hw : w.half? = some h) {u v : Val 𝕜}
    (ha : Val.Agree w u v) (hu : u.IntFits w) (hi : Bool) :
    match u.half h hi, v.half h hi with
    | some u', some v' => Val.Agree h u' v' ∧ u'.IntFits h
    | none, none => True
    | _, _ => False := by
  cases ha with
  | refl =>
    cases hv : u.half h hi with
    | none => trivial
    | some c =>
      refine ⟨.refl h c, ?_⟩
      cases u with
      | int z =>
        simp only [Val.half, Option.some.injEq] at hv
        subst hv
        have hpos : (0 : ℤ) < 2 ^ h.bits := by positivity
        cases hi
        · exact ⟨Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
        · exact ⟨Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
      | num _ _ => simp [Val.half] at hv
      | pair lo hi' =>
        obtain ⟨h', hh', hlo, hhi⟩ := hu
        rw [hw, Option.some.injEq] at hh'
        subst hh'
        cases hi <;> simp only [Val.half, Option.some.injEq] at hv <;> subst hv <;> assumption
  | @intPair _ h' hw' lo hi' a b hl hh ha hb =>
    rw [hw, Option.some.injEq] at hw'
    subst hw'
    have hH : (0 : ℤ) < 2 ^ h.bits := by positivity
    have hmod : (a + b * 2 ^ h.bits) % 2 ^ h.bits = a := by
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt ha.1 ha.2]
    have hdiv : (a + b * 2 ^ h.bits) / 2 ^ h.bits = b := by
      rw [Int.add_mul_ediv_right _ _ (ne_of_gt hH), Int.ediv_eq_zero_of_lt ha.1 ha.2, zero_add]
    cases hi
    · simp only [Val.half, Bool.false_eq_true, ↓reduceIte, hmod]
      exact ⟨hl, ha⟩
    · simp only [Val.half, ↓reduceIte, hdiv, Int.emod_eq_of_lt hb.1 hb.2]
      exact ⟨hh, hb⟩

private inductive ValHalfChain : Width → List Width → Prop where
  | nil (w : Width) : ValHalfChain w []
  | cons {w h : Width} {rest : List Width} : w.half? = some h → ValHalfChain h rest → ValHalfChain w (h :: rest)

private theorem foldlM_half_agree :
    ∀ {hs : List Width} {w t : Width} (_ : ValHalfChain w hs) (_ : hs.getLastD w = t)
      {u v : Val 𝕜} (_ : Val.Agree w u v) (_ : u.IntFits w),
      match hs.foldlM (fun x h => x.half h false) u, hs.foldlM (fun x h => x.half h false) v with
      | some u', some v' => Val.Agree t u' v' ∧ u'.IntFits t
      | none, none => True
      | _, _ => False
  | [], _, _, .nil _, rfl, _, _, ha, hu => by
    simp only [List.foldlM_nil]
    exact ⟨ha, hu⟩
  | h :: rest, w, t, .cons hw hc, hlast, u, v, ha, hu => by
    have hm := ha.half_agree hw hu false
    simp only [List.foldlM_cons, Option.bind_eq_bind]
    cases hu' : u.half h false <;> cases hv' : v.half h false <;> simp_all
    have hlast' : rest.getLastD h = t := by
      cases rest
      · exact hlast
      · exact hlast
    exact foldlM_half_agree hc hlast' hm.1 hm.2

private theorem halfChain_filter_halves (w t : Width) :
    ValHalfChain w (w.halves.filter (t.bits ≤ ·.bits)) ∧
      (t.bits ≤ w.bits → (w.halves.filter (t.bits ≤ ·.bits)).getLastD w = t) := by
  cases w <;> cases t <;>
    refine ⟨by simp [Width.halves, Width.bits]; repeat first | exact .nil _ | apply ValHalfChain.cons (by rfl),
            by decide⟩

theorem Val.Agree.chop_agree {sw st : Width} {u v : Val 𝕜} (ha : Val.Agree sw u v) (hu : u.IntFits sw) :
    match Val.chop sw st u, Val.chop sw st v with
    | some u', some v' => Val.Agree (if st.bits ≤ sw.bits then st else sw) u' v' ∧
        u'.IntFits (if st.bits ≤ sw.bits then st else sw)
    | none, none => True
    | _, _ => False := by
  have ⟨hc, hlast⟩ := halfChain_filter_halves sw st
  have hfold := foldlM_half_agree hc rfl ha hu
  simp only [Val.chop, Option.orElse_eq_orElse, Option.orElse, ha.bits_eq]
  cases hf1 : (sw.halves.filter (st.bits ≤ ·.bits)).foldlM (fun x h => x.half h false) u <;>
  cases hf2 : (sw.halves.filter (st.bits ≤ ·.bits)).foldlM (fun x h => x.half h false) v <;>
    simp_all only [Option.map_eq_map]
  · cases hv : v.bits? sw with
    | none => trivial
    | some z =>
      have hpos : (0 : ℤ) < 2 ^ st.bits := by positivity
      split_ifs with hle
      · exact ⟨.refl st _, Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
      · cases sw <;> cases st <;> simp_all [Width.bits, Width.halves]
  · split_ifs with hle
    · rw [hlast hle] at hfold; exact hfold
    · have hemp : sw.halves.filter (st.bits ≤ ·.bits) = [] := by
        cases sw <;> cases st <;> simp_all [Width.bits, Width.halves]
      simp only [hemp, List.getLastD] at hfold
      exact hfold

theorem Val.Agree.chop_agree_of_le {sw st : Width} (hle : st.bits ≤ sw.bits) {u v : Val 𝕜}
    (ha : Val.Agree sw u v) (hu : u.IntFits sw) :
    match Val.chop sw st u, Val.chop sw st v with
    | some u', some v' => Val.Agree st u' v' ∧ u'.IntFits st
    | none, none => True
    | _, _ => False := by
  simpa [hle] using ha.chop_agree (st := st) hu

theorem Val.Agree.ofVal_eq {w : Width} {F : Spec.Numerics.FloatFormat} (hF : F.regWidth? = some w)
    {u v : Val 𝕜} (ha : Val.Agree w u v) :
    FP.ofVal F u = FP.ofVal F v := by
  cases ha with
  | refl _ _ => rfl
  | @intPair _ h hw lo hi a b hl hh ha hb =>
    have hbits : (Val.pair lo hi).bits? w = some (a + b * 2 ^ h.bits) := by
      have := (Val.Agree.intPair w h hw hl hh ha hb).bits_eq
      simpa [Val.bits?] using this.symm
    have hpair : FP.pairVal F lo hi = FP.ofBits F (a + b * 2 ^ h.bits) := by
      cases lo with
      | int _ =>
        cases hi with
        | num _ _ => cases hh
        | int _ => simp [FP.pairVal, hF, hbits]
        | pair _ _ => simp [FP.pairVal, hF, hbits]
      | num _ _ => cases hl
      | pair _ _ => simp [FP.pairVal, hF, hbits]
    simp [FP.ofVal, hpair]

theorem Val.Agree.scalar_eq {t : FTy} {u v : Val 𝕜} (ha : Val.Agree t.width u v) :
    FP.scalar t u = FP.scalar t v := by
  unfold FP.scalar
  split_ifs with hp
  · rfl
  · cases t <;> simp_all [FTy.packed, FTy.width, FTy.fmt]
    all_goals exact ha.ofVal_eq (by decide)

theorem Val.Agree.elem_eq {t : FTy} {u v : Val 𝕜} (ha : Val.Agree t.width u v) (hu : u.IntFits t.width) (hi : Bool) :
    FP.elem t hi u = FP.elem t hi v := by
  unfold FP.elem
  split_ifs with hp
  · have hw : t.width.half? = some t.part := by cases t <;> simp_all [FTy.packed, FTy.width, FTy.part, Width.half?]
    have hF : t.fmt.regWidth? = some t.part := by cases t <;> simp_all [FTy.packed] <;> decide
    have hm := ha.half_agree hw hu hi
    cases hu' : u.half t.part hi <;> cases hv' : v.half t.part hi <;> simp_all
    exact hm.1.ofVal_eq hF
  · have hF : t.fmt.regWidth? = some t.width := by cases t <;> simp_all [FTy.packed] <;> decide
    exact ha.ofVal_eq hF

theorem Val.Agree.isNaN_eq {t : FTy} {u v : Val 𝕜} (ha : Val.Agree t.width u v) (hu : u.IntFits t.width) (hi : Bool) :
    FP.isNaN t hi u = FP.isNaN t hi v := by
  unfold FP.isNaN
  split_ifs with hp
  · have hw : t.width.half? = some t.part := by cases t <;> simp_all [FTy.packed, FTy.width, FTy.part, Width.half?]
    have hF : t.fmt.regWidth? = some t.part := by cases t <;> simp_all [FTy.packed] <;> decide
    have hm := ha.half_agree hw hu hi
    cases hu' : u.half t.part hi <;> cases hv' : v.half t.part hi <;> simp_all
    rw [hm.1.bits_eq]
  · have hF : t.fmt.regWidth? = some t.width := by cases t <;> simp_all [FTy.packed] <;> decide
    simp only [hF, ha.bits_eq]

theorem Val.Agree.setp_eq {c : Cmp} {unord : Bool} {t : FTy} {ua va ub vb : Val 𝕜}
    (ha : Val.Agree t.width ua va) (hua : ua.IntFits t.width)
    (hb : Val.Agree t.width ub vb) (hub : ub.IntFits t.width) (hi : Bool) :
    FP.setp c unord t hi ua ub = FP.setp c unord t hi va vb := by
  simp only [FP.setp, ha.isNaN_eq hua hi, hb.isNaN_eq hub hi, ha.elem_eq hua hi, hb.elem_eq hub hi]

theorem Val.IntFits.exactLanes {t : FTy} {g : Bool → Option (ExtReal 𝕜)} {r : Val 𝕜}
    (h : FP.exactLanes t g = some r) : r.IntFits t.width := by
  unfold FP.exactLanes at h
  split_ifs at h with hp
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact ⟨t.part, by cases t <;> simp_all [FTy.packed, FTy.width, FTy.part, Width.half?], trivial, trivial⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    trivial

theorem Val.IntFits.of_widen {t : ITy} {dw : Width} {v res : Val 𝕜}
    (hv : v.IntFits t.width) (hw : t.widen dw v = some res) : res.IntFits dw := by
  unfold ITy.widen at hw
  split_ifs at hw with heq hlt
  · subst heq; injection hw with hw; subst hw; exact hv
  · cases v with
    | int z =>
      injection hw with hw; subst hw
      have hpos : (0 : ℤ) < 2 ^ dw.bits := by positivity
      exact ⟨Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
    | num _ _ | pair _ _ => cases hw
  · cases v <;> cases hw

theorem Val.IntFits.of_widen_num {t : ITy} {dw : Width} {f : Spec.Numerics.FloatFormat} {x : ExtReal 𝕜} {res : Val 𝕜}
    (hw : t.widen dw (.num f x) = some res) : res.IntFits dw :=
  Val.IntFits.of_widen (v := .num f x) trivial hw

theorem FMods.recorded_sat (m : FMods) : m.recorded.sat = m.sat := by
  unfold FMods.recorded; split <;> rfl

end PtxSem.Semantics

namespace PtxSem.Symbolic
open PtxSem.Semantics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## 2. Value-level `ReadsVal` / `DescribesVal` and compatibility with `StepSound.Reads` -/

/-- Direct value-level reading: where `x.evalVal envV M₀ = some u`, `u` agrees with `v` and its
integer components fit `w`. -/
def ReadsValDirect (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : (τ : Ty) → SymTerm → τ.Holds 𝕜 → Prop
  | .pred, x, b => ∀ v, x.evalVal envV M₀ = some v → v = .int (if b then 1 else 0)
  | .bits w, x, v => ∀ u, x.evalVal envV M₀ = some u → Val.Agree w u v ∧ u.IntFits w

/-- The 16-bit truncation of a 32-bit zero extension (`SymTerm.truncOfZext`). -/
abbrev trunc16Fn : Fn1 := .cvtData none {} (.int false .w16) (.int false .w32) .w16 .w32

/-- Value-level reading of a 32-bit register, closed under `SymTerm.mk1`'s half extraction
(`lo`/`hi` for `b32`) and 16-bit truncation (`truncOfZext`). -/
@[reducible] def ReadsValBits32 (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : SymTerm) (v : Val 𝕜) : Prop :=
  ReadsValDirect envV M₀ (.bits .w32) x v ∧
  (∀ c, v.half .w16 false = some c → ReadsValDirect envV M₀ (.bits .w16) (SymTerm.mk1 (.lo .b32) x) c) ∧
  (∀ c, v.half .w16 true = some c → ReadsValDirect envV M₀ (.bits .w16) (SymTerm.mk1 (.hi .b32) x) c) ∧
  (∀ c, Val.chop .w32 .w16 v = some c → ReadsValDirect envV M₀ (.bits .w16) (SymTerm.mk1 trunc16Fn x) c)

/-- Value-level reading of a 64-bit register, closed under `lo`/`hi` `.b64`. -/
@[reducible] def ReadsValBits64 (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : SymTerm) (v : Val 𝕜) : Prop :=
  ReadsValDirect envV M₀ (.bits .w64) x v ∧
  (∀ c, v.half .w32 false = some c → ReadsValBits32 envV M₀ (SymTerm.mk1 (.lo .b64) x) c) ∧
  (∀ c, v.half .w32 true = some c → ReadsValBits32 envV M₀ (SymTerm.mk1 (.hi .b64) x) c)

/-- Value-level reading of a `w`-bit register, closed under `SymTerm.mk1`'s half extraction
(`lo`/`hi` for `b32`/`b64`/`b128`) and 16-bit truncation (`truncOfZext`). -/
@[reducible] def ReadsValBits (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : (w : Width) → SymTerm → Val 𝕜 → Prop
  | .w8, x, v => ReadsValDirect envV M₀ (.bits .w8) x v
  | .w16, x, v => ReadsValDirect envV M₀ (.bits .w16) x v
  | .w32, x, v => ReadsValBits32 envV M₀ x v
  | .w64, x, v => ReadsValBits64 envV M₀ x v
  | .w128, x, v =>
      ReadsValDirect envV M₀ (.bits .w128) x v ∧
      (∀ c, v.half .w64 false = some c → ReadsValBits64 envV M₀ (SymTerm.mk1 (.lo .b128) x) c) ∧
      (∀ c, v.half .w64 true = some c → ReadsValBits64 envV M₀ (SymTerm.mk1 (.hi .b128) x) c)

/-- Value-level soundness of a symbolic term for register class `τ`. -/
@[reducible] def ReadsVal (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : (τ : Ty) → SymTerm → τ.Holds 𝕜 → Prop
  | .pred, x, b => ReadsValDirect envV M₀ .pred x b
  | .bits w, x, v => ReadsValBits envV M₀ w x v

theorem ReadsVal.of_w16 {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : SymTerm} {v : Val 𝕜}
    (h : ReadsValDirect envV M₀ (.bits .w16) x v) : ReadsVal envV M₀ (.bits .w16) x v := h

theorem ReadsVal.lo {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {p : PackTy} {x : SymTerm} {v c : Val 𝕜}
    (h : ReadsVal envV M₀ (.bits p.whole) x v) (hc : v.half p.part false = some c) :
    ReadsVal envV M₀ (.bits p.part) (SymTerm.mk1 (.lo p) x) c := by
  cases p with
  | b32 => exact h.2.1 c hc
  | b64 => exact h.2.1 c hc
  | b128 => exact h.2.1 c hc

theorem ReadsVal.hi {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {p : PackTy} {x : SymTerm} {v c : Val 𝕜}
    (h : ReadsVal envV M₀ (.bits p.whole) x v) (hc : v.half p.part true = some c) :
    ReadsVal envV M₀ (.bits p.part) (SymTerm.mk1 (.hi p) x) c := by
  cases p with
  | b32 => exact h.2.2.1 c hc
  | b64 => exact h.2.2 c hc
  | b128 => exact h.2.2 c hc

theorem ReadsVal.direct {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {τ : Ty} {x : SymTerm} {v : τ.Holds 𝕜}
    (h : ReadsVal envV M₀ τ x v) : ReadsValDirect envV M₀ τ x v := by
  cases τ with
  | pred => exact h
  | bits w => cases w <;> first | exact h | exact h.1

theorem ReadsValBits.direct {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {w : Width} {x : SymTerm} {v : Val 𝕜}
    (h : ReadsValBits envV M₀ w x v) : ReadsValDirect envV M₀ (.bits w) x v := by
  cases w <;> first | exact h | exact h.1

private theorem readsValBits32_unknown (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (v : Val 𝕜) :
    ReadsValBits32 envV M₀ .unknown v :=
  ⟨fun _ hu => by simp [SymTerm.evalVal] at hu,
   fun _ _ _ hu => by simp [SymTerm.mk1, SymTerm.evalVal] at hu,
   fun _ _ _ hu => by simp [SymTerm.mk1, SymTerm.evalVal] at hu,
   fun _ _ _ hu => by simp [SymTerm.mk1, SymTerm.evalVal] at hu⟩

private theorem readsValBits64_unknown (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (v : Val 𝕜) :
    ReadsValBits64 envV M₀ .unknown v :=
  ⟨fun _ hu => by simp [SymTerm.evalVal] at hu,
   fun _ _ => by simp only [SymTerm.mk1]; exact readsValBits32_unknown envV M₀ _,
   fun _ _ => by simp only [SymTerm.mk1]; exact readsValBits32_unknown envV M₀ _⟩

theorem ReadsVal.unknown (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (τ : Ty) (v : τ.Holds 𝕜) :
    ReadsVal envV M₀ τ .unknown v := by
  cases τ with
  | pred => intro u hu; simp [SymTerm.evalVal] at hu
  | bits w =>
    cases w with
    | w8 | w16 => intro u hu; simp [SymTerm.evalVal] at hu
    | w32 => exact readsValBits32_unknown envV M₀ v
    | w64 => exact readsValBits64_unknown envV M₀ v
    | w128 =>
      refine ⟨fun _ hu => by simp [SymTerm.evalVal] at hu,
        fun _ _ => by simp only [SymTerm.mk1]; exact readsValBits64_unknown envV M₀ _,
        fun _ _ => by simp only [SymTerm.mk1]; exact readsValBits64_unknown envV M₀ _⟩

/-- Compatibility with integer-only `StepSound.Reads`: wherever `env` and `envV` agree on integer
variables and initial memory cells, `ReadsVal` implies `StepSound.Reads`. -/
theorem ReadsVal.to_reads {env : Var → Option ℤ} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (henv : ∀ v z, env v = some z → envV v = some (.int z))
    (hcell : ∀ a w z, env (.initCell a w) = some z → 0 ≤ a ∧ M₀.load a.toNat w = some (.int z))
    {τ : Ty} {x : SymTerm} {v : τ.Holds 𝕜} (hv : ReadsVal envV M₀ τ x v) :
    Reads env τ x v := by
  cases τ with
  | pred =>
    intro z hz
    have hev := SymTerm.evalVal_of_eval M₀ henv hcell x hz
    have := hv (.int z) hev
    exact Val.int.inj this
  | bits w =>
    intro z hz
    have hev := SymTerm.evalVal_of_eval M₀ henv hcell x hz
    obtain ⟨hag, hfit⟩ := hv.direct (.int z) hev
    refine ⟨by simpa [Val.bits?] using hag.bits_eq.symm, hag.fits_of_int rfl hfit⟩

/-- Every register's symbolic term reads as its concrete value in `rf`. -/
def SymRegs.DescribesVal (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (r : SymRegs) (rf : RegFile 𝕜) : Prop :=
  ∀ (τ : Ty) (k : Nat), ReadsVal envV M₀ τ (r.get τ k) (rf.get (⟨k⟩ : Reg τ))

theorem SymRegs.DescribesVal.to_describes {env : Var → Option ℤ} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (henv : ∀ v z, env v = some z → envV v = some (.int z))
    (hcell : ∀ a w z, env (.initCell a w) = some z → 0 ≤ a ∧ M₀.load a.toNat w = some (.int z))
    {r : SymRegs} {rf : RegFile 𝕜} (hr : r.DescribesVal envV M₀ rf) :
    r.Describes env rf :=
  fun τ k => (hr τ k).to_reads henv hcell

/-- `r.base` reads as the thread's CTA shared base address (a 32-bit unsigned address). -/
def SymRegs.BaseReadsVal (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (r : SymRegs) (th : Thread 𝕜) : Prop :=
  ReadsVal envV M₀ (.bits .w32) r.base (.int th.sharedBase) ∧
    (th.sharedBase : ℤ) < 2 ^ Width.w32.bits ∧
    (∀ w, r.base.intWidth? = some w → w = .w32)

theorem SymRegs.DescribesVal.set {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {r : SymRegs} {rf : RegFile 𝕜}
    (hr : r.DescribesVal envV M₀ rf) {τ : Ty} (d : Reg τ) {x : SymTerm} {v : τ.Holds 𝕜}
    (hx : ReadsVal envV M₀ τ x v) :
    (r.set τ d.idx x).DescribesVal envV M₀ (rf.set d v) := by
  intro τ' k
  simp only [SymRegs.get_set]
  split
  · rename_i heq
    obtain ⟨rfl, rfl⟩ := heq
    simpa [RegFile.get_set_self] using hx
  · rename_i hne
    rw [RegFile.get_set_ne rf d v ⟨k⟩ (by intro h; exact hne (Prod.mk.inj h |>.elim fun h1 h2 => ⟨h1.symm, h2.symm⟩))]
    exact hr τ' k

/-! ## 3. Scratch execution helpers & `Fn1.evalVal` for `lo`/`hi`/`trunc16` -/

private theorem scratch_eval_r1 (w : Width) (v1 : Val 𝕜) (rest : List (Val 𝕜)) :
    (Scratch.thread (v1 :: rest)).eval (Scratch.r (τ := .bits w) 1) = v1 := by
  cases w <;> rfl

private theorem scratch_eval_r2 (w : Width) (v1 v2 : Val 𝕜) (rest : List (Val 𝕜)) :
    (Scratch.thread (v1 :: v2 :: rest)).eval (Scratch.r (τ := .bits w) 2) = v2 := by
  cases w <;> rfl

private theorem scratch_eval_r3 (w : Width) (v1 v2 v3 : Val 𝕜) (rest : List (Val 𝕜)) :
    (Scratch.thread (v1 :: v2 :: v3 :: rest)).eval (Scratch.r (τ := .bits w) 3) = v3 := by
  cases w <;> rfl

private theorem fn1_evalVal_lo (M₀ : Mem 𝕜) (p : PackTy) (u : Val 𝕜) :
    match Fn1.evalVal M₀ (.lo p) u, u.half p.part false with
    | some u', some v' => u' = v'
    | none, none => True
    | _, _ => False := by
  cases u with
  | int z =>
    cases p <;> simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Val.half, Width.bits]
  | num f x =>
    cases p <;> simp [Fn1.evalVal, Fn1.instr, Scratch.run, exec, scratch_eval_r1, Val.half, withSome]
  | pair lo hi =>
    have hrun : Fn1.evalVal M₀ (.lo p) (.pair lo hi) =
        Scratch.run (.unpack p (some ⟨0⟩) none (Scratch.r 1)) (.bits p.part) 0 [.pair lo hi] := rfl
    rw [hrun]
    cases p <;>
      simp only [Scratch.run, exec, scratch_eval_r1, Val.half, PackTy.part, PackTy.whole,
        Bool.false_eq_true, ↓reduceIte, withSome, Thread.next, Thread.setOpt, Thread.set,
        RegFile.get_set_self]

private theorem fn1_evalVal_hi (M₀ : Mem 𝕜) (p : PackTy) (u : Val 𝕜) :
    match Fn1.evalVal M₀ (.hi p) u, u.half p.part true with
    | some u', some v' => u' = v'
    | none, none => True
    | _, _ => False := by
  cases u with
  | int z =>
    cases p <;> simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Val.half, Width.bits]
  | num f x =>
    cases p <;> simp [Fn1.evalVal, Fn1.instr, Scratch.run, exec, scratch_eval_r1, Val.half, withSome]
  | pair lo hi =>
    have hrun : Fn1.evalVal M₀ (.hi p) (.pair lo hi) =
        Scratch.run (.unpack p none (some ⟨0⟩) (Scratch.r 1)) (.bits p.part) 0 [.pair lo hi] := rfl
    rw [hrun]
    cases p <;>
      simp only [Scratch.run, exec, scratch_eval_r1, Val.half, PackTy.part, PackTy.whole,
        Bool.false_eq_true, ↓reduceIte, withSome, Thread.next, Thread.setOpt, Thread.set,
        RegFile.get_set_self]

private theorem fn1_evalVal_trunc16 (M₀ : Mem 𝕜) (u : Val 𝕜) (hu : u.IntFits .w32)
    {v c : Val 𝕜} (ha : Val.Agree .w32 u v) (hc : Val.chop .w32 .w16 v = some c)
    {r : Val 𝕜} (hr : Fn1.evalVal M₀ trunc16Fn u = some r) :
    Val.Agree .w16 r c ∧ r.IntFits .w16 := by
  have hrun : Fn1.evalVal M₀ trunc16Fn u =
      Scratch.run (.cvt none {} (.int false .w16) (.int false .w32) .w16 .w32 ⟨0⟩ (Scratch.r 1))
        (.bits .w16) 0 [u] := by
    cases u <;> rfl
  rw [hrun] at hr
  simp only [Scratch.run, exec, scratch_eval_r1, Val.chop_self, withSome, Bool.false_eq_true, ↓reduceIte,
    CTy.width, CTy.ity, Width.double?, reduceCtorEq, and_false] at hr
  cases u with
  | int z =>
    simp only [Val.bits?, ITy.widen, ↓reduceIte, Thread.next, Thread.set, RegFile.get_set_self,
      Option.some.injEq] at hr
    subst hr
    have hch := ha.chop_agree_of_le (sw := .w32) (st := .w16) (by decide) hu
    rw [hc] at hch
    have hchU : Val.chop (𝕜 := 𝕜) .w32 .w16 (.int z) = some (.int (z % 2 ^ Width.w16.bits)) := by
      simp [Val.chop, Width.halves, Width.bits, Val.half]
    rw [hchU] at hch
    exact hch
  | num f x =>
    cases ha
    simp only [Option.some.injEq, reduceCtorEq, and_false, ↓reduceIte] at hr
    cases hb : (Val.num f x : Val 𝕜).bits? .w32 with
    | none => simp [hb] at hr
    | some z =>
      simp only [hb, ITy.widen, ↓reduceIte, Thread.next, Thread.set, RegFile.get_set_self,
        Option.some.injEq] at hr
      subst hr
      have hflt : Width.w32.halves.filter (Width.w16.bits ≤ ·.bits) = [.w16] := rfl
      simp only [Val.chop, hflt, List.foldlM_cons, List.foldlM_nil, Val.half, Option.bind_eq_bind,
        Option.bind_none, Option.orElse_eq_orElse, Option.orElse, hb, Option.map_some, Option.some.injEq] at hc
      subst hc
      have hpos : (0 : ℤ) < 2 ^ Width.w16.bits := by decide
      exact ⟨.refl .w16 _, Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
  | pair lo hi =>
    cases ha
    obtain ⟨h0, hh0, hlo, _⟩ := hu
    cases h0 <;> simp only [Width.half?, Option.some.injEq, reduceCtorEq] at hh0
    simp only [ITy.widen, ↓reduceIte, Thread.next, Thread.set, RegFile.get_set_self,
      Option.some.injEq] at hr
    subst hr
    have hflt : Width.w32.halves.filter (Width.w16.bits ≤ ·.bits) = [.w16] := rfl
    simp only [Val.chop, hflt, List.foldlM_cons, List.foldlM_nil, Val.half, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.orElse_eq_orElse, Option.orElse,
      Option.some.injEq] at hc
    subst hc
    exact ⟨.refl .w16 _, hlo⟩

private theorem readsValBits32_of_app1_eq {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {v : Val 𝕜}
    (hd : ReadsValDirect envV M₀ (.bits .w32) x v)
    (hlo : SymTerm.mk1 (.lo .b32) x = .app1 (.lo .b32) x)
    (hhi : SymTerm.mk1 (.hi .b32) x = .app1 (.hi .b32) x)
    (htr : SymTerm.mk1 trunc16Fn x = .app1 trunc16Fn x) :
    ReadsValBits32 envV M₀ x v := by
  refine ⟨hd, ?_, ?_, ?_⟩
  · intro c hc u hu
    rw [hlo] at hu
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨ux, hux, hf⟩ := hu
    obtain ⟨hag, hfit⟩ := hd ux hux
    have hm := hag.half_agree (w := .w32) (h := .w16) rfl hfit false
    have hfn := fn1_evalVal_lo M₀ .b32 ux
    rw [hf] at hfn; rw [hc] at hm
    cases hux' : ux.half .w16 false <;> simp_all
  · intro c hc u hu
    rw [hhi] at hu
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨ux, hux, hf⟩ := hu
    obtain ⟨hag, hfit⟩ := hd ux hux
    have hm := hag.half_agree (w := .w32) (h := .w16) rfl hfit true
    have hfn := fn1_evalVal_hi M₀ .b32 ux
    rw [hf] at hfn; rw [hc] at hm
    cases hux' : ux.half .w16 true <;> simp_all
  · intro c hc u hu
    rw [htr] at hu
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨ux, hux, hf⟩ := hu
    obtain ⟨hag, hfit⟩ := hd ux hux
    exact fn1_evalVal_trunc16 M₀ ux hfit hag hc hf

/-- Direct half-extraction soundness when `mk1` does not rewrite the root of `x`
(i.e. `mk1 (.lo p) x = .app1 (.lo p) x`, etc.). -/
private theorem readsValBits64_of_app1_eq {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {v : Val 𝕜}
    (hd : ReadsValDirect envV M₀ (.bits .w64) x v)
    (hlo : SymTerm.mk1 (.lo .b64) x = .app1 (.lo .b64) x)
    (hhi : SymTerm.mk1 (.hi .b64) x = .app1 (.hi .b64) x) :
    ReadsValBits64 envV M₀ x v := by
  refine ⟨hd, ?_, ?_⟩
  · intro c hc
    apply readsValBits32_of_app1_eq
    · intro u hu
      rw [hlo] at hu
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ux, hux, hf⟩ := hu
      obtain ⟨hag, hfit⟩ := hd ux hux
      have hm := hag.half_agree (w := .w64) (h := .w32) rfl hfit false
      have hfn := fn1_evalVal_lo M₀ .b64 ux
      rw [hf] at hfn; rw [hc] at hm
      cases hux' : ux.half .w32 false <;> simp_all
    · rw [hlo]; simp [SymTerm.mk1, SymTerm.truncOfZext]
    · rw [hlo]; simp [SymTerm.mk1, SymTerm.truncOfZext]
    · rw [hlo]; simp [SymTerm.mk1, SymTerm.truncOfZext]
  · intro c hc
    apply readsValBits32_of_app1_eq
    · intro u hu
      rw [hhi] at hu
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ux, hux, hf⟩ := hu
      obtain ⟨hag, hfit⟩ := hd ux hux
      have hm := hag.half_agree (w := .w64) (h := .w32) rfl hfit true
      have hfn := fn1_evalVal_hi M₀ .b64 ux
      rw [hf] at hfn; rw [hc] at hm
      cases hux' : ux.half .w32 true <;> simp_all
    · rw [hhi]; simp [SymTerm.mk1, SymTerm.truncOfZext]
    · rw [hhi]; simp [SymTerm.mk1, SymTerm.truncOfZext]
    · rw [hhi]; simp [SymTerm.mk1, SymTerm.truncOfZext]

theorem readsValBits_of_app1_eq {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} :
    ∀ {w : Width} {x : SymTerm} {v : Val 𝕜},
      ReadsValDirect envV M₀ (.bits w) x v →
      (w = .w32 → SymTerm.mk1 (.lo .b32) x = .app1 (.lo .b32) x ∧
                  SymTerm.mk1 (.hi .b32) x = .app1 (.hi .b32) x ∧
                  SymTerm.mk1 trunc16Fn x = .app1 trunc16Fn x) →
      (w = .w64 → SymTerm.mk1 (.lo .b64) x = .app1 (.lo .b64) x ∧
                  SymTerm.mk1 (.hi .b64) x = .app1 (.hi .b64) x) →
      (w = .w128 → SymTerm.mk1 (.lo .b128) x = .app1 (.lo .b128) x ∧
                   SymTerm.mk1 (.hi .b128) x = .app1 (.hi .b128) x) →
      ReadsValBits envV M₀ w x v
  | .w8, _, _, hd, _, _, _ => hd
  | .w16, _, _, hd, _, _, _ => hd
  | .w32, _, _, hd, h32, _, _ => by
    obtain ⟨hlo, hhi, htr⟩ := h32 rfl
    exact readsValBits32_of_app1_eq hd hlo hhi htr
  | .w64, _, _, hd, _, h64, _ => by
    obtain ⟨hlo, hhi⟩ := h64 rfl
    exact readsValBits64_of_app1_eq hd hlo hhi
  | .w128, x, v, hd, _, _, h128 => by
    obtain ⟨hlo, hhi⟩ := h128 rfl
    refine ⟨hd, ?_, ?_⟩
    · intro c hc
      apply readsValBits64_of_app1_eq
      · intro u hu
        rw [hlo] at hu
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ux, hux, hf⟩ := hu
        obtain ⟨hag, hfit⟩ := hd ux hux
        have hm := hag.half_agree (w := .w128) (h := .w64) rfl hfit false
        have hfn := fn1_evalVal_lo M₀ .b128 ux
        rw [hf] at hfn; rw [hc] at hm
        cases hux' : ux.half .w64 false <;> simp_all
      · rw [hlo]; simp [SymTerm.mk1, SymTerm.truncOfZext]
      · rw [hlo]; simp [SymTerm.mk1, SymTerm.truncOfZext]
    · intro c hc
      apply readsValBits64_of_app1_eq
      · intro u hu
        rw [hhi] at hu
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ux, hux, hf⟩ := hu
        obtain ⟨hag, hfit⟩ := hd ux hux
        have hm := hag.half_agree (w := .w128) (h := .w64) rfl hfit true
        have hfn := fn1_evalVal_hi M₀ .b128 ux
        rw [hf] at hfn; rw [hc] at hm
        cases hux' : ux.half .w64 true <;> simp_all
      · rw [hhi]; simp [SymTerm.mk1, SymTerm.truncOfZext]
      · rw [hhi]; simp [SymTerm.mk1, SymTerm.truncOfZext]

private theorem readsVal_const_int32 (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (z : ℤ)
    (hz : 0 ≤ z ∧ z < 2 ^ Width.w32.bits) :
    ReadsValBits32 envV M₀ (.const z) (.int z) := by
  have hpos : (0 : ℤ) < 2 ^ Width.w16.bits := by decide
  refine ⟨fun u hu => by simp only [SymTerm.evalVal, Option.some.injEq] at hu; subst hu; exact ⟨.refl _ _, hz⟩,
    ?_, ?_, ?_⟩
  · intro c hc u hu
    simp only [Val.half, Bool.false_eq_true, ite_false, Option.some.injEq] at hc; subst hc
    simp only [SymTerm.mk1, Fn1.eval, PackTy.part, SymTerm.evalVal, Option.some.injEq] at hu; subst hu
    exact ⟨.refl _ _, Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
  · intro c hc u hu
    simp only [Val.half, ite_true, Option.some.injEq] at hc; subst hc
    simp only [SymTerm.mk1, Fn1.eval, PackTy.part, SymTerm.evalVal, Option.some.injEq] at hu; subst hu
    exact ⟨.refl _ _, Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
  · intro c hc u hu
    have h16 : Val.chop (𝕜 := 𝕜) .w32 .w16 (.int z) = some (.int (z % 2 ^ Width.w16.bits)) := by
      simp [Val.chop, Width.halves, Width.bits, Val.half]
    rw [h16, Option.some.injEq] at hc; subst hc
    simp only [SymTerm.mk1, Fn1.eval, Fn1.isData, ↓reduceIte, SymTerm.evalVal, Option.bind_some] at hu
    exact fn1_evalVal_trunc16 M₀ (.int z) hz (.refl _ _) h16 hu

private theorem readsVal_const_int64 (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (z : ℤ)
    (hz : 0 ≤ z ∧ z < 2 ^ Width.w64.bits) :
    ReadsValBits64 envV M₀ (.const z) (.int z) := by
  have hpos32 : (0 : ℤ) < 2 ^ Width.w32.bits := by decide
  refine ⟨fun u hu => by simp only [SymTerm.evalVal, Option.some.injEq] at hu; subst hu; exact ⟨.refl _ _, hz⟩,
    ?_, ?_⟩
  · intro c hc
    simp only [Val.half, Bool.false_eq_true, ite_false, Option.some.injEq] at hc; subst hc
    simp only [SymTerm.mk1, Fn1.eval, PackTy.part]
    exact readsVal_const_int32 envV M₀ _ ⟨Int.emod_nonneg _ (ne_of_gt hpos32), Int.emod_lt_of_pos _ hpos32⟩
  · intro c hc
    simp only [Val.half, ite_true, Option.some.injEq] at hc; subst hc
    simp only [SymTerm.mk1, Fn1.eval, PackTy.part]
    exact readsVal_const_int32 envV M₀ _ ⟨Int.emod_nonneg _ (ne_of_gt hpos32), Int.emod_lt_of_pos _ hpos32⟩

theorem readsVal_const_int (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (w : Width) (z : ℤ)
    (hz : 0 ≤ z ∧ z < 2 ^ w.bits) :
    ReadsVal envV M₀ (.bits w) (.const z) (.int z) := by
  cases w with
  | w8 | w16 =>
    intro u hu; simp only [SymTerm.evalVal, Option.some.injEq] at hu; subst hu
    exact ⟨.refl _ _, hz⟩
  | w32 => exact readsVal_const_int32 envV M₀ z hz
  | w64 => exact readsVal_const_int64 envV M₀ z hz
  | w128 =>
    have hpos64 : (0 : ℤ) < 2 ^ Width.w64.bits := by decide
    refine ⟨fun u hu => by simp only [SymTerm.evalVal, Option.some.injEq] at hu; subst hu; exact ⟨.refl _ _, hz⟩,
      ?_, ?_⟩
    · intro c hc
      simp only [Val.half, Bool.false_eq_true, ite_false, Option.some.injEq] at hc; subst hc
      simp only [SymTerm.mk1, Fn1.eval, PackTy.part]
      exact readsVal_const_int64 envV M₀ _ ⟨Int.emod_nonneg _ (ne_of_gt hpos64), Int.emod_lt_of_pos _ hpos64⟩
    · intro c hc
      simp only [Val.half, ite_true, Option.some.injEq] at hc; subst hc
      simp only [SymTerm.mk1, Fn1.eval, PackTy.part]
      exact readsVal_const_int64 envV M₀ _ ⟨Int.emod_nonneg _ (ne_of_gt hpos64), Int.emod_lt_of_pos _ hpos64⟩

theorem SymRegs.DescribesVal.opnd {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {r : SymRegs} {th : Thread 𝕜}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th) :
    ∀ {τ : Ty} (a : Operand τ), ReadsVal envV M₀ τ (r.opnd a) (th.eval a)
  | τ, .reg x => hr τ x.idx
  | .pred, .imm b => by
    intro u hu; simp only [SymRegs.opnd, SymTerm.evalVal, Option.some.injEq] at hu; exact hu.symm
  | .bits w, .imm z => by
    have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
    exact readsVal_const_int envV M₀ w (z % 2 ^ w.bits)
      ⟨Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
  | .pred, .shared _ => ReadsVal.unknown envV M₀ .pred _
  | .bits w, .shared off => by
    simp only [SymRegs.opnd, SymRegs.sharedAddr, Thread.eval]
    have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
    obtain ⟨hbR, hbLt, hbW⟩ := hbase
    cases hbr : r.base with
    | const b =>
      simp only []
      have ⟨hag, _⟩ := hbR.direct (.int b) (by simp [hbr, SymTerm.evalVal])
      cases hag
      exact readsVal_const_int envV M₀ w _ ⟨Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
    | unknown =>
      simp only []
      have hmk : SymTerm.mk2 (.ibin .add ⟨.b, w⟩) .unknown (.const (off % 2 ^ w.bits)) = .unknown := by
        unfold SymTerm.mk2
        split <;> simp_all [SymTerm.intWidth?]
      rw [hmk]
      exact ReadsVal.unknown envV M₀ (.bits w) _
    | var _ | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ =>
      simp only []
      by_cases hzero : off % 2 ^ w.bits = 0 ∧ r.base.intWidth? = some w
      · obtain ⟨hz, hwi⟩ := hzero
        have hw32 : w = .w32 := hbW w hwi
        subst hw32
        have hmk : SymTerm.mk2 (.ibin .add ⟨.b, .w32⟩) r.base (.const (off % 2 ^ Width.w32.bits)) = r.base := by
          rw [hz]
          cases hbr' : r.base <;> simp_all [SymTerm.mk2]
        rw [← hbr, hmk]
        have hval : ((th.sharedBase : ℤ) + off) % 2 ^ Width.w32.bits = th.sharedBase := by
          rw [Int.add_emod, hz, add_zero, Int.emod_emod, Int.emod_eq_of_lt (Nat.cast_nonneg _) hbLt]
        simpa [hval] using hbR
      · have hmk : SymTerm.mk2 (.ibin .add ⟨.b, w⟩) r.base (.const (off % 2 ^ w.bits)) =
            .app2 (.ibin .add ⟨.b, w⟩) r.base (.const (off % 2 ^ w.bits)) := by
          rw [not_and] at hzero
          by_cases hz : off % 2 ^ w.bits = 0
          · have hnw := hzero hz
            rw [hz]
            cases hbr' : r.base <;> simp_all [SymTerm.mk2]
          · cases hbr' : r.base <;> simp_all [SymTerm.mk2]
            all_goals split <;> simp_all
        rw [← hbr, hmk]
        apply readsValBits_of_app1_eq
        · intro u hu
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
          obtain ⟨ub, hub, uc, huc, hf⟩ := hu
          simp only [Option.some.injEq] at huc; subst huc
          obtain ⟨hag, _⟩ := hbR.direct ub hub
          cases hag
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
            ITy.read, reduceCtorEq, Option.map_some, Option.some.injEq] at hf
          subst hf
          rw [Int.add_emod_emod]
          exact ⟨.refl w _, Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
        · intro _
          exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext], by simp [SymTerm.mk1, SymTerm.truncOfZext],
            by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
        · intro _
          exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩
        · intro _
          exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩

/-! ## 4. Non-vacuous value-level step soundness for float, conversion, and data-movement instructions -/

private theorem mk2_eq_app2_of_data {f : Fn2} (h1 : f.isData = true) (h2 : ∀ x y, f.eval x y = none)
    (hnp : ∀ q, f ≠ .pack q) (hnb : ∀ op, f ≠ .pbin op) (hni : ∀ op t, f ≠ .ibin op t)
    {a b : SymTerm} (ha : a ≠ .unknown) (hb : b ≠ .unknown) :
    SymTerm.mk2 f a b = .app2 f a b := by
  unfold SymTerm.mk2
  split
  · simp [h1, h2]
  all_goals first
    | exact absurd rfl (hnb _)
    | exact absurd rfl (hnp _)
    | exact absurd rfl (hni _ _)
    | simp [ha, hb]

private theorem mk2_eq_unknown_of_data {f : Fn2}
    (hnp : ∀ q, f ≠ .pack q) (hnb : ∀ op, f ≠ .pbin op) (hni : ∀ op t, f ≠ .ibin op t)
    {a b : SymTerm} (h : a = .unknown ∨ b = .unknown) :
    SymTerm.mk2 f a b = .unknown := by
  unfold SymTerm.mk2
  split
  · rcases h with h' | h' <;> cases h'
  all_goals first
    | exact absurd rfl (hnb _)
    | exact absurd rfl (hnp _)
    | exact absurd rfl (hni _ _)
    | simp [h]

private theorem evalVal_mk2_of_data (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) {f : Fn2}
    (h1 : f.isData = true) (h2 : ∀ x y, f.eval x y = none)
    (hnp : ∀ q, f ≠ .pack q) (hnb : ∀ op, f ≠ .pbin op) (hni : ∀ op t, f ≠ .ibin op t) (a b : SymTerm) :
    (SymTerm.mk2 f a b).evalVal envV M₀ = (SymTerm.app2 f a b).evalVal envV M₀ := by
  by_cases h : a = .unknown ∨ b = .unknown
  · rw [mk2_eq_unknown_of_data hnp hnb hni h]
    rcases h with rfl | rfl <;> simp [SymTerm.evalVal]
  · rw [not_or] at h
    rw [mk2_eq_app2_of_data h1 h2 hnp hnb hni h.1 h.2]

private theorem mk3_eq_app3_of_data {f : Fn3} (h1 : f.isData = true) (h2 : ∀ x y z, f.eval x y z = none)
    (hns : f ≠ .selp) (hnm1 : ∀ t, f ≠ .madLo t) (hnm2 : ∀ t, f ≠ .madWide t)
    {a b c : SymTerm} (ha : a ≠ .unknown) (hb : b ≠ .unknown) (hc : c ≠ .unknown) :
    SymTerm.mk3 f a b c = .app3 f a b c := by
  unfold SymTerm.mk3
  split
  · exact absurd rfl hns
  · exact absurd rfl hns
  · simp [h1, h2]
  all_goals first
    | exact absurd rfl (hnm1 _)
    | exact absurd rfl (hnm2 _)
    | simp [ha, hb, hc]

private theorem mk3_eq_unknown_of_data {f : Fn3}
    (hns : f ≠ .selp) (hnm1 : ∀ t, f ≠ .madLo t) (hnm2 : ∀ t, f ≠ .madWide t)
    {a b c : SymTerm} (h : a = .unknown ∨ b = .unknown ∨ c = .unknown) :
    SymTerm.mk3 f a b c = .unknown := by
  unfold SymTerm.mk3
  split
  · exact absurd rfl hns
  · exact absurd rfl hns
  · rcases h with h' | h' | h' <;> cases h'
  all_goals first
    | exact absurd rfl (hnm1 _)
    | exact absurd rfl (hnm2 _)
    | simp [h]

private theorem evalVal_mk3_of_data (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) {f : Fn3}
    (h1 : f.isData = true) (h2 : ∀ x y z, f.eval x y z = none)
    (hns : f ≠ .selp) (hnm1 : ∀ t, f ≠ .madLo t) (hnm2 : ∀ t, f ≠ .madWide t)
    (hnf : ∀ g site f', f ≠ .familyReadOf g site f') (hnr : ∀ op k, f ≠ .reduce op k) (a b c : SymTerm) :
    (SymTerm.mk3 f a b c).evalVal envV M₀ = (SymTerm.app3 f a b c).evalVal envV M₀ := by
  by_cases h : a = .unknown ∨ b = .unknown ∨ c = .unknown
  · rw [mk3_eq_unknown_of_data hns hnm1 hnm2 h]
    cases f with
    | selp => exact absurd rfl hns
    | familyReadOf g site f' => exact absurd rfl (hnf g site f')
    | reduce op k => exact absurd rfl (hnr op k)
    | _ => rcases h with rfl | rfl | rfl <;> simp [SymTerm.evalVal]
  · push Not at h
    rw [mk3_eq_app3_of_data h1 h2 hns hnm1 hnm2 h.1 h.2.1 h.2.2]

private theorem mk1_eq_app1_of_data {f : Fn1} (h1 : f.isData = true) (h2 : ∀ x, f.eval x = none)
    (hnl : ∀ p, f ≠ .lo p) (hnh : ∀ p, f ≠ .hi p) (hnt : f ≠ trunc16Fn)
    {a : SymTerm} (ha : a ≠ .unknown) :
    SymTerm.mk1 f a = .app1 f a := by
  have hlane : ∀ t, SymTerm.laneHalf f t = false := by
    intro t; unfold SymTerm.laneHalf
    cases f <;> simp_all
  have htrunc : ∀ g, SymTerm.truncOfZext f g = false := by
    intro g; unfold SymTerm.truncOfZext
    have : (f == trunc16Fn) = false := beq_false_of_ne hnt
    simp [trunc16Fn] at this; simp [this]
  have hpack : ∀ q x y, SymTerm.halfOfPack f q x y = .app1 f (.app2 (.pack q) x y) := by
    intro q x y; unfold SymTerm.halfOfPack; cases f <;> simp_all
  have hor : ∀ t x y, SymTerm.halfOfOr f t x y = .app1 f (.app2 (.ibin .or t) x y) := by
    intro t x y; unfold SymTerm.halfOfOr; cases f <;> simp_all
  cases a with
  | unknown => exact absurd rfl ha
  | const x => simp [SymTerm.mk1, h1, h2]
  | var _ => rfl
  | app1 g x =>
    cases g <;> simp [SymTerm.mk1, hlane, htrunc]
  | app2 g x y =>
    cases g with
    | pack q => simp [SymTerm.mk1, hpack]
    | ibin op t => cases op <;> simp [SymTerm.mk1, hor]
    | fbin _ _ _ => simp [SymTerm.mk1, hlane]
    | _ => rfl
  | app3 g x y z =>
    cases g <;> simp [SymTerm.mk1, hlane]

private theorem readsVal_fbin_direct {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : FBin} {m : FMods} {t : FTy} {xa xb : SymTerm} {va vb res : Val 𝕜}
    (ha : ReadsValDirect envV M₀ (.bits t.width) xa va)
    (hb : ReadsValDirect envV M₀ (.bits t.width) xb vb)
    (hres : FP.exactLanes t (fun i => do
      let r ← FP.bin op (← FP.elem t i va) (← FP.elem t i vb)
      pure (if m.sat then FP.sat r else r)) = some res) :
    ReadsValDirect envV M₀ (.bits t.width) (SymTerm.mk2 (.fbin op m.recorded t) xa xb) res := by
  intro u hu
  rw [evalVal_mk2_of_data envV M₀ rfl (fun _ _ => rfl) (by simp) (by simp) (by simp)] at hu
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
  obtain ⟨ua, hua, ub, hub, hf⟩ := hu
  obtain ⟨haga, hfita⟩ := ha ua hua
  obtain ⟨hagb, hfitb⟩ := hb ub hub
  have hrun : Fn2.evalVal envV M₀ (.fbin op m.recorded t) ua ub =
      Scratch.run (.fbin op m.recorded t ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits t.width) 0 [ua, ub] := by
    cases ua <;> cases ub <;> rfl
  rw [hrun] at hf
  have hsat : m.recorded.sat = m.sat := FMods.recorded_sat m
  have heq : FP.exactLanes t (fun i => do
      let r ← FP.bin op (← FP.elem t i ua) (← FP.elem t i ub)
      pure (if m.recorded.sat then FP.sat r else r)) = some res := by
    rw [← hres]; congr 1; funext i
    rw [haga.elem_eq hfita i, hagb.elem_eq hfitb i, hsat]
  simp only [Scratch.run, exec, scratch_eval_r1, scratch_eval_r2, heq, withSome,
    Thread.next, Thread.set, RegFile.get_set_self, Option.some.injEq] at hf
  subst hf
  exact ⟨.refl t.width res, Val.IntFits.exactLanes hres⟩

private theorem readsVal_fbin_scalar {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : FBin} {m : FMods} {t : FTy} (hnp : t.packed = false) {xa xb : SymTerm} {va vb res : Val 𝕜}
    (ha : ReadsValDirect envV M₀ (.bits t.width) xa va)
    (hb : ReadsValDirect envV M₀ (.bits t.width) xb vb)
    (hres : FP.exactLanes t (fun i => do
      let r ← FP.bin op (← FP.elem t i va) (← FP.elem t i vb)
      pure (if m.sat then FP.sat r else r)) = some res) :
    ReadsVal envV M₀ (.bits t.width) (SymTerm.mk2 (.fbin op m.recorded t) xa xb) res := by
  have hdir := readsVal_fbin_direct ha hb hres
  by_cases hunk : xa = .unknown ∨ xb = .unknown
  · rw [mk2_eq_unknown_of_data (by simp) (by simp) (by simp) hunk]
    exact ReadsVal.unknown envV M₀ (.bits t.width) res
  · rw [not_or] at hunk
    have hmk := mk2_eq_app2_of_data (f := .fbin op m.recorded t) rfl (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hunk.1 hunk.2
    apply readsValBits_of_app1_eq hdir
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.laneHalf, hnp],
        by simp [SymTerm.mk1, SymTerm.laneHalf, hnp], by simp [SymTerm.mk1, SymTerm.laneHalf, hnp]⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.laneHalf, hnp],
        by simp [SymTerm.mk1, SymTerm.laneHalf, hnp]⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.laneHalf, hnp],
        by simp [SymTerm.mk1, SymTerm.laneHalf, hnp]⟩

private theorem exactLanes_packed_eq_some {t : FTy} (hp : t.packed = true)
    {g : Bool → Option (ExtReal 𝕜)} {res : Val 𝕜} (h : FP.exactLanes t g = some res) :
    ∃ r0 r1, g false = some r0 ∧ g true = some r1 ∧ res = .pair (.num t.fmt r0) (.num t.fmt r1) := by
  simp only [FP.exactLanes, hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨r0, h0, r1, h1, rfl⟩ := h
  exact ⟨r0, r1, h0, h1, rfl⟩

private theorem readsVal_fbin_bits {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : FBin} {m : FMods} {t : FTy} {xa xb : SymTerm} {va vb res : Val 𝕜}
    (ha : ReadsVal envV M₀ (.bits t.width) xa va)
    (hb : ReadsVal envV M₀ (.bits t.width) xb vb)
    (hres : FP.exactLanes t (fun i => do
      let r ← FP.bin op (← FP.elem t i va) (← FP.elem t i vb)
      pure (if m.sat then FP.sat r else r)) = some res) :
    ReadsVal envV M₀ (.bits t.width) (SymTerm.mk2 (.fbin op m.recorded t) xa xb) res := by
  by_cases hunk : xa = .unknown ∨ xb = .unknown
  · rw [mk2_eq_unknown_of_data (by simp) (by simp) (by simp) hunk]
    exact ReadsVal.unknown envV M₀ (.bits t.width) res
  · rw [not_or] at hunk
    have hdir := readsVal_fbin_direct ha.direct hb.direct hres
    have hmk := mk2_eq_app2_of_data (f := .fbin op m.recorded t) rfl (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hunk.1 hunk.2
    cases t with
    | f16 | bf16 | f32 | f64 => exact readsVal_fbin_scalar rfl ha.direct hb.direct hres
    | f16x2 | bf16x2 =>
      obtain ⟨r0, r1, hr0, hr1, rfl⟩ := exactLanes_packed_eq_some rfl hres
      refine ⟨hdir, ?_, ?_, ?_⟩
      · intro c hc; simp only [Val.half, Bool.false_eq_true, ite_false, Option.some.injEq] at hc; subst hc
        simp only [FP.elem, FTy.packed, ↓reduceIte, FTy.part] at hr0
        cases hha : va.half .w16 false with
        | none => simp [hha] at hr0
        | some ca =>
          cases hhb : vb.half .w16 false with
          | none => simp [hha, hhb] at hr0
          | some cb =>
            rw [hmk]
            simp only [SymTerm.mk1, SymTerm.laneHalf, FTy.packed, PackTy.whole, FTy.width,
              beq_self_eq_true, Bool.and_self, FTy.lane]
            exact readsVal_fbin_direct (ha.2.1 ca hha) (hb.2.1 cb hhb) (by
              simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem, Option.map_eq_some_iff]
              simp only [hha, hhb, Option.bind_some] at hr0
              exact ⟨r0, hr0, rfl⟩)
      · intro c hc; simp only [Val.half, ite_true, Option.some.injEq] at hc; subst hc
        simp only [FP.elem, FTy.packed, ↓reduceIte, FTy.part] at hr1
        cases hha : va.half .w16 true with
        | none => simp [hha] at hr1
        | some ca =>
          cases hhb : vb.half .w16 true with
          | none => simp [hha, hhb] at hr1
          | some cb =>
            rw [hmk]
            simp only [SymTerm.mk1, SymTerm.laneHalf, FTy.packed, PackTy.whole, FTy.width,
              beq_self_eq_true, Bool.and_self, FTy.lane]
            exact readsVal_fbin_direct (ha.2.2.1 ca hha) (hb.2.2.1 cb hhb) (by
              simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem, Option.map_eq_some_iff]
              simp only [hha, hhb, Option.bind_some] at hr1
              exact ⟨r1, hr1, rfl⟩)
      · intro c hc u hu
        rw [hmk] at hu
        simp only [SymTerm.mk1, SymTerm.laneHalf, FTy.packed, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hu
        rw [← hmk] at hu
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ux, hux, hf⟩ := hu
        obtain ⟨hag, hfit⟩ := hdir ux hux
        exact fn1_evalVal_trunc16 M₀ ux hfit hag hc hf
    | f32x2 =>
      obtain ⟨r0, r1, hr0, hr1, rfl⟩ := exactLanes_packed_eq_some rfl hres
      have hlane (hi : Bool) (rv : ExtReal 𝕜)
          (hl : (do let r ← FP.bin op (← FP.elem .f32x2 hi va) (← FP.elem .f32x2 hi vb)
                    pure (if m.sat then FP.sat r else r)) = some rv) :
          ReadsValBits32 envV M₀
            (SymTerm.mk1 (if hi then .hi .b64 else .lo .b64) (SymTerm.mk2 (.fbin op m.recorded .f32x2) xa xb))
            (.num .fp32 rv) := by
        simp only [FP.elem, FTy.packed, ↓reduceIte, FTy.part] at hl
        cases hha : va.half .w32 hi with
        | none => simp [hha] at hl
        | some ca =>
          cases hhb : vb.half .w32 hi with
          | none => simp [hha, hhb] at hl
          | some cb =>
            rw [hmk]
            cases hi
            · simp only [Bool.false_eq_true, ↓reduceIte, SymTerm.mk1, SymTerm.laneHalf, FTy.packed,
                PackTy.whole, FTy.width, beq_self_eq_true, Bool.and_self, FTy.lane]
              exact readsVal_fbin_scalar (t := .f32) rfl (ha.2.1 ca hha).1 (hb.2.1 cb hhb).1 (by
                simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem,
                  Option.map_eq_some_iff]
                simp only [hha, hhb, Option.bind_some] at hl
                exact ⟨rv, hl, rfl⟩)
            · simp only [↓reduceIte, SymTerm.mk1, SymTerm.laneHalf, FTy.packed,
                PackTy.whole, FTy.width, beq_self_eq_true, Bool.and_self, FTy.lane]
              exact readsVal_fbin_scalar (t := .f32) rfl (ha.2.2 ca hha).1 (hb.2.2 cb hhb).1 (by
                simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem,
                  Option.map_eq_some_iff]
                simp only [hha, hhb, Option.bind_some] at hl
                exact ⟨rv, hl, rfl⟩)
      refine ⟨hdir, ?_, ?_⟩
      · intro c hc; simp only [Val.half, Bool.false_eq_true, ite_false, Option.some.injEq] at hc; subst hc
        exact hlane false r0 hr0
      · intro c hc; simp only [Val.half, ite_true, Option.some.injEq] at hc; subst hc
        exact hlane true r1 hr1

/-- Non-vacuous value-level soundness of `SymRegs.step` for `fbin` (both scalar and packed,
including `mk1`'s lane push-through for packed `f16x2`/`bf16x2`/`f32x2`). -/
theorem step_fbin_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {op : FBin} {m : FMods} {t : FTy} {d : Reg (.bits t.width)} {a b : Operand (.bits t.width)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.fbin op m t d a b) th sh = .next th' sh') :
    (r.step L (.fbin op m t d a b) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  obtain ⟨res, hres, h⟩ := withSome_next h
  cases h
  exact hr.set d (readsVal_fbin_bits (hr.opnd hbase a) (hr.opnd hbase b) hres)

private theorem readsVal_fun1_direct {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : FUn} {m : FMods} {t : FTy} {xa : SymTerm} {va res : Val 𝕜}
    (ha : ReadsValDirect envV M₀ (.bits t.width) xa va)
    (hres : FP.exactLanes t (fun i => do FP.un op (← FP.elem t i va)) = some res) :
    ReadsValDirect envV M₀ (.bits t.width) (SymTerm.mk1 (.fun1 op m.recorded t) xa) res := by
  intro u hu
  by_cases hunk : xa = .unknown
  · subst hunk; simp [SymTerm.mk1, SymTerm.evalVal] at hu
  · rw [mk1_eq_app1_of_data rfl (fun _ => rfl) (by simp) (by simp) (by simp) hunk] at hu
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨ua, hua, hf⟩ := hu
    obtain ⟨haga, hfita⟩ := ha ua hua
    have hrun : Fn1.evalVal M₀ (.fun1 op m.recorded t) ua =
        Scratch.run (.fun1 op m.recorded t ⟨0⟩ (Scratch.r 1)) (.bits t.width) 0 [ua] := by
      cases ua <;> rfl
    rw [hrun] at hf
    have heq : FP.exactLanes t (fun i => do FP.un op (← FP.elem t i ua)) = some res := by
      rw [← hres]; congr 1; funext i; rw [haga.elem_eq hfita i]
    simp only [Scratch.run, exec, scratch_eval_r1, heq, withSome,
      Thread.next, Thread.set, RegFile.get_set_self, Option.some.injEq] at hf
    subst hf
    exact ⟨.refl t.width res, Val.IntFits.exactLanes hres⟩

private theorem readsVal_fun1_scalar {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : FUn} {m : FMods} {t : FTy} (hnp : t.packed = false) {xa : SymTerm} {va res : Val 𝕜}
    (ha : ReadsValDirect envV M₀ (.bits t.width) xa va)
    (hres : FP.exactLanes t (fun i => do FP.un op (← FP.elem t i va)) = some res) :
    ReadsVal envV M₀ (.bits t.width) (SymTerm.mk1 (.fun1 op m.recorded t) xa) res := by
  have hdir := readsVal_fun1_direct (m := m) ha hres
  by_cases hunk : xa = .unknown
  · subst hunk; simp only [SymTerm.mk1]; exact ReadsVal.unknown envV M₀ (.bits t.width) res
  · have hmk := mk1_eq_app1_of_data (f := .fun1 op m.recorded t) rfl (fun _ => rfl)
      (by simp) (by simp) (by simp) hunk
    apply readsValBits_of_app1_eq hdir
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.laneHalf, hnp],
        by simp [SymTerm.mk1, SymTerm.laneHalf, hnp], by simp [SymTerm.mk1, SymTerm.laneHalf, hnp]⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.laneHalf, hnp],
        by simp [SymTerm.mk1, SymTerm.laneHalf, hnp]⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.laneHalf, hnp],
        by simp [SymTerm.mk1, SymTerm.laneHalf, hnp]⟩

private theorem readsVal_fun1_app1_direct {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : FUn} {m : FMods} {t : FTy} {xa : SymTerm} {va res : Val 𝕜} (hne : xa ≠ .unknown)
    (ha : ReadsValDirect envV M₀ (.bits t.width) xa va)
    (hres : FP.exactLanes t (fun i => do FP.un op (← FP.elem t i va)) = some res) :
    ReadsValDirect envV M₀ (.bits t.width) (.app1 (.fun1 op m.recorded t) xa) res := by
  rw [← mk1_eq_app1_of_data (f := .fun1 op m.recorded t) rfl (fun _ => rfl) (by simp) (by simp) (by simp) hne]
  exact readsVal_fun1_direct (m := m) ha hres

private theorem readsVal_fun1_app1_scalar {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : FUn} {m : FMods} {t : FTy} (hnp : t.packed = false) {xa : SymTerm} {va res : Val 𝕜} (hne : xa ≠ .unknown)
    (ha : ReadsValDirect envV M₀ (.bits t.width) xa va)
    (hres : FP.exactLanes t (fun i => do FP.un op (← FP.elem t i va)) = some res) :
    ReadsVal envV M₀ (.bits t.width) (.app1 (.fun1 op m.recorded t) xa) res := by
  rw [← mk1_eq_app1_of_data (f := .fun1 op m.recorded t) rfl (fun _ => rfl) (by simp) (by simp) (by simp) hne]
  exact readsVal_fun1_scalar (m := m) hnp ha hres

private theorem readsVal_fun1_bits {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : FUn} {m : FMods} {t : FTy} {xa : SymTerm} {va res : Val 𝕜}
    (ha : ReadsVal envV M₀ (.bits t.width) xa va)
    (hres : FP.exactLanes t (fun i => do FP.un op (← FP.elem t i va)) = some res) :
    ReadsVal envV M₀ (.bits t.width) (SymTerm.mk1 (.fun1 op m.recorded t) xa) res := by
  by_cases hunk : xa = .unknown
  · subst hunk; simp only [SymTerm.mk1]; exact ReadsVal.unknown envV M₀ (.bits t.width) res
  · have hdir := readsVal_fun1_direct (m := m) ha.direct hres
    have hmk := mk1_eq_app1_of_data (f := .fun1 op m.recorded t) rfl (fun _ => rfl)
      (by simp) (by simp) (by simp) hunk
    cases t with
    | f16 | bf16 | f32 | f64 => exact readsVal_fun1_scalar (m := m) rfl ha.direct hres
    | f16x2 | bf16x2 =>
      obtain ⟨r0, r1, hr0, hr1, rfl⟩ := exactLanes_packed_eq_some rfl hres
      refine ⟨hdir, ?_, ?_, ?_⟩
      · intro c hc; simp only [Val.half, Bool.false_eq_true, ite_false, Option.some.injEq] at hc; subst hc
        simp only [FP.elem, FTy.packed, ↓reduceIte, FTy.part] at hr0
        cases hha : va.half .w16 false with
        | none => simp [hha] at hr0
        | some ca =>
          rw [hmk]
          simp only [SymTerm.mk1, SymTerm.laneHalf, FTy.packed, PackTy.whole, FTy.width,
            beq_self_eq_true, Bool.and_self, FTy.lane]
          cases hxb : SymTerm.mk1 (.lo .b32) xa with
          | unknown => exact ReadsVal.unknown envV M₀ (.bits .w16) _
          | _ =>
            exact readsVal_fun1_app1_direct (m := m) (by simp) (hxb ▸ ha.2.1 ca hha) (by
              simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem, Option.map_eq_some_iff]
              simp only [hha, Option.bind_some] at hr0
              exact ⟨r0, hr0, rfl⟩)
      · intro c hc; simp only [Val.half, ite_true, Option.some.injEq] at hc; subst hc
        simp only [FP.elem, FTy.packed, ↓reduceIte, FTy.part] at hr1
        cases hha : va.half .w16 true with
        | none => simp [hha] at hr1
        | some ca =>
          rw [hmk]
          simp only [SymTerm.mk1, SymTerm.laneHalf, FTy.packed, PackTy.whole, FTy.width,
            beq_self_eq_true, Bool.and_self, FTy.lane]
          cases hxb : SymTerm.mk1 (.hi .b32) xa with
          | unknown => exact ReadsVal.unknown envV M₀ (.bits .w16) _
          | _ =>
            exact readsVal_fun1_app1_direct (m := m) (by simp) (hxb ▸ ha.2.2.1 ca hha) (by
              simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem, Option.map_eq_some_iff]
              simp only [hha, Option.bind_some] at hr1
              exact ⟨r1, hr1, rfl⟩)
      · intro c hc u hu
        rw [hmk] at hu
        simp only [SymTerm.mk1, SymTerm.laneHalf, FTy.packed, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hu
        rw [← hmk] at hu
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ux, hux, hf⟩ := hu
        obtain ⟨hag, hfit⟩ := hdir ux hux
        exact fn1_evalVal_trunc16 M₀ ux hfit hag hc hf
    | f32x2 =>
      obtain ⟨r0, r1, hr0, hr1, rfl⟩ := exactLanes_packed_eq_some rfl hres
      have hlane (hi : Bool) (rv : ExtReal 𝕜)
          (hl : (do FP.un op (← FP.elem .f32x2 hi va)) = some rv) :
          ReadsValBits32 envV M₀
            (SymTerm.mk1 (if hi then .hi .b64 else .lo .b64) (SymTerm.mk1 (.fun1 op m.recorded .f32x2) xa))
            (.num .fp32 rv) := by
        simp only [FP.elem, FTy.packed, ↓reduceIte, FTy.part] at hl
        cases hha : va.half .w32 hi with
        | none => simp [hha] at hl
        | some ca =>
          rw [hmk]
          cases hi
          · simp only [Bool.false_eq_true, ↓reduceIte, SymTerm.mk1, SymTerm.laneHalf, FTy.packed,
              PackTy.whole, FTy.width, beq_self_eq_true, Bool.and_self, FTy.lane]
            cases hxb : SymTerm.mk1 (.lo .b64) xa with
            | unknown => exact ReadsVal.unknown envV M₀ (.bits .w32) _
            | _ =>
              exact readsVal_fun1_app1_scalar (t := .f32) (m := m) rfl (by simp)
                (hxb ▸ (ha.2.1 ca hha).1) (by
                  simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem, Option.map_eq_some_iff]
                  simp only [hha, Option.bind_some] at hl
                  exact ⟨rv, hl, rfl⟩)
          · simp only [↓reduceIte, SymTerm.mk1, SymTerm.laneHalf, FTy.packed,
              PackTy.whole, FTy.width, beq_self_eq_true, Bool.and_self, FTy.lane]
            cases hxb : SymTerm.mk1 (.hi .b64) xa with
            | unknown => exact ReadsVal.unknown envV M₀ (.bits .w32) _
            | _ =>
              exact readsVal_fun1_app1_scalar (t := .f32) (m := m) rfl (by simp)
                (hxb ▸ (ha.2.2 ca hha).1) (by
                  simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem, Option.map_eq_some_iff]
                  simp only [hha, Option.bind_some] at hl
                  exact ⟨rv, hl, rfl⟩)
      refine ⟨hdir, ?_, ?_⟩
      · intro c hc; simp only [Val.half, Bool.false_eq_true, ite_false, Option.some.injEq] at hc; subst hc
        exact hlane false r0 hr0
      · intro c hc; simp only [Val.half, ite_true, Option.some.injEq] at hc; subst hc
        exact hlane true r1 hr1

/-- Non-vacuous value-level soundness of `SymRegs.step` for `fun1` (both scalar and packed). -/
theorem step_fun1_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {op : FUn} {m : FMods} {t : FTy} {d : Reg (.bits t.width)} {a : Operand (.bits t.width)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.fun1 op m t d a) th sh = .next th' sh') :
    (r.step L (.fun1 op m t d a) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  obtain ⟨res, hres, h⟩ := withSome_next h
  cases h
  exact hr.set d (readsVal_fun1_bits (hr.opnd hbase a) hres)

private theorem readsVal_ffma_direct {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {m : FMods} {t : FTy} {xa xb xc : SymTerm} {va vb vc res : Val 𝕜}
    (ha : ReadsValDirect envV M₀ (.bits t.width) xa va)
    (hb : ReadsValDirect envV M₀ (.bits t.width) xb vb)
    (hc : ReadsValDirect envV M₀ (.bits t.width) xc vc)
    (hres : FP.exactLanes t (fun i => do
      let r ← FP.fma (← FP.elem t i va) (← FP.elem t i vb) (← FP.elem t i vc)
      pure (if m.sat then FP.sat r else r)) = some res) :
    ReadsValDirect envV M₀ (.bits t.width) (SymTerm.mk3 (.ffma m.recorded t) xa xb xc) res := by
  intro u hu
  rw [evalVal_mk3_of_data envV M₀ rfl (fun _ _ _ => rfl) (by simp) (by simp) (by simp) (by simp) (by simp)] at hu
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
  obtain ⟨ua, hua, ub, hub, uc, huc, hf⟩ := hu
  obtain ⟨haga, hfita⟩ := ha ua hua
  obtain ⟨hagb, hfitb⟩ := hb ub hub
  obtain ⟨hagc, hfitc⟩ := hc uc huc
  have hrun : Fn3.evalVal (.ffma m.recorded t) ua ub uc =
      Scratch.run (.ffma m.recorded t ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3)) (.bits t.width) 0 [ua, ub, uc] := by
    cases ua <;> cases ub <;> cases uc <;> rfl
  rw [hrun] at hf
  have hsat : m.recorded.sat = m.sat := FMods.recorded_sat m
  have heq : FP.exactLanes t (fun i => do
      let r ← FP.fma (← FP.elem t i ua) (← FP.elem t i ub) (← FP.elem t i uc)
      pure (if m.recorded.sat then FP.sat r else r)) = some res := by
    rw [← hres]; congr 1; funext i
    rw [haga.elem_eq hfita i, hagb.elem_eq hfitb i, hagc.elem_eq hfitc i, hsat]
  simp only [Scratch.run, exec, scratch_eval_r1, scratch_eval_r2, scratch_eval_r3, heq, withSome,
    Thread.next, Thread.set, RegFile.get_set_self, Option.some.injEq] at hf
  subst hf
  exact ⟨.refl t.width res, Val.IntFits.exactLanes hres⟩

private theorem readsVal_ffma_scalar {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {m : FMods} {t : FTy} (hnp : t.packed = false) {xa xb xc : SymTerm} {va vb vc res : Val 𝕜}
    (ha : ReadsValDirect envV M₀ (.bits t.width) xa va)
    (hb : ReadsValDirect envV M₀ (.bits t.width) xb vb)
    (hc : ReadsValDirect envV M₀ (.bits t.width) xc vc)
    (hres : FP.exactLanes t (fun i => do
      let r ← FP.fma (← FP.elem t i va) (← FP.elem t i vb) (← FP.elem t i vc)
      pure (if m.sat then FP.sat r else r)) = some res) :
    ReadsVal envV M₀ (.bits t.width) (SymTerm.mk3 (.ffma m.recorded t) xa xb xc) res := by
  have hdir := readsVal_ffma_direct ha hb hc hres
  by_cases hunk : xa = .unknown ∨ xb = .unknown ∨ xc = .unknown
  · rw [mk3_eq_unknown_of_data (by simp) (by simp) (by simp) hunk]
    exact ReadsVal.unknown envV M₀ (.bits t.width) res
  · push Not at hunk
    have hmk := mk3_eq_app3_of_data (f := .ffma m.recorded t) rfl (fun _ _ _ => rfl)
      (by simp) (by simp) (by simp) hunk.1 hunk.2.1 hunk.2.2
    apply readsValBits_of_app1_eq hdir
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.laneHalf, hnp],
        by simp [SymTerm.mk1, SymTerm.laneHalf, hnp], by simp [SymTerm.mk1, SymTerm.laneHalf, hnp]⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.laneHalf, hnp],
        by simp [SymTerm.mk1, SymTerm.laneHalf, hnp]⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.laneHalf, hnp],
        by simp [SymTerm.mk1, SymTerm.laneHalf, hnp]⟩

private theorem readsVal_ffma_bits {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {m : FMods} {t : FTy} {xa xb xc : SymTerm} {va vb vc res : Val 𝕜}
    (ha : ReadsVal envV M₀ (.bits t.width) xa va)
    (hb : ReadsVal envV M₀ (.bits t.width) xb vb)
    (hc : ReadsVal envV M₀ (.bits t.width) xc vc)
    (hres : FP.exactLanes t (fun i => do
      let r ← FP.fma (← FP.elem t i va) (← FP.elem t i vb) (← FP.elem t i vc)
      pure (if m.sat then FP.sat r else r)) = some res) :
    ReadsVal envV M₀ (.bits t.width) (SymTerm.mk3 (.ffma m.recorded t) xa xb xc) res := by
  by_cases hunk : xa = .unknown ∨ xb = .unknown ∨ xc = .unknown
  · rw [mk3_eq_unknown_of_data (by simp) (by simp) (by simp) hunk]
    exact ReadsVal.unknown envV M₀ (.bits t.width) res
  · push Not at hunk
    have hdir := readsVal_ffma_direct ha.direct hb.direct hc.direct hres
    have hmk := mk3_eq_app3_of_data (f := .ffma m.recorded t) rfl (fun _ _ _ => rfl)
      (by simp) (by simp) (by simp) hunk.1 hunk.2.1 hunk.2.2
    cases t with
    | f16 | bf16 | f32 | f64 => exact readsVal_ffma_scalar rfl ha.direct hb.direct hc.direct hres
    | f16x2 | bf16x2 =>
      obtain ⟨r0, r1, hr0, hr1, rfl⟩ := exactLanes_packed_eq_some rfl hres
      refine ⟨hdir, ?_, ?_, ?_⟩
      · intro c hc; simp only [Val.half, Bool.false_eq_true, ite_false, Option.some.injEq] at hc; subst hc
        simp only [FP.elem, FTy.packed, ↓reduceIte, FTy.part] at hr0
        cases hha : va.half .w16 false with
        | none => simp [hha] at hr0
        | some ca =>
          cases hhb : vb.half .w16 false with
          | none => simp [hha, hhb] at hr0
          | some cb =>
            cases hhc : vc.half .w16 false with
            | none => simp [hha, hhb, hhc] at hr0
            | some cc =>
              rw [hmk]
              simp only [SymTerm.mk1, SymTerm.laneHalf, FTy.packed, PackTy.whole, FTy.width,
                beq_self_eq_true, Bool.and_self, FTy.lane]
              exact readsVal_ffma_direct (ha.2.1 ca hha) (hb.2.1 cb hhb) (hc.2.1 cc hhc) (by
                simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem, Option.map_eq_some_iff]
                simp only [hha, hhb, hhc, Option.bind_some] at hr0
                exact ⟨r0, hr0, rfl⟩)
      · intro c hc; simp only [Val.half, ite_true, Option.some.injEq] at hc; subst hc
        simp only [FP.elem, FTy.packed, ↓reduceIte, FTy.part] at hr1
        cases hha : va.half .w16 true with
        | none => simp [hha] at hr1
        | some ca =>
          cases hhb : vb.half .w16 true with
          | none => simp [hha, hhb] at hr1
          | some cb =>
            cases hhc : vc.half .w16 true with
            | none => simp [hha, hhb, hhc] at hr1
            | some cc =>
              rw [hmk]
              simp only [SymTerm.mk1, SymTerm.laneHalf, FTy.packed, PackTy.whole, FTy.width,
                beq_self_eq_true, Bool.and_self, FTy.lane]
              exact readsVal_ffma_direct (ha.2.2.1 ca hha) (hb.2.2.1 cb hhb) (hc.2.2.1 cc hhc) (by
                simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem, Option.map_eq_some_iff]
                simp only [hha, hhb, hhc, Option.bind_some] at hr1
                exact ⟨r1, hr1, rfl⟩)
      · intro c hc u hu
        rw [hmk] at hu
        simp only [SymTerm.mk1, SymTerm.laneHalf, FTy.packed, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hu
        rw [← hmk] at hu
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ux, hux, hf⟩ := hu
        obtain ⟨hag, hfit⟩ := hdir ux hux
        exact fn1_evalVal_trunc16 M₀ ux hfit hag hc hf
    | f32x2 =>
      obtain ⟨r0, r1, hr0, hr1, rfl⟩ := exactLanes_packed_eq_some rfl hres
      have hlane (hi : Bool) (rv : ExtReal 𝕜)
          (hl : (do let r ← FP.fma (← FP.elem .f32x2 hi va) (← FP.elem .f32x2 hi vb) (← FP.elem .f32x2 hi vc)
                    pure (if m.sat then FP.sat r else r)) = some rv) :
          ReadsValBits32 envV M₀
            (SymTerm.mk1 (if hi then .hi .b64 else .lo .b64) (SymTerm.mk3 (.ffma m.recorded .f32x2) xa xb xc))
            (.num .fp32 rv) := by
        simp only [FP.elem, FTy.packed, ↓reduceIte, FTy.part] at hl
        cases hha : va.half .w32 hi with
        | none => simp [hha] at hl
        | some ca =>
          cases hhb : vb.half .w32 hi with
          | none => simp [hha, hhb] at hl
          | some cb =>
            cases hhc : vc.half .w32 hi with
            | none => simp [hha, hhb, hhc] at hl
            | some cc =>
              rw [hmk]
              cases hi
              · simp only [Bool.false_eq_true, ↓reduceIte, SymTerm.mk1, SymTerm.laneHalf, FTy.packed,
                  PackTy.whole, FTy.width, beq_self_eq_true, Bool.and_self, FTy.lane]
                exact readsVal_ffma_scalar (t := .f32) rfl (ha.2.1 ca hha).1 (hb.2.1 cb hhb).1 (hc.2.1 cc hhc).1 (by
                  simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem,
                    Option.map_eq_some_iff]
                  simp only [hha, hhb, hhc, Option.bind_some] at hl
                  exact ⟨rv, hl, rfl⟩)
              · simp only [↓reduceIte, SymTerm.mk1, SymTerm.laneHalf, FTy.packed,
                  PackTy.whole, FTy.width, beq_self_eq_true, Bool.and_self, FTy.lane]
                exact readsVal_ffma_scalar (t := .f32) rfl (ha.2.2 ca hha).1 (hb.2.2 cb hhb).1 (hc.2.2 cc hhc).1 (by
                  simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.elem,
                    Option.map_eq_some_iff]
                  simp only [hha, hhb, hhc, Option.bind_some] at hl
                  exact ⟨rv, hl, rfl⟩)
      refine ⟨hdir, ?_, ?_⟩
      · intro c hc; simp only [Val.half, Bool.false_eq_true, ite_false, Option.some.injEq] at hc; subst hc
        exact hlane false r0 hr0
      · intro c hc; simp only [Val.half, ite_true, Option.some.injEq] at hc; subst hc
        exact hlane true r1 hr1

/-- Non-vacuous value-level soundness of `SymRegs.step` for `ffma` (both scalar and packed). -/
theorem step_ffma_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {m : FMods} {t : FTy} {d : Reg (.bits t.width)} {a b c : Operand (.bits t.width)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.ffma m t d a b c) th sh = .next th' sh') :
    (r.step L (.ffma m t d a b c) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  obtain ⟨res, hres, h⟩ := withSome_next h
  cases h
  exact hr.set d (readsVal_ffma_bits (hr.opnd hbase a) (hr.opnd hbase b) (hr.opnd hbase c) hres)

/-- Non-vacuous value-level soundness of `SymRegs.step` for `ffmaMix`. -/
theorem step_ffmaMix_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {m : FMods} {t s : FTy} {d : Reg (.bits t.width)} {a b : Operand (.bits s.width)} {c : Operand (.bits t.width)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.ffmaMix m t s d a b c) th sh = .next th' sh') :
    (r.step L (.ffmaMix m t s d a b c) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  obtain ⟨res, hres, h⟩ := withSome_next h
  cases h
  refine hr.set d ?_
  have ha := hr.opnd hbase a
  have hb := hr.opnd hbase b
  have hc := hr.opnd hbase c
  by_cases hunk : r.opnd a = .unknown ∨ r.opnd b = .unknown ∨ r.opnd c = .unknown
  · rw [mk3_eq_unknown_of_data (by simp) (by simp) (by simp) hunk]
    exact ReadsVal.unknown envV M₀ (.bits t.width) res
  · push Not at hunk
    have hmk := mk3_eq_app3_of_data (f := .ffmaMix m.recorded t s) rfl (fun _ _ _ => rfl)
      (by simp) (by simp) (by simp) hunk.1 hunk.2.1 hunk.2.2
    apply readsValBits_of_app1_eq
    · intro u hu
      rw [hmk] at hu
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ua, hua, ub, hub, uc, huc, hf⟩ := hu
      obtain ⟨haga, hfita⟩ := ha.direct ua hua
      obtain ⟨hagb, hfitb⟩ := hb.direct ub hub
      obtain ⟨hagc, hfitc⟩ := hc.direct uc huc
      have hrun : Fn3.evalVal (.ffmaMix m.recorded t s) ua ub uc =
          Scratch.run (.ffmaMix m.recorded t s ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3)) (.bits t.width) 0 [ua, ub, uc] := by
        cases ua <;> cases ub <;> cases uc <;> rfl
      rw [hrun] at hf
      have hsat : m.recorded.sat = m.sat := FMods.recorded_sat m
      have heq : (do
          let r ← FP.fma (← FP.elem s false ua) (← FP.elem s false ub) (← FP.elem t false uc)
          pure (Val.num t.fmt (if m.recorded.sat then FP.sat r else r))) = some res := by
        rw [← hres, haga.elem_eq hfita false, hagb.elem_eq hfitb false, hagc.elem_eq hfitc false, hsat]
      simp only [Scratch.run, exec, scratch_eval_r1, scratch_eval_r2, scratch_eval_r3, heq, withSome,
        Thread.next, Thread.set, RegFile.get_set_self, Option.some.injEq] at hf
      subst hf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hres
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hres
      exact ⟨.refl t.width _, trivial⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩

/-- Non-vacuous value-level soundness of `SymRegs.step` for `fsetp` (scalar and packed, both `p` and `q`). -/
theorem step_fsetp_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {c : Cmp} {u ftz : Bool} {t : FTy} {p : Reg .pred} {q : Option (Reg .pred)}
    {a b : Operand (.bits t.width)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.fsetp c u ftz t p q a b) th sh = .next th' sh') :
    (r.step L (.fsetp c u ftz t p q a b) site).DescribesVal envV M₀ th'.regs := by
  have ha := hr.opnd hbase a
  have hb := hr.opnd hbase b
  simp only [exec] at h
  obtain ⟨lo, hlo, h⟩ := withSome_next h
  have hlane (hi : Bool) (rv : Bool) (hhi : FP.setp c u t hi (th.eval a) (th.eval b) = some rv)
      (hlo' : FP.setp c u t false (th.eval a) (th.eval b) = some lo)
      (hpack : hi = true → t.packed = true) :
      ReadsVal envV M₀ .pred (SymTerm.mk2 (.fsetp c u t hi) (r.opnd a) (r.opnd b)) rv := by
    intro v hv
    rw [evalVal_mk2_of_data envV M₀ rfl (fun _ _ => rfl) (by simp) (by simp) (by simp)] at hv
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨ua, hua, ub, hub, hf⟩ := hv
    obtain ⟨haga, hfita⟩ := ha.direct ua hua
    obtain ⟨hagb, hfitb⟩ := hb.direct ub hub
    have hrun : Fn2.evalVal envV M₀ (.fsetp c u t hi) ua ub =
        Scratch.run (.fsetp c u false t ⟨0⟩ (some ⟨9⟩) (Scratch.r 1) (Scratch.r 2))
          .pred (if hi then 9 else 0) [ua, ub] := by
      cases ua <;> cases ub <;> rfl
    rw [hrun] at hf
    have hloU : FP.setp c u t false ua ub = some lo := by
      rw [haga.setp_eq hfita hagb hfitb false]; exact hlo'
    have hhiU : FP.setp c u t hi ua ub = some rv := by
      rw [haga.setp_eq hfita hagb hfitb hi]; exact hhi
    cases hi with
    | false =>
      have : lo = rv := Option.some.inj (hlo'.symm.trans hhi)
      subst this
      cases hp : t.packed with
      | false =>
        simp only [Scratch.run, exec, scratch_eval_r1, scratch_eval_r2, hloU, hp, Bool.false_eq_true,
          ↓reduceIte, withSome, Thread.next, Thread.setOpt, Thread.set, RegFile.set,
          PtxSem.Semantics.upd, Option.some.injEq] at hf
        exact hf.symm
      | true =>
        simp only [Scratch.run, exec, scratch_eval_r1, scratch_eval_r2, hloU, hp, ↓reduceIte, withSome] at hf
        cases h1 : FP.setp c u t true ua ub with
        | none => simp [h1] at hf
        | some b1 =>
          simp only [h1, Thread.next, Thread.setOpt, Thread.set, RegFile.set,
            PtxSem.Semantics.upd, Option.some.injEq] at hf
          exact hf.symm
    | true =>
      have hp := hpack rfl
      simp only [Scratch.run, exec, scratch_eval_r1, scratch_eval_r2, hloU, hp, hhiU, ↓reduceIte, withSome,
        Thread.next, Thread.setOpt, Thread.set, RegFile.set,
        PtxSem.Semantics.upd, Option.some.injEq] at hf
      exact hf.symm
  have hrLo : ReadsVal envV M₀ .pred (SymTerm.mk2 (.fsetp c u t false) (r.opnd a) (r.opnd b)) lo :=
    hlane false lo hlo hlo (fun h => by cases h)
  split_ifs at h with hpacked
  · obtain ⟨hi, hhi, h⟩ := withSome_next h
    cases h
    have hrHi : ReadsVal envV M₀ .pred (SymTerm.mk2 (.fsetp c u t true) (r.opnd a) (r.opnd b)) hi :=
      hlane true hi hhi hlo (fun _ => hpacked)
    cases q with
    | none => simpa [SymRegs.step, Thread.setOpt, Thread.next, Thread.set, hpacked] using hr.set p hrLo
    | some q' => simpa [SymRegs.step, Thread.setOpt, Thread.next, Thread.set, hpacked] using (hr.set p hrLo).set q' hrHi
  · cases h
    have hrNotLo : ReadsVal envV M₀ .pred
        (SymTerm.mk1 .pnot (SymTerm.mk2 (.fsetp c u t false) (r.opnd a) (r.opnd b))) (!lo) := by
      intro v hv
      by_cases hunk : r.opnd a = .unknown ∨ r.opnd b = .unknown
      · rw [mk2_eq_unknown_of_data (by simp) (by simp) (by simp) hunk] at hv
        simp [SymTerm.mk1, SymTerm.evalVal] at hv
      · rw [not_or] at hunk
        have hmk := mk2_eq_app2_of_data (f := .fsetp c u t false) rfl (fun _ _ => rfl)
          (by simp) (by simp) (by simp) hunk.1 hunk.2
        rw [hmk] at hv
        change ((SymTerm.app2 (.fsetp c u t false) (r.opnd a) (r.opnd b)).evalVal envV M₀).bind
          (Fn1.evalVal M₀ .pnot) = some v at hv
        rw [← hmk, Option.bind_eq_some_iff] at hv
        obtain ⟨u0, hu0, hf⟩ := hv
        have := hrLo u0 hu0
        subst this
        cases lo <;> simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
          Option.map_some, Option.some.injEq, Bool.not_false, Bool.not_true] at hf ⊢ <;> exact hf.symm
    cases q with
    | none => simpa [SymRegs.step, Thread.setOpt, Thread.next, Thread.set, hpacked] using hr.set p hrLo
    | some q' => simpa [SymRegs.step, Thread.setOpt, Thread.next, Thread.set, hpacked] using (hr.set p hrLo).set q' hrNotLo

/-- Non-vacuous value-level soundness of `SymRegs.step` for `cvtPack`. -/
theorem step_cvtPack_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : FTy} {d : Reg B32} {a b : Operand B32}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.cvtPack t d a b) th sh = .next th' sh') :
    (r.step L (.cvtPack t d a b) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  cases hpack : t.packed with
  | false => simp [hpack] at h
  | true =>
    simp only [hpack, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨x, hx, h⟩ := withSome_next h
    obtain ⟨y, hy, h⟩ := withSome_next h
    obtain ⟨res, hres, h⟩ := withSome_next h
    cases h
    have hfit32 : res.IntFits .w32 := by
      simp only [FP.exactLanes, hpack, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, pure] at hres
      injection hres with hres; subst hres
      exact ⟨.w16, rfl, trivial, trivial⟩
    have ha := hr.opnd hbase a
    have hb := hr.opnd hbase b
    refine hr.set d ?_
    by_cases hunk : r.opnd a = .unknown ∨ r.opnd b = .unknown
    · rw [mk2_eq_unknown_of_data (by simp) (by simp) (by simp) hunk]
      exact ReadsVal.unknown envV M₀ B32 res
    · rw [not_or] at hunk
      have hmk := mk2_eq_app2_of_data (f := .cvtPack t) rfl (fun _ _ => rfl)
        (by simp) (by simp) (by simp) hunk.1 hunk.2
      change ReadsValBits envV M₀ .w32 _ _
      apply readsValBits_of_app1_eq
      · intro u hu
        rw [hmk] at hu
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ua, hua, ub, hub, hf⟩ := hu
        obtain ⟨haga, _⟩ := ha.direct ua hua
        obtain ⟨hagb, _⟩ := hb.direct ub hub
        have hrun : Fn2.evalVal envV M₀ (.cvtPack t) ua ub =
            Scratch.run (.cvtPack t ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) B32 0 [ua, ub] := by
          cases ua <;> cases ub <;> rfl
        rw [hrun] at hf
        have hxa : FP.ofVal .fp32 ua = some x := by rw [haga.ofVal_eq rfl]; exact hx
        have hyb : FP.ofVal .fp32 ub = some y := by rw [hagb.ofVal_eq rfl]; exact hy
        simp only [Scratch.run, exec, scratch_eval_r1, scratch_eval_r2, hpack, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hxa, hyb, hres, withSome, Thread.next, Thread.set,
          RegFile.get_set_self, Option.some.injEq] at hf
        subst hf
        exact ⟨.refl .w32 res, hfit32⟩
      · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩
      · intro h'; cases h'
      · intro h'; cases h'

/-- Non-vacuous value-level soundness of `SymRegs.step` for `cvtToF8x2`. -/
theorem step_cvtToF8x2_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {f : F8} {d : Reg (.bits .w16)} {a b : Operand B32}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.cvtToF8x2 f d a b) th sh = .next th' sh') :
    (r.step L (.cvtToF8x2 f d a b) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  obtain ⟨x, hx, h⟩ := withSome_next h
  obtain ⟨y, hy, h⟩ := withSome_next h
  cases h
  have ha := hr.opnd hbase a
  have hb := hr.opnd hbase b
  refine hr.set d (ReadsVal.of_w16 ?_)
  intro u hu
  rw [evalVal_mk2_of_data envV M₀ rfl (fun _ _ => rfl) (by simp) (by simp) (by simp)] at hu
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
  obtain ⟨ua, hua, ub, hub, hf⟩ := hu
  obtain ⟨haga, _⟩ := ha.direct ua hua
  obtain ⟨hagb, _⟩ := hb.direct ub hub
  have hrun : Fn2.evalVal envV M₀ (.cvtToF8x2 f) ua ub =
      Scratch.run (.cvtToF8x2 f ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits .w16) 0 [ua, ub] := by
    cases ua <;> cases ub <;> rfl
  rw [hrun] at hf
  have hxa : FP.ofVal .fp32 ua = some x := by rw [haga.ofVal_eq rfl]; exact hx
  have hyb : FP.ofVal .fp32 ub = some y := by rw [hagb.ofVal_eq rfl]; exact hy
  simp only [Scratch.run, exec, scratch_eval_r1, scratch_eval_r2, hxa, hyb, withSome,
    Thread.next, Thread.set, RegFile.get_set_self, Option.some.injEq] at hf
  subst hf
  exact ⟨.refl .w16 _, ⟨.w8, rfl, trivial, trivial⟩⟩

/-- Non-vacuous value-level soundness of `SymRegs.step` for `cvtFromF8x2`. -/
theorem step_cvtFromF8x2_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {f : F8} {d : Reg B32} {a : Operand (.bits .w16)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.cvtFromF8x2 f d a) th sh = .next th' sh') :
    (r.step L (.cvtFromF8x2 f d a) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  obtain ⟨res, hres, h⟩ := withSome_next h
  cases h
  have ha := hr.opnd hbase a
  refine hr.set d ?_
  by_cases hunk : r.opnd a = .unknown
  · rw [hunk]; simp only [SymTerm.mk1]; exact ReadsVal.unknown envV M₀ B32 res
  · have hmk := mk1_eq_app1_of_data (f := .cvtFromF8x2 f) rfl (fun _ => rfl)
      (by simp) (by simp) (by simp) hunk
    change ReadsValBits envV M₀ .w32 _ _
    apply readsValBits_of_app1_eq
    · intro u hu
      rw [hmk] at hu
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ua, hua, hf⟩ := hu
      obtain ⟨haga, hfita⟩ := ha.direct ua hua
      have hrun : Fn1.evalVal M₀ (.cvtFromF8x2 f) ua =
          Scratch.run (.cvtFromF8x2 f ⟨0⟩ (Scratch.r 1)) B32 0 [ua] := by
        cases ua <;> rfl
      rw [hrun] at hf
      have hF : f.fmt.regWidth? = some .w8 := by cases f <;> rfl
      have heq : FP.exactLanes .f16x2 (fun hi => (ua.half .w8 hi).bind (FP.ofVal f.fmt)) = some res := by
        rw [← hres]; congr 1; funext hi
        have hm := haga.half_agree (w := .w16) (h := .w8) rfl hfita hi
        cases h1 : ua.half .w8 hi <;> cases h2 : (th.eval a).half .w8 hi <;> simp_all
        exact hm.1.ofVal_eq hF
      simp only [Scratch.run, exec, scratch_eval_r1, heq, withSome,
        Thread.next, Thread.set, RegFile.get_set_self, Option.some.injEq] at hf
      subst hf
      exact ⟨.refl .w32 res, Val.IntFits.exactLanes hres⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
        by simp [SymTerm.mk1, SymTerm.truncOfZext], by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
    · intro h'; cases h'
    · intro h'; cases h'

/-- Non-vacuous value-level soundness of `SymRegs.step` for `mov` (all register classes & `Val`s). -/
theorem step_mov_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {τ : Ty} {d : Reg τ} {s : Operand τ}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.mov τ d s) th sh = .next th' sh') :
    (r.step L (.mov τ d s) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h; cases h
  exact hr.set d (hr.opnd hbase s)

/-- Non-vacuous value-level soundness of `SymRegs.step` for `unpack` (both `lo` and `hi`, including
pairs, partial packs, and lane-pushed packed floats!). -/
theorem step_unpack_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {p : PackTy} {lo hi : Option (Reg (.bits p.part))} {s : Operand (.bits p.whole)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.unpack p lo hi s) th sh = .next th' sh') :
    (r.step L (.unpack p lo hi s) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  obtain ⟨l, hl, h⟩ := withSome_next h
  obtain ⟨u, hu, h⟩ := withSome_next h
  cases h
  have hs := hr.opnd hbase s
  have hrl := hs.lo hl
  have hru := hs.hi hu
  cases lo <;> cases hi <;> simp only [SymRegs.step, Thread.setOpt, Thread.set, Thread.next]
  · exact hr
  · exact hr.set _ hru
  · exact hr.set _ hrl
  · exact (hr.set _ hrl).set _ hru

/-- Non-vacuous value-level soundness of `SymRegs.step` for float-involving `cvt`
(`flt → flt`, `int → flt`, `flt → int`, with source register at least as wide as source type,
matching PTX ISA well-formedness). -/
theorem step_cvt_float_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {irnd : Option IRnd} {m : FMods} {dt st : CTy} {dw sw : Width}
    {d : Reg (.bits dw)} {a : Operand (.bits sw)}
    (hflt : (dt matches .flt _) ∨ (st matches .flt _))
    (hsw : st.width.bits ≤ sw.bits)
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.cvt irnd m dt st dw sw d a) th sh = .next th' sh') :
    (r.step L (.cvt irnd m dt st dw sw d a) site).DescribesVal envV M₀ th'.regs := by
  have hstep : r.step L (.cvt irnd m dt st dw sw d a) site =
      r.set (.bits dw) d.idx (SymTerm.mk1 (.cvtData irnd m.recorded dt st dw sw) (r.opnd a)) := by
    cases dt <;> cases st <;> simp_all [SymRegs.step]
  rw [hstep]
  have hnt : Fn1.cvtData irnd m.recorded dt st dw sw ≠ trunc16Fn := by
    intro heq; injection heq; cases dt <;> cases st <;> simp_all
  have ha := hr.opnd hbase a
  have hsat : m.recorded.sat = m.sat := FMods.recorded_sat m
  simp only [exec] at h
  obtain ⟨v, hv, h⟩ := withSome_next h
  have finish (res : Val 𝕜) (hres : th' = (th.set d res).next) (hfit : res.IntFits dw)
      (hsim : ∀ ua, Val.Agree sw ua (th.eval a) → ua.IntFits sw →
        Scratch.run (.cvt irnd m.recorded dt st dw sw ⟨0⟩ (Scratch.r 1)) (.bits dw) 0 [ua] = some res ∨
        Scratch.run (.cvt irnd m.recorded dt st dw sw ⟨0⟩ (Scratch.r 1)) (.bits dw) 0 [ua] = none) :
      (r.set (.bits dw) d.idx (SymTerm.mk1 (.cvtData irnd m.recorded dt st dw sw) (r.opnd a))).DescribesVal
        envV M₀ th'.regs := by
    rw [hres]
    refine hr.set d ?_
    by_cases hunk : r.opnd a = .unknown
    · rw [hunk]; simp only [SymTerm.mk1]; exact ReadsVal.unknown envV M₀ (.bits dw) res
    · have hmk := mk1_eq_app1_of_data (f := .cvtData irnd m.recorded dt st dw sw) rfl (fun _ => rfl)
        (by simp) (by simp) hnt hunk
      have hntZext : SymTerm.truncOfZext trunc16Fn (.cvtData irnd m.recorded dt st dw sw) = false := by
        unfold SymTerm.truncOfZext
        have : (Fn1.cvtData irnd m.recorded dt st dw sw ==
            .cvtData none {} (.int false .w32) (.int false .w16) .w32 .w16) = false := by
          apply beq_false_of_ne; intro heq; injection heq; cases dt <;> cases st <;> simp_all
        simp [this]
      apply readsValBits_of_app1_eq
      · intro u hu
        rw [hmk] at hu
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ua, hua, hf⟩ := hu
        obtain ⟨haga, hfita⟩ := ha.direct ua hua
        have hrun : Fn1.evalVal M₀ (.cvtData irnd m.recorded dt st dw sw) ua =
            Scratch.run (.cvt irnd m.recorded dt st dw sw ⟨0⟩ (Scratch.r 1)) (.bits dw) 0 [ua] := by
          cases ua <;> rfl
        rw [hrun] at hf
        rcases hsim ua haga hfita with hs | hs
        · rw [hs, Option.some.injEq] at hf; subst hf; exact ⟨.refl dw res, hfit⟩
        · rw [hs] at hf; cases hf
      · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
          by simp [SymTerm.mk1, SymTerm.truncOfZext], by simp [SymTerm.mk1, hntZext]⟩
      · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
          by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
      · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
          by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
  cases dt with
  | flt t =>
    cases st with
    | int s w =>
      cases hp : t.packed with
      | true => simp [hp] at h
      | false =>
        simp only [hp] at h
        obtain ⟨z, hz, h⟩ := withSome_next h
        obtain ⟨res, hwid, h⟩ := withSome_next h
        cases h
        have hfit : res.IntFits dw := Val.IntFits.of_widen_num hwid
        refine finish res rfl hfit fun ua haga hfita => ?_
        have hch := haga.chop_agree_of_le (st := w) hsw hfita
        rw [hv] at hch
        cases hchu : Val.chop sw w ua with
        | none => right; simp [Scratch.run, exec, scratch_eval_r1, hchu, withSome, CTy.width]
        | some vu =>
          rw [hchu] at hch
          have hbu : vu.bits? w = some z := by rw [hch.1.bits_eq]; exact hz
          left
          simp only [Scratch.run, exec, scratch_eval_r1, CTy.width, hchu, withSome, hp,
            Bool.false_eq_true, ↓reduceIte, hbu, hsat, hwid, Thread.next, Thread.set, RegFile.get_set_self]
    | flt u =>
      cases hp : t.packed with
      | true => simp [hp] at h
      | false =>
        simp only [hp] at h
        obtain ⟨x, hx, h⟩ := withSome_next h
        obtain ⟨res, hwid, h⟩ := withSome_next h
        cases h
        have hfit : res.IntFits dw := Val.IntFits.of_widen_num hwid
        refine finish res rfl hfit fun ua haga hfita => ?_
        have hch := haga.chop_agree_of_le (st := u.width) hsw hfita
        rw [hv] at hch
        cases hchu : Val.chop sw u.width ua with
        | none => right; simp [Scratch.run, exec, scratch_eval_r1, hchu, withSome, CTy.width]
        | some vu =>
          rw [hchu] at hch
          have hsc : FP.scalar u vu = some x := by rw [hch.1.scalar_eq]; exact hx
          left
          simp only [Scratch.run, exec, scratch_eval_r1, CTy.width, hchu, withSome, hp,
            Bool.false_eq_true, ↓reduceIte, hsc, hsat, hwid, Thread.next, Thread.set, RegFile.get_set_self]
  | int s w =>
    cases st with
    | int _ _ => simp at hflt
    | flt t =>
      obtain ⟨rnd, hrnd, h⟩ := withSome_next h
      obtain ⟨x, hx, h⟩ := withSome_next h
      obtain ⟨res, hwid, h⟩ := withSome_next h
      cases h
      have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
      have hfit : res.IntFits dw :=
        Val.IntFits.of_widen (v := .int (FP.toInt rnd s w x % 2 ^ w.bits))
          ⟨Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩ hwid
      refine finish res rfl hfit fun ua haga hfita => ?_
      have hch := haga.chop_agree_of_le (st := t.width) hsw hfita
      rw [hv] at hch
      cases hchu : Val.chop sw t.width ua with
      | none => right; simp [Scratch.run, exec, scratch_eval_r1, hchu, withSome, CTy.width]
      | some vu =>
        rw [hchu] at hch
        have hsc : FP.scalar t vu = some x := by rw [hch.1.scalar_eq]; exact hx
        left
        simp only [Scratch.run, exec, scratch_eval_r1, CTy.width, hchu, withSome, hrnd, hsc,
          hwid, Thread.next, Thread.set, RegFile.get_set_self]

private theorem evalVal_app3_selp (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (c a b : SymTerm) :
    (SymTerm.app3 .selp c a b).evalVal envV M₀ =
      (c.evalVal envV M₀).bind fun cv => if cv = .int 1 then a.evalVal envV M₀ else b.evalVal envV M₀ :=
  rfl

/-- Value-level soundness of a choice (`SymTerm.mk3 .selp c a b`) over arbitrary `Val 𝕜`. -/
theorem readsVal_selp {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {τ : Ty}
    {c a b : SymTerm} {p : Bool} {u v : τ.Holds 𝕜}
    (hc : ReadsVal envV M₀ .pred c p)
    (ha : p = true → ReadsVal envV M₀ τ a u)
    (hb : p = false → ReadsVal envV M₀ τ b v)
    (hfast : ∀ d, (SymTerm.fastDivOf? c a b <|> SymTerm.fastRemOf? c a b) = some d →
      ReadsVal envV M₀ τ d (if p then u else v)) :
    ReadsVal envV M₀ τ (SymTerm.mk3 .selp c a b) (if p then u else v) := by
  have happ : ReadsVal envV M₀ τ (.app3 .selp c a b) (if p then u else v) := by
    cases τ with
    | pred =>
      intro w hw
      rw [evalVal_app3_selp] at hw
      obtain ⟨cv, hcv, hw⟩ := Option.bind_eq_some_iff.1 hw
      have hce := hc cv hcv
      subst hce
      cases p with
      | true => simp only [↓reduceIte] at hw ⊢; exact ha rfl w hw
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Val.int.injEq, zero_ne_one] at hw ⊢; exact hb rfl w hw
    | bits w =>
      apply readsValBits_of_app1_eq
      · intro x hx
        rw [evalVal_app3_selp] at hx
        obtain ⟨cv, hcv, hx⟩ := Option.bind_eq_some_iff.1 hx
        have hce := hc cv hcv
        subst hce
        cases p with
        | true => simp only [↓reduceIte] at hx ⊢; exact (ha rfl).direct x hx
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Val.int.injEq, zero_ne_one] at hx ⊢; exact (hb rfl).direct x hx
      · intro _; exact ⟨rfl, rfl, rfl⟩
      · intro _; exact ⟨rfl, rfl⟩
      · intro _; exact ⟨rfl, rfl⟩
  cases hce : c with
  | const x =>
    have hx := hc (.int x) (by simp [hce, SymTerm.evalVal])
    injection hx with hx
    simp only [SymTerm.mk3]
    by_cases h1 : x = 1
    · simp only [h1, ↓reduceIte]
      cases p
      · simp [h1] at hx
      · simpa using ha rfl
    · simp only [h1, ↓reduceIte]
      cases p
      · simpa using hb rfl
      · simp at hx; exact absurd hx h1
  | _ =>
    simp only [SymTerm.mk3]
    split
    · next d hd => exact hfast d (by simpa [hce] using hd)
    · by_cases hab : a = b
      · simp only [hab, ↓reduceIte]; cases p <;> simp_all
      · simp only [hab, ↓reduceIte]; simpa [hce] using happ

/-- Value-level soundness of `SymRegs.step` for `selp` (polymorphic across all `Val 𝕜`). -/
theorem step_selp_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {d : Reg (.bits t.width)} {a b : Operand (.bits t.width)} {c : Operand .pred}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hfast : ∀ x, (SymTerm.fastDivOf? (r.opnd c) (r.opnd a) (r.opnd b) <|>
        SymTerm.fastRemOf? (r.opnd c) (r.opnd a) (r.opnd b)) = some x →
      ReadsVal envV M₀ (.bits t.width) x (if th.eval c then th.eval a else th.eval b))
    (h : exec L tid (.selp t d a b c) th sh = .next th' sh') :
    (r.step L (.selp t d a b c) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h; cases h
  exact hr.set d (readsVal_selp (hr.opnd hbase c) (fun _ => hr.opnd hbase a) (fun _ => hr.opnd hbase b) hfast)

/-- Value-level soundness of merging two symbolic register files across a branch condition `c`. -/
theorem SymRegs.DescribesVal.merge {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c : SymTerm} {p : Bool}
    {a b : SymRegs} {rf : RegFile 𝕜}
    (hc : ReadsVal envV M₀ .pred c p)
    (ha : p = true → a.DescribesVal envV M₀ rf)
    (hb : p = false → b.DescribesVal envV M₀ rf)
    (hfast : ∀ τ k d,
      (SymTerm.fastDivOf? c (a.get τ k) (b.get τ k) <|> SymTerm.fastRemOf? c (a.get τ k) (b.get τ k)) = some d →
      ReadsVal envV M₀ τ d (rf.get ⟨k⟩)) :
    (SymRegs.merge c a b).DescribesVal envV M₀ rf := by
  intro τ k
  simp only [SymRegs.merge, SymRegs.get]
  rw [getD_insertAll]
  split
  · exact cast (by cases p <;> rfl) (readsVal_selp (u := rf.get ⟨k⟩) (v := rf.get ⟨k⟩) hc
      (fun h => ha h τ k) (fun h => hb h τ k) (fun d hd => by simpa using hfast τ k d hd))
  · rename_i hk
    simp only [Std.HashMap.getD_empty]
    simp only [Std.HashMap.map_fst_toList_eq_keys, List.mem_append, Std.HashMap.mem_keys, not_or] at hk
    cases p with
    | false => simpa only [SymRegs.get, Std.HashMap.getD_eq_fallback hk.2] using hb rfl τ k
    | true => simpa only [SymRegs.get, Std.HashMap.getD_eq_fallback hk.1] using ha rfl τ k

private theorem evalVal_mk1_pnot (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : SymTerm) :
    (SymTerm.mk1 .pnot x).evalVal envV M₀ = (SymTerm.app1 .pnot x).evalVal envV M₀ := by
  cases x with
  | const z => simp [SymTerm.mk1, SymTerm.evalVal, Fn1.evalVal, Fn1.isData, Fn1.eval]
  | unknown => simp [SymTerm.mk1, SymTerm.evalVal]
  | var _ => rfl
  | app1 f _ => cases f <;> simp [SymTerm.mk1, SymTerm.laneHalf, SymTerm.truncOfZext]
  | app2 f _ _ =>
    cases f with
    | ibin op _ => cases op <;> simp [SymTerm.mk1, SymTerm.halfOfOr]
    | _ => simp [SymTerm.mk1, SymTerm.halfOfPack, SymTerm.laneHalf]
  | app3 f _ _ _ => cases f <;> simp [SymTerm.mk1, SymTerm.laneHalf]

/-- A guard's symbolic term reads as whether the guard holds on `rf`. -/
theorem readsVal_guard {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {r : SymRegs} {rf : RegFile 𝕜}
    (hr : r.DescribesVal envV M₀ rf) (g : Guard) :
    ReadsVal envV M₀ .pred (r.guard g) (g.holds rf) := by
  have hp : ReadsVal envV M₀ .pred (r.get .pred g.pred.idx) (rf.get g.pred) := hr .pred g.pred.idx
  have hb : g.holds rf = (rf.get g.pred != g.neg) := rfl
  rw [hb]
  simp only [SymRegs.guard]
  cases hneg : g.neg with
  | false =>
    cases hval : rf.get g.pred <;> simpa [hval] using hp
  | true =>
    simp only [↓reduceIte]
    intro v hv
    rw [evalVal_mk1_pnot] at hv
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨u0, hu0, hf⟩ := hv
    have h0 := hp u0 hu0
    subst h0
    cases hval : rf.get g.pred <;>
      simp only [hval, Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
        Option.map_some, Option.some.injEq, bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true,
        Bool.false_eq_true] at hf ⊢ <;>
      exact hf.symm

/-- Non-vacuous value-level soundness of a weak global load reading initial memory `M₀`
(`Fn1.initCell`): when the global memory at address `q` still equals `M₀` and the address term
evaluates to `q`, the loaded register holds the value from `M₀`. -/
theorem step_ld_global_weak_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {d : Reg (.bits w)} {a : Address (.bits .w64)}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .global a = some p →
      ∀ u, (r.addr a).evalVal envV M₀ = some u → u = .int p)
    (hunmod : ∀ p : Nat, th.addrIn? .global a = some p →
      sh.global.load p t.width = M₀.load p t.width)
    (hmemRead : envV (.memRead site 0) = none)
    (hfitM0 : ∀ p v, M₀.load p t.width = some v → v.IntFits t.width)
    (h : exec L tid (.ld .global t w d a) th sh = .next th' sh') :
    (r.step L (.ld .global t w d a) site (strong := false)).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  cases ha : th.addrIn? .global a with
  | none => simp [ha] at h
  | some p =>
    simp only [ha, Launch.placeOf, withSome, Launch.spaceAt, Launch.read, reduceCtorEq,
      false_and, ↓reduceIte] at h
    by_cases hmod : p % t.width.bytes = 0
    · simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte] at h
      cases hld : sh.global.load p t.width with
      | none => simp [hld] at h
      | some v =>
        simp only [hld] at h
        obtain ⟨vw, hvw, h⟩ := withSome_next h
        cases h
        refine hr.set d ?_
        have hM0 : M₀.load p t.width = some v := (hunmod p ha).symm.trans hld
        have hvfit : v.IntFits t.width := hfitM0 p v hM0
        simp only [SymRegs.globalLoadValue, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hcond
          -- weak uniform/non-run-dependent load: `widen (mk1 (initCell t.width) (r.addr a))`
          have hcellDirect : ReadsValDirect envV M₀ (.bits t.width) (SymTerm.mk1 (.initCell t.width) (r.addr a)) v := by
            intro u hu
            have hmk : (SymTerm.mk1 (.initCell t.width) (r.addr a)).evalVal envV M₀ =
                (SymTerm.app1 (.initCell t.width) (r.addr a)).evalVal envV M₀ := by
              cases r.addr a with
              | unknown => simp [SymTerm.mk1, SymTerm.evalVal]
              | const _ => simp [SymTerm.mk1, Fn1.eval, Fn1.isData, Fn1.uninterpreted]
              | var _ => rfl
              | app1 g _ => cases g <;> simp [SymTerm.mk1, SymTerm.laneHalf, SymTerm.truncOfZext]
              | app2 g _ _ =>
                cases g with
                | ibin op _ => cases op <;> simp [SymTerm.mk1, SymTerm.halfOfOr]
                | _ => simp [SymTerm.mk1, SymTerm.halfOfPack, SymTerm.laneHalf]
              | app3 g _ _ _ => cases g <;> simp [SymTerm.mk1, SymTerm.laneHalf]
            rw [hmk] at hu
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
            obtain ⟨ua, hua, hf⟩ := hu
            have := haddr p ha ua hua
            subst this
            simp only [Fn1.evalVal, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hM0, Option.some.injEq] at hf
            subst hf
            exact ⟨.refl t.width v, hvfit⟩
          by_cases hweq : w = t.width
          · subst hweq
            simp only [↓reduceIte]
            have hvw' : vw = v := by simp [ITy.widen] at hvw; exact hvw.symm
            subst hvw'
            by_cases hunk : r.addr a = .unknown
            · rw [hunk]; simp only [SymTerm.mk1]; exact ReadsVal.unknown envV M₀ (.bits t.width) vw
            · have hmk := mk1_eq_app1_of_data (f := .initCell t.width) rfl (fun _ => rfl)
                (by simp) (by simp) (by simp) hunk
              apply readsValBits_of_app1_eq hcellDirect
              · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
                  by simp [SymTerm.mk1, SymTerm.truncOfZext], by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
              · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
                  by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
              · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
                  by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
          · -- widened load (`w ≠ t.width`)
            simp only [hweq, ↓reduceIte]
            have hcell_ne_unk : SymTerm.mk1 (.initCell t.width) (r.addr a) = .unknown ∨
                SymTerm.mk1 (.initCell t.width) (r.addr a) = .app1 (.initCell t.width) (r.addr a) := by
              by_cases hunk : r.addr a = .unknown
              · exact Or.inl (by simp [hunk, SymTerm.mk1])
              · exact Or.inr (mk1_eq_app1_of_data (f := .initCell t.width) rfl (fun _ => rfl)
                  (by simp) (by simp) (by simp) hunk)
            rcases hcell_ne_unk with hc | hc
            · rw [hc]; simp only [SymTerm.mk1]; exact ReadsVal.unknown envV M₀ (.bits w) vw
            · have hmk : SymTerm.mk1 (.cvt (t.basic = .s) t.width false w w)
                  (SymTerm.mk1 (.initCell t.width) (r.addr a)) =
                  .app1 (.cvt (t.basic = .s) t.width false w w)
                    (.app1 (.initCell t.width) (r.addr a)) := by
                rw [hc]; simp [SymTerm.mk1, SymTerm.truncOfZext]
              apply readsValBits_of_app1_eq
              · intro u hu
                rw [hmk] at hu
                simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
                obtain ⟨ux, ⟨ua, hua, hcell⟩, hf⟩ := hu
                have := haddr p ha ua hua
                subst this
                simp only [Fn1.evalVal, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hM0, Option.some.injEq] at hcell
                subst hcell
                cases v with
                | int z =>
                  simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
                    Option.map_some, Option.some.injEq] at hf
                  subst hf
                  simp only [ITy.widen, hweq, ↓reduceIte] at hvw
                  split_ifs at hvw with hlt
                  injection hvw with hvw; subst hvw
                  have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
                  have hzmod : z % 2 ^ t.width.bits = z := Int.emod_eq_of_lt hvfit.1 hvfit.2
                  have hread : t.read z = if decide (t.basic = .s) = true then toSigned t.width z else z := by
                    simp [ITy.read]
                  simp only [false_and, ↓reduceIte, hzmod, Int.emod_emod, ← hread]
                  exact ⟨.refl w _, Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
                | num _ _ | pair _ _ =>
                  simp [Fn1.evalVal, Fn1.instr] at hf
              · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
                  by simp [SymTerm.mk1, SymTerm.truncOfZext], by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
              · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
                  by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
              · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
                  by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
        · -- non-uniform weak load: `.var (.memRead site 0)` where `envV (.memRead site 0) = none`
          apply readsValBits_of_app1_eq
          · intro u hu; simp [SymTerm.evalVal, hmemRead] at hu
          · intro _; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩
          · intro _; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩
          · intro _; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩
    · simp [hmod] at h

/-- Dropping probe ghost registers to `.unknown` preserves `DescribesVal`. -/
theorem SymRegs.DescribesVal.dropProbes {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {rf : RegFile 𝕜} {r₀ : SymRegs}
    (xs : List (Ty × Nat)) {acc : SymRegs} (hacc : acc.DescribesVal envV M₀ rf) :
    (xs.foldl (fun a (τ, k) => if r₀.map.contains (tyCode τ, k) then a.set τ k .unknown else a) acc).DescribesVal envV M₀ rf := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons p xs ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · intro τ k
      rw [SymRegs.get_set]
      split
      · exact ReadsVal.unknown envV M₀ τ _
      · exact hacc τ k
    · exact hacc

theorem stepProbes_sound_val_of {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜} {i : Instr}
    (hnp : ¬ (i matches .mbarTryWaitParity ..))
    (hstep : exec L tid i th sh = .next th' sh' → (r.step L i site).DescribesVal envV M₀ th'.regs)
    (h : exec L tid i th sh = .next th' sh') :
    (r.stepProbes L i site).DescribesVal envV M₀ th'.regs := by
  unfold SymRegs.stepProbes
  split_ifs with hm
  · exact False.elim (hnp hm)
  · exact SymRegs.DescribesVal.dropProbes (SymRegs.probeGhosts i) (hstep h)

/-- A guarded instruction's step is value-sound whenever its unguarded instruction is value-sound. -/
theorem stepGuarded_sound_val_of {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {gi : GInstr} {gt : SymTerm}
    (hnp : ¬ (gi.instr matches .mbarTryWaitParity ..))
    (hgt : ReadsVal envV M₀ .pred gt (gi.guard.all (·.holds th.regs)))
    (hr : r.DescribesVal envV M₀ th.regs)
    (hstep : ∀ th'', exec L tid gi.instr th sh = .next th'' sh' →
      (r.step L gi.instr site).DescribesVal envV M₀ th''.regs)
    (hfast : ∀ τ k d,
      (SymTerm.fastDivOf? gt ((r.stepProbes L gi.instr site).get τ k) (r.get τ k) <|>
       SymTerm.fastRemOf? gt ((r.stepProbes L gi.instr site).get τ k) (r.get τ k)) = some d →
      ReadsVal envV M₀ τ d (th'.regs.get ⟨k⟩))
    (h : execG L tid gi th sh = .next th' sh') :
    (r.stepGuarded L gt gi.instr site).DescribesVal envV M₀ th'.regs := by
  intro τ k
  simp only [SymRegs.stepGuarded]
  set r' := r.stepProbes L gi.instr site
  set ghosts := (SymRegs.probeGhosts gi.instr).filter fun (τ, k) => r'.map.contains (tyCode τ, k) || r.map.contains (tyCode τ, k)
  rw [SymRegs.get_setAll (gi.instr.dsts ++ ghosts) (fun τ k => SymTerm.mk3 .selp gt (r'.get τ k) (r.get τ k))]
  rcases SymRegs.execG_next h with ⟨hp, th'', he, hregs⟩ | ⟨hp, hregs⟩
  · split
    · have hnew := stepProbes_sound_val_of hnp (hstep th'') he τ k
      have hsel := readsVal_selp (u := th''.regs.get ⟨k⟩) (v := th.regs.get ⟨k⟩) hgt
        (fun _ => hnew) (fun h' => by simp [hp] at h')
        (fun d hd => by simpa [hp, hregs] using hfast τ k d hd)
      simpa [hp, hregs] using hsel
    · rename_i hk
      have hk_dst : (τ, k) ∉ gi.instr.dsts := fun hm => hk (List.mem_append_left ghosts hm)
      rw [hregs, exec_frame he ⟨k⟩ hk_dst]
      exact hr τ k
  · split
    · have hsel := readsVal_selp (u := th.regs.get ⟨k⟩) (v := th.regs.get ⟨k⟩) hgt
        (fun h' => by simp [hp] at h') (fun _ => hr τ k)
        (fun d hd => by simpa [hp, hregs] using hfast τ k d hd)
      simpa [hp, hregs] using hsel
    · rw [hregs]; exact hr τ k

/-- Multi-step straight-line sequence soundness: if each guarded instruction in `gs` steps
value-soundly, then symbolically stepping through the entire list preserves `DescribesVal`. -/
theorem execSeq_sound_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (step1 : ∀ (site : Nat) (gi : GInstr) (r : SymRegs) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜),
      r.DescribesVal envV M₀ th.regs →
      execG L tid gi th sh = .next th' sh' →
      (r.stepGuarded L (gi.guard.map r.guard |>.getD (.const 1)) gi.instr site).DescribesVal envV M₀ th'.regs) :
    ∀ (gs : List (Nat × GInstr)) (r : SymRegs) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜),
      r.DescribesVal envV M₀ th.regs →
      (gs.foldlM (fun (p : Thread 𝕜 × CTAShared 𝕜) (_, gi) =>
        match execG L tid gi p.1 p.2 with
        | .next th₁ sh₁ => some (th₁, sh₁)
        | _ => none) (th, sh) = some (th', sh')) →
      (gs.foldl (fun r (site, gi) =>
        r.stepGuarded L (gi.guard.map r.guard |>.getD (.const 1)) gi.instr site) r).DescribesVal envV M₀ th'.regs
  | [], _, _, _, _, _, hr, h => by
    simp only [List.foldlM_nil] at h
    cases h; exact hr
  | (site, gi) :: rest, r, th, th', sh, sh', hr, h => by
    simp only [List.foldlM_cons, List.foldl_cons, Option.bind_eq_bind] at h ⊢
    cases hg : execG L tid gi th sh with
    | next th₁ sh₁ =>
      simp only [hg, Option.bind_some] at h
      exact execSeq_sound_val step1 rest _ th₁ th' sh₁ sh' (step1 site gi r th th₁ sh sh₁ hr hg) h
    | block => simp [hg] at h
    | wrong _ => simp [hg] at h

end PtxSem.Symbolic



