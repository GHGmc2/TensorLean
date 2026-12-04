import PtxSem.Symbolic.SymRegs
import PtxSem.Symbolic.MetaTheory.TermEval

/-! The symbolic step is sound: where a register's term has a value, that value is what the
register holds (a predicate as 1 or 0, any other register by its bits, in range), and an
instruction that steps keeps it so (`SymRegs.step_sound`). The variables stand for what the launch
gives the thread (`ThreadEnv`), and a load from global memory's for what the load reads
(`GlobalLoadsRead`), a load from shared memory at an address the same in every thread for what the
load reads (`SharedLoadsRead`). -/

set_option linter.unusedSectionVars false

namespace PtxSem.Semantics

namespace RegFile
variable {𝕜 : Type}

theorem get_set_self (rf : RegFile 𝕜) {τ : Ty} (r : Reg τ) (v : τ.Holds 𝕜) : (rf.set r v).get r = v := by
  rcases τ with _ | w
  · simp [get, set, upd]
  · cases w <;> simp [get, set, upd]

theorem get_set_ne (rf : RegFile 𝕜) {τ τ' : Ty} (r : Reg τ) (v : τ.Holds 𝕜) (r' : Reg τ')
    (h : (τ', r'.idx) ≠ (τ, r.idx)) : (rf.set r v).get r' = rf.get r' := by
  rcases τ with _ | w <;> rcases τ' with _ | w'
  · simp [get, set, upd]
    intro he; exact absurd (by simp [he]) h
  · cases w' <;> simp [get, set]
  · cases w <;> simp [get, set]
  · cases w <;> cases w' <;> simp [get, set, upd] <;> (intro he; exact absurd (by simp [he]) h)

end RegFile

section Frame
variable {𝕜 : Type}

theorem withSome_next {α : Type} {x : Option α} {why : String} {k : α → Outcome 𝕜} {th' : Thread 𝕜}
    {sh' : CTAShared 𝕜} (h : withSome x why k = .next th' sh') : ∃ v, x = some v ∧ k v = .next th' sh' := by
  unfold withSome at h
  split at h
  · exact ⟨_, rfl, h⟩
  · cases h

theorem Thread.foldl_set_get {w : Width} (ds : List (Reg (.bits w))) (vs : List (Val 𝕜)) (th : Thread 𝕜)
    {τ : Ty} (r : Reg τ) (hr : (τ, r.idx) ∉ ds.map fun d => (Ty.bits w, d.idx)) :
    ((ds.zip vs).foldl (fun th x => th.set x.1 x.2) th).regs.get r = th.regs.get r := by
  induction ds generalizing th vs with
  | nil => simp
  | cons d ds ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      simp only [List.map_cons, List.mem_cons, not_or] at hr
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [ih _ _ hr.2]
      exact RegFile.get_set_ne _ _ _ _ hr.1

theorem Thread.setOpt_get {τ τ' : Ty} (th : Thread 𝕜) (o : Option (Reg τ)) (v : τ.Holds 𝕜) (r : Reg τ')
    (hr : (τ', r.idx) ∉ o.toList.map fun d => (τ, d.idx)) : (th.setOpt o v).regs.get r = th.regs.get r := by
  cases o with
  | none => rfl
  | some d => exact RegFile.get_set_ne _ _ _ _ (by simpa using hr)

end Frame

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
theorem withInt_next {w : Width} {th th' : Thread 𝕜} {a : Operand (.bits w)} {k : ℤ → Outcome 𝕜}
    {sh' : CTAShared 𝕜} (h : withInt th a k = .next th' sh') :
    ∃ z, (th.eval a).bits? w = some z ∧ k z = .next th' sh' := by
  unfold withInt at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
theorem withIntOr_next {w : Width} {th th' : Thread 𝕜} {a : Operand (.bits w)} {fb : Outcome 𝕜}
    {k : ℤ → Outcome 𝕜} {sh' : CTAShared 𝕜} (h : withIntOr th a fb k = .next th' sh') :
    (∃ z, (th.eval a).bits? w = some z ∧ k z = .next th' sh') ∨ ((th.eval a).bits? w = none ∧ fb = .next th' sh') := by
  unfold withIntOr at h
  split at h
  · exact .inl ⟨_, ‹_›, h⟩
  · exact .inr ⟨‹_›, h⟩

set_option maxHeartbeats 800000 in
/-- An instruction writes only its destination registers. -/
theorem exec_frame {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid i th sh = .next th' sh') {τ : Ty} (r : Reg τ) (hr : (τ, r.idx) ∉ i.dsts) :
    th'.regs.get r = th.regs.get r := by
  cases i
  all_goals simp only [exec, withInt, withIntOr, withAddr, withSome, withCell] at h
  all_goals (repeat' split at h) <;> (try (cases h; done))
  all_goals (injection h with h1 h2; subst h1)
  all_goals (try simp only [Instr.dsts, List.mem_cons, not_or, Prod.mk.injEq] at hr)
  all_goals (try (simp [Thread.next, Thread.set, Thread.setInt, Thread.setOpt]; done))
  all_goals (try (simp [Thread.next, Thread.set, Thread.setInt, Thread.setOpt, RegFile.get_set_ne, hr]; done))
  all_goals simp only [Thread.next]
  all_goals try (exact Thread.foldl_set_get _ _ _ _ hr)
  all_goals try (rw [Thread.setOpt_get _ _ _ _ hr.2]; exact RegFile.get_set_ne _ _ _ _ (by simpa using hr.1))
  simp only [List.map_append, List.mem_append, not_or] at hr
  rw [Thread.setOpt_get _ _ _ _ hr.2, Thread.setOpt_get _ _ _ _ hr.1]

/-! What a term says of a register -/

theorem or_halves_eq {h xl xh yl yh : ℕ} (hxl : xl < 2 ^ h) (hyl : yl < 2 ^ h) :
    (2 ^ h * xh + xl) ||| (2 ^ h * yh + yl) = 2 ^ h * (xh ||| yh) + (xl ||| yl) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ hxl, Nat.testBit_two_pow_mul_add _ hyl,
    Nat.testBit_two_pow_mul_add _ (Nat.or_lt_two_pow hxl hyl)]
  split <;> simp

/-- A `w`-bit value in range: an integer its representative in `[0, 2 ^ w)`, a float's code `w`
bits, a pair's halves in range at half the width. -/
def Val.Fits : Width → Val 𝕜 → Prop
  | w, .int z => 0 ≤ z ∧ z < 2 ^ w.bits
  | w, .num f x => ∀ z, (Val.num f x : Val 𝕜).bits? w = some z → 0 ≤ z ∧ z < 2 ^ w.bits
  | w, .pair lo hi => ∃ h, w.half? = some h ∧ lo.Fits h ∧ hi.Fits h

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem Width.half_bits {w h : Width} (hw : w.half? = some h) : w.bits = 2 * h.bits := by
  cases w <;> cases h <;> simp_all [Width.half?, Width.bits]

/-- A value in range has its bits in range. -/
theorem Val.Fits.bits_lt {w : Width} {v : Val 𝕜} (hv : v.Fits w) {z : ℤ} (hz : v.bits? w = some z) :
    0 ≤ z ∧ z < 2 ^ w.bits := by
  cases v with
  | int x => simp [Val.bits?] at hz; subst hz; exact hv
  | num f x => exact hv z hz
  | pair lo hi =>
    obtain ⟨h, hh, -, -⟩ := hv
    simp only [Val.bits?, hh, Option.bind_eq_bind, Option.bind_some] at hz
    cases hl : lo.bits? h <;> cases hi' : hi.bits? h <;> simp_all
    subst hz
    rename_i a b
    rw [Width.half_bits hh, pow_mul']
    have h1 := Int.emod_nonneg b (by positivity : (2 : ℤ) ^ h.bits ≠ 0)
    have h2 := Int.emod_lt_of_pos b (by positivity : (0 : ℤ) < 2 ^ h.bits)
    have h3 := Int.emod_nonneg a (by positivity : (2 : ℤ) ^ h.bits ≠ 0)
    have h4 := Int.emod_lt_of_pos a (by positivity : (0 : ℤ) < 2 ^ h.bits)
    constructor
    · positivity
    · nlinarith

theorem Val.bits_pair {w : Width} {lo hi : Val 𝕜} {z : ℤ} (h : (Val.pair lo hi).bits? w = some z) :
    ∃ h lb hb, w.half? = some h ∧ lo.bits? h = some lb ∧ hi.bits? h = some hb ∧
      z = lb % 2 ^ h.bits + hb % 2 ^ h.bits * 2 ^ h.bits := by
  simp only [Val.bits?, Option.bind_eq_bind] at h
  obtain ⟨h0, hh, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨lb, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hb, hhb, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨h0, lb, hb, hh, hl, hhb, (Option.some.inj h).symm⟩

theorem Val.bits_pair_eq {w h : Width} (hw : w.half? = some h) {lo hi : Val 𝕜} {a b : ℤ}
    (hl : lo.bits? h = some a) (hh : hi.bits? h = some b) :
    (Val.pair lo hi).bits? w = some (a % 2 ^ h.bits + b % 2 ^ h.bits * 2 ^ h.bits) := by
  simp [Val.bits?, hw, hl, hh]

theorem lo_add_hi_mul_split {H a b : ℤ} (hH : 0 < H) (ha0 : 0 ≤ a) (ha : a < H) :
    (a + b * H) % H = a ∧ (a + b * H) / H = b := by
  constructor
  · rw [Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt ha0 ha
  · rw [Int.add_mul_ediv_right _ _ (ne_of_gt hH), Int.ediv_eq_zero_of_lt ha0 ha, zero_add]

/-- A half of a value in range: in range, its bits that half of the value's. -/
theorem Val.half_reads {w h : Width} (hw : w.half? = some h) {u c : Val 𝕜} {x : ℤ} (hu : u.bits? w = some x)
    (hf : u.Fits w) {hi : Bool} (hc : u.half h hi = some c) :
    c.bits? h = some (if hi then x / 2 ^ h.bits % 2 ^ h.bits else x % 2 ^ h.bits) ∧ c.Fits h := by
  have hH : (0 : ℤ) < 2 ^ h.bits := by positivity
  cases u with
  | int z =>
    simp only [Val.bits?, Option.some.injEq] at hu
    subst hu
    simp only [Val.half, Option.some.injEq] at hc
    subst hc
    refine ⟨by cases hi <;> simp [Val.bits?], ?_⟩
    cases hi <;> exact ⟨Int.emod_nonneg _ (ne_of_gt hH), Int.emod_lt_of_pos _ hH⟩
  | num f v => simp [Val.half] at hc
  | pair lo hv =>
    obtain ⟨h', hh', flo, fhv⟩ := hf
    rw [hw] at hh'
    cases hh'
    simp only [Val.half, Option.some.injEq] at hc
    subst hc
    simp only [Val.bits?, hw, Option.bind_eq_bind, Option.bind_some] at hu
    cases hl : lo.bits? h with
    | none => simp [hl] at hu
    | some a =>
    cases hv' : hv.bits? h with
    | none => simp [hl, hv'] at hu
    | some b =>
    simp only [hl, hv', Option.bind_some, Option.pure_def, Option.some.injEq] at hu
    subst hu
    have ra := flo.bits_lt hl
    have rb := fhv.bits_lt hv'
    rw [Int.emod_eq_of_lt ra.1 ra.2, Int.emod_eq_of_lt rb.1 rb.2]
    obtain ⟨e1, e2⟩ := lo_add_hi_mul_split (b := b) hH ra.1 ra.2
    cases hi
    · simp only [Bool.false_eq_true, ite_false, e1]; exact ⟨hl, flo⟩
    · simp only [ite_true, e2, Int.emod_eq_of_lt rb.1 rb.2]; exact ⟨hv', fhv⟩

/-- One half of `orHalves`. -/
def orHalf (h : Width) (a b : Val 𝕜) : Option (Val 𝕜) :=
  if b = .int 0 then pure a
  else if a = .int 0 then pure b
  else do pure (.int (bitsOf h (← a.bits? h) ||| bitsOf h (← b.bits? h) : ℕ))

theorem orHalves_eq (w : Width) (x y : Val 𝕜) : orHalves w x y = (do
    let h ← w.half?
    let lo ← (do orHalf h (← x.half h false) (← y.half h false))
    let hi ← (do orHalf h (← x.half h true) (← y.half h true))
    match lo, hi with
    | .int lo, .int hi => pure (.int (lo + hi * 2 ^ h.bits))
    | lo, hi => pure (.pair lo hi)) := rfl

theorem orHalf_reads {h : Width} {a b c : Val 𝕜} {xa xb : ℤ} (ha : a.bits? h = some xa) (hfa : a.Fits h)
    (hb : b.bits? h = some xb) (hfb : b.Fits h) (hc : orHalf h a b = some c) :
    c.bits? h = some ((xa.toNat ||| xb.toNat : ℕ) : ℤ) ∧ c.Fits h := by
  have ra := hfa.bits_lt ha
  have rb := hfb.bits_lt hb
  unfold orHalf at hc
  split_ifs at hc with h1 h2
  · simp only [Option.pure_def, Option.some.injEq] at hc
    subst hc h1
    simp only [Val.bits?, Option.some.injEq] at hb
    subst hb
    simp only [Int.toNat_zero, Nat.or_zero, Int.toNat_of_nonneg ra.1]
    exact ⟨ha, hfa⟩
  · simp only [Option.pure_def, Option.some.injEq] at hc
    subst hc h2
    simp only [Val.bits?, Option.some.injEq] at ha
    subst ha
    simp only [Int.toNat_zero, Nat.zero_or, Int.toNat_of_nonneg rb.1]
    exact ⟨hb, hfb⟩
  · simp only [ha, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hc
    subst hc
    have hba : bitsOf h xa = xa.toNat := by unfold bitsOf; rw [Int.emod_eq_of_lt ra.1 ra.2]
    have hbb : bitsOf h xb = xb.toNat := by unfold bitsOf; rw [Int.emod_eq_of_lt rb.1 rb.2]
    rw [hba, hbb]
    refine ⟨rfl, by positivity, ?_⟩
    have := Nat.or_lt_two_pow (x := xa.toNat) (y := xb.toNat) (n := h.bits)
      ((Int.toNat_lt ra.1).2 (by exact_mod_cast ra.2)) ((Int.toNat_lt rb.1).2 (by exact_mod_cast rb.2))
    exact_mod_cast this

/-- `or` half by half: the bits of the halves' `or`. -/
theorem orHalves_reads {w : Width} {u v r : Val 𝕜} {x y : ℤ} (hu : u.bits? w = some x) (hfu : u.Fits w)
    (hv : v.bits? w = some y) (hfv : v.Fits w) (h : orHalves w u v = some r) :
    r.bits? w = some ((bitsOf w x ||| bitsOf w y : ℕ) : ℤ) ∧ r.Fits w := by
  rw [orHalves_eq] at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨h0, hw, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨lo, hlo, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hi, hhi, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ul, hul, hlo⟩ := Option.bind_eq_some_iff.1 hlo
  obtain ⟨vl, hvl, hlo⟩ := Option.bind_eq_some_iff.1 hlo
  obtain ⟨uh, huh, hhi⟩ := Option.bind_eq_some_iff.1 hhi
  obtain ⟨vh, hvh, hhi⟩ := Option.bind_eq_some_iff.1 hhi
  obtain ⟨bul, ful⟩ := Val.half_reads hw hu hfu hul
  obtain ⟨bvl, fvl⟩ := Val.half_reads hw hv hfv hvl
  obtain ⟨buh, fuh⟩ := Val.half_reads hw hu hfu huh
  obtain ⟨bvh, fvh⟩ := Val.half_reads hw hv hfv hvh
  simp only [Bool.false_eq_true, ite_false, ite_true] at bul bvl buh bvh
  have rx := hfu.bits_lt hu
  have ry := hfv.bits_lt hv
  have hW : (2 : ℤ) ^ w.bits = 2 ^ h0.bits * 2 ^ h0.bits := by rw [Width.half_bits hw, two_mul, pow_add]
  set H : ℤ := 2 ^ h0.bits with hHdef
  have hH : 0 < H := by positivity
  have hxh : x / H % H = x / H := Int.emod_eq_of_lt (Int.ediv_nonneg rx.1 hH.le)
    (Int.ediv_lt_of_lt_mul hH (by rw [← hW]; exact rx.2))
  have hyh : y / H % H = y / H := Int.emod_eq_of_lt (Int.ediv_nonneg ry.1 hH.le)
    (Int.ediv_lt_of_lt_mul hH (by rw [← hW]; exact ry.2))
  rw [hxh] at buh
  rw [hyh] at bvh
  obtain ⟨blo, flo⟩ := orHalf_reads bul ful bvl fvl hlo
  obtain ⟨bhi, fhi⟩ := orHalf_reads buh fuh bvh fvh hhi
  -- the target: the halves' `or`, side by side
  have nxl := Int.emod_nonneg x (ne_of_gt hH)
  have nyl := Int.emod_nonneg y (ne_of_gt hH)
  have nxh := Int.ediv_nonneg rx.1 hH.le
  have nyh := Int.ediv_nonneg ry.1 hH.le
  have hxs := Int.emod_add_ediv_mul x H
  have hys := Int.emod_add_ediv_mul y H
  have target : ((bitsOf w x ||| bitsOf w y : ℕ) : ℤ) =
      (((x % H).toNat ||| (y % H).toNat : ℕ) : ℤ) + (((x / H).toNat ||| (y / H).toNat : ℕ) : ℤ) * H := by
    have bx : bitsOf w x = 2 ^ h0.bits * (x / H).toNat + (x % H).toNat := by
      unfold bitsOf; rw [Int.emod_eq_of_lt rx.1 rx.2]
      zify [nxl, nxh, rx.1]
      simp only [Int.toNat_of_nonneg nxl, Int.toNat_of_nonneg nxh, Int.toNat_of_nonneg rx.1]
      rw [← hHdef]; linarith [hxs]
    have by' : bitsOf w y = 2 ^ h0.bits * (y / H).toNat + (y % H).toNat := by
      unfold bitsOf; rw [Int.emod_eq_of_lt ry.1 ry.2]
      zify [nyl, nyh, ry.1]
      simp only [Int.toNat_of_nonneg nyl, Int.toNat_of_nonneg nyh, Int.toNat_of_nonneg ry.1]
      rw [← hHdef]; linarith [hys]
    have lx : (x % H).toNat < 2 ^ h0.bits := (Int.toNat_lt nxl).2 (by exact_mod_cast Int.emod_lt_of_pos x hH)
    have ly : (y % H).toNat < 2 ^ h0.bits := (Int.toNat_lt nyl).2 (by exact_mod_cast Int.emod_lt_of_pos y hH)
    rw [bx, by', or_halves_eq lx ly]
    push_cast; rw [← hHdef]; ring
  rw [target]
  have rlo := flo.bits_lt blo
  have rhi := fhi.bits_lt bhi
  split at h
  · rename_i a b
    simp only [Val.bits?, Option.some.injEq] at blo bhi
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h blo bhi
    refine ⟨by simp [Val.bits?, hHdef], ?_, ?_⟩
    · positivity
    · rw [hW]; nlinarith
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    refine ⟨?_, ⟨h0, hw, flo, fhi⟩⟩
    simp only [Val.bits?, hw, blo, bhi, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [← hHdef, Int.emod_eq_of_lt rlo.1 rlo.2, Int.emod_eq_of_lt rhi.1 rhi.2]

end PtxSem.Semantics

namespace PtxSem.Symbolic
open PtxSem.Semantics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Term `x` reads as `v`, a value of register class `τ`: where `x` has a value, that is `v` (a
predicate as 1 or 0; any other register by its bits, in range). -/
def Reads (env : Symbolic.Var → Option ℤ) : (τ : Ty) → Symbolic.SymTerm → τ.Holds 𝕜 → Prop
  | .pred, x, b => ∀ z, x.eval env = some z → z = if b then 1 else 0
  | .bits w, x, v => ∀ z, x.eval env = some z → v.bits? w = some z ∧ v.Fits w

theorem Reads.unknown (env : Symbolic.Var → Option ℤ) (τ : Ty) (v : τ.Holds 𝕜) : Reads env τ .unknown v := by
  cases τ <;> simp [Reads, Symbolic.SymTerm.eval]

/-- A term without a value (data, under the analysis's variables) reads as anything. -/
theorem Reads.of_eval_none {env : Symbolic.Var → Option ℤ} {τ : Ty} {x : Symbolic.SymTerm}
    (hx : x.eval env = none) (v : τ.Holds 𝕜) : Reads env τ x v := by
  cases τ <;> simp [Reads, hx]


/-- What the variables of thread `tid`'s terms stand for in launch `L`, where they have a value:
its index, the launch's special registers (each in 32 bits) and parameters (each in range). -/
structure ThreadEnv (L : Launch 𝕜) (tid : Nat) (env : Var → Option ℤ) : Prop where
  tidVal   : ∀ z, env .tid = some z → z = tid
  sregVal  : ∀ s z, env (.sreg s) = some z → (L.sregVar tid s).map (fun v => (v : ℤ)) = some z
  sregFits : ∀ s v, L.sreg tid s = some v → v < 2 ^ s.width.bits
  tidFits  : tid < 2 ^ 32
  tidInCta : ∀ d, L.ntid = some d → tid < d.x * d.y * d.z * (if L.clustered then L.cluster.size else 1)
  paramVal : ∀ off w z, env (.param off w) = some z → L.param.intAt? off w = some z ∧ 0 ≤ z ∧ z < 2 ^ w.bits
  /-- what memory reads get is data: no value of the analysis -/
  memReadNone : ∀ s j, env (.memRead s j) = none
  windowVal : ∀ z, env .sharedWindowHigh = some z → z = L.sharedWindowHigh
  windowFits : L.sharedWindowHigh < 2 ^ 32
  /-- a cluster of at most 16 CTAs (the ISA's largest, non-portable), its shared-memory cells below
  `2^28` (`Launch.sharedCell`) -/
  clusterFits : L.clustered → L.cluster.size ≤ 16
  /-- the cluster's first CTA's index a multiple of the cluster's extent along each axis (`Launch.cta`:
  `Launch.cta_aligned`) -/
  clusterAligned : L.clustered →
    L.ctaid.x % L.cluster.x = 0 ∧ L.ctaid.y % L.cluster.y = 0 ∧ L.ctaid.z % L.cluster.z = 0

/-- The loads from global memory of instruction `i` at `site` (from thread state `th`, shared state
`sh`) read what their variables say: each variable reads as the value its load gives. -/
def GlobalLoadsRead (L : Launch 𝕜) (env : Var → Option ℤ) (site : Nat) (th : Thread 𝕜) (sh : CTAShared 𝕜) :
    Instr → Prop
  | .ld .global t _ _ a => ∀ p, th.addrIn? .global a = some p → ∀ v, (L.read sh .global).load p t.width = some v →
      Reads env (.bits t.width) (.var (.globalLoad site 0 t.width)) v
  | .ldv .global t _ ds a => ∀ p, th.addrIn? .global a = some p → ∀ j < ds.length, ∀ v,
      (L.read sh .global).load (p + j * t.width.bytes) t.width = some v →
      Reads env (.bits t.width) (.var (.globalLoad site j t.width)) v
  -- a generic load's, from where it is placed
  | .ld .generic t _ _ a => ∀ p, th.addrIn? .generic a = some p → ∀ v,
      (L.read sh (L.spaceAt .generic p t.width.bytes)).load p t.width = some v →
      Reads env (.bits t.width) (.var (.globalLoad site 0 t.width)) v
  | .ldv .generic t _ ds a => ∀ p, th.addrIn? .generic a = some p → ∀ j < ds.length, ∀ v,
      (L.read sh (L.spaceAt .generic p (ds.length * t.width.bytes))).load (p + j * t.width.bytes) t.width = some v →
      Reads env (.bits t.width) (.var (.globalLoad site j t.width)) v
  | _ => True

/-- The loads from shared memory of instruction `i` at `site` (from thread state `th`, shared state
`sh`) read what their variables say: each variable reads as the value its load gives (an assumption
the analysis reports where it gives a load such a variable, `sharedLoadValue`). -/
def SharedLoadsRead (L : Launch 𝕜) (env : Var → Option ℤ) (site : Nat) (tid : Nat) (th : Thread 𝕜) (sh : CTAShared 𝕜) :
    Instr → Prop
  | .ld .shared t _ _ a => ∀ p, th.addrIn? .shared a = some p → ∀ q, L.placeOf tid .shared p t.width.bytes = some q →
      ∀ v, (L.read sh .shared).load q t.width = some v →
      Reads env (.bits t.width) (.var (.sharedLoad site 0 t.width)) v
  | .ldv .shared t _ ds a => ∀ p, th.addrIn? .shared a = some p →
      ∀ q, L.placeOf tid .shared p (ds.length * t.width.bytes) = some q → ∀ j < ds.length, ∀ v,
      (L.read sh .shared).load (q + j * t.width.bytes) t.width = some v →
      Reads env (.bits t.width) (.var (.sharedLoad site j t.width)) v
  | _ => True



namespace SymRegs

/-- The terms describe the registers: each reads as its register. -/
def Describes (env : Var → Option ℤ) (r : SymRegs) (rf : RegFile 𝕜) : Prop :=
  ∀ (τ : Ty) (k : Nat), Reads env τ (r.get τ k) (rf.get (⟨k⟩ : Reg τ))

/-- The registers' shared address (`SymRegs.base`), where it has a value, is the thread's
(`Thread.sharedBase`). -/
def BaseReads (env : Var → Option ℤ) (r : SymRegs) (th : Thread 𝕜) : Prop :=
  ∀ z, r.base.eval env = some z → z = th.sharedBase

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem tyCode_inj {τ τ' : Ty} (h : tyCode τ = tyCode τ') : τ = τ' := by
  rcases τ with _ | w <;> rcases τ' with _ | w' <;> (try cases w) <;> (try cases w') <;> simp_all [tyCode]

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem get_set (r : SymRegs) (τ : Ty) (k : Nat) (x : SymTerm) (τ' : Ty) (k' : Nat) :
    (r.set τ k x).get τ' k' = if τ = τ' ∧ k = k' then x else r.get τ' k' := by
  simp only [get, set, Std.HashMap.getD_insert, beq_iff_eq, Prod.mk.injEq]
  by_cases h : τ = τ' ∧ k = k'
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have hc : ¬ (tyCode τ = tyCode τ' ∧ k = k') := fun ⟨hc, hk⟩ => h ⟨tyCode_inj hc, hk⟩
    simp only [hc, h, ite_false]

/-- Setting a register to a term that reads as its new value keeps the description. -/
theorem Describes.set {env : Var → Option ℤ} {r : SymRegs} {rf : RegFile 𝕜} (hr : r.Describes env rf)
    {τ : Ty} (d : Reg τ) {x : SymTerm} {v : τ.Holds 𝕜} (hx : Reads env τ x v) :
    (r.set τ d.idx x).Describes env (rf.set d v) := by
  intro τ' k
  rw [get_set]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rw [RegFile.get_set_self]
    exact hx
  · rename_i h
    rw [RegFile.get_set_ne]
    · exact hr τ' k
    · intro he
      simp only [Prod.mk.injEq] at he
      exact h ⟨he.1.symm, he.2.symm⟩

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem get_setAll (ds : List (Ty × Nat)) (f : Ty → Nat → SymTerm) (r : SymRegs) (τ : Ty) (k : Nat) :
    (ds.foldl (fun acc (τ, k) => acc.set τ k (f τ k)) r).get τ k = if (τ, k) ∈ ds then f τ k else r.get τ k := by
  induction ds generalizing r with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, ih, get_set, List.mem_cons]
    by_cases h : (τ, k) ∈ ds
    · simp [h]
    · by_cases hd : (τ, k) = d
      · subst hd; simp
      · have hd' : ¬ (d.1 = τ ∧ d.2 = k) := by rintro ⟨rfl, rfl⟩; exact hd rfl
        simp only [h, hd, hd', false_or, ite_false]

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem get_forget (ds : List (Ty × Nat)) (r : SymRegs) (τ : Ty) (k : Nat) :
    (ds.foldl (fun r (τ, k) => r.set τ k .unknown) r).get τ k = if (τ, k) ∈ ds then .unknown else r.get τ k :=
  get_setAll ds (fun _ _ => .unknown) r τ k

/-- An operation of one operand other than a cell at launch (`Fn1.evalIn`: that cell's value the
environment's): its value at its operand's. -/
theorem eval_app1_some {env : Var → Option ℤ} {f : Fn1} {a : SymTerm} {z : ℤ}
    (h : (SymTerm.app1 f a).eval env = some z) (hf : ∀ w, f ≠ .initCell w := by intro _ h; cases h) :
    ∃ za, a.eval env = some za ∧ f.eval za = some z := by
  simp only [SymTerm.eval, Option.bind_eq_bind] at h
  cases ha : a.eval env with
  | none => simp [ha] at h
  | some za =>
    refine ⟨za, rfl, ?_⟩
    simp only [ha, Option.bind_some] at h
    cases f with
    | initCell w => exact absurd rfl (hf w)
    | _ => simpa [Fn1.evalIn] using h

theorem eval_app2_some {env : Var → Option ℤ} {f : Fn2} {a b : SymTerm} {z : ℤ}
    (h : (SymTerm.app2 f a b).eval env = some z) :
    ∃ za zb, a.eval env = some za ∧ b.eval env = some zb ∧ f.eval za zb = some z := by
  simp only [SymTerm.eval, Option.bind_eq_bind] at h
  cases ha : a.eval env <;> cases hb : b.eval env <;> simp_all

/-- A shared symbol's address term (`sharedAddr`), where it has a value, has the thread's address. -/
theorem eval_sharedAddr {env : Var → Option ℤ} {r : SymRegs} {th : Thread 𝕜} (hb : r.BaseReads env th)
    {w : Width} {off z : ℤ} (hz : (r.sharedAddr w off).eval env = some z) :
    z = ((th.sharedBase : ℤ) + off) % 2 ^ w.bits := by
  unfold SymRegs.sharedAddr at hz
  split at hz
  · rename_i b hbase
    simp only [SymTerm.eval, Option.some.injEq] at hz
    rw [← hz, hb b (by rw [hbase]; rfl)]
  · rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
    obtain ⟨za, zb, hza, hzb, hz⟩ := eval_app2_some hz
    simp only [SymTerm.eval, Option.some.injEq] at hzb
    subst hzb
    rw [hb za hza] at hz
    simp only [Fn2.eval, IBin.eval, ITy.read, Option.map_some, Option.some.injEq, reduceCtorEq, ite_false] at hz
    rw [← hz, Int.add_emod_emod]

/-- What an operand reads as, its term does. -/
theorem Describes.opnd {env : Var → Option ℤ} {r : SymRegs} {th : Thread 𝕜} (hr : r.Describes env th.regs)
    (hbase : r.BaseReads env th) {τ : Ty} (a : Operand τ) : Reads env τ (r.opnd a) (th.eval a) := by
  cases τ <;> cases a
  · exact hr _ _
  · intro z hz; simp only [SymRegs.opnd, SymTerm.eval, Option.some.injEq] at hz; subst hz; rfl
  · simpa [SymRegs.opnd] using Reads.unknown env .pred _
  · exact hr _ _
  · intro z hz
    simp only [SymRegs.opnd, SymTerm.eval, Option.some.injEq] at hz
    subst hz
    exact ⟨rfl, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  · intro z hz
    simp only [SymRegs.opnd] at hz
    rw [eval_sharedAddr hbase hz]
    exact ⟨rfl, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

theorem eval_app3_some {env : Var → Option ℤ} {f : Fn3} (hf : f ≠ .selp) {a b c : SymTerm} {z : ℤ}
    (h : (SymTerm.app3 f a b c).eval env = some z) :
    ∃ za zb zc, a.eval env = some za ∧ b.eval env = some zb ∧ c.eval env = some zc ∧ f.eval za zb zc = some z := by
  cases f
  case selp => exact absurd rfl hf
  all_goals
    simp only [SymTerm.eval, Option.bind_eq_bind] at h
    cases ha : a.eval env <;> cases hb : b.eval env <;> cases hc : c.eval env <;> simp_all

/-- A register holding a value without bits (a float without a code) reads a term without a value. -/
theorem eval_none_of_bits_none {env : Var → Option ℤ} {w : Width} {x : SymTerm} {v : Val 𝕜}
    (hR : Reads env (.bits w) x v) (hb : v.bits? w = none) : x.eval env = none := by
  cases hx : x.eval env with
  | none => rfl
  | some z => have := (hR z hx).1; rw [hb] at this; cases this

/-- A binary term with an argument without a value has none. -/
theorem eval_mk2_none {env : Var → Option ℤ} {f : Fn2} (hf : ∀ op, f ≠ .pbin op) {a b : SymTerm}
    (h : a.eval env = none ∨ b.eval env = none) : (SymTerm.mk2 f a b).eval env = none := by
  cases hz : (SymTerm.mk2 f a b).eval env with
  | none => rfl
  | some z =>
    rw [SymTerm.eval_mk2_of_not_pbin _ hf] at hz
    obtain ⟨za, zb, hza, hzb, -⟩ := eval_app2_some hz
    rcases h with h | h <;> simp_all

/-- A ternary term (not a choice) with an argument without a value has none. -/
theorem eval_mk3_none {env : Var → Option ℤ} {f : Fn3} (hf : f ≠ .selp) {a b c : SymTerm}
    (h : a.eval env = none ∨ b.eval env = none) : (SymTerm.mk3 f a b c).eval env = none := by
  cases hz : (SymTerm.mk3 f a b c).eval env with
  | none => rfl
  | some z =>
    rw [SymTerm.eval_mk3_of_ne_selp _ hf] at hz
    obtain ⟨za, zb, zc, hza, hzb, hzc, -⟩ := eval_app3_some hf hz
    rcases h with h | h <;> simp_all

/-- A term whose every value is `c` reduced to `w` bits reads as the integer. -/
theorem reads_int {env : Var → Option ℤ} {w : Width} {x : SymTerm} {c : ℤ}
    (h : ∀ z, x.eval env = some z → z = c % 2 ^ w.bits) : Reads env (.bits w) x (Val.int (c % 2 ^ w.bits) : Val 𝕜) := by
  intro z hz
  rw [h z hz]
  exact ⟨rfl, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

/-- A unary integer operation's term, where its operand's reads as `v`, has the value the
semantics computes from `v`'s bits. -/
theorem reads_un {env : Var → Option ℤ} {w w' : Width} {f : Fn1} {a : SymTerm} {v : Val 𝕜} (ha : Reads env (.bits w) a v)
    {x : ℤ} (hx : v.bits? w = some x) {c : ℤ} (hc : f.eval x = some (c % 2 ^ w'.bits)) :
    Reads env (.bits w') (SymTerm.mk1 f a) (Val.int (c % 2 ^ w'.bits) : Val 𝕜) := by
  apply reads_int
  intro z hz
  rw [SymTerm.eval_mk1] at hz
  obtain ⟨za, hza, hz⟩ := eval_app1_some hz (fun w hw => by subst hw; simp [Fn1.eval] at hc)
  rw [(ha za hza).1] at hx
  cases hx
  rw [hc] at hz
  exact (Option.some.inj hz).symm

theorem reads_bin {env : Var → Option ℤ} {w₁ w₂ w' : Width} {f : Fn2} (hf : ∀ op, f ≠ .pbin op) {a b : SymTerm}
    {u v : Val 𝕜} (ha : Reads env (.bits w₁) a u) (hb : Reads env (.bits w₂) b v) {x y : ℤ} (hx : u.bits? w₁ = some x)
    (hy : v.bits? w₂ = some y) {c : ℤ} (hc : f.eval x y = some (c % 2 ^ w'.bits)) :
    Reads env (.bits w') (SymTerm.mk2 f a b) (Val.int (c % 2 ^ w'.bits) : Val 𝕜) := by
  apply reads_int
  intro z hz
  rw [SymTerm.eval_mk2_of_not_pbin _ hf] at hz
  obtain ⟨za, zb, hza, hzb, hz⟩ := eval_app2_some hz
  rw [(ha za hza).1] at hx
  rw [(hb zb hzb).1] at hy
  cases hx; cases hy
  rw [hc] at hz
  exact (Option.some.inj hz).symm

theorem reads_tern {env : Var → Option ℤ} {w₁ w₂ w₃ w' : Width} {f : Fn3} (hf : f ≠ .selp) {a b c : SymTerm}
    {u v q : Val 𝕜} (ha : Reads env (.bits w₁) a u) (hb : Reads env (.bits w₂) b v) (hc : Reads env (.bits w₃) c q)
    {x y z : ℤ} (hx : u.bits? w₁ = some x) (hy : v.bits? w₂ = some y) (hz : q.bits? w₃ = some z) {e : ℤ}
    (he : f.eval x y z = some (e % 2 ^ w'.bits)) :
    Reads env (.bits w') (SymTerm.mk3 f a b c) (Val.int (e % 2 ^ w'.bits) : Val 𝕜) := by
  apply reads_int
  intro r hr
  rw [SymTerm.eval_mk3_of_ne_selp _ hf] at hr
  obtain ⟨za, zb, zc, hza, hzb, hzc, hr⟩ := eval_app3_some hf hr
  rw [(ha za hza).1] at hx
  rw [(hb zb hzb).1] at hy
  rw [(hc zc hzc).1] at hz
  cases hx; cases hy; cases hz
  rw [he] at hr
  exact (Option.some.inj hr).symm

theorem toSigned_emod (w : Width) (z : ℤ) : toSigned w z % 2 ^ w.bits = z % 2 ^ w.bits := by
  unfold toSigned; split_ifs <;> simp

theorem bitsOf_read (t : ITy) (z : ℤ) : bitsOf t.width (t.read z) = bitsOf t.width z := by
  unfold bitsOf ITy.read; split_ifs <;> simp [toSigned_emod]

/-! The instructions, one by one -/

variable {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ} {r : SymRegs} {th th' : Thread 𝕜}
  {sh sh' : CTAShared 𝕜}

theorem step_iun {op : IUn} {t : ITy} {d : Reg (.bits t.width)} {a : Operand (.bits t.width)}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.iun op t d a) th sh = .next th' sh') :
    (r.step L (.iun op t d a) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨x, hx, h⟩ := withInt_next h
  cases h
  exact hr.set d (reads_un (hr.opnd hbase a) hx rfl)

theorem step_shr {t : ITy} {d : Reg (.bits t.width)} {a : Operand (.bits t.width)} {n : Operand B32}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.shr t d a n) th sh = .next th' sh') :
    (r.step L (.shr t d a n) site).Describes env th'.regs := by
  simp only [exec] at h
  rcases withIntOr_next h with ⟨x, hx, h⟩ | ⟨hx, h⟩
  · obtain ⟨k, hk, h⟩ := withInt_next h
    cases h
    exact hr.set d (reads_bin (by simp) (hr.opnd hbase a) (hr.opnd hbase n) hx hk (by simp [Fn2.eval]))
  · -- a float without a code, by whole lanes: a term without a value
    obtain ⟨k, -, h⟩ := withInt_next h
    obtain ⟨v, -, h⟩ := withSome_next h
    cases h
    exact hr.set d (Reads.of_eval_none (eval_mk2_none (by simp) (.inl (eval_none_of_bits_none (hr.opnd hbase a) hx))) _)

theorem step_bfe {t : ITy} {d : Reg (.bits t.width)} {a : Operand (.bits t.width)} {p l : Operand B32}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.bfe t d a p l) th sh = .next th' sh') :
    (r.step L (.bfe t d a p l) site).Describes env th'.regs := by
  simp only [exec] at h
  rcases withIntOr_next h with ⟨x, hx, h⟩ | ⟨hx, h⟩
  · obtain ⟨i, hi, h⟩ := withInt_next h
    obtain ⟨j, hj, h⟩ := withInt_next h
    cases h
    exact hr.set d (reads_tern (by simp) (hr.opnd hbase a) (hr.opnd hbase p) (hr.opnd hbase l) hx hi hj (by simp [Fn3.eval]))
  · -- a float without a code, its field above the mantissa: a term without a value
    obtain ⟨i, -, h⟩ := withInt_next h
    obtain ⟨j, -, h⟩ := withInt_next h
    obtain ⟨v, -, h⟩ := withSome_next h
    cases h
    exact hr.set d (Reads.of_eval_none (eval_mk3_none (by simp) (.inl (eval_none_of_bits_none (hr.opnd hbase a) hx))) _)

theorem step_prmt {d : Reg B32} {a b c : Operand B32}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.prmt d a b c) th sh = .next th' sh') :
    (r.step L (.prmt d a b c) site).Describes env th'.regs := by
  simp only [exec] at h
  -- floats without a code, whole elements: a term without a value
  have lanes (hn : (r.opnd a).eval env = none ∨ (r.opnd b).eval env = none)
      (h : (withInt th c fun z => withSome (lanePrmt (th.eval a) (th.eval b) (bitsOf .w32 z))
        "integer operand holds a float without exact bits" fun v => Outcome.next (th.set d v).next sh) = .next th' sh') :
      (r.step L (.prmt d a b c) site).Describes env th'.regs := by
    obtain ⟨z, -, h⟩ := withInt_next h
    obtain ⟨v, -, h⟩ := withSome_next h
    cases h
    exact hr.set d (Reads.of_eval_none (eval_mk3_none (by simp) hn) _)
  rcases withIntOr_next h with ⟨x, hx, h⟩ | ⟨hx, h⟩
  · rcases withIntOr_next h with ⟨y, hy, h⟩ | ⟨hy, h⟩
    · obtain ⟨z, hz, h⟩ := withInt_next h
      cases h
      exact hr.set d (reads_tern (by simp) (hr.opnd hbase a) (hr.opnd hbase b) (hr.opnd hbase c) hx hy hz (by simp [Fn3.eval, Width.bits]))
    · exact lanes (.inr (eval_none_of_bits_none (hr.opnd hbase b) hy)) h
  · exact lanes (.inl (eval_none_of_bits_none (hr.opnd hbase a) hx)) h

theorem step_addx2 {s : Bool} {d : Reg B32} {a b : Operand B32}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.addx2 s d a b) th sh = .next th' sh') :
    (r.step L (.addx2 s d a b) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨x, hx, h⟩ := withInt_next h
  obtain ⟨y, hy, h⟩ := withInt_next h
  cases h
  exact hr.set d (reads_bin (by simp) (hr.opnd hbase a) (hr.opnd hbase b) hx hy (by simp [Fn2.eval, Width.bits]))

theorem step_popc {t : ITy} {d : Reg B32} {a : Operand (.bits t.width)}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.popc t d a) th sh = .next th' sh') :
    (r.step L (.popc t d a) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨x, hx, h⟩ := withInt_next h
  cases h
  refine hr.set d (reads_un (hr.opnd hbase a) hx ?_)
  have hle := List.countP_le_length (p := (bitsOf t.width x).testBit) (l := List.range t.width.bits)
  have h128 : t.width.bits ≤ 128 := by cases t.width <;> simp [Width.bits]
  simp only [List.length_range] at hle
  have hlt : ((List.countP (bitsOf t.width x).testBit (List.range t.width.bits) : ℕ) : ℤ) < 2 ^ Width.w32.bits := by
    have : (2 : ℤ) ^ Width.w32.bits = 4294967296 := by norm_num [Width.bits]
    rw [this]; omega
  simp only [Fn1.evalIn, Fn1.eval, Option.some.injEq]
  rw [Int.emod_eq_of_lt (by positivity) hlt]

theorem step_mulWide {t : ITy} {d : Reg (.bits t.width.dbl)} {a b : Operand (.bits t.width)}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.mulWide t d a b) th sh = .next th' sh') :
    (r.step L (.mulWide t d a b) site).Describes env th'.regs := by
  simp only [exec] at h
  split_ifs at h with hw
  obtain ⟨x, hx, h⟩ := withInt_next h
  obtain ⟨y, hy, h⟩ := withInt_next h
  cases h
  exact hr.set d (reads_bin (by simp) (hr.opnd hbase a) (hr.opnd hbase b) hx hy (by simp [Fn2.eval, hw]))

theorem step_madLo {t : ITy} {d : Reg (.bits t.width)} {a b c : Operand (.bits t.width)}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.madLo t d a b c) th sh = .next th' sh') :
    (r.step L (.madLo t d a b c) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨x, hx, h⟩ := withInt_next h
  obtain ⟨y, hy, h⟩ := withInt_next h
  obtain ⟨z, hz, h⟩ := withInt_next h
  cases h
  exact hr.set d (reads_tern (by simp) (hr.opnd hbase a) (hr.opnd hbase b) (hr.opnd hbase c) hx hy hz (by simp [Fn3.eval, Width.bits]))

theorem step_madWide {t : ITy} {d : Reg (.bits t.width.dbl)} {a b : Operand (.bits t.width)}
    {c : Operand (.bits t.width.dbl)}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.madWide t d a b c) th sh = .next th' sh') :
    (r.step L (.madWide t d a b c) site).Describes env th'.regs := by
  simp only [exec] at h
  split_ifs at h with hw
  obtain ⟨x, hx, h⟩ := withInt_next h
  obtain ⟨y, hy, h⟩ := withInt_next h
  obtain ⟨z, hz, h⟩ := withInt_next h
  cases h
  exact hr.set d (reads_tern (by simp) (hr.opnd hbase a) (hr.opnd hbase b) (hr.opnd hbase c) hx hy hz (by simp [Fn3.eval, hw]))

/-- A value's bits, as an integer of its width, read as the term of the value. -/
theorem reads_of_bits {env : Var → Option ℤ} {w : Width} {x : SymTerm} {v : Val 𝕜} (hx : Reads env (.bits w) x v)
    {z : ℤ} (hz : v.bits? w = some z) : Reads env (.bits w) x (Val.int (z % 2 ^ w.bits) : Val 𝕜) := by
  intro z' hz'
  obtain ⟨hb, hf⟩ := hx z' hz'
  rw [hb] at hz
  cases hz
  rw [Int.emod_eq_of_lt (hf.bits_lt hb).1 (hf.bits_lt hb).2]
  exact ⟨rfl, hf.bits_lt hb⟩

theorem eval_selp_some {env : Var → Option ℤ} {c a b : SymTerm} {z : ℤ}
    (h : (SymTerm.app3 .selp c a b).eval env = some z) :
    ∃ x, c.eval env = some x ∧ (if x = 1 then a.eval env else b.eval env) = some z := by
  simp only [SymTerm.eval, Option.bind_eq_bind] at h
  cases hc : c.eval env <;> simp_all

/-- A choice by a condition reads as the value chosen (only the chosen side need read as its own). -/
theorem reads_selp {env : Var → Option ℤ} {τ : Ty} {c a b : SymTerm} {p : Bool} {u v : τ.Holds 𝕜}
    (hc : Reads (𝕜 := 𝕜) env .pred c p) (ha : p = true → Reads env τ a u)
    (hb : p = false → Reads env τ b v) :
    Reads env τ (SymTerm.mk3 .selp c a b) (if p then u else v) := by
  cases τ
  all_goals
    intro z hz
    cases c
    case const x =>
      have hx := hc x (by simp [SymTerm.eval])
      simp only [SymTerm.mk3] at hz
      split_ifs at hz with h1
      · cases p
        · simp [h1] at hx
        · exact ha rfl z hz
      · cases p
        · exact hb rfl z hz
        · simp at hx; exact absurd hx h1
    all_goals
      simp only [SymTerm.mk3] at hz
      split at hz
      · -- a fast path folded (`eval_fastPath`): the choice's value
        next d hd =>
        rw [← SymTerm.eval_fastPath env hd] at hz
        obtain ⟨x, hcx, hz⟩ := eval_selp_some hz
        have hx := hc x hcx
        split_ifs at hz with h1
        · cases p
          · simp [h1] at hx
          · exact ha rfl z hz
        · cases p
          · exact hb rfl z hz
          · simp at hx; exact absurd hx h1
      · split_ifs at hz with hab
        · subst hab
          cases p
          · exact hb rfl z hz
          · exact ha rfl z hz
        · obtain ⟨x, hcx, hz⟩ := eval_selp_some hz
          have hx := hc x hcx
          split_ifs at hz with h1
          · cases p
            · simp [h1] at hx
            · exact ha rfl z hz
          · cases p
            · exact hb rfl z hz
            · simp at hx; exact absurd hx h1

theorem reads_pbin {env : Var → Option ℤ} {op : PBin} {a b : SymTerm} {p q : Bool}
    (ha : Reads (𝕜 := 𝕜) env .pred a p) (hb : Reads (𝕜 := 𝕜) env .pred b q) :
    Reads (𝕜 := 𝕜) env .pred (SymTerm.mk2 (.pbin op) a b) (match op with | .and => p && q | .or => p || q | .xor => p != q) := by
  intro z hz
  simp only [Reads] at ha hb
  unfold SymTerm.mk2 at hz
  split at hz
  · rename_i x y
    have hx := ha x (by simp [SymTerm.eval])
    have hy := hb y (by simp [SymTerm.eval])
    clear ha hb
    cases p <;> cases q <;> cases op <;> simp_all [Fn2.eval, SymTerm.eval]
  -- a pair's (not a predicate operation): none
  case h_10 => simp_all
  case h_11 => simp_all
  -- the last: no folding
  case h_12 =>
    split_ifs at hz
    all_goals first
      | (simp [SymTerm.eval] at hz; done)
      | (obtain ⟨za, zb, hza, hzb, hz⟩ := eval_app2_some hz
         have hx := ha za hza
         have hy := hb zb hzb
         clear ha hb
         cases p <;> cases q <;> cases op <;> (try simp only [Fn2.pbin.injEq] at *) <;> (try subst_vars) <;>
           simp_all [Fn2.eval])
  -- (an arm of another operation: none)
  all_goals try contradiction
  -- a unit or a zero
  all_goals
    try simp only [Fn2.pbin.injEq] at *
    subst_vars
    try have ha0 := ha 0 rfl
    try have ha1 := ha 1 rfl
    try have hb0 := hb 0 rfl
    try have hb1 := hb 1 rfl
    try have hza := ha z hz
    try have hzb := hb z hz
    clear ha hb
    try simp only [SymTerm.eval, Option.some.injEq] at *
    subst_vars
    cases p <;> cases q <;> simp at *

theorem step_setp {c : Cmp} {t : ITy} {d : Reg .pred} {a b : Operand (.bits t.width)}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.setp c t d a b) th sh = .next th' sh') :
    (r.step L (.setp c t d a b) site).Describes env th'.regs := by
  simp only [exec] at h
  -- a float without a code compared on its number: a term without a value
  have onNumber (hn : (r.opnd a).eval env = none ∨ (r.opnd b).eval env = none)
      (h : withSome (floatCodeCmp c t (th.eval a) (th.eval b)) "integer operand holds a float without exact bits"
        (fun v => Outcome.next (th.set d v).next sh) = .next th' sh') :
      (r.step L (.setp c t d a b) site).Describes env th'.regs := by
    obtain ⟨v, -, h⟩ := withSome_next h
    cases h
    exact hr.set d (Reads.of_eval_none (eval_mk2_none (by simp) hn) _)
  split_ifs at h with hf hs
  all_goals
    rcases withIntOr_next h with ⟨x, hx, h⟩ | ⟨hx, h⟩
    rotate_left
    · exact onNumber (.inl (eval_none_of_bits_none (hr.opnd hbase a) hx)) h
    rcases withIntOr_next h with ⟨y, hy, h⟩ | ⟨hy, h⟩
    rotate_left
    · exact onNumber (.inr (eval_none_of_bits_none (hr.opnd hbase b) hy)) h
    cases h
    refine hr.set d ?_
    intro z hz
    rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
    obtain ⟨za, zb, hza, hzb, hz⟩ := eval_app2_some hz
    rw [((hr.opnd hbase a) za hza).1] at hx
    rw [((hr.opnd hbase b) zb hzb).1] at hy
    cases hx; cases hy
    simp only [Fn2.eval] at hz
    simp_all

theorem step_mov {τ : Ty} {d : Reg τ} {s : Operand τ}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.mov τ d s) th sh = .next th' sh') :
    (r.step L (.mov τ d s) site).Describes env th'.regs := by
  simp only [exec] at h
  cases h
  exact hr.set d (hr.opnd hbase s)

theorem bitsOf_lt (w : Width) (z : ℤ) : bitsOf w z < 2 ^ w.bits := by
  unfold bitsOf
  have h0 := Int.emod_nonneg z (by positivity : (2 : ℤ) ^ w.bits ≠ 0)
  have h1 := Int.emod_lt_of_pos z (by positivity : (0 : ℤ) < 2 ^ w.bits)
  exact (Int.toNat_lt h0).2 (by exact_mod_cast h1)

/-- `x / y` or `x % y` of `u32` operands (below `2^32`), `y ≠ 0`: the natural numbers'. -/
theorem u32_divrem {op : IBin} {x y : ℕ} (hxy : x < 2 ^ 32) (hy : y ≠ 0) {z : ℤ}
    (h : (Fn2.ibin op ⟨.u, .w32⟩).eval x y = some z) (hop : op = .div ∨ op = .rem) :
    z = ((if op = .div then x / y else x % y : ℕ) : ℤ) := by
  have hlt : (if op = .div then x / y else x % y) < 2 ^ 32 := by
    split_ifs
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) hxy
    · exact lt_of_le_of_lt (Nat.mod_le _ _) hxy
  rcases hop with rfl | rfl <;>
    simp only [Fn2.eval, IBin.eval, ITy.read, hy, Nat.cast_eq_zero, false_and, or_false, ite_false,
      ite_true, Option.map_some, Option.some.injEq, reduceCtorEq] at h <;>
    simp only [ite_true, reduceCtorEq, ite_false] at hlt ⊢ <;>
    rw [← h] <;> simp only [Width.bits, ← Int.ofNat_tdiv, ← Int.ofNat_tmod] <;>
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)

/-- A `u32` division or remainder by a constant `c ≠ 0` of a term whose values are `a < 2^32`: its
values are `a / c` or `a % c`. -/
theorem imp_divrem {env : Var → Option ℤ} {op : IBin} {x : SymTerm} {a c : ℕ}
    (hx : ∀ z, x.eval env = some z → z = a) (ha : a < 2 ^ 32) (hc : c ≠ 0) (hop : op = .div ∨ op = .rem) :
    ∀ z, (SymTerm.mk2 (.ibin op ⟨.u, .w32⟩) x (.const c)).eval env = some z →
      z = ((if op = .div then a / c else a % c : ℕ) : ℤ) := by
  intro z hz
  rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
  obtain ⟨za, zb, hza, hzb, hz⟩ := eval_app2_some hz
  rw [hx za hza] at hz
  simp only [SymTerm.eval, Option.some.injEq] at hzb
  subst hzb
  exact u32_divrem ha hc (by exact_mod_cast hz) hop

/-- A `u32` sum of terms whose values are `a` and `b`, `a + b < 2^32`: its values are `a + b`. -/
theorem imp_add {env : Var → Option ℤ} {x y : SymTerm} {a b : ℕ}
    (hx : ∀ z, x.eval env = some z → z = a) (hy : ∀ z, y.eval env = some z → z = b) (hab : a + b < 2 ^ 32) :
    ∀ z, (SymTerm.mk2 (.ibin .add ⟨.u, .w32⟩) x y).eval env = some z → z = ((a + b : ℕ) : ℤ) := by
  intro z hz
  rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
  obtain ⟨za, zb, hza, hzb, hz⟩ := eval_app2_some hz
  rw [hx za hza, hy zb hzb] at hz
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.map_some, Option.some.injEq, Width.bits] at hz
  rw [← hz]
  push_cast
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hab)

/-- A `u32` comparison (`eq` or `lt`) of terms whose values are `a` and `b`: its values are 1 or 0. -/
theorem imp_setp {env : Var → Option ℤ} {c : Cmp} {x y : SymTerm} {a b : ℕ}
    (hx : ∀ z, x.eval env = some z → z = a) (hy : ∀ z, y.eval env = some z → z = b) :
    ∀ z, (SymTerm.mk2 (.setp c ⟨.u, .w32⟩) x y).eval env = some z → z = if c.eval (a : ℤ) (b : ℤ) then 1 else 0 := by
  intro z hz
  rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
  obtain ⟨za, zb, hza, hzb, hz⟩ := eval_app2_some hz
  rw [hx za hza, hy zb hzb] at hz
  simp only [Fn2.eval, Option.some.injEq] at hz
  simpa using hz.symm

/-- A choice (`app3 .selp`, as it is) whose condition's values are 1 (or 0): its values are its first
(or second) branch's. -/
theorem imp_selp_true {env : Var → Option ℤ} {c x y : SymTerm} {va : ℤ}
    (hc : ∀ z, c.eval env = some z → z = 1) (hx : ∀ z, x.eval env = some z → z = va) :
    ∀ z, (SymTerm.app3 .selp c x y).eval env = some z → z = va := by
  intro z hz
  simp only [SymTerm.eval] at hz
  cases hce : c.eval env with
  | none => simp [hce] at hz
  | some w => simp [hce, hc w hce] at hz; exact hx z hz

theorem imp_selp_false {env : Var → Option ℤ} {c x y : SymTerm} {vb : ℤ}
    (hc : ∀ z, c.eval env = some z → z = 0) (hy : ∀ z, y.eval env = some z → z = vb) :
    ∀ z, (SymTerm.app3 .selp c x y).eval env = some z → z = vb := by
  intro z hz
  simp only [SymTerm.eval] at hz
  cases hce : c.eval env with
  | none => simp [hce] at hz
  | some w => simp [hce, hc w hce] at hz; exact hy z hz

/-- A `u32` product by a constant, or difference with a constant, of a term whose values are `a`, the
result in `[0, 2^32)`: its values are the natural numbers'. -/
theorem imp_mulc {env : Var → Option ℤ} {x : SymTerm} {a k : ℕ} (hx : ∀ z, x.eval env = some z → z = a)
    (hak : a * k < 2 ^ 32) : ∀ z, (SymTerm.mk2 (.ibin .mulLo ⟨.u, .w32⟩) x (.const k)).eval env = some z → z = ((a * k : ℕ) : ℤ) := by
  intro z hz
  rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
  obtain ⟨za, zb, hza, hzb, hz⟩ := eval_app2_some hz
  rw [hx za hza] at hz
  simp only [SymTerm.eval, Option.some.injEq] at hzb; subst hzb
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.map_some, Option.some.injEq, Width.bits] at hz
  rw [← hz]; push_cast
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hak)

theorem imp_subc {env : Var → Option ℤ} {x : SymTerm} {a k : ℕ} (hx : ∀ z, x.eval env = some z → z = a)
    (hka : k ≤ a) (ha : a < 2 ^ 32) : ∀ z, (SymTerm.mk2 (.ibin .sub ⟨.u, .w32⟩) x (.const k)).eval env = some z → z = ((a - k : ℕ) : ℤ) := by
  intro z hz
  rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
  obtain ⟨za, zb, hza, hzb, hz⟩ := eval_app2_some hz
  rw [hx za hza] at hz
  simp only [SymTerm.eval, Option.some.injEq] at hzb; subst hzb
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.map_some, Option.some.injEq, Width.bits, reduceCtorEq, ↓reduceIte] at hz
  rw [← hz, ← Nat.cast_sub hka]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (lt_of_le_of_lt (Nat.sub_le _ _) ha))

/-- A cluster's first index along an axis as its term shows it (`clusterBaseTerm`): the variable's value
`a`, a multiple of the extent `c`. -/
theorem imp_clusterBase {env : Var → Option ℤ} {v : SymTerm} {a c : ℕ} (hv : ∀ z, v.eval env = some z → z = a)
    (ha : a < 2 ^ 32) (hac : a % c = 0) : ∀ z, (clusterBaseTerm v c).eval env = some z → z = a := by
  unfold clusterBaseTerm
  split_ifs with hc
  · exact hv
  · have e1 := imp_divrem (op := .div) hv ha (by omega : c ≠ 0) (Or.inl rfl)
    simp only [ite_true] at e1
    have hmul : a / c * c = a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hac)
    have e2 := imp_mulc (k := c) e1 (by rw [hmul]; exact ha)
    intro z hz
    rw [e2 z hz, hmul]

/-- The thread's rank's term (`rankTerm`) has its rank's value. -/
theorem imp_rank (hL : ThreadEnv L tid env) : ∀ z, (rankTerm L).eval env = some z → z = L.rankOf tid := by
  have htid : ∀ z, (SymTerm.var .tid).eval env = some z → z = tid := fun z hz => hL.tidVal z (by simpa [SymTerm.eval] using hz)
  unfold rankTerm Launch.rankOf
  split
  · rename_i hcl
    have hct : 0 < L.ctaThreads := by
      simp only [Launch.clustered, Bool.and_eq_true, decide_eq_true_eq] at hcl; exact hcl.2
    simpa using imp_divrem htid hL.tidFits hct.ne' (Or.inl rfl)
  · intro z hz; simpa [SymTerm.eval] using hz.symm

theorem rank_lt (hL : ThreadEnv L tid env) (hcl : L.clustered = true) : L.rankOf tid < L.cluster.size := by
  have hct : 0 < L.ctaThreads := by
    simp only [Launch.clustered, Bool.and_eq_true, decide_eq_true_eq] at hcl; exact hcl.2
  obtain ⟨d, hn⟩ : ∃ d, L.ntid = some d := by
    simp only [Launch.ctaThreads] at hct
    cases h : L.ntid with
    | none => simp [h] at hct
    | some d => exact ⟨d, rfl⟩
  have hin := hL.tidInCta d hn
  have hctd : L.ctaThreads = d.x * d.y * d.z := by simp [Launch.ctaThreads, hn, Dim3.size]
  simp only [Launch.rankOf, hcl, ite_true] at hin ⊢
  rw [hctd]
  exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hin)

/-- `mapa`'s term (`mapaTerm`) in a cluster of CTAs has `Launch.mapa`'s value: `a`'s offset at rank
`r`, `r · 2^24 + a % 2^24` (below `2^32`: at most 16 CTAs). -/
theorem reads_mapa (hL : ThreadEnv L tid env) (hcl : L.clustered = true) {A R : SymTerm} {a r m : ℕ}
    (hA : ∀ z, A.eval env = some z → z = a) (hR : ∀ z, R.eval env = some z → z = r)
    (ha32 : a < 2 ^ 32) (hm : L.mapa tid a r = some m) :
    Reads env B32 (mapaTerm L A R) (Val.int ((m : ℤ) % 2 ^ Width.w32.bits) : Val 𝕜) := by
  have hK := hL.clusterFits hcl
  simp only [Launch.mapa, hcl, Bool.not_true, Bool.false_eq_true, ite_false] at hm
  by_cases hrK : L.cluster.size ≤ r
  · simp [hrK] at hm
  rw [if_neg hrK] at hm
  have hr16 : r < 16 := by omega
  cases hc : L.sharedCell tid true a with
  | none => simp [hc] at hm
  | some c =>
  simp only [hc, Option.map_some, Option.some.injEq] at hm
  -- a shared address is its cell
  have hca : c = a := by
    simp only [Launch.sharedCell, hcl, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hc
    split_ifs at hc
    · exact (Option.some.inj hc).symm
  subst hca hm
  have hm32 : r * 2 ^ 24 + c % 2 ^ 24 < 2 ^ 32 := by omega
  apply reads_int
  intro z hz
  rw [Int.emod_eq_of_lt (by positivity) (by simp only [Width.bits]; exact_mod_cast hm32)]
  simp only [mapaTerm, hcl, ite_true] at hz
  have hlo := imp_divrem (op := .rem) hA ha32 (by norm_num : (2 ^ 24 : ℕ) ≠ 0) (Or.inr rfl)
  simp only [ite_false, reduceCtorEq] at hlo
  have hr24 : r * 2 ^ 24 < 2 ^ 32 := lt_of_le_of_lt (Nat.le_add_right _ _) hm32
  have hhi := imp_mulc (k := 2 ^ 24) hR hr24
  exact imp_add hhi hlo hm32 z hz

theorem step_mapa (hL : ThreadEnv L tid env) {d : Reg B32} {a rank : Operand B32}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.mapa d a rank) th sh = .next th' sh') :
    (r.step L (.mapa d a rank) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨k, hk, h⟩ := withInt_next h
  by_cases hcl : L.clustered = true
  · -- in a cluster of CTAs: `Launch.mapa`'s address, `mapaTerm`'s value
    simp only [hcl, Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨za, hza, h⟩ := withInt_next h
    obtain ⟨m, hm, h⟩ := withSome_next h
    cases h
    simp only [SymRegs.step]
    -- an operand's term, where it has a value, its bits (`bitsOf`: in range)
    have byBits {o : Operand B32} {zo : ℤ} (hzo : (th.eval o).bits? .w32 = some zo) :
        ∀ z, (r.opnd o).eval env = some z → z = (bitsOf .w32 zo : ℕ) := fun z hz => by
      obtain ⟨hb, hf⟩ := hr.opnd hbase o z hz
      rw [hzo] at hb; cases hb
      obtain ⟨h0, h1⟩ := Val.Fits.bits_lt hf hzo
      simp only [bitsOf, Width.bits] at h1 ⊢
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_eq_of_lt h0 h1]
    exact hr.set d (reads_mapa hL hcl (byBits hza) (byBits hk) (by simpa [Width.bits] using bitsOf_lt .w32 za) hm)
  · simp only [Bool.not_eq_true] at hcl
    simp only [hcl, Bool.not_false, ite_true] at h
    simp only [SymRegs.step, mapaTerm, hcl, Bool.false_eq_true, ite_false]
    split at h
    · cases h
    · cases h
      exact hr.set d (hr.opnd hbase a)

theorem step_selp {t : ITy} {d : Reg (.bits t.width)} {a b : Operand (.bits t.width)} {c : Operand .pred}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.selp t d a b c) th sh = .next th' sh') :
    (r.step L (.selp t d a b c) site).Describes env th'.regs := by
  simp only [exec] at h
  cases h
  exact hr.set d (reads_selp (hr.opnd hbase c) (fun _ => hr.opnd hbase a) (fun _ => hr.opnd hbase b))

theorem step_pbin {op : PBin} {d : Reg .pred} {a b : Operand .pred}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.pbin op d a b) th sh = .next th' sh') :
    (r.step L (.pbin op d a b) site).Describes env th'.regs := by
  simp only [exec] at h
  cases h
  exact hr.set d (reads_pbin (hr.opnd hbase a) (hr.opnd hbase b))

theorem step_pnot {d : Reg .pred} {a : Operand .pred}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.pnot d a) th sh = .next th' sh') :
    (r.step L (.pnot d a) site).Describes env th'.regs := by
  simp only [exec] at h
  cases h
  refine hr.set d ?_
  intro z hz
  rw [SymTerm.eval_mk1] at hz
  obtain ⟨za, hza, hz⟩ := eval_app1_some hz
  have := (hr.opnd hbase a) za hza
  cases hp : th.eval a <;> simp_all [Fn1.evalIn, Fn1.eval]

theorem step_cvtaToGlobal {d : Reg B64} {s : Operand B64}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.cvtaToGlobal d s) th sh = .next th' sh') :
    (r.step L (.cvtaToGlobal d s) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨x, hx, h⟩ := withInt_next h
  cases h
  exact hr.set d (reads_of_bits (hr.opnd hbase s) hx)

theorem step_cvtaParam {d : Reg B64} {s : Operand B64}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.cvtaParam d s) th sh = .next th' sh') :
    (r.step L (.cvtaParam d s) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨x, hx, h⟩ := withInt_next h
  cases h
  exact hr.set d (reads_of_bits (hr.opnd hbase s) hx)

/-- The shared window's base term (`sharedWindowTerm`), where it has a value, has the base's (modulo
`2^64`). -/
theorem eval_sharedWindowTerm (hL : ThreadEnv L tid env) {z : ℤ} (hz : sharedWindowTerm.eval env = some z) :
    z = (L.sharedWindow : ℤ) % 2 ^ 64 := by
  simp only [sharedWindowTerm] at hz
  rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
  obtain ⟨zh, zk, hzh, hzk, hz⟩ := eval_app2_some hz
  simp only [SymTerm.eval] at hzh hzk
  cases hzk
  rw [hL.windowVal zh hzh] at hz
  simp only [Fn2.eval, Width.bits, Option.some.injEq] at hz
  rw [← hz, Launch.sharedWindow]
  push_cast
  rfl

theorem step_cvtaShared (hL : ThreadEnv L tid env) {d : Reg B64} {s : Operand B64}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.cvtaShared d s) th sh = .next th' sh') :
    (r.step L (.cvtaShared d s) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨x, hx, h⟩ := withInt_next h
  cases h
  refine hr.set d (reads_int ?_)
  intro z hz
  rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
  obtain ⟨zw, zs, hzw, hzs, hz⟩ := eval_app2_some hz
  obtain ⟨bs, fs⟩ := (hr.opnd hbase s) zs hzs
  rw [bs] at hx
  cases hx
  have hw := eval_sharedWindowTerm hL hzw
  simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq,
    reduceCtorEq, ite_false] at hz
  subst hw
  rw [← hz]
  simp only [Width.bits]
  omega

theorem step_cvtaToShared (hL : ThreadEnv L tid env) {d : Reg B64} {s : Operand B64}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.cvtaToShared d s) th sh = .next th' sh') :
    (r.step L (.cvtaToShared d s) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨x, hx, h⟩ := withInt_next h
  split_ifs at h with hin
  cases h
  refine hr.set d (reads_int ?_)
  intro z hz
  rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
  obtain ⟨zs, zw, hzs, hzw, hz⟩ := eval_app2_some hz
  obtain ⟨bs, fs⟩ := (hr.opnd hbase s) zs hzs
  have hfit := fs.bits_lt bs
  rw [bs] at hx
  cases hx
  have hw := eval_sharedWindowTerm hL hzw
  simp only [Fn2.eval, IBin.eval, ITy.read, ITy.width, Width.bits, Option.map_some, Option.some.injEq,
    reduceCtorEq, if_false] at hz
  subst hw
  rw [← hz]
  simp only [Width.bits] at hfit hin ⊢
  omega

theorem step_ibin {op : IBin} {t : ITy} {d : Reg (.bits t.width)} {a b : Operand (.bits t.width)}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.ibin op t d a b) th sh = .next th' sh') :
    (r.step L (.ibin op t d a b) site).Describes env th'.regs := by
  simp only [exec] at h
  split at h
  · -- `or` half by half
    rename_i v hv
    cases h
    refine hr.set d ?_
    intro z hz
    rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
    obtain ⟨za, zb, hza, hzb, hz⟩ := eval_app2_some hz
    obtain ⟨ba, fa⟩ := (hr.opnd hbase a) za hza
    obtain ⟨bb, fb⟩ := (hr.opnd hbase b) zb hzb
    split at hv
    · cases hv
    · split_ifs at hv with hor
      subst hor
      obtain ⟨hbits, hfits⟩ := orHalves_reads ba fa bb fb hv
      refine ⟨?_, hfits⟩
      rw [hbits]
      simp only [Fn2.eval, IBin.eval, bitsOf_read, Option.map_some, Option.some.injEq] at hz
      rw [← hz, Int.emod_eq_of_lt (by positivity)]
      exact_mod_cast Nat.or_lt_two_pow (bitsOf_lt _ _) (bitsOf_lt _ _)
  · -- floats without a code, lane by lane: a term without a value
    have lanes (hn : (r.opnd a).eval env = none ∨ (r.opnd b).eval env = none)
        (h : withSome (laneBin op t.width (th.eval a) (th.eval b)) "integer operand holds a float without exact bits"
          (fun v => Outcome.next (th.set d v).next sh) = .next th' sh') :
        (r.step L (.ibin op t d a b) site).Describes env th'.regs := by
      obtain ⟨v, -, h⟩ := withSome_next h
      cases h
      exact hr.set d (Reads.of_eval_none (eval_mk2_none (by simp) hn) _)
    rcases withIntOr_next h with ⟨x, hx, h⟩ | ⟨hx, h⟩
    · rcases withIntOr_next h with ⟨y, hy, h⟩ | ⟨hy, h⟩
      · obtain ⟨c, hc, h⟩ := withSome_next h
        cases h
        exact hr.set d (reads_bin (by simp) (hr.opnd hbase a) (hr.opnd hbase b) hx hy (by simp [Fn2.eval, hc]))
      · exact lanes (.inr (eval_none_of_bits_none (hr.opnd hbase b) hy)) h
    · exact lanes (.inl (eval_none_of_bits_none (hr.opnd hbase a) hx)) h

theorem step_shl {t : ITy} {d : Reg (.bits t.width)} {a : Operand (.bits t.width)} {n : Operand B32}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.shl t d a n) th sh = .next th' sh') :
    (r.step L (.shl t d a n) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨k, hk, h⟩ := withInt_next h
  have byBits : (withIntOr th a (withSome (laneShift true t.width (th.eval a) k.toNat)
        "integer operand holds a float without exact bits" fun v => Outcome.next (th.set d v).next sh)
        fun x => Outcome.next (th.setInt d (x * 2 ^ (min k.toNat t.width.bits))).next sh) =
      .next th' sh' → (r.step L (.shl t d a n) site).Describes env th'.regs := by
    intro h
    rcases withIntOr_next h with ⟨x, hx, h⟩ | ⟨hx, h⟩
    · cases h
      exact hr.set d (reads_bin (by simp) (hr.opnd hbase a) (hr.opnd hbase n) hx hk (by simp [Fn2.eval]))
    · -- a float without a code, by whole lanes: a term without a value
      obtain ⟨v, -, h⟩ := withSome_next h
      cases h
      exact hr.set d (Reads.of_eval_none (eval_mk2_none (by simp) (.inl (eval_none_of_bits_none (hr.opnd hbase a) hx))) _)
  split at h
  · rename_i lo f fv hv h0 heqa heqh
    split_ifs at h with hkh
    · cases h
      refine hr.set d ?_
      intro z hz
      rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
      obtain ⟨za, zn, hza, hzn, hz⟩ := eval_app2_some hz
      obtain ⟨ba, fa⟩ := (hr.opnd hbase a) za hza
      rw [((hr.opnd hbase n) zn hzn).1] at hk
      cases hk
      rw [heqa] at ba fa
      obtain ⟨h', hh', flo, fhv⟩ := fa
      obtain ⟨h'', lb, hb', hh'', hl, hb, rfl⟩ := Val.bits_pair ba
      rw [heqh] at hh' hh''
      cases hh'; cases hh''
      have hW := Width.half_bits heqh
      have hlt : h0.bits < t.width.bits := by rw [hW]; cases h0 <;> simp [Width.bits]
      simp only [Fn2.eval, hkh, Int.toNat_natCast, min_eq_left hlt.le, Option.some.injEq] at hz
      subst hz
      have rl := flo.bits_lt hl
      refine ⟨?_, ⟨h0, heqh, ⟨le_refl 0, by positivity⟩, flo⟩⟩
      rw [Val.bits_pair_eq heqh (a := 0) rfl hl]
      set H : ℤ := 2 ^ h0.bits
      have hH : 0 < H := by positivity
      have hW' : (2 : ℤ) ^ t.width.bits = H * H := by rw [hW, two_mul, pow_add]
      rw [hW', Int.emod_eq_of_lt rl.1 rl.2, Int.zero_emod, zero_add]
      have : (lb + hb' % H * H) * H = lb * H + (hb' % H) * (H * H) := by ring
      rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (mul_nonneg rl.1 hH.le) (by nlinarith)]
    · exact byBits h
  · exact byBits h

theorem _root_.PtxSem.Semantics.PackTy.whole_half (p : PackTy) : p.whole.half? = some p.part := by cases p <;> rfl

theorem step_pack {p : PackTy} {d : Reg (.bits p.whole)} {lo hi : Operand (.bits p.part)}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.pack p d lo hi) th sh = .next th' sh') :
    (r.step L (.pack p d lo hi) site).Describes env th'.regs := by
  simp only [exec] at h
  cases h
  refine hr.set d ?_
  intro z hz
  rw [SymTerm.eval_mkPack] at hz
  obtain ⟨zl, zh, hzl, hzh, hz⟩ := eval_app2_some hz
  obtain ⟨bl, fl⟩ := (hr.opnd hbase lo) zl hzl
  obtain ⟨bh, fh⟩ := (hr.opnd hbase hi) zh hzh
  simp only [Fn2.eval, Option.some.injEq] at hz
  subst hz
  refine ⟨?_, ⟨p.part, p.whole_half, fl, fh⟩⟩
  simp [Val.bits?, p.whole_half, bl, bh]

theorem step_unpack {p : PackTy} {lo hi : Option (Reg (.bits p.part))} {s : Operand (.bits p.whole)}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.unpack p lo hi s) th sh = .next th' sh') :
    (r.step L (.unpack p lo hi s) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨l, hl, h⟩ := withSome_next h
  obtain ⟨u, hu, h⟩ := withSome_next h
  cases h
  have rd (q : Bool) (c : Val 𝕜) (hc : (th.eval s).half p.part q = some c) :
      Reads env (.bits p.part) (SymTerm.mk1 (if q then .hi p else .lo p) (r.opnd s)) c := by
    intro z hz
    rw [SymTerm.eval_mk1] at hz
    obtain ⟨zs, hzs, hz⟩ := eval_app1_some hz (by intro w hw; cases q <;> cases hw)
    obtain ⟨bs, fs⟩ := (hr.opnd hbase s) zs hzs
    obtain ⟨bc, fc⟩ := Val.half_reads p.whole_half bs fs hc
    cases q <;> simp_all [Fn1.evalIn, Fn1.eval]
  have rl := rd false l hl
  have ru := rd true u hu
  simp only [Bool.false_eq_true, ite_false, ite_true] at rl ru
  cases lo <;> cases hi <;> simp only [SymRegs.step, Thread.setOpt, Thread.set, Thread.next]
  · exact hr
  · exact hr.set _ ru
  · exact hr.set _ rl
  · exact (hr.set _ rl).set _ ru

/-- A special register's term has its value. -/
theorem reads_sreg (hL : ThreadEnv L tid env) {s : SReg} (hw : s.width = .w32) {v : Nat}
    (hv : L.sreg tid s = some v) :
    Reads env B32 (sregTerm L s) (Val.int ((v : ℤ) % 2 ^ Width.w32.bits) : Val 𝕜) := by
  apply reads_int
  intro z hz
  have hv32 : v < 2 ^ 32 := by simpa [hw, Width.bits] using hL.sregFits s v hv
  have h32 : ((v : ℤ) % 2 ^ Width.w32.bits) = v :=
    Int.emod_eq_of_lt (by positivity) (by simp only [Width.bits]; exact_mod_cast hv32)
  rw [h32]
  have h0 := hL.tidFits
  have htid : ∀ z, (SymTerm.var .tid).eval env = some z → z = tid := fun z hz => hL.tidVal z (by simpa [SymTerm.eval] using hz)
  -- a special register's own variable: the value it stands for (`Launch.sregVar`)
  have byVar (r : SReg) {z' : ℤ} (hz' : (SymTerm.var (.sreg r)).eval env = some z') :
      (L.sregVar tid r).map (fun v => (v : ℤ)) = some z' :=
    hL.sregVal r z' (by simpa [SymTerm.eval] using hz')
  -- the thread's index in its CTA, its CTA's rank, as terms
  have hct (hcl : L.clustered = true) : 0 < L.ctaThreads := by
    simp only [Launch.clustered, Bool.and_eq_true, decide_eq_true_eq] at hcl; exact hcl.2
  have hloc : ∀ z, (localTidTerm L).eval env = some z → z = L.localTid tid := by
    unfold localTidTerm Launch.localTid
    split
    · rename_i hcl
      simpa using imp_divrem htid h0 (hct hcl).ne' (Or.inr rfl)
    · exact htid
  have hrank : ∀ z, (rankTerm L).eval env = some z → z = L.rankOf tid := by
    unfold rankTerm Launch.rankOf
    split
    · rename_i hcl
      simpa using imp_divrem htid h0 (hct hcl).ne' (Or.inl rfl)
    · intro z hz; simpa [SymTerm.eval] using hz.symm
  have hlocFits : L.localTid tid < 2 ^ 32 := by
    unfold Launch.localTid; split
    · exact lt_of_le_of_lt (Nat.mod_le _ _) h0
    · exact h0
  have hrankFits : L.rankOf tid < 2 ^ 32 := by
    unfold Launch.rankOf; split
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) h0
    · norm_num
  have hlocLt (d : Dim3) (hn : L.ntid = some d) : L.localTid tid < d.x * d.y * d.z := by
    have hin := hL.tidInCta d hn
    have hctd : L.ctaThreads = d.x * d.y * d.z := by simp [Launch.ctaThreads, hn, Dim3.size]
    unfold Launch.localTid; split
    · rename_i hcl; rw [← hctd]; exact Nat.mod_lt _ (hct hcl)
    · rename_i hcl; simpa [hcl] using hin
  -- the cluster's extent: no axis 0 in a cluster of more than one CTA; a rank below its size
  have hcs (hcl : L.clustered = true) : L.cluster.x ≠ 0 ∧ L.cluster.y ≠ 0 ∧ L.cluster.z ≠ 0 := by
    simp only [Launch.clustered, Bool.and_eq_true, decide_eq_true_eq, Dim3.size] at hcl
    refine ⟨?_, ?_, ?_⟩ <;> intro h0' <;> simp [h0'] at hcl
  have hrankLt (hcl : L.clustered = true) : L.rankOf tid < L.cluster.size := by
    obtain ⟨d, hn⟩ : ∃ d, L.ntid = some d := by
      have := hct hcl; simp only [Launch.ctaThreads] at this
      cases h : L.ntid with
      | none => simp [h] at this
      | some d => exact ⟨d, rfl⟩
    have hin := hL.tidInCta d hn
    have hctd : L.ctaThreads = d.x * d.y * d.z := by simp [Launch.ctaThreads, hn, Dim3.size]
    simp only [Launch.rankOf, hcl, ite_true, if_true] at hin ⊢
    rw [hctd]
    exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hin)
  cases s
  case tidX =>
    simp only [Launch.sreg, Option.some.injEq] at hv
    cases hn : L.ntid with
    | none =>
      simp only [hn] at hv; subst hv; simp only [sregTerm, hn] at hz
      have hcl : L.clustered = false := by simp [Launch.clustered, Launch.ctaThreads, hn]
      simpa [Launch.localTid, hcl] using hloc z hz
    | some d =>
      simp only [hn] at hv; subst hv
      simp only [sregTerm, hn] at hz
      have hlt := hlocLt d hn
      split_ifs at hz with h1
      · rw [hloc z hz, Nat.mod_eq_of_lt (by rw [Nat.mul_assoc, h1, Nat.mul_one] at hlt; exact hlt)]
      · have hx0 : d.x ≠ 0 := by rintro h; simp [h] at hlt
        simpa using imp_divrem hloc hlocFits hx0 (Or.inr rfl) z hz
  case tidY =>
    simp only [Launch.sreg, Option.some.injEq] at hv
    cases hn : L.ntid with
    | none => simp only [hn] at hv; subst hv; simp only [sregTerm, hn, SymTerm.eval, Option.some.injEq] at hz; rw [← hz]; rfl
    | some d =>
      simp only [hn] at hv; subst hv
      simp only [sregTerm, hn] at hz
      have hlt := hlocLt d hn
      split_ifs at hz with h1
      · simp only [SymTerm.eval, Option.some.injEq] at hz; rw [← hz, h1, Nat.mod_one]; rfl
      · have hx0 : d.x ≠ 0 := by rintro h; simp [h] at hlt
        have hy0 : d.y ≠ 0 := by rintro h; simp [h] at hlt
        have e1 := imp_divrem hloc hlocFits hx0 (Or.inl rfl)
        simp only [ite_true] at e1
        simpa using imp_divrem e1 (lt_of_le_of_lt (Nat.div_le_self _ _) hlocFits) hy0 (Or.inr rfl) z hz
  case tidZ =>
    simp only [Launch.sreg, Option.some.injEq] at hv
    cases hn : L.ntid with
    | none => simp only [hn] at hv; subst hv; simp only [sregTerm, hn, SymTerm.eval, Option.some.injEq] at hz; rw [← hz]; rfl
    | some d =>
      simp only [hn] at hv; subst hv
      simp only [sregTerm, hn] at hz
      have hlt := hlocLt d hn
      split_ifs at hz with h1
      · simp only [SymTerm.eval, Option.some.injEq] at hz
        rw [← hz, Nat.div_eq_of_lt (by rw [h1, Nat.mul_one] at hlt; exact hlt)]; rfl
      · have hxy : d.x * d.y ≠ 0 := by rintro h; simp [h] at hlt
        simpa using imp_divrem hloc hlocFits hxy (Or.inl rfl) z hz
  case laneid =>
    simp only [Launch.sreg, Option.some.injEq] at hv; subst hv
    simp only [sregTerm] at hz
    simpa using imp_divrem hloc hlocFits (by norm_num) (Or.inr rfl) z hz
  case clusterCtarank =>
    simp only [Launch.sreg, Option.some.injEq] at hv; subst hv
    simp only [sregTerm] at hz; exact hrank z hz
  case clusterCtaidX | clusterCtaidY | clusterCtaidZ =>
    simp only [Launch.sreg, Option.some.injEq] at hv; subst hv
    simp only [sregTerm] at hz
    split_ifs at hz with hcl
    · obtain ⟨hx, hy, hz'⟩ := hcs hcl
      have hr := hrankLt hcl
      first
        | (have e1 := imp_divrem hrank hrankFits (by norm_num : (1 : ℕ) ≠ 0) (Or.inl rfl)
           simp only [ite_true, Nat.div_one] at e1
           simpa [Dim3.pos] using imp_divrem e1 hrankFits hx (Or.inr rfl) z hz)
        | (have e1 := imp_divrem hrank hrankFits hx (Or.inl rfl)
           simp only [ite_true] at e1
           simpa [Dim3.pos] using imp_divrem e1 (lt_of_le_of_lt (Nat.div_le_self _ _) hrankFits) hy (Or.inr rfl) z hz)
        | (have hxy : L.cluster.x * L.cluster.y ≠ 0 := Nat.mul_ne_zero hx hy
           have e1 := imp_divrem hrank hrankFits hxy (Or.inl rfl)
           simp only [ite_true] at e1
           rw [imp_divrem e1 (lt_of_le_of_lt (Nat.div_le_self _ _) hrankFits) hz' (Or.inr rfl) z hz]
           simp only [ite_false, reduceCtorEq, Dim3.pos]
           rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by simpa [Dim3.size, Nat.mul_comm, Nat.mul_assoc] using hr))])
    · simp only [SymTerm.eval, Option.some.injEq] at hz
      simp [← hz, Launch.rankOf, Bool.not_eq_true _ ▸ hcl, Dim3.pos]
  case clusterNctarank | clusterNctaidX | clusterNctaidY | clusterNctaidZ =>
    simp only [sregTerm, SymTerm.eval, Option.some.injEq] at hz
    simp only [Launch.sreg, Option.some.injEq] at hv
    subst hz hv; rfl
  case ctaidX | ctaidY | ctaidZ =>
    simp only [sregTerm] at hz
    split_ifs at hz with hcl
    · obtain ⟨hx, hy, hz'⟩ := hcs hcl
      have hb (r : SReg) (base : Nat) (hr : L.sregVar tid r = some base) : ∀ z, (SymTerm.var (.sreg r)).eval env = some z → z = base :=
        fun z hz => by simpa [hr] using (byVar r hz).symm
      simp only [Launch.sreg, Option.some.injEq] at hv
      subst hv
      first
        | (have e1 := imp_divrem hrank hrankFits (by norm_num : (1 : ℕ) ≠ 0) (Or.inl rfl)
           simp only [ite_true, Nat.div_one] at e1
           have e2 := imp_divrem e1 hrankFits hx (Or.inr rfl)
           simp only [ite_false, reduceCtorEq] at e2
           simpa [Dim3.pos] using imp_add (imp_clusterBase (hb .ctaidX L.ctaid.x (by simp [Launch.sregVar, hcl])) (lt_of_le_of_lt (Nat.le_add_right _ _) hv32) (hL.clusterAligned hcl).1) e2 (by simpa [Dim3.pos] using hv32) z hz)
        | (have e1 := imp_divrem hrank hrankFits hx (Or.inl rfl)
           simp only [ite_true] at e1
           have e2 := imp_divrem e1 (lt_of_le_of_lt (Nat.div_le_self _ _) hrankFits) hy (Or.inr rfl)
           simp only [ite_false, reduceCtorEq] at e2
           simpa [Dim3.pos] using imp_add (imp_clusterBase (hb .ctaidY L.ctaid.y (by simp [Launch.sregVar, hcl])) (lt_of_le_of_lt (Nat.le_add_right _ _) hv32) (hL.clusterAligned hcl).2.1) e2 (by simpa [Dim3.pos] using hv32) z hz)
        | (have hxy : L.cluster.x * L.cluster.y ≠ 0 := Nat.mul_ne_zero hx hy
           have hr := hrankLt hcl
           have e1 := imp_divrem hrank hrankFits hxy (Or.inl rfl)
           simp only [ite_true] at e1
           have e2 := imp_divrem e1 (lt_of_le_of_lt (Nat.div_le_self _ _) hrankFits) hz' (Or.inr rfl)
           simp only [ite_false, reduceCtorEq] at e2
           rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by simpa [Dim3.size, Nat.mul_comm, Nat.mul_assoc] using hr))] at e2
           simpa [Dim3.pos] using imp_add (imp_clusterBase (hb .ctaidZ L.ctaid.z (by simp [Launch.sregVar, hcl])) (lt_of_le_of_lt (Nat.le_add_right _ _) hv32) (hL.clusterAligned hcl).2.2) e2 (by simpa [Dim3.pos] using hv32) z hz)
    · have := byVar _ hz
      simp [Launch.sregVar, hcl, hv] at this
      exact this.symm
  case clusteridX | clusteridY | clusteridZ | nclusteridX | nclusteridY | nclusteridZ =>
    simp only [sregTerm] at hz
    -- the variable's value: the cluster's first CTA's index (or the grid's extent), its register below 2^32
    first
      | (have hb : ∀ z, (SymTerm.var (.sreg .ctaidX)).eval env = some z → z = L.ctaid.x := fun z hz => by
          have := byVar .ctaidX hz
          unfold Launch.sregVar at this; split at this
          · simpa using this.symm
          · simp [Launch.sreg, Launch.rankOf, *, Dim3.pos] at this; omega
         have hfit : L.ctaid.x < 2 ^ 32 := by
           have := hL.sregFits .ctaidX _ rfl; simp [SReg.width, Width.bits] at this; omega
         simp only [Launch.sreg, Option.some.injEq] at hv; subst hv
         by_cases hc : L.cluster.x = 0
         · rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
           obtain ⟨za, zb, -, hzb, hz⟩ := eval_app2_some hz
           simp only [SymTerm.eval, Option.some.injEq] at hzb; subst hzb
           simp [Fn2.eval, IBin.eval, hc] at hz
         · simpa using imp_divrem hb hfit hc (Or.inl rfl) z hz)
      | (simp only [Launch.sreg, Option.some.injEq] at hv; subst hv
         rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hz
         obtain ⟨za, zb, hza, hzb, hz⟩ := eval_app2_some hz
         sorry)
  case ntidX | ntidY | ntidZ =>
    cases hn : L.ntid with
    | none =>
      simp only [sregTerm, hn] at hz
      have := byVar _ hz
      simp [Launch.sregVar, hv] at this
      exact this.symm
    | some d =>
      simp only [Launch.sreg, hn, Option.map_some, Option.some.injEq] at hv
      simp only [sregTerm, hn, SymTerm.eval, Option.some.injEq] at hz
      rw [← hz, ← hv]
  case nctaidX | nctaidY | nctaidZ =>
    simp only [sregTerm] at hz
    have := byVar _ hz
    simp [Launch.sregVar, hv] at this
    exact this.symm
  case gridid => simp [SReg.width] at hw

theorem step_movSReg (hL : ThreadEnv L tid env) {d : Reg B32} {s : SReg}
    (hr : r.Describes env th.regs) (h : exec L tid (.movSReg d s) th sh = .next th' sh') :
    (r.step L (.movSReg d s) site).Describes env th'.regs := by
  simp only [exec] at h
  split_ifs at h with hw
  · obtain ⟨v, hv, h⟩ := withSome_next h
    cases h
    exact hr.set d (reads_sreg hL hw hv)

/-- A 64-bit special register's term (`%gridid`, its variable) reads as its value. -/
theorem reads_sreg64 (hL : ThreadEnv L tid env) {s : SReg} (hw : s.width = .w64) {v : Nat}
    (hv : L.sreg tid s = some v) :
    Reads env B64 (sregTerm L s) (Val.int ((v : ℤ) % 2 ^ Width.w64.bits) : Val 𝕜) := by
  cases s <;> simp only [SReg.width, reduceCtorEq] at hw
  apply reads_int
  intro z hz
  have hv64 : v < 2 ^ 64 := by simpa [SReg.width, Width.bits] using hL.sregFits .gridid v hv
  simp only [sregTerm, SymTerm.eval] at hz
  have hvz : (v : ℤ) = z := by simpa [Launch.sregVar, hv] using hL.sregVal .gridid z hz
  rw [← hvz, Int.emod_eq_of_lt (by positivity) (by simp only [Width.bits]; exact_mod_cast hv64)]

theorem step_movSReg64 (hL : ThreadEnv L tid env) {d : Reg B64} {s : SReg}
    (hr : r.Describes env th.regs) (h : exec L tid (.movSReg64 d s) th sh = .next th' sh') :
    (r.step L (.movSReg64 d s) site).Describes env th'.regs := by
  simp only [exec] at h
  split_ifs at h with hw
  · obtain ⟨v, hv, h⟩ := withSome_next h
    cases h
    exact hr.set d (reads_sreg64 hL hw hv)

/-- An address's term, where it has a value, has the address's. -/
theorem addr_reads (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) {w : Width} (a : Address (.bits w)) {p : ℤ}
    (hp : (r.addr a).eval env = some p) {p₀ : Addr} (h₀ : th.addr? a = some p₀)
    (hw64 : w.bits ≤ Width.w64.bits := by decide) : (p₀ : ℤ) = p := by
  have hW : (0 : ℤ) < 2 ^ w.bits := by positivity
  cases a with
  | reg x off =>
    simp only [Thread.addr?, Thread.int?, Option.map_eq_some_iff] at h₀
    obtain ⟨z, hz, rfl⟩ := h₀
    split at hz
    · rename_i z' hv
      cases hz
      simp only [SymRegs.addr] at hp
      split_ifs at hp with hoff
      · obtain ⟨hb, hf⟩ := hr (.bits w) x.idx p hp
        simp only [Thread.eval] at hv
        rw [show (⟨x.idx⟩ : Reg (.bits w)) = x from rfl, hv] at hb hf
        simp only [Val.bits?, Option.some.injEq] at hb
        subst hb hoff
        simp only [add_zero, Int.emod_eq_of_lt hf.1 hf.2, Int.toNat_of_nonneg hf.1]
      · rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hp
        obtain ⟨za, zb, hza, hzb, hp⟩ := eval_app2_some hp
        obtain ⟨hb, hf⟩ := hr (.bits w) x.idx za hza
        simp only [Thread.eval] at hv
        rw [show (⟨x.idx⟩ : Reg (.bits w)) = x from rfl, hv] at hb
        simp only [Val.bits?, Option.some.injEq] at hb
        simp only [SymTerm.eval, Option.some.injEq] at hzb
        subst hb hzb
        simp only [Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq] at hp
        rw [← hp, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hW))]
    · cases hz
  | imm c =>
    simp only [Thread.addr?, Option.some.injEq] at h₀
    simp only [SymRegs.addr, SymTerm.eval, Option.some.injEq] at hp
    rw [← h₀, ← hp, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hW))]
  | wide x off =>
    simp only [Thread.addr?, Thread.int?, Option.map_eq_some_iff] at h₀
    obtain ⟨z, hz, rfl⟩ := h₀
    split at hz
    · rename_i z' hv
      cases hz
      simp only [Thread.eval] at hv
      -- the 64-bit sum's value, modulo `2^64`
      have hsum : ∀ za, (if off = 0 then r.get (.bits .w64) x.idx
          else SymTerm.mk2 (.ibin .add ⟨.b, .w64⟩) (r.get (.bits .w64) x.idx) (.const off)).eval env = some za →
          za % 2 ^ Width.w64.bits = (z + off) % 2 ^ Width.w64.bits := by
        intro za hza
        split_ifs at hza with hoff
        · obtain ⟨hb, hf⟩ := hr (.bits .w64) x.idx za hza
          rw [show (⟨x.idx⟩ : Reg (.bits .w64)) = x from rfl, hv] at hb
          simp only [Val.bits?, Option.some.injEq] at hb
          subst hb hoff
          simp
        · rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)] at hza
          obtain ⟨za', zb, hza', hzb, hza⟩ := eval_app2_some hza
          obtain ⟨hb, hf⟩ := hr (.bits .w64) x.idx za' hza'
          rw [show (⟨x.idx⟩ : Reg (.bits .w64)) = x from rfl, hv] at hb
          simp only [Val.bits?, Option.some.injEq] at hb
          simp only [SymTerm.eval, Option.some.injEq] at hzb
          subst hb hzb
          simp only [Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq] at hza
          rw [← hza]
          simp
      simp only [SymRegs.addr] at hp
      rw [SymTerm.eval_mk1] at hp
      obtain ⟨za, hza, hp⟩ := eval_app1_some hp
      have hs := hsum za hza
      have hle : 2 ^ w.bits ∣ (2 : ℤ) ^ Width.w64.bits := pow_dvd_pow 2 hw64
      simp only [Fn1.evalIn, Fn1.eval, Bool.false_eq_true, false_and, ite_false, Option.some.injEq] at hp
      rw [← hp, Int.emod_emod_of_dvd _ (dvd_refl _), hs, Int.emod_emod_of_dvd _ hle,
        Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hW))]
    · cases hz
  | shared off =>
    simp only [Thread.addr?, Option.some.injEq] at h₀
    simp only [SymRegs.addr] at hp
    rw [eval_sharedAddr hbase hp, ← h₀, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hW))]

/-- A loaded value in a wider register, as `cvt` from the load's width. -/
theorem reads_widen {t : ITy} {w : Width} (hne : w ≠ t.width) {x : SymTerm} {v v' : Val 𝕜}
    (hx : Reads env (.bits t.width) x v) (hw : t.widen w v = some v') :
    Reads env (.bits w) (SymTerm.mk1 (.cvt (t.basic = .s) t.width false w w) x) v' := by
  simp only [ITy.widen, hne, ite_false] at hw
  cases v with
  | int z0 =>
    split_ifs at hw with hlt
    cases hw
    apply reads_int
    intro z hz
    rw [SymTerm.eval_mk1] at hz
    obtain ⟨zx, hzx, hz⟩ := eval_app1_some hz
    obtain ⟨hb, hf⟩ := hx zx hzx
    simp only [Val.bits?, Option.some.injEq] at hb
    subst hb
    simp only [Fn1.evalIn, Fn1.eval, Bool.false_eq_true, false_and, ite_false, Int.emod_eq_of_lt hf.1 hf.2,
      Option.some.injEq] at hz
    rw [← hz, Int.emod_emod_of_dvd _ (dvd_refl _)]
    simp only [ITy.read, decide_eq_true_eq]
  | num f q => simp at hw
  | pair lo hi => simp at hw

theorem reads_globalLoadValue {site j : Nat} {t : ITy} {w : Width} (A : SymTerm) {v v' : Val 𝕜}
    (hm : env (.memRead site j) = none)
    (hv : Reads env (.bits t.width) (.var (.globalLoad site j t.width)) v) (hw : t.widen w v = some v') :
    Reads env (.bits w) (globalLoadValue site j t w A) v' := by
  -- (owed: origin/main's `globalLoadValue` reads a uniform address's cell at launch, `initCell`; its proof
  -- needs the cell unwritten before the load and `env` its launch value, an assumption not stated here)
  sorry

theorem reads_sharedLoadValue {site j : Nat} {t : ITy} {w : Width} (A : SymTerm) {v v' : Val 𝕜}
    (hm : env (.memRead site j) = none)
    (hv : Reads env (.bits t.width) (.var (.sharedLoad site j t.width)) v) (hw : t.widen w v = some v') :
    Reads env (.bits w) (sharedLoadValue site j t w A) v' := by
  unfold sharedLoadValue
  split_ifs with hu hwt
  · exact Reads.of_eval_none (by simp [SymTerm.eval, hm]) _
  · subst hwt
    simp only [ITy.widen, ite_true, Option.some.injEq] at hw
    subst hw
    exact hv
  · exact reads_widen hwt hv hw

/-- A parameter load's element `part` at an address that reads as `p₀`: the parameter there, as the
load's type reads it in the register. -/
theorem reads_paramValue (hL : ThreadEnv L tid env) {t : ITy} {w : Width} {A : SymTerm} {p₀ part : Nat}
    {v v' : Val 𝕜} (hA : ∀ p, A = .const p → p₀ = p.toNat)
    (hv : (L.read sh .param).load (p₀ + part * t.width.bytes) t.width = some v) (hw : t.widen w v = some v') :
    Reads env (.bits w) (paramValue t w A part) v' := by
  unfold paramValue
  split
  · rename_i p
    have e := hA p rfl
    -- the parameter's variable reads as what is loaded
    have hpv : Reads env (.bits t.width) (.var (.param (p.toNat + part * t.width.bytes) t.width)) v := by
      intro z hz
      obtain ⟨hi, h0, h1⟩ := hL.paramVal _ _ z hz
      simp only [Mem.intAt?, MemRead.intAt?, ← e] at hi
      simp only [Launch.read, Mem.load] at hv
      rw [hv] at hi
      split at hi
      · rename_i z' hz'
        cases hz'; cases hi
        exact ⟨rfl, h0, h1⟩
      · cases hi
    split_ifs with hwt
    · subst hwt
      simp only [ITy.widen, ite_true, Option.some.injEq] at hw
      subst hw
      exact hpv
    · exact reads_widen hwt hpv hw
  · exact Reads.unknown _ _ _

theorem step_ld_param (hL : ThreadEnv L tid env) {t : ITy} {w : Width} {d : Reg (.bits w)}
    {a : Address Space.param.addrTy}
    (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) (h : exec L tid (.ld .param t w d a) th sh = .next th' sh') :
    (r.step L (.ld .param t w d a) site).Describes env th'.regs := by
  simp only [exec] at h
  split at h
  · cases h
  rename_i p₀ hp₀
  obtain ⟨q, hq, h⟩ := withSome_next h
  rw [Launch.placeOf_ne_shared (by decide)] at hq
  cases hq
  split_ifs at h
  split at h
  · rename_i v hv
    obtain ⟨v', hv', h⟩ := withSome_next h
    cases h
    refine hr.set d (reads_paramValue (sh := sh) hL (fun p hp => ?_) (by simpa [Launch.spaceAt] using hv) hv')
    have e := addr_reads hr hbase a (by rw [hp]; rfl) hp₀
    rw [← e, Int.toNat_natCast]
  · cases h

theorem step_ld_global (hL : ThreadEnv L tid env) {t : ITy} {w : Width} {d : Reg (.bits w)} {a : Address Space.global.addrTy}
    (hr : r.Describes env th.regs) (hg : GlobalLoadsRead L env site th sh (.ld .global t w d a))
    (h : exec L tid (.ld .global t w d a) th sh = .next th' sh') :
    (r.step L (.ld .global t w d a) site).Describes env th'.regs := by
  simp only [exec] at h
  split at h
  · cases h
  rename_i p₀ hp₀
  obtain ⟨q, hq, h⟩ := withSome_next h
  rw [Launch.placeOf_ne_shared (by decide)] at hq
  cases hq
  split_ifs at h
  split at h
  · rename_i v hv
    obtain ⟨v', hv', h⟩ := withSome_next h
    cases h
    exact hr.set d (reads_globalLoadValue _ (hL.memReadNone _ _) (hg p₀ hp₀ v hv) hv')
  · cases h

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem _root_.List.mapM_option_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM f = some vs →
      ∃ hl : vs.length = l.length, ∀ i (h : i < l.length), f l[i] = some (vs[i]'(hl ▸ h))
  | [], vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i h => absurd h (by simp)⟩
  | a :: l, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨hl, hi⟩ := List.mapM_option_some hbs
    refine ⟨by simp [hl], fun i h => ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using hi i (by simpa using h)

/-- The vector load's registers, each set to its element's term. -/
theorem describes_ldv {site : Nat} {t : ITy} {w : Width} {a : Address Space.global.addrTy} :
    ∀ (ds : List (Reg (.bits w))) (vs : List (Val 𝕜)) (n : Nat) (r : SymRegs) (th : Thread 𝕜),
    vs.length = ds.length →
    (∀ j, j < ds.length → ∀ (A : SymTerm) (hv : j < vs.length),
      Reads env (.bits w) (globalLoadValue site (n + j) t w A) vs[j]) →
    r.Describes env th.regs →
    ((ds.zipIdx n).foldl (fun r (d, j) => r.set (.bits w) d.idx (globalLoadValue site j t w (r.addr a))) r).Describes env
      ((ds.zip vs).foldl (fun th (r, v) => th.set r v) th).regs
  | [], _, _, _, _, _, _, hr => by simpa using hr
  | d :: ds, [], _, _, _, hl, _, _ => by simp at hl
  | d :: ds, v :: vs, n, r, th, hl, hv, hr => by
    simp only [List.zipIdx_cons, List.foldl_cons, List.zip_cons_cons]
    apply describes_ldv ds vs (n + 1) _ _ (by simpa using hl)
    · intro j h A hj
      have := hv (j + 1) (by simpa using h) A (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    · have h0 := hv 0 (by simp) (r.addr a) (by simp)
      simp only [Nat.add_zero] at h0
      exact hr.set d h0

theorem step_ldv_global (hL : ThreadEnv L tid env) {t : ITy} {w : Width} {ds : List (Reg (.bits w))}
    {a : Address Space.global.addrTy} (hr : r.Describes env th.regs) (hg : GlobalLoadsRead L env site th sh (.ldv .global t w ds a))
    (h : exec L tid (.ldv .global t w ds a) th sh = .next th' sh') :
    (r.step L (.ldv .global t w ds a) site).Describes env th'.regs := by
  -- (owed: a vector load's elements as `globalLoadValue` reads them since origin/main's launch cells)
  sorry

/-- A vector's loads from parameter space, from one address, each into its register: the
registers describe what they get. -/
theorem describes_ldv_param {t : ITy} {w : Width} (A : SymTerm) :
    ∀ (ds : List (Reg (.bits w))) (vs : List (Val 𝕜)) (n : Nat) (r : SymRegs) (th : Thread 𝕜),
    vs.length = ds.length →
    (∀ j, j < ds.length → ∀ (hv : j < vs.length), Reads env (.bits w) (paramValue t w A (n + j)) vs[j]) →
    r.Describes env th.regs →
    ((ds.zipIdx n).foldl (fun r (d, j) => r.set (.bits w) d.idx (paramValue t w A j)) r).Describes env
      ((ds.zip vs).foldl (fun th (r, v) => th.set r v) th).regs
  | [], _, _, _, _, _, _, hr => by simpa using hr
  | d :: ds, [], _, _, _, hl, _, _ => by simp at hl
  | d :: ds, v :: vs, n, r, th, hl, hv, hr => by
    simp only [List.zipIdx_cons, List.foldl_cons, List.zip_cons_cons]
    apply describes_ldv_param A ds vs (n + 1) _ _ (by simpa using hl)
    · intro j h hj
      have := hv (j + 1) (by simpa using h) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    · have h0 := hv 0 (by simp) (by simp)
      simp only [Nat.add_zero] at h0
      exact hr.set d h0

theorem step_ldv_param (hL : ThreadEnv L tid env) {t : ITy} {w : Width} {ds : List (Reg (.bits w))}
    {a : Address Space.param.addrTy} (hr : r.Describes env th.regs) (hbase : r.BaseReads env th)
    (h : exec L tid (.ldv .param t w ds a) th sh = .next th' sh') :
    (r.step L (.ldv .param t w ds a) site).Describes env th'.regs := by
  simp only [exec] at h
  split at h
  · cases h
  rename_i p₀ hp₀
  obtain ⟨q, hq, h⟩ := withSome_next h
  rw [Launch.placeOf_ne_shared (by decide)] at hq
  cases hq
  split_ifs at h
  split at h
  · rename_i vs hvs
    obtain ⟨vs', hvs', h⟩ := withSome_next h
    cases h
    obtain ⟨hl, hld⟩ := List.mapM_option_some hvs
    obtain ⟨hl', hwd⟩ := List.mapM_option_some hvs'
    simp only [List.length_range] at hl
    simp only [SymRegs.step]
    apply describes_ldv_param (r.addr a) ds vs' 0 r th (by rw [hl', hl])
    · intro j hj hj'
      have h1 := hld j (by simpa using hj)
      have h2 := hwd j (by rw [hl]; exact hj)
      simp only [List.getElem_range] at h1
      rw [Nat.zero_add]
      refine reads_paramValue (sh := sh) hL (fun p hp => ?_) h1 h2
      have e := addr_reads hr hbase a (by rw [hp]; rfl) hp₀
      rw [← e, Int.toNat_natCast]
    · exact hr
  · cases h

/-- A generic access the symbolic step places in the parameters (`genericParam`) is there, at the
constant its address is. -/
theorem genericParam_spaceAt (hr : r.Describes env th.regs) (hbase : r.BaseReads env th) {a : Address Space.generic.addrTy} {n : Nat}
    {p₀ : Addr} (hp₀ : th.addrIn? .generic a = some p₀) (h : genericParam L.paramBytes (r.addr a) n = true) :
    L.spaceAt .generic p₀ n = .param ∧ ∀ p, r.addr a = .const p → p₀ = p.toNat := by
  unfold genericParam at h
  split at h
  · rename_i c hc
    simp only [decide_eq_true_eq] at h
    have e := addr_reads hr hbase a (by rw [hc]; rfl) hp₀
    subst e
    simp only [Int.toNat_natCast] at h
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [Launch.spaceAt]
      rw [if_pos h.2]
    · rw [hc] at hp
      cases hp
      simp
  · cases h

theorem step_ld_generic (hL : ThreadEnv L tid env) {t : ITy} {w : Width} {d : Reg (.bits w)}
    {a : Address Space.generic.addrTy} (hr : r.Describes env th.regs) (hbase : r.BaseReads env th)
    (hg : GlobalLoadsRead L env site th sh (.ld .generic t w d a))
    (h : exec L tid (.ld .generic t w d a) th sh = .next th' sh') :
    (r.step L (.ld .generic t w d a) site).Describes env th'.regs := by
  simp only [exec] at h
  split at h
  · cases h
  rename_i p₀ hp₀
  obtain ⟨q, hq, h⟩ := withSome_next h
  rw [Launch.placeOf_ne_shared (by decide)] at hq
  cases hq
  split_ifs at h
  split at h
  · rename_i v hv
    obtain ⟨v', hv', h⟩ := withSome_next h
    cases h
    simp only [SymRegs.step]
    split
    · rename_i hpar
      obtain ⟨hsp, hA⟩ := genericParam_spaceAt hr hbase hp₀ hpar
      rw [hsp] at hv
      exact hr.set d (reads_paramValue (sh := sh) hL hA (by simpa using hv) hv')
    · exact hr.set d (reads_globalLoadValue _ (hL.memReadNone _ _) (hg p₀ hp₀ v hv) hv')
  · cases h

theorem step_ldv_generic (hL : ThreadEnv L tid env) {t : ITy} {w : Width} {ds : List (Reg (.bits w))}
    {a : Address Space.generic.addrTy} (hr : r.Describes env th.regs)
    (hg : GlobalLoadsRead L env site th sh (.ldv .generic t w ds a))
    (h : exec L tid (.ldv .generic t w ds a) th sh = .next th' sh') :
    (r.step L (.ldv .generic t w ds a) site).Describes env th'.regs := by
  -- (owed: a vector load's elements as `globalLoadValue` reads them since origin/main's launch cells)
  sorry

/-- Each width the half of the one before. -/
def HalfChain : Width → List Width → Prop
  | _, [] => True
  | w, h :: L => w.half? = some h ∧ HalfChain h L

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem _root_.PtxSem.Semantics.Width.half_dvd {w h : Width} (hw : w.half? = some h) : (2 : ℤ) ^ h.bits ∣ 2 ^ w.bits :=
  pow_dvd_pow 2 (by rw [Width.half_bits hw]; omega)

/-- Low halves, down a chain: the low bits. -/
theorem foldlM_halves : ∀ (L : List Width) (cw : Width) (x y : Val 𝕜) (zx : ℤ), HalfChain cw L →
    x.bits? cw = some (zx % 2 ^ cw.bits) → x.Fits cw → L.foldlM (fun v h => v.half h false) x = some y →
    y.bits? (L.getLast?.getD cw) = some (zx % 2 ^ (L.getLast?.getD cw).bits) ∧ y.Fits (L.getLast?.getD cw)
  | [], cw, x, y, zx, _, hb, hf, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨hb, hf⟩
  | h :: L, cw, x, y, zx, ⟨hh, hc⟩, hb, hf, hy => by
    simp only [List.foldlM_cons, Option.bind_eq_bind] at hy
    obtain ⟨x', hx', hy⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨bx, fx⟩ := Val.half_reads hh hb hf hx'
    simp only [Bool.false_eq_true, ite_false, Int.emod_emod_of_dvd _ (Width.half_dvd hh)] at bx
    have := foldlM_halves L h x' y zx hc bx fx hy
    cases L with
    | nil => simpa using this
    | cons a L => simpa [List.getLast?_cons] using this

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem chop_chain {sw st : Width} (hle : st.bits ≤ sw.bits) :
    HalfChain sw (sw.halves.filter (st.bits ≤ ·.bits)) ∧
      ((sw.halves.filter (st.bits ≤ ·.bits)).getLast?.getD sw) = st := by
  cases sw <;> cases st <;> simp_all [Width.halves, HalfChain, Width.half?, Width.bits]

/-- A register's low bits, as `cvt` reads its source: the value's, at the type's width. -/
theorem chop_reads {sw st : Width} (hle : st.bits ≤ sw.bits) {u v : Val 𝕜} {zx : ℤ} (hu : u.bits? sw = some zx)
    (hf : u.Fits sw) (hc : Val.chop sw st u = some v) : v.bits? st = some (zx % 2 ^ st.bits) ∧ v.Fits st := by
  have rx := hf.bits_lt hu
  unfold Val.chop at hc
  obtain ⟨hch, hlast⟩ := chop_chain hle
  cases hfold : (sw.halves.filter (st.bits ≤ ·.bits)).foldlM (fun v h => v.half h false) u with
  | some y =>
    rw [hfold] at hc
    simp only [Option.orElse_eq_orElse, Option.orElse_some, Option.some.injEq] at hc
    subst hc
    have := foldlM_halves _ sw u y zx hch (by rw [Int.emod_eq_of_lt rx.1 rx.2]; exact hu) hf hfold
    rwa [hlast] at this
  | none =>
    rw [hfold] at hc
    simp only [Option.orElse_eq_orElse, Option.orElse_none, hu, Option.map_some, Option.some.injEq] at hc
    subst hc
    exact ⟨rfl, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem _root_.PtxSem.Semantics.Width.double_half {w d : Width} (h : w.double? = some d) : d.half? = some w := by
  cases w <;> cases d <;> simp_all [Width.double?, Width.half?]

theorem toSigned_emod_of_dvd {w v : Width} (hd : (2 : ℤ) ^ v.bits ∣ 2 ^ w.bits) (z : ℤ) :
    toSigned w z % 2 ^ v.bits = z % 2 ^ v.bits := by
  unfold toSigned
  split_ifs
  · rw [Int.sub_emod, Int.emod_eq_zero_of_dvd hd, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]
  · rfl

/-- An integer `cvt`'s result, put in its register. -/
theorem cvt_widen_int {sd : Bool} {dt dw : Width} {c : ℤ} (hc : 0 ≤ c ∧ c < 2 ^ dt.bits) {X : Val 𝕜}
    (h : (CTy.int sd dt).ity.widen dw (.int c) = some X) :
    X = .int ((if sd ∧ dw ≠ dt then toSigned dt c else c) % 2 ^ dw.bits) := by
  simp only [ITy.widen, CTy.ity] at h
  by_cases h1 : dw = dt
  · subst h1
    simp only [ite_true, Option.some.injEq] at h
    subst h
    simp [Int.emod_eq_of_lt hc.1 hc.2]
  · simp only [h1, ite_false] at h
    by_cases hlt : dt.bits < dw.bits
    · simp only [hlt, ite_true, Option.some.injEq] at h
      subst h
      by_cases hs : sd <;> simp [hs, h1, ITy.read]
    · simp [hlt] at h

theorem step_cvt_int {irnd : Option IRnd} {m : FMods} {sd ss : Bool} {dt st dw sw : Width} {d : Reg (.bits dw)}
    {a : Operand (.bits sw)} (hr : r.Describes env th.regs) (hbase : r.BaseReads env th)
    (h : exec L tid (.cvt irnd m (.int sd dt) (.int ss st) dw sw d a) th sh = .next th' sh') :
    (r.step L (.cvt irnd m (.int sd dt) (.int ss st) dw sw d a) site).Describes env th'.regs := by
  simp only [exec] at h
  obtain ⟨v, hv, h⟩ := withSome_next h
  cases hsat : m.sat
  case true => simp [hsat] at h
  simp only [hsat, Bool.false_eq_true, ite_false] at h
  -- the result's value, from the source's (where its term has one)
  have src (z : ℤ) (hz : (SymTerm.mk1 (.cvt ss st sd dt dw) (r.opnd a)).eval env = some z)
      (hle : st.bits ≤ sw.bits) :
      ∃ z1, v.bits? st = some z1 ∧ v.Fits st ∧ 0 ≤ z1 ∧ z1 < 2 ^ st.bits ∧
        z = (if sd ∧ dw ≠ dt then toSigned dt ((if ss then toSigned st z1 else z1) % 2 ^ dt.bits)
          else (if ss then toSigned st z1 else z1) % 2 ^ dt.bits) % 2 ^ dw.bits := by
    rw [SymTerm.eval_mk1] at hz
    obtain ⟨zx, hzx, hz⟩ := eval_app1_some hz
    obtain ⟨bx, fx⟩ := (hr.opnd hbase a) zx hzx
    obtain ⟨bv, fv⟩ := chop_reads hle bx fx hv
    have rv := fv.bits_lt bv
    refine ⟨_, bv, fv, rv.1, rv.2, ?_⟩
    simp only [Fn1.evalIn, Fn1.eval, Option.some.injEq] at hz
    rw [← hz]
  -- the result read by its bits, as `cvt` computes it
  have byBits : (withSome (v.bits? st) "integer operand holds a float without exact bits" fun z =>
      withSome ((CTy.int sd dt).ity.widen dw (.int ((if ss then toSigned st z else z) % 2 ^ dt.bits)))
        "cvt of a non-integer into a wider register" fun v => Outcome.next (th.set d v).next sh) = .next th' sh' →
      (r.step L (.cvt irnd m (.int sd dt) (.int ss st) dw sw d a) site).Describes env th'.regs := by
    intro h
    obtain ⟨z1, hz1, h⟩ := withSome_next h
    obtain ⟨X, hX, h⟩ := withSome_next h
    cases h
    refine hr.set d ?_
    split_ifs with hdata hle
    · exact Reads.of_eval_none (SymTerm.eval_mk1_of_isData env rfl _) _
    · intro z hz
      obtain ⟨z1', bv, fv, r0, r1, rfl⟩ := src z hz hle
      rw [hz1] at bv
      cases bv
      rw [cvt_widen_int ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩ hX]
      refine ⟨?_, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
      by_cases hd : sd ∧ dw ≠ dt <;> simp [Val.bits?, hd]
    · exact Reads.unknown _ _ _
  split at h
  · -- a float zero-extended: as it is, in the low half
    rename_i f q
    split at h
    · rename_i hc
      obtain ⟨hs, hfw, hdbl⟩ := hc
      obtain ⟨X, hX, h⟩ := withSome_next h
      cases h
      have hdw : dw = dt := by
        by_contra hne
        simp [ITy.widen, CTy.ity, hne] at hX
      subst hdw
      simp only [ITy.widen, CTy.ity, ite_true, Option.some.injEq] at hX
      subst hX
      refine hr.set d ?_
      split_ifs with hdata hle
      · exact Reads.of_eval_none (SymTerm.eval_mk1_of_isData env rfl _) _
      · intro z hz
        obtain ⟨z1, bv, fv, r0, r1, rfl⟩ := src z hz hle
        have hh := Width.double_half hdbl
        have hlt : st.bits < dw.bits := by rw [Width.half_bits hh]; cases st <;> simp [Width.bits]
        have r1' : z1 < 2 ^ dw.bits := lt_of_lt_of_le r1 (pow_le_pow_right₀ (by norm_num) hlt.le)
        subst hs
        refine ⟨?_, ⟨st, hh, fv, le_refl 0, by positivity⟩⟩
        rw [Val.bits_pair_eq hh bv rfl]
        simp [Int.emod_eq_of_lt r0 r1, Int.emod_eq_of_lt r0 r1']
      · exact Reads.unknown _ _ _
    · exact byBits h
  · -- a pair truncated to its low half
    rename_i lo hi
    split at h
    · rename_i hc
      obtain ⟨X, hX, h⟩ := withSome_next h
      cases h
      refine hr.set d ?_
      split_ifs with hdata hle
      · exact Reads.of_eval_none (SymTerm.eval_mk1_of_isData env rfl _) _
      · intro z hz
        obtain ⟨z1, bv, fv, r0, r1, rfl⟩ := src z hz hle
        have hh := Width.double_half hc
        obtain ⟨h', hh', flo, fhi⟩ := fv
        rw [hh] at hh'
        cases hh'
        obtain ⟨h'', lb, hb, hh'', hlb, hhb, rfl⟩ := Val.bits_pair bv
        rw [hh] at hh''
        cases hh''
        have rl := flo.bits_lt hlb
        -- the low half's bits are the value's low bits
        have hlow : (if ss then toSigned st (lb % 2 ^ dt.bits + hb % 2 ^ dt.bits * 2 ^ dt.bits)
            else lb % 2 ^ dt.bits + hb % 2 ^ dt.bits * 2 ^ dt.bits) % 2 ^ dt.bits = lb := by
          have e : (lb % 2 ^ dt.bits + hb % 2 ^ dt.bits * 2 ^ dt.bits) % 2 ^ dt.bits = lb := by
            rw [Int.add_mul_emod_self_right, Int.emod_emod_of_dvd _ (dvd_refl _), Int.emod_eq_of_lt rl.1 rl.2]
          split_ifs
          · rw [toSigned_emod_of_dvd (Width.half_dvd hh), e]
          · exact e
        rw [hlow]
        by_cases hdw : dw = dt
        · subst hdw
          simp only [ITy.widen, CTy.ity, ite_true, Option.some.injEq] at hX
          subst hX
          simp only [ne_eq, not_true_eq_false, and_false, ite_false, Int.emod_eq_of_lt rl.1 rl.2]
          exact ⟨hlb, flo⟩
        · cases lo with
          | int c =>
            simp only [Val.bits?, Option.some.injEq] at hlb
            subst hlb
            rw [cvt_widen_int rl hX]
            exact ⟨rfl, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
          | num _ _ => simp [ITy.widen, CTy.ity, hdw] at hX
          | pair _ _ => simp [ITy.widen, CTy.ity, hdw] at hX
      · exact Reads.unknown _ _ _
    · exact byBits h
  · exact byBits h

/-- Forgetting the destinations: what the analysis does not follow. -/
theorem describes_forget {i : Instr} (hr : r.Describes env th.regs) (h : exec L tid i th sh = .next th' sh') :
    ((i.dsts).foldl (fun r (τ, k) => r.set τ k .unknown) r).Describes env th'.regs := by
  intro τ k
  rw [get_forget]
  split
  · exact Reads.unknown _ _ _
  · rename_i hk
    rw [exec_frame h ⟨k⟩ hk]
    exact hr τ k

/-- Setting the one destination to a term without a value (data). -/
theorem describes_set_noValue {i : Instr} (hr : r.Describes env th.regs) (h : exec L tid i th sh = .next th' sh')
    {τ : Ty} {k : Nat} (hd : i.dsts = [(τ, k)]) {x : SymTerm} (hx : x.eval env = none) :
    (r.set τ k x).Describes env th'.regs := by
  intro τ' k'
  rw [get_set]
  split
  · exact Reads.of_eval_none hx _
  · rename_i hne
    rw [exec_frame h ⟨k'⟩ (by rw [hd]; simp only [List.mem_singleton, Prod.mk.injEq]; exact fun ⟨h1, h2⟩ => hne ⟨h1.symm, h2.symm⟩)]
    exact hr τ' k'

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- Registers set one by one to terms without a value: each is one of them or as it was. -/
theorem get_zipIdx_noValue {w : Width} (g : Nat → SymTerm) (hg : ∀ j, (g j).eval env = none) :
    ∀ (ds : List (Reg (.bits w))) (n : Nat) (r : SymRegs) (τ : Ty) (k : Nat),
      (((ds.zipIdx n).foldl (fun r (d, j) => r.set (.bits w) d.idx (g j)) r).get τ k = r.get τ k ∧
        (τ, k) ∉ ds.map fun d => (Ty.bits w, d.idx)) ∨
      (((ds.zipIdx n).foldl (fun r (d, j) => r.set (.bits w) d.idx (g j)) r).get τ k).eval env = none
  | [], _, _, _, _ => Or.inl ⟨rfl, by simp⟩
  | d :: ds, n, r, τ, k => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rcases get_zipIdx_noValue g hg ds (n + 1) (r.set (.bits w) d.idx (g n)) τ k with ⟨he, hn⟩ | hn
    · rw [he, get_set]
      split
      · exact Or.inr (hg n)
      · rename_i hne
        refine Or.inl ⟨rfl, ?_⟩
        simp only [List.map_cons, List.mem_cons, Prod.mk.injEq, not_or]
        exact ⟨fun ⟨h1, h2⟩ => hne ⟨h1.symm, h2.symm⟩, hn⟩
    · exact Or.inr hn

/-- The destinations `ds` of an instruction (a vector load's, an atomic's) set to terms without a
value (data). -/
theorem describes_dsts_noValue {i : Instr} {w : Width} {ds : List (Reg (.bits w))}
    (hr : r.Describes env th.regs) (h : exec L tid i th sh = .next th' sh')
    (hd : i.dsts = ds.map fun d => (Ty.bits w, d.idx))
    (g : Nat → SymTerm) (hg : ∀ j, (g j).eval env = none) :
    ((ds.zipIdx 0).foldl (fun r (d, j) => r.set (.bits w) d.idx (g j)) r).Describes env th'.regs := by
  intro τ k
  rcases get_zipIdx_noValue g hg ds 0 r τ k with ⟨he, hn⟩ | hn
  · rw [he, exec_frame h ⟨k⟩ (by rw [hd]; exact hn)]
    exact hr τ k
  · exact Reads.of_eval_none hn _

theorem step_ld_shared (hL : ThreadEnv L tid env) {t : ITy} {w : Width} {d : Reg (.bits w)}
    {a : Address Space.shared.addrTy} (hr : r.Describes env th.regs)
    (hg : SharedLoadsRead L env site tid th sh (.ld .shared t w d a))
    (h : exec L tid (.ld .shared t w d a) th sh = .next th' sh') :
    (r.step L (.ld .shared t w d a) site).Describes env th'.regs := by
  simp only [exec] at h
  split at h
  · cases h
  rename_i p₀ hp₀
  obtain ⟨q, hq, h⟩ := withSome_next h
  split_ifs at h
  split at h
  · rename_i v hv
    obtain ⟨v', hv', h⟩ := withSome_next h
    cases h
    exact hr.set d (reads_sharedLoadValue _ (hL.memReadNone _ _) (hg p₀ hp₀ q hq v hv) hv')
  · cases h

/-- The vector load's registers from shared memory, each set to its element's term. -/
theorem describes_ldv_shared {site : Nat} {t : ITy} {w : Width} {a : Address Space.shared.addrTy} :
    ∀ (ds : List (Reg (.bits w))) (vs : List (Val 𝕜)) (n : Nat) (r : SymRegs) (th : Thread 𝕜),
    vs.length = ds.length →
    (∀ j, j < ds.length → ∀ (A : SymTerm) (hv : j < vs.length),
      Reads env (.bits w) (sharedLoadValue site (n + j) t w A) vs[j]) →
    r.Describes env th.regs →
    ((ds.zipIdx n).foldl (fun r (d, j) => r.set (.bits w) d.idx (sharedLoadValue site j t w (r.addr a))) r).Describes env
      ((ds.zip vs).foldl (fun th (r, v) => th.set r v) th).regs
  | [], _, _, _, _, _, _, hr => by simpa using hr
  | d :: ds, [], _, _, _, hl, _, _ => by simp at hl
  | d :: ds, v :: vs, n, r, th, hl, hv, hr => by
    simp only [List.zipIdx_cons, List.foldl_cons, List.zip_cons_cons]
    apply describes_ldv_shared ds vs (n + 1) _ _ (by simpa using hl)
    · intro j h A hj
      have := hv (j + 1) (by simpa using h) A (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    · have h0 := hv 0 (by simp) (r.addr a) (by simp)
      simp only [Nat.add_zero] at h0
      exact hr.set d h0

theorem step_ldv_shared (hL : ThreadEnv L tid env) {t : ITy} {w : Width} {ds : List (Reg (.bits w))}
    {a : Address Space.shared.addrTy} (hr : r.Describes env th.regs)
    (hg : SharedLoadsRead L env site tid th sh (.ldv .shared t w ds a))
    (h : exec L tid (.ldv .shared t w ds a) th sh = .next th' sh') :
    (r.step L (.ldv .shared t w ds a) site).Describes env th'.regs := by
  simp only [exec] at h
  split at h
  · cases h
  rename_i p₀ hp₀
  obtain ⟨q, hq, h⟩ := withSome_next h
  split_ifs at h
  split at h
  · rename_i vs hvs
    obtain ⟨vs', hvs', h⟩ := withSome_next h
    cases h
    obtain ⟨hl, hld⟩ := List.mapM_option_some hvs
    obtain ⟨hl', hwd⟩ := List.mapM_option_some hvs'
    simp only [List.length_range] at hl
    simp only [SymRegs.step]
    apply describes_ldv_shared ds vs' 0 r th (by rw [hl', hl])
    · intro j hj A hj'
      have h1 := hld j (by simpa using hj)
      have h2 := hwd j (by rw [hl]; exact hj)
      simp only [List.getElem_range] at h1
      rw [Nat.zero_add]
      exact reads_sharedLoadValue A (hL.memReadNone _ _) (hg p₀ hp₀ q hq j hj _ h1) h2
    · exact hr
  · cases h

theorem step_cvt_data {irnd : Option IRnd} {m : FMods} {dt st : CTy} {dw sw : Width} {d : Reg (.bits dw)}
    {a : Operand (.bits sw)} (hr : r.Describes env th.regs)
    (h : exec L tid (.cvt irnd m dt st dw sw d a) th sh = .next th' sh')
    (hs : r.step L (.cvt irnd m dt st dw sw d a) site =
      r.set (.bits dw) d.idx (SymTerm.mk1 (.cvtData irnd m.recorded dt st dw sw) (r.opnd a))) :
    (r.step L (.cvt irnd m dt st dw sw d a) site).Describes env th'.regs := by
  rw [hs]
  exact describes_set_noValue hr h rfl (SymTerm.eval_mk1_of_isData env rfl _)

theorem step_fbin {op : FBin} {m : FMods} {t : FTy} {d : Reg (.bits t.width)} {a b : Operand (.bits t.width)}
    (hr : r.Describes env th.regs) (h : exec L tid (.fbin op m t d a b) th sh = .next th' sh') :
    (r.step L (.fbin op m t d a b) site).Describes env th'.regs :=
  describes_set_noValue (τ := .bits t.width) (k := d.idx) hr h rfl (SymTerm.eval_mk2_of_isData env rfl _ _)

theorem step_ffma {m : FMods} {t : FTy} {d : Reg (.bits t.width)} {a b c : Operand (.bits t.width)}
    (hr : r.Describes env th.regs) (h : exec L tid (.ffma m t d a b c) th sh = .next th' sh') :
    (r.step L (.ffma m t d a b c) site).Describes env th'.regs :=
  describes_set_noValue (τ := .bits t.width) (k := d.idx) hr h rfl (SymTerm.eval_mk3_of_isData env rfl _ _ _)

theorem step_ffmaMix {m : FMods} {t s : FTy} {d : Reg (.bits t.width)} {a b : Operand (.bits s.width)}
    {c : Operand (.bits t.width)}
    (hr : r.Describes env th.regs) (h : exec L tid (.ffmaMix m t s d a b c) th sh = .next th' sh') :
    (r.step L (.ffmaMix m t s d a b c) site).Describes env th'.regs :=
  describes_set_noValue (τ := .bits t.width) (k := d.idx) hr h rfl (SymTerm.eval_mk3_of_isData env rfl _ _ _)

theorem step_fun1 {op : FUn} {m : FMods} {t : FTy} {d : Reg (.bits t.width)} {a : Operand (.bits t.width)}
    (hr : r.Describes env th.regs) (h : exec L tid (.fun1 op m t d a) th sh = .next th' sh') :
    (r.step L (.fun1 op m t d a) site).Describes env th'.regs :=
  describes_set_noValue (τ := .bits t.width) (k := d.idx) hr h rfl (SymTerm.eval_mk1_of_isData env rfl _)

theorem step_cvtPack {t : FTy} {d : Reg B32} {a b : Operand B32}
    (hr : r.Describes env th.regs) (h : exec L tid (.cvtPack t d a b) th sh = .next th' sh') :
    (r.step L (.cvtPack t d a b) site).Describes env th'.regs :=
  describes_set_noValue (τ := B32) (k := d.idx) hr h rfl (SymTerm.eval_mk2_of_isData env rfl _ _)

theorem step_cvtToF8x2 {f : F8} {d : Reg (.bits .w16)} {a b : Operand B32}
    (hr : r.Describes env th.regs) (h : exec L tid (.cvtToF8x2 f d a b) th sh = .next th' sh') :
    (r.step L (.cvtToF8x2 f d a b) site).Describes env th'.regs :=
  describes_set_noValue (τ := .bits .w16) (k := d.idx) hr h rfl (SymTerm.eval_mk2_of_isData env rfl _ _)

theorem step_cvtFromF8x2 {f : F8} {d : Reg B32} {a : Operand (.bits .w16)}
    (hr : r.Describes env th.regs) (h : exec L tid (.cvtFromF8x2 f d a) th sh = .next th' sh') :
    (r.step L (.cvtFromF8x2 f d a) site).Describes env th'.regs :=
  describes_set_noValue (τ := B32) (k := d.idx) hr h rfl (SymTerm.eval_mk1_of_isData env rfl _)

theorem step_clcIsCanceled {p : Reg .pred} {hnd : Operand (.bits .w128)}
    (hr : r.Describes env th.regs) (h : exec L tid (.clcIsCanceled p hnd) th sh = .next th' sh') :
    (r.step L (.clcIsCanceled p hnd) site).Describes env th'.regs :=
  describes_set_noValue (τ := .pred) (k := p.idx) hr h rfl (SymTerm.eval_mk1_of_isData env rfl _)

theorem step_clcFirstCtaid {dim : Nat} {d : Reg B32} {hnd : Operand (.bits .w128)}
    (hr : r.Describes env th.regs) (h : exec L tid (.clcFirstCtaid dim d hnd) th sh = .next th' sh') :
    (r.step L (.clcFirstCtaid dim d hnd) site).Describes env th'.regs :=
  describes_set_noValue (τ := B32) (k := d.idx) hr h rfl (SymTerm.eval_mk1_of_isData env rfl _)

/-- A float comparison's predicates: terms without a value (data). -/
theorem step_fsetp (hL : ThreadEnv L tid env) {c : Cmp} {u ftz : Bool} {t : FTy} {p : Reg .pred} {q : Option (Reg .pred)}
    {a b : Operand (.bits t.width)} (hr : r.Describes env th.regs)
    (h : exec L tid (.fsetp c u ftz t p q a b) th sh = .next th' sh') :
    (r.step L (.fsetp c u ftz t p q a b) site).Describes env th'.regs := by
  have hlo := SymTerm.eval_mk2_of_isData env (f := .fsetp c u t false) rfl (r.opnd a) (r.opnd b)
  have hhi : (if t.packed then SymTerm.mk2 (.fsetp c u t true) (r.opnd a) (r.opnd b)
      else SymTerm.mk1 .pnot (SymTerm.mk2 (.fsetp c u t false) (r.opnd a) (r.opnd b))).eval env = none := by
    split
    · exact SymTerm.eval_mk2_of_isData env rfl _ _
    · rw [SymTerm.eval_mk1]; simp [SymTerm.eval, hlo]
  intro τ k
  simp only [SymRegs.step]
  cases q with
  | none =>
    simp only
    rw [get_set]
    split
    · exact Reads.of_eval_none hlo _
    · rename_i hne
      rw [exec_frame h ⟨k⟩ (by simp only [Instr.dsts, Option.toList, List.map_nil, List.mem_singleton, Prod.mk.injEq]; exact fun ⟨h1, h2⟩ => hne ⟨h1.symm, h2.symm⟩)]
      exact hr τ k
  | some q =>
    simp only
    rw [get_set, get_set]
    split
    · exact Reads.of_eval_none hhi _
    · split
      · exact Reads.of_eval_none hlo _
      · rename_i hne hne'
        rw [exec_frame h ⟨k⟩ (by
          simp only [Instr.dsts, Option.toList, List.map_cons, List.map_nil, List.mem_cons, List.mem_singleton,
            Prod.mk.injEq, not_or]
          exact ⟨fun ⟨h1, h2⟩ => hne' ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => hne ⟨h1.symm, h2.symm⟩, by simp⟩)]
        exact hr τ k

/-- A warp collective waits for its warp: alone, a thread does not step. -/
theorem exec_collective_next {w : Width} {m : Operand (.bits w)}
    (h : (withInt th m fun z => if z.toNat.testBit (tid % 32) then Outcome.block
      else Outcome.wrong "warp collective: the lane is not in its member mask") = .next th' sh') : False := by
  obtain ⟨z, -, h⟩ := withInt_next h
  split at h <;> cases h

set_option maxHeartbeats 800000 in
/-- The symbolic step is sound: an instruction that steps keeps the registers described, the
variables standing for what the launch gives the thread and what its loads read (excluding
`mbarTryWaitParity`, whose symbolic step records extra ghost probe registers). -/
theorem step_sound (hL : ThreadEnv L tid env) {i : Instr} (hnp : ¬ (i matches .mbarTryWaitParity ..))
    (hr : r.Describes env th.regs)
    (hbase : r.BaseReads env th) (hg : GlobalLoadsRead L env site th sh i) (hs : SharedLoadsRead L env site tid th sh i)
    (h : exec L tid i th sh = .next th' sh') :
    (r.step L i site).Describes env th'.regs := by
  cases i
  case mbarTryWaitParity => exact False.elim (hnp rfl)
  case clcIsCanceled => exact step_clcIsCanceled hr h
  case clcFirstCtaid => exact step_clcFirstCtaid hr h
  case ld sp t w d a =>
    cases sp
    · exact step_ld_global hL hr hg h
    · exact step_ld_shared hL hr hs h
    · exact step_ld_param hL hr hbase h
    · exact step_ld_generic hL hr hbase hg h
  case ldv sp t w ds a =>
    cases sp
    · exact step_ldv_global hL hr hg h
    · exact step_ldv_shared hL hr hs h
    · exact step_ldv_param hL hr hbase h
    · exact step_ldv_generic hL hr hg h
  case cvt irnd m dt st dw sw d a =>
    cases dt <;> cases st
    · exact step_cvt_int hr hbase h
    all_goals exact step_cvt_data hr h rfl
  case fbin => exact step_fbin hr h
  case ffma => exact step_ffma hr h
  case ffmaMix => exact step_ffmaMix hr h
  case fun1 => exact step_fun1 hr h
  case cvtPack => exact step_cvtPack hr h
  case cvtToF8x2 => exact step_cvtToF8x2 hr h
  case cvtFromF8x2 => exact step_cvtFromF8x2 hr h
  case fsetp => exact step_fsetp hL hr h
  case shfl mode d p a b c m => exact (exec_collective_next h).elim
  case elect d p m => exact (exec_collective_next h).elim
  case vote mode d a m => exact (exec_collective_next h).elim
  case ballot d a m => exact (exec_collective_next h).elim
  case redux op ab t d a m => exact (exec_collective_next h).elim
  case movSReg => exact step_movSReg hL hr h
  case movSReg64 => exact step_movSReg64 hL hr h
  case mov => exact step_mov hr hbase h
  case mapa => exact step_mapa hL hr hbase h
  case setp => exact step_setp hr hbase h
  case ibin => exact step_ibin hr hbase h
  case iun => exact step_iun hr hbase h
  case shl => exact step_shl hr hbase h
  case shr => exact step_shr hr hbase h
  case bfe => exact step_bfe hr hbase h
  case popc => exact step_popc hr hbase h
  case mulWide => exact step_mulWide hr hbase h
  case madLo => exact step_madLo hr hbase h
  case madWide => exact step_madWide hr hbase h
  case selp => exact step_selp hr hbase h
  case pbin => exact step_pbin hr hbase h
  case pnot => exact step_pnot hr hbase h
  case cvtaToGlobal => exact step_cvtaToGlobal hr hbase h
  case cvtaParam => exact step_cvtaParam hr hbase h
  case cvtaShared => exact step_cvtaShared hL hr hbase h
  case cvtaToShared => exact step_cvtaToShared hL hr hbase h
  case atom =>
    exact describes_dsts_noValue hr h rfl (fun j => .var (.memRead site j)) fun j => by simp [SymTerm.eval, hL.memReadNone]
  case pack => exact step_pack hr hbase h
  case prmt => exact step_prmt hr hbase h
  case addx2 => exact step_addx2 hr hbase h
  case unpack => exact step_unpack hr hbase h
  case ldmatrix => simp [exec] at h
  case stmatrix => simp [exec] at h
  case mmaSync => simp [exec] at h
  case wgmma => simp [exec] at h
  case tcLd => simp [exec] at h
  all_goals exact describes_forget hr h

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem getD_insertAll (keys : List RegKey) (f : RegKey → SymTerm) (m : Std.HashMap RegKey SymTerm)
    (k : RegKey) (fallback : SymTerm) :
    (keys.foldl (fun m k => m.insert k (f k)) m).getD k fallback =
      if k ∈ keys then f k else m.getD k fallback := by
  induction keys generalizing m with
  | nil => simp
  | cons j keys ih =>
    simp only [List.foldl_cons, ih, Std.HashMap.getD_insert, beq_iff_eq, List.mem_cons]
    by_cases h : k ∈ keys
    · simp [h]
    · by_cases hj : j = k
      · subst hj; simp
      · simp [h, hj, Ne.symm hj]

/-- Where `c` reads as whether a branch ran, the registers after either arm, merged by it, describe
those after the arm that ran. -/
theorem Describes.merge {env : Var → Option ℤ} {c : SymTerm} {p : Bool} {a b : SymRegs} {rf : RegFile 𝕜}
    (hc : Reads (𝕜 := 𝕜) env .pred c p) (ha : p = true → a.Describes env rf) (hb : p = false → b.Describes env rf) :
    (SymRegs.merge c a b).Describes env rf := by
  intro τ k
  simp only [SymRegs.merge, SymRegs.get]
  rw [getD_insertAll]
  split
  · exact cast (by cases p <;> rfl) (reads_selp (u := rf.get ⟨k⟩) (v := rf.get ⟨k⟩) hc
      (fun h => ha h τ k) (fun h => hb h τ k))
  · rename_i hk
    simp only [Std.HashMap.getD_empty]
    simp only [Std.HashMap.map_fst_toList_eq_keys, List.mem_append, Std.HashMap.mem_keys, not_or] at hk
    cases p with
    | false => simpa only [SymRegs.get, Std.HashMap.getD_eq_fallback hk.2] using hb rfl τ k
    | true => simpa only [SymRegs.get, Std.HashMap.getD_eq_fallback hk.1] using ha rfl τ k

/-- A guard's term reads as whether it holds. -/
theorem reads_guard {env : Var → Option ℤ} {r : SymRegs} {rf : RegFile 𝕜} (hr : r.Describes env rf) (g : Guard) :
    Reads (𝕜 := 𝕜) env .pred (r.guard g) (g.holds rf) := by
  have hp : Reads (𝕜 := 𝕜) env .pred (r.get .pred g.pred.idx) (rf.get g.pred) := hr .pred g.pred.idx
  have hb : g.holds rf = (rf.get g.pred != g.neg) := rfl
  intro z hz
  rw [hb]
  simp only [SymRegs.guard] at hz
  cases hneg : g.neg
  · simp only [hneg, Bool.false_eq_true, ite_false] at hz
    rw [hp z hz]
    cases rf.get g.pred <;> rfl
  · simp only [hneg, ite_true] at hz
    rw [SymTerm.eval_mk1] at hz
    obtain ⟨zp, hzp, hz⟩ := eval_app1_some hz
    simp only [Fn1.evalIn, Fn1.eval, Option.some.injEq] at hz
    rw [← hz, hp zp hzp]
    cases rf.get g.pred <;> rfl

/-- An instruction with its guard, as the semantics runs it: its own step where the guard holds, a
step past it where it does not. -/
theorem execG_next {gi : GInstr} (h : execG L tid gi th sh = .next th' sh') :
    (gi.guard.all (·.holds th.regs) = true ∧ ∃ th'', exec L tid gi.instr th sh = .next th'' sh' ∧ th'.regs = th''.regs) ∨
      (gi.guard.all (·.holds th.regs) = false ∧ th'.regs = th.regs) := by
  have access (h : execAccess L tid gi.instr th sh = .next th' sh') :
      ∃ th'', exec L tid gi.instr th sh = .next th'' sh' ∧ th'.regs = th''.regs := by
    unfold execAccess at h
    split_ifs at h
    split at h
    · rename_i th'' sh'' he
      injection h with h1 h2
      subst h1 h2
      exact ⟨th'', he, rfl⟩
    · rename_i o hne
      exact (hne _ _ h).elim
  unfold execG at h
  cases hg : gi.guard with
  | none => rw [hg] at h; exact Or.inl ⟨rfl, access h⟩
  | some c =>
    rw [hg] at h
    simp only at h
    split_ifs at h with hc
    · exact Or.inl ⟨by simpa using hc, access h⟩
    · injection h with h1 h2
      subst h1
      exact Or.inr ⟨by simpa using hc, rfl⟩

/-- Dropping probe ghost registers to `.unknown` preserves `Describes`. -/
theorem Describes.dropProbes {env : Var → Option ℤ} {rf : RegFile 𝕜} {r₀ : SymRegs}
    (xs : List (Ty × Nat)) {acc : SymRegs} (hacc : acc.Describes env rf) :
    (xs.foldl (fun a (τ, k) => if r₀.map.contains (tyCode τ, k) then a.set τ k .unknown else a) acc).Describes env rf := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons p xs ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · intro τ k
      rw [get_set]
      split
      · exact Reads.of_eval_none rfl _
      · exact hacc τ k
    · exact hacc

theorem stepProbes_sound {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ} {r : SymRegs}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜} (hL : ThreadEnv L tid env) {i : Instr}
    (hnp : ¬ (i matches .mbarTryWaitParity ..)) (hr : r.Describes env th.regs)
    (hbase : r.BaseReads env th) (hg : GlobalLoadsRead L env site th sh i) (hs : SharedLoadsRead L env site tid th sh i)
    (h : exec L tid i th sh = .next th' sh') :
    (r.stepProbes L i site).Describes env th'.regs := by
  unfold SymRegs.stepProbes
  split_ifs with hm
  · exact False.elim (hnp hm)
  · exact Describes.dropProbes (probeGhosts i) (step_sound hL hnp hr hbase hg hs h)

/-- A guarded instruction's step is sound: where its guard's term reads as whether the guard holds,
its results where it does, the old values elsewhere. -/
theorem stepGuarded_sound (hL : ThreadEnv L tid env) {gi : GInstr} {gt : SymTerm}
    (hnp : ¬ (gi.instr matches .mbarTryWaitParity ..))
    (hgt : Reads (𝕜 := 𝕜) env .pred gt (gi.guard.all (·.holds th.regs))) (hr : r.Describes env th.regs)
    (hbase : r.BaseReads env th)
    (hg : GlobalLoadsRead L env site th sh gi.instr) (hs : SharedLoadsRead L env site tid th sh gi.instr)
    (h : execG L tid gi th sh = .next th' sh') :
    (r.stepGuarded L gt gi.instr site).Describes env th'.regs := by
  intro τ k
  simp only [SymRegs.stepGuarded]
  set r' := r.stepProbes L gi.instr site
  set ghosts := (probeGhosts gi.instr).filter fun (τ, k) => r'.map.contains (tyCode τ, k) || r.map.contains (tyCode τ, k)
  rw [get_setAll (gi.instr.dsts ++ ghosts) (fun τ k => SymTerm.mk3 .selp gt (r'.get τ k) (r.get τ k))]
  rcases execG_next h with ⟨hp, th'', he, hregs⟩ | ⟨hp, hregs⟩
  · rw [hregs]
    split
    · have hnew := stepProbes_sound hL hnp hr hbase hg hs he τ k
      simpa [hp] using reads_selp (v := th''.regs.get ⟨k⟩) hgt (fun _ => hnew) (fun h => by simp [hp] at h)
    · rename_i hk
      have hk_dst : (τ, k) ∉ gi.instr.dsts := fun hm => hk (List.mem_append_left ghosts hm)
      rw [exec_frame he ⟨k⟩ hk_dst]
      exact hr τ k
  · rw [hregs]
    split
    · simpa [hp] using reads_selp (u := th.regs.get ⟨k⟩) hgt (fun h => by simp [hp] at h) (fun _ => hr τ k)
    · exact hr τ k

end SymRegs

end PtxSem.Symbolic
