import Reconstruct.Numerics.SignCopy

/-! A bf16 widened to f32 by its code. bf16's codes are f32's high halves (the same sign, exponent
field and bias; the mantissa's top 7 bits), so an f32 code whose low 16 bits are zero has the value
its high 16 bits have as a bf16 code (`ofBits_fp32_shift`). Hence `x & 0xFFFF0000` read as an f32 is
`x`'s high 16-bit element read as a bf16, and `x << 16` its low one (`widen_and`, `widen_shl`), for
`x` a word of two 16-bit elements or an integer (`Val.IsWordOf`). -/

namespace ErrorBound
open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics PtxSem.Semantics.FloatCodeIdioms

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-! ## Codes -/

/-- The value of a bf16 code, by its fields; `none` for infinities and NaN. -/
def decodeBF16 (n : ℕ) : Option 𝕜 :=
  let sign : 𝕜 := if n / 2 ^ 15 = 1 then -1 else 1
  if n / 2 ^ 7 % 2 ^ 8 = 255 then none
  else if n / 2 ^ 7 % 2 ^ 8 = 0 then some (sign * (n % 2 ^ 7 : ℕ) * 2 ^ (-133 : ℤ))
  else some (sign * (2 ^ 7 + (n % 2 ^ 7 : ℕ)) * 2 ^ (((n / 2 ^ 7 % 2 ^ 8 : ℕ) : ℤ) - 134))

theorem decode_bf16 (c : BitVec (FloatBits.width FloatFormat.bf16)) :
    FloatBits.decode (α := 𝕜) FloatFormat.bf16 c = decodeBF16 c.toNat := by
  have hm : FloatFormat.bf16.mbits = 7 := rfl
  have he : FloatFormat.bf16.ebits = 8 := rfl
  have hb : FloatFormat.bf16.bias = 127 := rfl
  have hn : FloatFormat.bf16.nonFinite = .ieee := rfl
  have hmin : FloatFormat.bf16.emin = -126 := rfl
  unfold FloatBits.decode decodeBF16
  simp only [hm, he, hb, hn, hmin]
  generalize c.toNat = n
  split_ifs <;> simp_all <;> ring_nf <;> simp

omit [FloorRing 𝕜] in
/-- An f32 code of zero low half: the value of its high half as a bf16 code. -/
theorem decodeF32_shift {n : ℕ} (hn : n < 2 ^ 16) : decodeF32 (𝕜 := 𝕜) (n * 2 ^ 16) = decodeBF16 n := by
  have h1 : n * 2 ^ 16 / 2 ^ 31 = n / 2 ^ 15 := by omega
  have h2 : expField (n * 2 ^ 16) = n / 2 ^ 7 % 2 ^ 8 := by unfold expField; omega
  have h3 : mantField (n * 2 ^ 16) = n % 2 ^ 7 * 2 ^ 16 := by unfold mantField; omega
  have hsub : (2 : 𝕜) ^ (-149 : ℤ) = 2 ^ (-133 : ℤ) / 65536 := by
    rw [show (-149 : ℤ) = -133 + (-16) by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have hnorm : ∀ e : ℤ, (2 : 𝕜) ^ (e - 150) = 2 ^ (e - 134) / 65536 := fun e => by
    rw [show e - 150 = (e - 134) + (-16) by ring, zpow_add₀ two_ne_zero, zpow_neg, div_eq_mul_inv]; norm_num
  unfold decodeF32 decodeBF16
  dsimp only
  rw [h1, h2, h3]
  generalize (if n / 2 ^ 15 = 1 then (-1 : 𝕜) else 1) = sign
  generalize n / 2 ^ 7 % 2 ^ 8 = e
  split_ifs
  · rfl
  · congr 1; rw [hsub]; push_cast; ring
  · congr 1; rw [hnorm]; push_cast; ring

/-- bf16's code width. -/
theorem width_bf16 : FloatBits.width FloatFormat.bf16 = 16 := rfl

theorem toNat_ofInt_bf16 (z : ℤ) :
    (BitVec.ofInt (FloatBits.width FloatFormat.bf16) z).toNat = (z % 2 ^ 16).toNat := by
  rw [BitVec.toNat_ofInt]
  rfl

/-- An f32 code of zero low half read as f32: its high half read as bf16 (the infinities' codes too). -/
theorem ofBits_fp32_shift {n : ℕ} (hn : n < 2 ^ 16) :
    FP.ofBits (𝕜 := 𝕜) .fp32 ((n * 2 ^ 16 : ℕ) : ℤ) = FP.ofBits .bf16 (n : ℤ) := by
  have hm32 : ((n * 2 ^ 16 : ℕ) : ℤ) % 2 ^ FloatBits.width FloatFormat.fp32 = ((n * 2 ^ 16 : ℕ) : ℤ) := by
    show ((n * 2 ^ 16 : ℕ) : ℤ) % 2 ^ 32 = _
    exact Int.emod_eq_of_lt (by positivity) (by push_cast; omega)
  have hm16 : (n : ℤ) % 2 ^ FloatBits.width FloatFormat.bf16 = n := by
    show (n : ℤ) % 2 ^ 16 = _
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hn)
  have hneg : (((n * 2 ^ 16 : ℕ) : ℤ) = ((FP.negInf .fp32 : ℕ) : ℤ)) ↔ ((n : ℤ) = ((FP.negInf .bf16 : ℕ) : ℤ)) := by
    simp only [FP.negInf, FloatFormat.fp32, FloatFormat.bf16]; push_cast; omega
  have hpos : (((n * 2 ^ 16 : ℕ) : ℤ) = ((FP.posInf .fp32 : ℕ) : ℤ)) ↔ ((n : ℤ) = ((FP.posInf .bf16 : ℕ) : ℤ)) := by
    simp only [FP.posInf, FloatFormat.fp32, FloatFormat.bf16]; push_cast; omega
  have hi32 : FloatFormat.fp32.nonFinite = .ieee := rfl
  have hi16 : FloatFormat.bf16.nonFinite = .ieee := rfl
  unfold FP.ofBits
  rw [hm32, hm16]
  simp only [hneg, hpos, hi32, hi16, true_and]
  split_ifs
  · rfl
  · rfl
  · rw [decode_fp32, toNat_ofInt_fp32, decode_bf16, toNat_ofInt_bf16]
    have hb : bitsOf .w32 ((n * 2 ^ 16 : ℕ) : ℤ) = n * 2 ^ 16 := by
      unfold bitsOf; simp only [Width.bits]
      rw [Int.emod_eq_of_lt (by positivity) (by push_cast; omega)]; push_cast; omega
    have hc : ((n : ℤ) % 2 ^ 16).toNat = n := by
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hn)]; simp
    rw [hb, hc, decodeF32_shift hn]

/-- A bf16's code read back: the bf16 (the infinities too). -/
theorem ofBits_bf16_of_toBits {x : ExtReal 𝕜} {c : ℤ} (h : FP.toBits .bf16 x = some c) :
    0 ≤ c ∧ c < 2 ^ 16 ∧ FP.ofBits .bf16 c = some x := by
  match x, h with
  | some (some y), h =>
    simp only [FP.toBits] at h
    split_ifs at h with hd
    simp only [Option.some.injEq] at h
    subst h
    have hlt : (FloatBits.encode (α := 𝕜) FloatFormat.bf16 y).toNat < 2 ^ 16 :=
      (FloatBits.encode (α := 𝕜) FloatFormat.bf16 y).isLt
    refine ⟨by positivity, by exact_mod_cast hlt, ?_⟩
    have hmod : (((FloatBits.encode (α := 𝕜) FloatFormat.bf16 y).toNat : ℤ)) % 2 ^ FloatBits.width FloatFormat.bf16 =
        (FloatBits.encode (α := 𝕜) FloatFormat.bf16 y).toNat := by
      show _ % 2 ^ 16 = _
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)
    have hofInt : BitVec.ofInt (FloatBits.width FloatFormat.bf16)
        ((FloatBits.encode (α := 𝕜) FloatFormat.bf16 y).toNat : ℤ) = FloatBits.encode (α := 𝕜) FloatFormat.bf16 y := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_ofInt_bf16]
      have : (((FloatBits.encode (α := 𝕜) FloatFormat.bf16 y).toNat : ℤ)) % 2 ^ 16 =
          (FloatBits.encode (α := 𝕜) FloatFormat.bf16 y).toNat := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)
      rw [this]; simp
    -- an infinity's code has no finite value, so a finite one's code is no infinity's
    have hd' := hd
    rw [decode_bf16] at hd'
    unfold FP.ofBits
    rw [hmod, hofInt, hd]
    rw [if_neg, if_neg]
    · rfl
    · rintro ⟨-, hp⟩
      have : (FloatBits.encode (α := 𝕜) FloatFormat.bf16 y).toNat = FP.posInf .bf16 := by exact_mod_cast hp
      rw [this] at hd'
      simp [FP.posInf, FloatFormat.bf16, decodeBF16] at hd'
    · rintro ⟨-, hp⟩
      have : (FloatBits.encode (α := 𝕜) FloatFormat.bf16 y).toNat = FP.negInf .bf16 := by exact_mod_cast hp
      rw [this] at hd'
      simp [FP.negInf, FloatFormat.bf16, decodeBF16] at hd'
  | some none, h =>
    simp only [FP.toBits, FloatFormat.bf16, if_true, Option.some.injEq] at h
    subst h
    refine ⟨by simp [FP.posInf], by simp [FP.posInf], ?_⟩
    simp [FP.ofBits, FP.posInf, FP.negInf, FloatBits.width]
    rfl
  | none, h =>
    simp only [FP.toBits, FloatFormat.bf16, if_true, Option.some.injEq] at h
    subst h
    refine ⟨by simp [FP.negInf], by simp [FP.negInf], ?_⟩
    simp [FP.ofBits, FP.negInf, FloatBits.width]
    rfl

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
/-- An integer read as bf16: its low 16 bits read so. -/
theorem ofBits_bf16_mod (z : ℤ) : FP.ofBits (𝕜 := 𝕜) .bf16 (z % 2 ^ 16) = FP.ofBits .bf16 z := by
  have hmm : z % 2 ^ 16 % 2 ^ FloatBits.width FloatFormat.bf16 = z % 2 ^ FloatBits.width FloatFormat.bf16 :=
    Int.emod_emod_of_dvd _ (dvd_refl _)
  have hbv : BitVec.ofInt (FloatBits.width FloatFormat.bf16) (z % 2 ^ 16) = BitVec.ofInt (FloatBits.width FloatFormat.bf16) z := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_ofInt_bf16, toNat_ofInt_bf16, Int.emod_emod_of_dvd _ (dvd_refl _)]
  unfold FP.ofBits
  rw [hmm, hbv]

/-! ## Words -/

/-- A 16-bit element of format `G` as a register half holds it: bits, or a number of `G`. -/
def _root_.PtxSem.Semantics.Val.IsHalfOf (G : FloatFormat) (v : Val 𝕜) : Prop :=
  (∃ z, v = .int z) ∨ ∃ y, v = .num G y

/-- A 32-bit word of two 16-bit elements of format `G`: an integer's bits, or a pair of such halves. -/
def _root_.PtxSem.Semantics.Val.IsWordOf (G : FloatFormat) (v : Val 𝕜) : Prop :=
  (∃ z, v = .int z) ∨ ∃ p q, v = .pair p q ∧ p.IsHalfOf G ∧ q.IsHalfOf G

/-- `n & 0xFFFF0000` of a 32-bit `n`: its high half, at its place. -/
theorem and_highHalf {n : ℕ} (hn : n < 2 ^ 32) : n &&& 0xFFFF0000 = n / 2 ^ 16 * 2 ^ 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : 16 ≤ i
  · by_cases hi' : i < 32
    · have : (0xFFFF0000 : ℕ).testBit i = true := by interval_cases i <;> rfl
      simp [this, hi, Nat.sub_add_cancel hi]
    · have h1 : (0xFFFF0000 : ℕ).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 32 ≤ i)))
      have h2 : n.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h1, hi, Nat.sub_add_cancel hi, h2]
  · have : (0xFFFF0000 : ℕ).testBit i = false := by
      have : i < 16 := by omega
      interval_cases i <;> rfl
    simp [this, hi]

variable [Spec.Transcendental 𝕜]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn1.evalVal_hi_b32_int (M0 : Mem 𝕜) (z : ℤ) :
    Fn1.evalVal M0 (.hi .b32) (.int z) = some (.int (z / 2 ^ 16 % 2 ^ 16)) := by
  simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Fn1.instr, PackTy.part, PackTy.whole, Width.bits, Scratch.run, exec,
    Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.setOpt, Thread.next, RegFile.get,
    RegFile.set, Val.half, withSome, PtxSem.Semantics.upd]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn1.evalVal_lo_b32_int (M0 : Mem 𝕜) (z : ℤ) :
    Fn1.evalVal M0 (.lo .b32) (.int z) = some (.int (z % 2 ^ 16)) := by
  simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Fn1.instr, PackTy.part, PackTy.whole, Width.bits, Scratch.run, exec,
    Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.setOpt, Thread.next, RegFile.get,
    RegFile.set, Val.half, withSome, PtxSem.Semantics.upd]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn1.evalVal_hi_b32_pair (M0 : Mem 𝕜) (p q : Val 𝕜) : Fn1.evalVal M0 (.hi .b32) (.pair p q) = some q := by
  simp [PackTy.whole, PackTy.part, Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
    Scratch.r, Thread.eval, Thread.set, Thread.setOpt, Thread.next, RegFile.get, RegFile.set, Val.half, withSome,
    PtxSem.Semantics.upd]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn1.evalVal_lo_b32_pair (M0 : Mem 𝕜) (p q : Val 𝕜) : Fn1.evalVal M0 (.lo .b32) (.pair p q) = some p := by
  simp [PackTy.whole, PackTy.part, Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
    Scratch.r, Thread.eval, Thread.set, Thread.setOpt, Thread.next, RegFile.get, RegFile.set, Val.half, withSome,
    PtxSem.Semantics.upd]

omit [Spec.Transcendental 𝕜] in
/-- An integer `n · 2^16` (`n` 16 bits) read as f32: `n` read as bf16. -/
theorem ofVal_fp32_high {c : ℤ} {n : ℕ} (hn : n < 2 ^ 16) (h : c = ((n * 2 ^ 16 : ℕ) : ℤ)) :
    FP.ofVal (𝕜 := 𝕜) .fp32 (.int c) = FP.ofBits .bf16 (n : ℤ) := by
  subst h; exact ofBits_fp32_shift hn

omit [Spec.Transcendental 𝕜] in
/-- A 16-bit half's bits (`Val.bits?`) read as bf16: the half read so. -/
theorem ofBits_half {q : Val 𝕜} (hq : q.IsHalfOf .bf16) {b : ℤ} (hb : q.bits? .w16 = some b) :
    FP.ofBits .bf16 (((b % 2 ^ 16).toNat : ℕ) : ℤ) = FP.ofVal .bf16 q := by
  have hcast : (((b % 2 ^ 16).toNat : ℕ) : ℤ) = b % 2 ^ 16 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  rw [hcast, ofBits_bf16_mod]
  rcases hq with ⟨z, rfl⟩ | ⟨y, rfl⟩
  · simp only [Val.bits?, Option.some.injEq] at hb; subst hb; rfl
  · simp only [Val.bits?, FloatFormat.regWidth?, FloatFormat.bf16, if_true] at hb
    obtain ⟨-, -, h⟩ := ofBits_bf16_of_toBits hb
    rw [h]; simp [FP.ofVal]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn2.evalVal_and_pairBits (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) {p q : Val 𝕜} {z m : ℤ}
    (hz : (Val.pair p q).bits? .w32 = some z) :
    Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) (.pair p q) (.int m) =
      some (.int ((bitsOf .w32 z &&& bitsOf .w32 m : ℕ) : ℤ)) := by
  have hlt : bitsOf .w32 z &&& bitsOf .w32 m < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left (bitsOf_lt z)
  have hm : (Val.int m : Val 𝕜).bits? .w32 = some m := rfl
  simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval,
    Thread.set, Thread.setInt, Thread.next, RegFile.get, RegFile.set, withIntOr, withSome,
    PtxSem.Semantics.upd, hz, hm, IBin.eval]
  have hr (z : ℤ) : bitsOf .w32 ((⟨bas, .w32⟩ : ITy).read z) = bitsOf .w32 z := SymTerm.bitsOf_read ⟨bas, .w32⟩ z
  rw [hr, hr]
  exact Int.emod_eq_of_lt (by positivity) (by simp [Width.bits]; exact_mod_cast hlt)

omit [IsStrictOrderedRing 𝕜] in
theorem Fn2.evalVal_and_pairLanes (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) {p q : Val 𝕜} {m : ℤ}
    (hz : (Val.pair p q).bits? .w32 = none) :
    Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) (.pair p q) (.int m) = laneBin .and .w32 (.pair p q) (.int m) := by
  simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval,
    Thread.set, Thread.next, RegFile.get, RegFile.set, withIntOr, withSome, hz]
  generalize laneBin (𝕜 := 𝕜) IBin.and Width.w32 (.pair p q) (.int m) = o
  cases o <;> simp [PtxSem.Semantics.upd]

/-- `x & 0xFFFF0000` of a word of two bf16 elements (or an integer) read as f32: its high half read
as bf16. -/
theorem widen_and (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) {v r : Val 𝕜} (hv : v.IsWordOf .bf16)
    (hr : Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) v (.int 0xFFFF0000) = some r) :
    ∃ u, Fn1.evalVal M0 (.hi .b32) v = some u ∧ FP.ofVal .fp32 r = FP.ofVal .bf16 u := by
  have hm : bitsOf .w32 0xFFFF0000 = 0xFFFF0000 := by norm_num [bitsOf, Width.bits]
  rcases hv with ⟨z, rfl⟩ | ⟨p, q, rfl, hp, hq⟩
  · rw [Fn2.evalVal_and_int, Option.some.injEq] at hr
    subst hr
    refine ⟨_, Fn1.evalVal_hi_b32_int M0 z, ?_⟩
    rw [hm, and_highHalf (bitsOf_lt z)]
    have hlt : bitsOf .w32 z / 2 ^ 16 < 2 ^ 16 := by have := bitsOf_lt z; omega
    rw [ofVal_fp32_high hlt rfl]
    simp only [FP.ofVal]
    congr 1
    unfold bitsOf; simp only [Width.bits]; omega
  · refine ⟨q, Fn1.evalVal_hi_b32_pair M0 p q, ?_⟩
    cases hz : (Val.pair p q).bits? .w32 with
    | some z =>
      rw [Fn2.evalVal_and_pairBits env M0 bas hz, Option.some.injEq] at hr
      subst hr
      simp [Val.bits?, Width.half?, Option.bind_eq_some_iff, Width.bits] at hz
      obtain ⟨pb, hpb, qb, hqb, rfl⟩ := hz
      rw [hm]
      have hz0 : 0 ≤ pb % 2 ^ 16 + qb % 2 ^ 16 * 2 ^ 16 := by
        have := Int.emod_nonneg pb (by norm_num : (2 : ℤ) ^ 16 ≠ 0)
        have := Int.emod_nonneg qb (by norm_num : (2 : ℤ) ^ 16 ≠ 0)
        positivity
      have hb : bitsOf .w32 (pb % 65536 + qb % 65536 * 65536) =
          (pb % 2 ^ 16).toNat + (qb % 2 ^ 16).toNat * 2 ^ 16 := by
        unfold bitsOf; simp only [Width.bits]; omega
      rw [hb, and_highHalf (by omega)]
      have hq16 : (qb % 2 ^ 16).toNat < 2 ^ 16 := by omega
      rw [ofVal_fp32_high hq16 (by push_cast; congr 1; omega), ofBits_half hq hqb]
    | none =>
      rw [Fn2.evalVal_and_pairLanes env M0 bas hz] at hr
      rcases hp with ⟨zp, rfl⟩ | ⟨yp, rfl⟩ <;> rcases hq with ⟨zq, rfl⟩ | ⟨yq, rfl⟩
      · simp [Val.bits?, Width.half?] at hz
      · simp [laneBin, laneWidth?, Val.floatWidth?, FloatFormat.regWidth?, FloatFormat.bf16, Val.lanes,
          Width.half?, Width.bits, laneLogic, floatMask, signMask, IBin.eval, bitsOf, Val.ofLanes,
          List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
          List.mapM_cons, List.mapM_nil, List.range'] at hr
        subst hr
        simp [FP.ofVal, FP.pairVal, FloatBits.width, FloatFormat.bf16, FloatFormat.fp32]
      · simp [laneBin, laneWidth?, Val.floatWidth?, FloatFormat.regWidth?, FloatFormat.bf16, Val.lanes,
          Width.half?, Width.bits, laneLogic, floatMask, signMask, IBin.eval, bitsOf, Val.ofLanes,
          List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
          List.mapM_cons, List.mapM_nil, List.range'] at hr
        subst hr
        have hand : (zq % 65536).toNat &&& 65535 = (zq % 65536).toNat := by
          rw [show (65535 : ℕ) = 2 ^ 16 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega
        rw [hand, ofVal_fp32_high (n := (zq % 65536).toNat) (by omega) (by push_cast; omega)]
        have hcast : (((zq % 65536).toNat : ℕ) : ℤ) = zq % 2 ^ 16 := by omega
        rw [hcast, ofBits_bf16_mod]; rfl
      · simp [laneBin, laneWidth?, Val.floatWidth?, FloatFormat.regWidth?, FloatFormat.bf16, Val.lanes,
          Width.half?, Width.bits, laneLogic, floatMask, signMask, IBin.eval, bitsOf, Val.ofLanes,
          List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
          List.mapM_cons, List.mapM_nil, List.range'] at hr
        subst hr
        simp [FP.ofVal, FP.pairVal, FloatBits.width, FloatFormat.bf16, FloatFormat.fp32]

/-- `x << 16` of a word of two bf16 elements (or an integer) read as f32: its low half read as bf16. -/
theorem widen_shl (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) {v r : Val 𝕜} (hv : v.IsWordOf .bf16)
    (hr : Fn2.evalVal env M0 (.shl ⟨bas, .w32⟩) v (.int 16) = some r) :
    ∃ u, Fn1.evalVal M0 (.lo .b32) v = some u ∧ FP.ofVal .fp32 r = FP.ofVal .bf16 u := by
  rcases hv with ⟨z, rfl⟩ | ⟨p, q, rfl, hp, hq⟩
  · refine ⟨_, Fn1.evalVal_lo_b32_int M0 z, ?_⟩
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
      Thread.eval, Thread.set, Thread.setInt, Thread.next, RegFile.get, RegFile.set, withIntOr, withInt, withSome,
      PtxSem.Semantics.upd, Val.bits?, Width.half?, Width.bits] at hr
    subst hr
    rw [ofVal_fp32_high (n := (z % 2 ^ 16).toNat) (by omega) (by push_cast; omega)]
    have hcast : (((z % 2 ^ 16).toNat : ℕ) : ℤ) = z % 2 ^ 16 := by omega
    rw [hcast]; rfl
  · refine ⟨p, Fn1.evalVal_lo_b32_pair M0 p q, ?_⟩
    have h16 : (Val.int 16 : Val 𝕜).bits? .w32 = some 16 := rfl
    rcases hp with ⟨zp, rfl⟩ | ⟨yp, rfl⟩
    · cases hz : (Val.pair (.int zp) q).bits? .w32 with
      | some z =>
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
          Thread.eval, Thread.set, Thread.setInt, Thread.next, RegFile.get, RegFile.set, withIntOr, withInt, withSome,
          PtxSem.Semantics.upd, hz, h16, Width.half?, Width.bits] at hr
        subst hr
        simp [Val.bits?, Width.half?, Option.bind_eq_some_iff, Width.bits] at hz
        obtain ⟨qb, hqb, rfl⟩ := hz
        rw [ofVal_fp32_high (n := (zp % 2 ^ 16).toNat) (by omega) (by push_cast; omega)]
        have hcast : (((zp % 2 ^ 16).toNat : ℕ) : ℤ) = zp % 2 ^ 16 := by omega
        rw [hcast, ofBits_bf16_mod]; rfl
      | none =>
        rcases hq with ⟨zq, rfl⟩ | ⟨yq, rfl⟩
        · simp [Val.bits?, Width.half?] at hz
        · have hw16 : FloatFormat.bf16.regWidth? = some Width.w16 := rfl
          simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
            Thread.eval, Thread.set, Thread.setInt, Thread.next, RegFile.get, RegFile.set, withIntOr, withInt,
            withSome, PtxSem.Semantics.upd, hz, h16, Width.half?, Width.bits, laneShift, Val.floatWidth?,
            hw16, Val.lanes, Val.ofLanes] at hr
          subst hr
          rw [ofVal_fp32_high (n := (zp % 2 ^ 16).toNat) (by omega) (by push_cast; omega)]
          have hcast : (((zp % 2 ^ 16).toNat : ℕ) : ℤ) = zp % 2 ^ 16 := by omega
          rw [hcast, ofBits_bf16_mod]; rfl
    · simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
        Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, withInt, withSome,
        PtxSem.Semantics.upd, h16, Width.half?, Width.bits] at hr
      subst hr
      simp [FP.ofVal, FP.pairVal, FloatBits.width, FloatFormat.bf16, FloatFormat.fp32]

end ErrorBound
