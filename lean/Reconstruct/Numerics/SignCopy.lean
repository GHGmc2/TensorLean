import PtxSem.Symbolic.ValueEval
import PtxSem.Symbolic.MetaTheory.TermEval
import PtxSem.Semantics.FloatCodeIdioms

/-! A sign copy on f32 operands, `(z & 0x80000000) | v` (`tanhf`'s sign, libdevice's `copysignf`):
the `and` gives `z`'s sign bit, the `or` sets it on `v`, so the result is `-|v|` for `z < 0` and `v`
otherwise. The semantics reads an integer instruction on a float by its code where it has one and on
the number where it has none (`floatMask`); both readings give the same. On codes as natural numbers
(`bitsOf`), values by `decodeF32`. -/

namespace ErrorBound
open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics PtxSem.Semantics.FloatCodeIdioms

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-! ## Bits of a 32-bit code -/

/-- A 32-bit code's sign bit, `n / 2^31`, is 0 or 1. -/
theorem signBit_le_one {n : ℕ} (hn : n < 2 ^ 32) : n / 2 ^ 31 ≤ 1 := by
  have : n / 2 ^ 31 < 2 := Nat.div_lt_of_lt_mul (by norm_num; omega)
  omega

/-- `n &&& 2^31` for a 32-bit code: its sign bit, at its place. -/
theorem and_signBit {n : ℕ} (hn : n < 2 ^ 32) : n &&& 2 ^ 31 = n / 2 ^ 31 * 2 ^ 31 := by
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  have := signBit_le_one hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> rw [h] <;> simp

/-- `n ||| 2^31` for a 32-bit code: the sign bit set, the rest as it is. -/
theorem or_signBit {n : ℕ} (hn : n < 2 ^ 32) :
    n ||| 2 ^ 31 = (if n / 2 ^ 31 = 1 then n else n + 2 ^ 31) := by
  have hle := signBit_le_one hn
  split_ifs with h
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hi : 31 = i
    · subst hi; norm_num at h ⊢; simp [Nat.testBit_eq_decide_div_mod_eq, h]
    · simp [hi]
  · have : n < 2 ^ 31 := by
      by_contra hc
      have : 1 ≤ n / 2 ^ 31 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      omega
    exact Nat.or_two_pow_eq_add_of_lt this

/-! ## Values of f32 codes by their sign -/

omit [FloorRing 𝕜] in
/-- A nonzero f32 value is negative exactly where its code's sign bit is set. -/
theorem decodeF32_neg_iff {n : ℕ} {x : 𝕜} (h : decodeF32 n = some x) (hx : x ≠ 0) :
    x < 0 ↔ n / 2 ^ 31 = 1 := by
  unfold decodeF32 at h
  have hk (k : ℤ) : (0 : 𝕜) < 2 ^ k := zpow_pos (by norm_num) k
  have hm : (0 : 𝕜) ≤ mantField n := Nat.cast_nonneg _
  have hn : (0 : 𝕜) < 2 ^ 23 + mantField n := by positivity
  by_cases hs : n / 2 ^ 31 = 1
  · simp only [hs, ↓reduceIte, iff_true] at h ⊢
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h
    · have hpos : (0 : 𝕜) < mantField n := by
        rcases hm.lt_or_eq with hlt | heq
        · exact hlt
        · simp [← heq] at hx
      nlinarith [hk (-149)]
    · nlinarith [hk ((expField n : ℤ) - 150)]
  · simp only [hs, ↓reduceIte, iff_false, not_lt] at h ⊢
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h
    · nlinarith [hk (-149)]
    · nlinarith [hk ((expField n : ℤ) - 150)]

omit [FloorRing 𝕜] in
/-- An f32 code with its sign bit set has a value at most 0. -/
theorem decodeF32_nonpos {n : ℕ} {y : 𝕜} (h : decodeF32 n = some y) (hs : n / 2 ^ 31 = 1) : y ≤ 0 := by
  unfold decodeF32 at h
  have hk (k : ℤ) : (0 : 𝕜) < 2 ^ k := zpow_pos (by norm_num) k
  have hm : (0 : 𝕜) ≤ mantField n := Nat.cast_nonneg _
  split_ifs at h <;> simp only [hs, ↓reduceIte, Option.some.injEq] at h <;> subst h
  · nlinarith [hk (-149)]
  · have : (0 : 𝕜) < 2 ^ 23 + mantField n := by positivity
    nlinarith [hk ((expField n : ℤ) - 150)]

omit [FloorRing 𝕜] in
/-- The sign bit set on an f32 code without it: the value negated. -/
theorem decodeF32_add_signBit {n : ℕ} (hn : n < 2 ^ 31) :
    decodeF32 (n + 2 ^ 31) = (decodeF32 n).map (fun y : 𝕜 => -y) := by
  have hexp : expField (n + 2 ^ 31) = expField n := by
    unfold expField
    have : (n + 2 ^ 31) / 2 ^ 23 = n / 2 ^ 23 + 2 ^ 8 := by omega
    rw [this, Nat.add_mod_right]
  have hmant : mantField (n + 2 ^ 31) = mantField n := by
    unfold mantField; omega
  have hs1 : (n + 2 ^ 31) / 2 ^ 31 = 1 := by omega
  have hs0 : n / 2 ^ 31 = 0 := by omega
  unfold decodeF32
  simp only [hexp, hmant, hs1, hs0, ↓reduceIte]
  split_ifs <;> simp_all <;> ring

/-! ## Readings of integers and f32 numbers -/

omit [FloorRing 𝕜] in
/-- The 32 bits of an integer: below `2^32`. -/
theorem bitsOf_lt (z : ℤ) : bitsOf .w32 z < 2 ^ 32 := by
  unfold bitsOf
  have h0 : 0 ≤ z % 2 ^ Width.w32.bits := Int.emod_nonneg _ (by norm_num [Width.bits])
  have h1 : z % 2 ^ Width.w32.bits < 2 ^ 32 := by
    have := Int.emod_lt_of_pos z (by norm_num [Width.bits] : (0 : ℤ) < 2 ^ Width.w32.bits)
    simpa [Width.bits] using this
  omega

/-- f32's code width. -/
theorem width_fp32 : FloatBits.width FloatFormat.fp32 = 32 := rfl

/-- An integer's 32 bits as a code of f32's width. -/
theorem toNat_ofInt_fp32 (z : ℤ) : (BitVec.ofInt (FloatBits.width FloatFormat.fp32) z).toNat = bitsOf .w32 z := by
  rw [width_fp32, BitVec.toNat_ofInt]
  simp [bitsOf, Width.bits]

/-- An integer read as a finite f32: the value of its 32 bits. -/
theorem decodeF32_of_ofVal_int {z : ℤ} {x : 𝕜} (h : FP.ofVal .fp32 (.int z) = some (x : ExtReal 𝕜)) :
    decodeF32 (bitsOf .w32 z) = some x := by
  simp only [FP.ofVal, FP.ofBits] at h
  split_ifs at h with hinf hpos
  · simp at h
  · simp at h
  · rw [decode_fp32, toNat_ofInt_fp32] at h
    cases hd : decodeF32 (𝕜 := 𝕜) (bitsOf .w32 z) with
    | none => simp [hd] at h
    | some y => simp [hd] at h; rw [h]

/-- A 32-bit code read as f32: its value, where finite. -/
theorem ofVal_int_of_decodeF32 {n : ℕ} (hn : n < 2 ^ 32) {x : 𝕜} (h : decodeF32 n = some x) :
    FP.ofVal .fp32 (.int (n : ℤ)) = some (x : ExtReal 𝕜) := by
  have hbits : bitsOf .w32 (n : ℤ) = n := by
    unfold bitsOf; simp [Width.bits]; omega
  simp only [FP.ofVal, FP.ofBits]
  have hmod : ((n : ℤ) % 2 ^ 32) = (n : ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hn)
  have he : FloatFormat.fp32.ebits = 8 := rfl
  have hm : FloatFormat.fp32.mbits = 23 := rfl
  rw [ite_eq_right_iff.mpr (fun hc => absurd hc ?_), ite_eq_right_iff.mpr (fun hc => absurd hc ?_)]
  · rw [decode_fp32, toNat_ofInt_fp32, hbits, h]; rfl
  · -- `+inf`'s code has an all-ones exponent, which has no finite value
    rintro ⟨-, hpos⟩
    rw [width_fp32, hmod] at hpos
    have hn' : n = 0x7F800000 := by
      have : (n : ℤ) = 0x7F800000 := by simpa [FP.posInf, he, hm] using hpos
      exact_mod_cast this
    subst hn'
    simp [decodeF32, expField] at h
  · -- `-inf`'s code has an all-ones exponent, which has no finite value
    rintro ⟨-, hneg⟩
    rw [width_fp32, hmod] at hneg
    have hn' : n = 0xFF800000 := by
      have : (n : ℤ) = 0xFF800000 := by simpa [FP.negInf, he, hm] using hneg
      exact_mod_cast this
    subst hn'
    simp [decodeF32, expField] at h

/-- An f32 number with a code: the value of its 32 bits. -/
theorem decodeF32_of_toBits {x : 𝕜} {c : ℤ} (hc : FP.toBits .fp32 (x : ExtReal 𝕜) = some c) :
    decodeF32 (bitsOf .w32 c) = some x := by
  simp only [FP.toBits] at hc
  split_ifs at hc with hd
  simp only [Option.some.injEq] at hc
  subst hc
  rw [decode_fp32] at hd
  have hlt : (FloatBits.encode (α := 𝕜) FloatFormat.fp32 x).toNat < 2 ^ 32 :=
    (FloatBits.encode (α := 𝕜) FloatFormat.fp32 x).isLt
  have hb : bitsOf .w32 ((FloatBits.encode (α := 𝕜) FloatFormat.fp32 x).toNat : ℤ) =
      (FloatBits.encode (α := 𝕜) FloatFormat.fp32 x).toNat := by
    unfold bitsOf; simp [Width.bits]; omega
  rw [hb]; exact hd

omit [FloorRing 𝕜] in
/-- The sign bit set on a finite f32 code: `-|y|`. -/
theorem decodeF32_or_signBit {n : ℕ} (hn : n < 2 ^ 32) {y : 𝕜} (h : decodeF32 n = some y) :
    2 ^ 31 ||| n < 2 ^ 32 ∧ decodeF32 (2 ^ 31 ||| n) = some (-|y|) := by
  rw [Nat.lor_comm, or_signBit hn]
  have hle := signBit_le_one hn
  split_ifs with hs
  · rw [h, abs_of_nonpos (decodeF32_nonpos h hs), neg_neg]; exact ⟨hn, rfl⟩
  · have hlt : n < 2 ^ 31 := by
      have : n / 2 ^ 31 = 0 := by omega
      omega
    refine ⟨by omega, ?_⟩
    rw [decodeF32_add_signBit hlt, h, Option.map_some]
    by_cases hy : y = 0
    · simp [hy]
    · rw [abs_of_nonneg (not_lt.mp fun hneg => hs ((decodeF32_neg_iff h hy).mp hneg))]

omit [FloorRing 𝕜] in
/-- The sign bit of a finite nonzero f32 code's value, at its place. -/
theorem signBit_of_decode {n : ℕ} (hn : n < 2 ^ 32) {x : 𝕜} (h : decodeF32 n = some x) (hx : x ≠ 0) :
    ((n &&& 2 ^ 31 : ℕ) : ℤ) = if x < 0 then 2 ^ 31 else 0 := by
  rw [and_signBit hn]
  have hle := signBit_le_one hn
  by_cases hneg : x < 0
  · rw [if_pos hneg, (decodeF32_neg_iff h hx).mp hneg]; norm_num
  · rw [if_neg hneg]
    have : n / 2 ^ 31 ≠ 1 := fun h1 => hneg ((decodeF32_neg_iff h hx).mpr h1)
    have : n / 2 ^ 31 = 0 := by omega
    rw [this]; norm_num

/-! ## `and` and `or` of a 32-bit f32 value with an integer

Generic in the f32 number (with a code or without), as the kernel checks them; a concrete `↑x`
unfolds too deep. -/

/-- An f32 in a 32-bit register: its code as an integer, or its number. -/
def _root_.PtxSem.Semantics.Val.IsF32 (v : Val 𝕜) : Prop := (∃ n, v = .int n) ∨ ∃ y, v = .num .fp32 y

section Instr
variable [Spec.Transcendental 𝕜]

theorem Fn2.evalVal_and_int (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) (n mask : ℤ) :
    Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) (.int n) (.int mask) =
      some (.int ((bitsOf .w32 n &&& bitsOf .w32 mask : ℕ) : ℤ)) := by
  have hlt : bitsOf .w32 n &&& bitsOf .w32 mask < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left (bitsOf_lt n)
  simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval]
  have hr (z : ℤ) : bitsOf .w32 ((⟨bas, .w32⟩ : ITy).read z) = bitsOf .w32 z := SymTerm.bitsOf_read ⟨bas, .w32⟩ z
  rw [hr, hr]
  exact Int.emod_eq_of_lt (by positivity) (by simp [Width.bits]; exact_mod_cast hlt)

theorem Fn2.evalVal_and_code (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) {mask c : ℤ}
    {y : ExtReal 𝕜} (hc : FP.toBits .fp32 y = some c) :
    Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) (.num .fp32 y) (.int mask) =
      some (.int ((bitsOf .w32 c &&& bitsOf .w32 mask : ℕ) : ℤ)) := by
  have he : FloatFormat.fp32.ebits = 8 := rfl
  have hm : FloatFormat.fp32.mbits = 23 := rfl
  have hlt : bitsOf .w32 c &&& bitsOf .w32 mask < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left (bitsOf_lt c)
  simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval,
    Thread.set, Thread.setInt, Thread.next, RegFile.get, RegFile.set, withIntOr, withSome,
    PtxSem.Semantics.upd, Val.bits?, FloatFormat.regWidth?, he, hm, hc, IBin.eval]
  have hr (z : ℤ) : bitsOf .w32 ((⟨bas, .w32⟩ : ITy).read z) = bitsOf .w32 z := SymTerm.bitsOf_read ⟨bas, .w32⟩ z
  rw [hr, hr]
  exact Int.emod_eq_of_lt (by positivity) (by simp [Width.bits]; exact_mod_cast hlt)

theorem Fn2.evalVal_and_noCode (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) {mask : ℤ}
    (hmask : mask % 2 ^ 32 = 2 ^ 31) {y : ExtReal 𝕜} (hc : FP.toBits .fp32 y = none) :
    Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) (.num .fp32 y) (.int mask) =
      some (.int (if y < 0 then 2 ^ 31 else 0)) := by
  have he : FloatFormat.fp32.ebits = 8 := rfl
  have hm : FloatFormat.fp32.mbits = 23 := rfl
  have hmask' : mask % 4294967296 = 2147483648 := by simpa using hmask
  have hndvd : ¬ (4294967296 : ℤ) ∣ mask := by
    intro hd; have := Int.emod_eq_zero_of_dvd hd; omega
  simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval,
    Thread.set, Thread.next, RegFile.get, RegFile.set, withIntOr, withSome,
    PtxSem.Semantics.upd, Val.bits?, FloatFormat.regWidth?, he, hm, hc, laneBin, laneWidth?, Val.floatWidth?,
    Val.lanes, laneLogic, floatMask, signMask, Val.ofLanes, Width.bits, hmask', hndvd]

theorem Fn2.evalVal_or_int (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) (s n : ℤ) :
    Fn2.evalVal env M0 (.ibin .or ⟨bas, .w32⟩) (.int s) (.int n) =
      some (.int ((bitsOf .w32 s ||| bitsOf .w32 n : ℕ) : ℤ)) := by
  have hlt : bitsOf .w32 s ||| bitsOf .w32 n < 2 ^ 32 := Nat.or_lt_two_pow (bitsOf_lt s) (bitsOf_lt n)
  simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval]
  have hr (z : ℤ) : bitsOf .w32 ((⟨bas, .w32⟩ : ITy).read z) = bitsOf .w32 z := SymTerm.bitsOf_read ⟨bas, .w32⟩ z
  rw [hr, hr]
  exact Int.emod_eq_of_lt (by positivity) (by simp [Width.bits]; exact_mod_cast hlt)

theorem Fn2.evalVal_or_code (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) {s c : ℤ}
    {y : ExtReal 𝕜} (hc : FP.toBits .fp32 y = some c) :
    Fn2.evalVal env M0 (.ibin .or ⟨bas, .w32⟩) (.int s) (.num .fp32 y) =
      some (.int ((bitsOf .w32 s ||| bitsOf .w32 c : ℕ) : ℤ)) := by
  have he : FloatFormat.fp32.ebits = 8 := rfl
  have hm : FloatFormat.fp32.mbits = 23 := rfl
  have hlt : bitsOf .w32 s ||| bitsOf .w32 c < 2 ^ 32 := Nat.or_lt_two_pow (bitsOf_lt s) (bitsOf_lt c)
  simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval,
    Thread.set, Thread.setInt, Thread.next, RegFile.get, RegFile.set, withIntOr, withSome,
    PtxSem.Semantics.upd, Val.bits?, FloatFormat.regWidth?, he, hm, hc, IBin.eval, orHalves, Width.half?, Val.half]
  have hr (z : ℤ) : bitsOf .w32 ((⟨bas, .w32⟩ : ITy).read z) = bitsOf .w32 z := SymTerm.bitsOf_read ⟨bas, .w32⟩ z
  rw [hr, hr]
  exact Int.emod_eq_of_lt (by positivity) (by simp [Width.bits]; exact_mod_cast hlt)

theorem Fn2.evalVal_or_noCode (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) {s : ℤ}
    {y : ExtReal 𝕜} (hc : FP.toBits .fp32 y = none) :
    Fn2.evalVal env M0 (.ibin .or ⟨bas, .w32⟩) (.int s) (.num .fp32 y) = floatMask .or .w32 .fp32 y s := by
  have he : FloatFormat.fp32.ebits = 8 := rfl
  have hm : FloatFormat.fp32.mbits = 23 := rfl
  simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval,
    Thread.set, Thread.next, RegFile.get, RegFile.set, withIntOr, withSome,
    Val.bits?, FloatFormat.regWidth?, he, hm, hc, laneBin, laneWidth?, Val.floatWidth?,
    Val.lanes, laneLogic, orHalves, Width.half?, Val.half]
  generalize floatMask (𝕜 := 𝕜) IBin.or Width.w32 FloatFormat.fp32 y s = o
  cases o <;> simp [Val.ofLanes, PtxSem.Semantics.upd]

/-- `and.b32` of an f32 value `x` (finite, not 0) with the sign mask: its sign bit, at its place. -/
theorem and_signMask (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) {mask : ℤ}
    (hmask : mask % 2 ^ 32 = 2 ^ 31) {u : Val 𝕜} (hu : u.IsF32) {x : 𝕜}
    (hx : FP.ofVal .fp32 u = some (x : ExtReal 𝕜)) (hx0 : x ≠ 0) :
    Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) u (.int mask) = some (.int (if x < 0 then 2 ^ 31 else 0)) := by
  have hmaskBits : bitsOf .w32 mask = 2 ^ 31 := by
    unfold bitsOf; simp only [Width.bits]; rw [hmask]; rfl
  rcases hu with ⟨n, rfl⟩ | ⟨y, rfl⟩
  · rw [Fn2.evalVal_and_int, hmaskBits, signBit_of_decode (bitsOf_lt n) (decodeF32_of_ofVal_int hx) hx0]
  · simp only [FP.ofVal, ite_true, Option.some.injEq] at hx
    subst hx
    cases hc : FP.toBits .fp32 (x : ExtReal 𝕜) with
    | some c =>
      rw [Fn2.evalVal_and_code env M0 bas hc, hmaskBits,
        signBit_of_decode (bitsOf_lt c) (decodeF32_of_toBits hc) hx0]
    | none =>
      have hlt : (x : ExtReal 𝕜) < 0 ↔ x < 0 := by norm_cast
      rw [Fn2.evalVal_and_noCode env M0 bas hmask hc]
      simp only [hlt]

/-- `and.b32` of an f32 value with the sign mask: its sign bit, at its place, or 0. -/
theorem and_signMask_bit (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) {mask : ℤ}
    (hmask : mask % 2 ^ 32 = 2 ^ 31) {u : Val 𝕜} (hu : u.IsF32) :
    ∃ neg : Bool, Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) u (.int mask) =
      some (.int (if neg then 2 ^ 31 else 0)) := by
  have hmaskBits : bitsOf .w32 mask = 2 ^ 31 := by
    unfold bitsOf; simp only [Width.bits]; rw [hmask]; rfl
  -- a code's sign bit
  have hbit {n : ℕ} (hn : n < 2 ^ 32) :
      ∃ neg : Bool, ((n &&& 2 ^ 31 : ℕ) : ℤ) = if neg then 2 ^ 31 else 0 := by
    rw [and_signBit hn]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (signBit_le_one hn) with h | h
    · exact ⟨false, by rw [h]; norm_num⟩
    · exact ⟨true, by rw [h]; norm_num⟩
  rcases hu with ⟨n, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨neg, hneg⟩ := hbit (bitsOf_lt n)
    exact ⟨neg, by rw [Fn2.evalVal_and_int, hmaskBits, hneg]⟩
  · cases hc : FP.toBits .fp32 y with
    | some c =>
      obtain ⟨neg, hneg⟩ := hbit (bitsOf_lt c)
      exact ⟨neg, by rw [Fn2.evalVal_and_code env M0 bas hc, hmaskBits, hneg]⟩
    | none =>
      exact ⟨decide (y < 0), by rw [Fn2.evalVal_and_noCode env M0 bas hmask hc]; simp⟩

/-- `or.b32` of an f32 value `w` with the sign bit or with 0: `-|w|` or `w`, an f32 still. -/
theorem or_signBit_val (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic) (neg : Prop) [Decidable neg]
    {u : Val 𝕜} (hu : u.IsF32) {w : 𝕜} (hw : FP.ofVal .fp32 u = some (w : ExtReal 𝕜)) :
    ∃ r, Fn2.evalVal env M0 (.ibin .or ⟨bas, .w32⟩) (.int (if neg then 2 ^ 31 else 0)) u = some r ∧ r.IsF32 ∧
      FP.ofVal .fp32 r = some ((if neg then -|w| else w : 𝕜) : ExtReal 𝕜) := by
  -- on a code `n`: `n` itself, or with the sign bit set
  have hcode {n : ℕ} (hn : n < 2 ^ 32) (hd : decodeF32 n = some w) :
      FP.ofVal .fp32 (.int (((bitsOf .w32 (if neg then 2 ^ 31 else 0) ||| n : ℕ) : ℤ)) : Val 𝕜) =
        some ((if neg then -|w| else w : 𝕜) : ExtReal 𝕜) := by
    by_cases hneg : neg
    · have hs : bitsOf .w32 (2 ^ 31 : ℤ) = 2 ^ 31 := rfl
      obtain ⟨hlt, hd'⟩ := decodeF32_or_signBit hn hd
      simp only [hneg, ite_true, hs]
      exact ofVal_int_of_decodeF32 hlt hd'
    · have hs : bitsOf .w32 (0 : ℤ) = 0 := rfl
      simp only [hneg, ite_false, hs, Nat.zero_or]
      exact ofVal_int_of_decodeF32 hn hd
  rcases hu with ⟨n, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨_, Fn2.evalVal_or_int env M0 bas _ n, Or.inl ⟨_, rfl⟩,
      hcode (bitsOf_lt n) (decodeF32_of_ofVal_int hw)⟩
  · simp only [FP.ofVal, ite_true, Option.some.injEq] at hw
    subst hw
    cases hc : FP.toBits .fp32 (w : ExtReal 𝕜) with
    | some c =>
      exact ⟨_, Fn2.evalVal_or_code env M0 bas hc, Or.inl ⟨_, rfl⟩,
        hcode (bitsOf_lt c) (decodeF32_of_toBits hc)⟩
    | none =>
      rw [Fn2.evalVal_or_noCode env M0 bas hc]
      by_cases hneg : neg
      · refine ⟨.num .fp32 ((-|w| : 𝕜) : ExtReal 𝕜), ?_, Or.inr ⟨_, rfl⟩, by simp [hneg, FP.ofVal]⟩
        simp [hneg, floatMask, signMask, Width.bits]
      · refine ⟨.num .fp32 (w : ExtReal 𝕜), ?_, Or.inr ⟨_, rfl⟩, by simp [hneg, FP.ofVal]⟩
        simp [hneg, floatMask]

end Instr

end ErrorBound
