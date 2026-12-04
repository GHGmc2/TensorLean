import PtxSem.Symbolic.SymTerm

/-! What the term constructors keep. A term is built through smart constructors (`mk1`, `mk2`,
`mk3`) that fold constants and units: each has the value of the plain application wherever that has
one. For the predicate units (`c ∧ 1` is `c`, `c ∨ 0` is `c`) only where `c` is a condition, 0 or 1:
what the analysis builds them from. -/

namespace PtxSem.Symbolic.SymTerm
open PtxSem.Semantics

/-- `x` is a condition under `env`: where it has a value, 0 or 1. -/
def IsCond (env : Var → Option ℤ) (x : SymTerm) : Prop := ∀ v, x.eval env = some v → v = 0 ∨ v = 1

/-- A symbol other than the cell of memory at launch has its value `Fn1.eval`. -/
theorem _root_.PtxSem.Symbolic.Fn1.evalIn_of_ne (env : Var → Option ℤ) {f : Fn1} (hf : ∀ w, f ≠ .initCell w)
    (x : ℤ) : f.evalIn env x = f.eval x := by
  cases f <;> first | exact absurd rfl (hf _) | rfl

/-- A symbol of no data has its value `Fn1.eval`. -/
theorem _root_.PtxSem.Symbolic.Fn1.evalIn_of_not_isData (env : Var → Option ℤ) {f : Fn1} (hf : ¬f.isData)
    (x : ℤ) : f.evalIn env x = f.eval x :=
  Fn1.evalIn_of_ne env (by rintro w rfl; exact hf rfl) x

/-- Where `Fn1.eval` has a value, the symbol has it under any `env`: it is no cell of memory at launch. -/
theorem _root_.PtxSem.Symbolic.Fn1.evalIn_of_eval_some (env : Var → Option ℤ) {f : Fn1} {x z : ℤ}
    (h : f.eval x = some z) : f.evalIn env x = some z := by
  rw [Fn1.evalIn_of_ne env (by rintro w rfl; simp [Fn1.eval] at h)]; exact h

theorem two_pow_bits (w : Width) : (2 : ℤ) ^ w.bits = 2 * 2 ^ (w.bits - 1) := by
  cases w <;> simp [Width.bits]

/-- A remainder by `c > 0`, its bits read back by `t`, is its own remainder by `c`: where `t` is
signed and `c ≤ 2^(bits-1)` (below `c` in magnitude, it reads back as itself), or unsigned of a
nonnegative operand (its bits below `c`). -/
theorem rem_rem_read (t : ITy) (z c d : ℤ) (hc : 0 < t.read c) (hcd : t.read c = t.read d)
    (hk : if t.basic = .s then t.read c ≤ 2 ^ (t.width.bits - 1) else 0 ≤ z) :
    ((t.read ((t.read z).tmod (t.read c) % 2 ^ t.width.bits)).tmod (t.read d)) % 2 ^ t.width.bits =
      (t.read z).tmod (t.read c) % 2 ^ t.width.bits := by
  rw [← hcd]
  have hw := two_pow_bits t.width
  have hpos : (0 : ℤ) < 2 ^ (t.width.bits - 1) := by positivity
  set C := t.read c
  set r := (t.read z).tmod C with hr
  have hlt : r < C := Int.tmod_lt_of_pos _ hc
  have hgt : -C < r := Int.lt_tmod_of_pos _ hc
  by_cases hs : t.basic = .s
  · rw [if_pos hs] at hk
    -- r reads back as itself
    have hback : t.read (r % 2 ^ t.width.bits) = r := by
      unfold ITy.read toSigned
      rw [if_pos hs]
      rcases le_or_gt 0 r with h0 | h0
      · rw [Int.emod_eq_of_lt h0 (by omega), if_neg (by omega)]
      · have : r % 2 ^ t.width.bits = r + 2 ^ t.width.bits := by
          rw [Int.emod_eq_add_self_emod, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [this, if_pos (by omega)]; omega
    rw [hback]
    rcases le_or_gt 0 r with h0 | h0
    · rw [Int.tmod_eq_of_lt h0 hlt]
    · have : r.tmod C = r := by
        have := Int.tmod_eq_of_lt (a := -r) (b := C) (by omega) (by omega)
        rw [Int.neg_tmod] at this; omega
      rw [this]
  · rw [if_neg hs] at hk
    have hread : ∀ y, t.read y = y := fun y => by unfold ITy.read; rw [if_neg hs]
    have hz : t.read z = z := hread z
    have h0 : 0 ≤ r := by rw [hr, hz]; exact Int.tmod_nonneg _ hk
    have hu0 : 0 ≤ r % 2 ^ t.width.bits := Int.emod_nonneg _ (by positivity)
    have hur : r % 2 ^ t.width.bits ≤ r := by
      have hm : (0 : ℤ) < 2 ^ t.width.bits := by positivity
      have e := Int.emod_add_mul_ediv r (2 ^ t.width.bits)
      have := Int.mul_nonneg hm.le (Int.ediv_nonneg h0 hm.le)
      omega
    rw [hread, Int.tmod_eq_of_lt hu0 (by omega), Int.emod_emod]

/-- A term `nonnegValue` names has only nonnegative values. -/
theorem eval_nonneg_of_nonnegValue (env : Var → Option ℤ) {x : SymTerm} (hx : x.nonnegValue = true) {z : ℤ}
    (h : x.eval env = some z) : 0 ≤ z := by
  cases x with
  | const z' =>
    simp only [eval, Option.some.injEq] at h
    subst h; simpa [nonnegValue] using hx
  | app2 f a b =>
    cases f <;> simp only [nonnegValue, Bool.false_eq_true] at hx
    all_goals
      simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Fn2.eval] at h
      obtain ⟨_, _, _, _, h⟩ := h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Int.emod_nonneg _ (by positivity)
    all_goals first
      | (split at h
         · simp at h
         · simp only [Option.some.injEq] at h; subst h; exact Int.emod_nonneg _ (by positivity))
      | (simp only [Option.some.injEq] at h; subst h; exact Int.emod_nonneg _ (by positivity))
  | _ => simp [nonnegValue] at hx

/-- The remainder of a remainder by the same `c` that `mk2` folds to the inner one: its value. -/
theorem eval_remRem (env : Var → Option ℤ) {t t' : ITy} {x : SymTerm} {c d : ℤ}
    (h : t == t' ∧ 0 < t.read c ∧ t.read c = t.read d ∧ x ≠ .unknown ∧
      (t.basic = .s ∧ t.read c ≤ 2 ^ (t.width.bits - 1) ∨ t.basic ≠ .s ∧ x.nonnegValue = true)) :
    (app2 (.ibin .rem t') x (.const c)).eval env =
      (app2 (.ibin .rem t) (app2 (.ibin .rem t') x (.const c)) (.const d)).eval env := by
  obtain ⟨htt, hc, hcd, _, hk⟩ := h
  obtain rfl : t = t' := by simpa using htt
  cases hx : x.eval env with
  | none => simp [eval, hx]
  | some z =>
    have hk' : if t.basic = .s then t.read c ≤ 2 ^ (t.width.bits - 1) else 0 ≤ z := by
      split
      · rename_i hs; simpa [hs] using hk
      · rename_i hs; simp only [hs, false_and, ne_eq, not_false_eq_true, true_and, false_or] at hk
        exact eval_nonneg_of_nonnegValue env hk hx
    have h1 : t.read c ≠ 0 := by omega
    have h2 : t.read c ≠ -1 := by omega
    have h3 : t.read d ≠ 0 := by omega
    have h4 : t.read d ≠ -1 := by omega
    simp only [eval, hx, Option.bind_eq_bind, Option.bind_some, Fn2.eval, IBin.eval, h1, h2, h3, h4, false_or,
      and_false, if_false, reduceCtorEq, Option.map_some]
    rw [rem_rem_read t z c d hc hcd hk']

/-- A reading of `t` (signed or not) is its value modulo `2^width`. -/
theorem read_emod (t : ITy) (x : ℤ) : t.read x % 2 ^ t.width.bits = x % 2 ^ t.width.bits := by
  unfold ITy.read
  split
  · unfold toSigned
    split
    · rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
    · rfl
  · rfl

/-- A term of an integer width (`intWidth?`: an integer operation's result, a conversion's, an assert's value)
evaluates in `[0, 2^width)`. -/
theorem eval_range_of_intWidth (env : Var → Option ℤ) {x : SymTerm} {w : Width} (hx : x.intWidth? = some w) {z : ℤ}
    (h : x.eval env = some z) : 0 ≤ z ∧ z < 2 ^ w.bits := by
  have hp : (0 : ℤ) < 2 ^ w.bits := by positivity
  suffices ∃ y, z = y % 2 ^ w.bits by
    obtain ⟨y, rfl⟩ := this
    exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  cases x with
  | app2 f a b =>
    cases f <;> simp only [intWidth?, Option.some.injEq, reduceCtorEq] at hx <;> subst hx <;>
      simp only [eval, Fn2.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Option.some.injEq, reduceCtorEq, and_false, exists_false] at h
    all_goals first
      | (obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact ⟨_, rfl⟩)
      | (obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨_, rfl⟩)
  | app1 f a =>
    cases f <;> simp only [intWidth?, Option.some.injEq, reduceCtorEq] at hx <;> subst hx <;>
      simp only [eval, Fn1.evalIn, Fn1.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    all_goals (obtain ⟨_, _, rfl⟩ := h; exact ⟨_, rfl⟩)
  | _ => simp [intWidth?] at hx

/-- `x + 0` (either side) has `x`'s value where `x` is of the addition's width (`mk2`'s fold). -/
theorem eval_add_zero_of_intWidth (env : Var → Option ℤ) {t : ITy} {x : SymTerm} (hx : x.intWidth? = some t.width) :
    (app2 (.ibin .add t) x (.const 0)).eval env = x.eval env ∧
      (app2 (.ibin .add t) (.const 0) x).eval env = x.eval env := by
  cases h : x.eval env with
  | none => simp [eval, h]
  | some z =>
    have hr := eval_range_of_intWidth env hx h
    have h0 : t.read 0 = 0 := by unfold ITy.read toSigned; split <;> simp
    have hz : t.read z % 2 ^ t.width.bits = z := by rw [read_emod]; exact Int.emod_eq_of_lt hr.1 hr.2
    simp [eval, h, Fn2.eval, IBin.eval, h0, hz]

/-- A pack of one value's two halves has that value where it is of the pack's whole width (`mk2`'s fold): its value in
`[0, 2^(2b))` (`eval_range_of_intWidth`), so its low half plus its high half times `2^b` is itself. -/
theorem eval_pack_halves (env : Var → Option ℤ) {q : PackTy} {x : SymTerm} (hx : x.intWidth? = some q.whole) :
    (app2 (.pack q) (app1 (.lo q) x) (app1 (.hi q) x)).eval env = x.eval env := by
  cases h : x.eval env with
  | none => simp [eval, h]
  | some z =>
    have hr := eval_range_of_intWidth env hx h
    have hp : (0 : ℤ) < 2 ^ q.part.bits := by positivity
    have hw : (2 : ℤ) ^ q.whole.bits = 2 ^ q.part.bits * 2 ^ q.part.bits := by
      cases q <;> norm_num [PackTy.whole, PackTy.part, Width.bits]
    have hq : z / 2 ^ q.part.bits < 2 ^ q.part.bits := by
      rw [Int.ediv_lt_iff_lt_mul hp]; rw [hw] at hr; exact hr.2
    have hq0 : 0 ≤ z / 2 ^ q.part.bits := Int.ediv_nonneg hr.1 hp.le
    have hd : z % 2 ^ q.part.bits + z / 2 ^ q.part.bits * 2 ^ q.part.bits = z := Int.emod_add_ediv_mul z _
    simp [eval, h, Fn1.evalIn, Fn1.eval, Fn2.eval, Int.emod_emod_of_dvd, Int.emod_eq_of_lt hq0 hq, hd]

/-- Other than a predicate operation's, folding keeps the value exactly. -/
theorem eval_mk2_of_not_pbin (env : Var → Option ℤ) {f : Fn2} (hf : ∀ op, f ≠ .pbin op) (a b : SymTerm) :
    (mk2 f a b).eval env = (app2 f a b).eval env := by
  unfold mk2
  split
  · rename_i x y
    cases h : f.eval x y with
    | none => simp only; split <;> simp [eval, h]
    | some z => simp [eval, h]
  all_goals first
    | (exfalso; exact hf _ rfl)
    | (split_ifs with hu
       · simp only [Bool.and_eq_true, beq_iff_eq] at hu
         obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hw⟩ := hu
         exact (eval_pack_halves env hw).symm
       · rfl)
    | (split_ifs with hu
       · exact eval_remRem env hu
       · rfl)
    | (split_ifs with hu
       · rcases hu with rfl | rfl <;> simp [eval]
       · rfl)
    | (split_ifs with hu hn
       · exact ((eval_add_zero_of_intWidth env (eq_of_beq hu)).1).symm
       · subst hn; simp [eval]
       · rfl)
    | (split_ifs with hu hn
       · exact ((eval_add_zero_of_intWidth env (eq_of_beq hu)).2).symm
       · subst hn; simp [eval]
       · rfl)

theorem eval_mk2 (env : Var → Option ℤ) (f : Fn2) (a b : SymTerm) {v : ℤ}
    (hab : (app2 f a b).eval env = some v) (ha : IsCond env a) (hb : IsCond env b) :
    (mk2 f a b).eval env = some v := by
  by_cases hf : ∀ op, f ≠ .pbin op
  · rw [eval_mk2_of_not_pbin env hf]; exact hab
  unfold IsCond at ha hb
  cases hA : a.eval env <;> cases hB : b.eval env <;> unfold mk2 <;> split <;>
    first
    | (exfalso; apply hf; intro op h; cases h; done)
    -- a conjunction or disjunction of two valued operands: neither is `unknown`
    | (split_ifs with h1 h2
       · obtain ⟨rfl, -⟩ := h1; simp [eval] at hA
       · rcases h2 with ⟨-, rfl | rfl⟩ <;> simp [eval] at hA hB
       · exact hab)
    | (split_ifs with h
       · rcases h with rfl | rfl <;> simp_all [eval]
       · exact hab)
    | (simp_all [eval]; done)
    | (simp_all [eval, Fn2.eval] <;> (split_ifs at hab <;> omega))

/-- A reading of `t` keeps the value's bits. -/
theorem bitsOf_read (t : ITy) (z : ℤ) : bitsOf t.width (t.read z) = bitsOf t.width z := by
  unfold bitsOf; rw [read_emod]

/-- A multiply-add of two constants folded to the product's constant added: its value. -/
theorem eval_madLo_consts (env : Var → Option ℤ) (t : ITy) (x y : ℤ) (c : SymTerm) :
    (if c = .unknown then .unknown else mk2 (.ibin .add t) (.const ((x * y) % 2 ^ t.width.bits)) c).eval env =
      (app3 (.madLo t) (.const x) (.const y) c).eval env := by
  split_ifs with hc
  · subst hc; simp [eval, Fn1.evalIn]
  · rw [eval_mk2_of_not_pbin _ (by intro op h; cases h)]
    cases hv : c.eval env with
    | none => simp [eval, hv, Fn1.evalIn]
    | some v =>
      simp only [eval, hv, Option.bind_eq_bind, Option.bind_some, Fn2.eval, Fn3.eval, IBin.eval, Option.map_some, Fn1.evalIn]
      rw [Int.add_emod, read_emod, read_emod, Int.emod_emod, ← Int.add_emod]

/-- A wide multiply-add of two constants (below 64 bits) folded to the product's constant added: its
value. -/
theorem eval_madWide_consts (env : Var → Option ℤ) (t : ITy) (x y : ℤ) (c : SymTerm) :
    (if c = .unknown then .unknown else if t.width = .w64 then .app3 (.madWide t) (.const x) (.const y) c
      else mk2 (.ibin .add ⟨t.basic, t.width.dbl⟩) (.const ((t.read x * t.read y) % 2 ^ t.width.dbl.bits)) c).eval env =
      (app3 (.madWide t) (.const x) (.const y) c).eval env := by
  split_ifs with hc hw
  · subst hc; simp [eval, Fn1.evalIn]
  · rfl
  · rw [eval_mk2_of_not_pbin _ (by intro op h; cases h)]
    cases hv : c.eval env with
    | none => simp [eval, hv, Fn1.evalIn]
    | some v =>
      simp only [eval, hv, Option.bind_eq_bind, Option.bind_some, Fn2.eval, Fn3.eval, IBin.eval, Option.map_some, hw,
        if_false, Fn1.evalIn]
      have e := read_emod ⟨t.basic, t.width.dbl⟩
      simp only at e
      rw [Int.add_emod, e, e, Int.emod_emod, ← Int.add_emod]

/-- Other than a choice's, folding keeps the value exactly. -/
theorem eval_mk3_of_ne_selp (env : Var → Option ℤ) {f : Fn3} (hf : f ≠ .selp) (a b c : SymTerm) :
    (mk3 f a b c).eval env = (app3 f a b c).eval env := by
  unfold mk3
  split
  · exact absurd rfl hf
  · exact absurd rfl hf
  · cases f
    all_goals first
      | exact absurd rfl hf
      | (simp only [eval, Option.bind_eq_bind, Option.bind_some, Fn1.evalIn]; split <;> (try split) <;> simp_all [eval, Fn1.evalIn])
  · exact eval_madLo_consts env _ _ _ _
  · exact eval_madWide_consts env _ _ _ _
  · split_ifs with hu
    · rcases hu with rfl | rfl | rfl <;> cases f <;> simp_all [eval, Fn1.evalIn]
    · rfl

/-- Below `2^64`, no bit from 32 up set (`(x | y) & 0xFFFFFFFF00000000 = 0`): below `2^32`. -/
theorem lt_two_pow_32_of_and_high {x y : ℕ} (hx : x < 2 ^ 64) (h : (x ||| y) &&& 18446744069414584320 = 0) :
    x < 2 ^ 32 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h64 : i < 64
  · have hK : (18446744069414584320 : ℕ).testBit i = true := by
      have : ∀ j, j < 64 → 32 ≤ j → (18446744069414584320 : ℕ).testBit j = true := by decide
      exact this i h64 hi
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_and, Nat.testBit_or, hK, Nat.zero_testBit, Bool.and_true, Bool.or_eq_false_iff] at this
    exact this.1
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))

/-- A 64-bit value's term (`isWord64`) evaluates in `[0, 2^64)`. -/
theorem eval_range_of_isWord64 (env : Var → Option ℤ) {x : SymTerm} (hx : x.isWord64 = true) {z : ℤ}
    (h : x.eval env = some z) : 0 ≤ z ∧ z < 2 ^ 64 := by
  cases x with
  | app2 f a b =>
    cases f <;> simp [isWord64] at hx
    rename_i op t
    simp only [eval, Fn2.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Fn1.evalIn] at h
    obtain ⟨_, _, _, _, r, _, rfl⟩ := h
    rw [hx]
    exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  | app1 f a =>
    cases f <;> simp [isWord64] at hx
    simp only [eval, Fn1.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Fn1.evalIn] at h
    obtain ⟨_, _, rfl⟩ := h
    rw [hx]
    exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  | _ => simp [isWord64] at hx

/-- The compiler's 64-bit division's fast path (`fastDivOf?`) has the 64-bit operation's value: both
operands below `2^32` where the fast path is taken, the 32-bit operation defined where the 64-bit one
is. -/
theorem eval_fastDivOf (env : Var → Option ℤ) {c x y d : SymTerm} (hd : fastDivOf? c x y = some d) :
    (app3 .selp c x y).eval env = d.eval env := by
  unfold fastDivOf? at hd
  split at hd
  · next a b op a' b' op' a'' b'' =>
    split_ifs at hd with hc
    obtain ⟨hop, rfl, rfl, rfl, rfl, rfl, ha, hb⟩ := hc
    cases hd
    cases hav : a''.eval env with
    | none => simp [eval, hav, Fn1.evalIn]
    | some A =>
    cases hbv : b''.eval env with
    | none => simp [eval, hav, hbv, Fn1.evalIn]
    | some B =>
    obtain ⟨hA0, hA1⟩ := eval_range_of_isWord64 env ha hav
    obtain ⟨hB0, hB1⟩ := eval_range_of_isWord64 env hb hbv
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hA0
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hB0
    have ha64 : a < 2 ^ 64 := by omega
    have hb64 : b < 2 ^ 64 := by omega
    have bits64 : ∀ n : ℕ, n < 2 ^ 64 → bitsOf .w64 (n : ℤ) = n := fun n hn => by
      simp only [bitsOf, Width.bits]; rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    have hor : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow ha64 hb64
    have hand : (a ||| b) &&& 18446744069414584320 < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hor
    have m64 : ∀ n : ℕ, n < 2 ^ 64 → ((n : ℤ) % 2 ^ 64) = n := fun n hn => Int.emod_eq_of_lt (by omega) (by omega)
    have hK : bitsOf .w64 18446744069414584320 = 18446744069414584320 := by decide
    have h0 : toSigned .w64 0 = 0 := by decide
    have ts : ∀ n : ℕ, n < 2 ^ 63 → toSigned .w64 (n : ℤ) = n := fun n hn => by
      unfold toSigned
      split
      · next hc => simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hc; omega
      · rfl
    have tsz : ∀ n : ℕ, n < 2 ^ 64 → toSigned .w64 (n : ℤ) = 0 → n = 0 := fun n hn h => by
      unfold toSigned at h
      split at h
      · next hc => simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hc h; omega
      · omega
    have red : ∀ q : ℤ, 0 ≤ q → q < 2 ^ 32 → q % 2 ^ 32 % 2 ^ 32 % 2 ^ 64 % 2 ^ 64 = q ∧ q % 2 ^ 64 = q := fun q h0 h1 => by
      refine ⟨?_, Int.emod_eq_of_lt h0 (by omega)⟩
      rw [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt h0 (by omega), Int.emod_eq_of_lt h0 (by omega)]
    rcases hop with rfl | rfl <;>
    simp only [eval, hav, hbv, Fn2.eval, Fn1.eval, Option.bind_eq_bind, Option.bind_some, IBin.eval, ITy.read,
      Width.bits, Option.map_some, ite_true, Cmp.eval, reduceCtorEq, ite_false, Bool.false_eq_true, false_and,
      bits64 a ha64, bits64 b hb64, hK, m64 _ hor, bits64 _ hor, h0, m64 _ hand, Fn1.evalIn] <;>
    by_cases hz : (a ||| b) &&& 18446744069414584320 = 0
    all_goals first
      | (-- the slow path taken: its value
         have hne : toSigned .w64 (((a ||| b) &&& 18446744069414584320 : ℕ) : ℤ) ≠ 0 := fun e => hz (tsz _ hand e)
         simp only [hne, decide_false, Bool.false_eq_true, ite_false, Int.reduceEq])
      | (-- the fast path taken: both below 2^32, the 32-bit result the 64-bit one
         have ha32 : a < 2 ^ 32 := lt_two_pow_32_of_and_high ha64 hz
         have hb32 : b < 2 ^ 32 := lt_two_pow_32_of_and_high (y := a) hb64 (by rw [Nat.or_comm]; exact hz)
         have r32 : ∀ n : ℕ, n < 2 ^ 32 → (n : ℤ) % 2 ^ 64 % 2 ^ 32 % 2 ^ 32 = n := fun n hn => by
           rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
             Int.emod_eq_of_lt (by omega) (by omega)]
         simp only [hz, Nat.cast_zero, h0, decide_true, ite_true, r32 a ha32, r32 b hb32, ts a (by omega),
           ts b (by omega)]
         by_cases hb0 : (b : ℤ) = 0
         · simp [hb0]
         · have hna : ¬ ((a : ℤ) = -2 ^ (64 - 1)) := by omega
           simp only [hb0, false_or, Option.map_some, Option.bind_some, Option.some.injEq, hna, false_and,
             and_false, ite_false]
           first
             | (have q0 := Int.tdiv_nonneg (a := (a : ℤ)) (b := (b : ℤ)) (by omega) (by omega)
                have q1 := Int.tdiv_le_self (a := (a : ℤ)) (b : ℤ) (by omega)
                obtain ⟨e1, e2⟩ := red _ q0 (by omega)
                rw [e1, e2])
             | (have q0 := Int.tmod_nonneg (a := (a : ℤ)) (b : ℤ) (by omega)
                have q1 := Int.tmod_lt_of_pos (a : ℤ) (b := (b : ℤ)) (by omega)
                obtain ⟨e1, e2⟩ := red _ q0 (by omega)
                rw [e1, e2]))
  · simp at hd

/-- `sub` of any reading: the difference modulo `2^width`. -/
theorem eval_ibin_sub (t : ITy) (x y : ℤ) : Fn2.eval (.ibin .sub t) x y = some ((x - y) % 2 ^ t.width.bits) := by
  simp only [Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq]
  rw [Int.sub_emod, read_emod, read_emod, ← Int.sub_emod]

/-- `mul.lo` of any reading: the product modulo `2^width`. -/
theorem eval_ibin_mulLo (t : ITy) (x y : ℤ) : Fn2.eval (.ibin .mulLo t) x y = some ((x * y) % 2 ^ t.width.bits) := by
  simp only [Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq]
  rw [Int.mul_emod, read_emod, read_emod, ← Int.mul_emod]

/-- The compiler's 64-bit remainder's fast path as a division, a product and a difference
(`fastRemOf?`) has the 64-bit one's value: nothing wraps where the fast path is taken. -/
theorem eval_fastRemOf (env : Var → Option ℤ) {c x y d : SymTerm} (hd : fastRemOf? c x y = some d) :
    (app3 .selp c x y).eval env = d.eval env := by
  unfold fastRemOf? at hd
  split at hd
  · next a b s₁ a₁ s₂ a₂ b₁ b₂ s₃ a₃ s₄ a₄ b₃ b₄ =>
    dsimp only at hd
    split_ifs at hd with hc
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ha, hb⟩ := hc
    cases hd
    cases hav : a₄.eval env with
    | none => simp [eval, hav, Fn1.evalIn]
    | some A =>
    cases hbv : b₄.eval env with
    | none => simp [eval, hav, hbv, Fn1.evalIn]
    | some B =>
    obtain ⟨hA0, hA1⟩ := eval_range_of_isWord64 env ha hav
    obtain ⟨hB0, hB1⟩ := eval_range_of_isWord64 env hb hbv
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hA0
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hB0
    have ha64 : a < 2 ^ 64 := by omega
    have hb64 : b < 2 ^ 64 := by omega
    have bits64 : ∀ n : ℕ, n < 2 ^ 64 → bitsOf .w64 (n : ℤ) = n := fun n hn => by
      simp only [bitsOf, Width.bits]; rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    have hor : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow ha64 hb64
    have hand : (a ||| b) &&& 18446744069414584320 < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hor
    have m64 : ∀ n : ℕ, n < 2 ^ 64 → ((n : ℤ) % 2 ^ 64) = n := fun n hn => Int.emod_eq_of_lt (by omega) (by omega)
    have hK : bitsOf .w64 18446744069414584320 = 18446744069414584320 := by decide
    have h0 : toSigned .w64 0 = 0 := by decide
    have tsz : ∀ n : ℕ, n < 2 ^ 64 → toSigned .w64 (n : ℤ) = 0 → n = 0 := fun n hn h => by
      unfold toSigned at h
      split at h
      · next hc => simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hc h; omega
      · omega
    have ts : ∀ n : ℕ, n < 2 ^ 63 → toSigned .w64 (n : ℤ) = n := fun n hn => by
      unfold toSigned
      split
      · next hc => simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hc; omega
      · rfl
    simp only [eval, hav, hbv, Option.bind_eq_bind, Option.bind_some, eval_ibin_sub, eval_ibin_mulLo, Fn1.evalIn]
    simp only [Fn2.eval, Fn1.eval, IBin.eval, ITy.read, Option.bind_some, Width.bits, Option.map_some,
      ite_true, Cmp.eval, reduceCtorEq, ite_false, Bool.false_eq_true, false_and, bits64 a ha64, bits64 b hb64, hK,
      m64 _ hor, bits64 _ hor, h0, m64 _ hand]
    by_cases hz : (a ||| b) &&& 18446744069414584320 = 0
    · -- the fast path taken: both below 2^32, nothing wraps
      have ha32 : a < 2 ^ 32 := lt_two_pow_32_of_and_high ha64 hz
      have hb32 : b < 2 ^ 32 := lt_two_pow_32_of_and_high (y := a) hb64 (by rw [Nat.or_comm]; exact hz)
      have r32 : ∀ n : ℕ, n < 2 ^ 32 → (n : ℤ) % 2 ^ 64 % 2 ^ 32 % 2 ^ 32 = n := fun n hn => by
        rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
          Int.emod_eq_of_lt (by omega) (by omega)]
      simp only [hz, Nat.cast_zero, h0, decide_true, ite_true, r32 a ha32, r32 b hb32, ts a (by omega),
        ts b (by omega)]
      by_cases hb0 : (b : ℤ) = 0
      · simp [hb0]
      · have hna : ¬ ((a : ℤ) = -2 ^ (64 - 1)) := by omega
        simp only [hb0, false_or, Option.map_some, Option.bind_some, Option.some.injEq, hna, false_and,
          and_false, ite_false]
        -- q = a / b, its product with b at most a, the difference below b
        have hq : (a : ℤ).tdiv b = (a : ℤ) / b := Int.tdiv_eq_ediv_of_nonneg (by omega)
        have hbpos : (0 : ℤ) < b := by omega
        have hq0 : 0 ≤ (a : ℤ) / b := Int.ediv_nonneg (by omega) (by omega)
        have hqb : (a : ℤ) / b * b ≤ a := Int.ediv_mul_le _ hb0
        have hr : (a : ℤ) - (a : ℤ) / b * b < b := by
          have := Int.lt_ediv_add_one_mul_self (a : ℤ) hbpos; rw [Int.add_mul, Int.one_mul] at this; omega
        have hq1 : (a : ℤ) / b ≤ a := Int.ediv_le_self _ (by omega)
        have hp0 : 0 ≤ (a : ℤ) / b * b := Int.mul_nonneg hq0 (by omega)
        rw [hq]
        have m32 : (a : ℤ) / b % 2 ^ 32 = (a : ℤ) / b := Int.emod_eq_of_lt hq0 (by omega)
        have p32 : (a : ℤ) / b * b % 2 ^ 32 = (a : ℤ) / b * b := Int.emod_eq_of_lt hp0 (by omega)
        have m64' : (a : ℤ) / b % 2 ^ 64 = (a : ℤ) / b := Int.emod_eq_of_lt hq0 (by omega)
        have p64 : (a : ℤ) / b * b % 2 ^ 64 = (a : ℤ) / b * b := Int.emod_eq_of_lt hp0 (by omega)
        rw [m32, p32, m64', p64]
        have d32 : ((a : ℤ) - (a : ℤ) / b * b) % 2 ^ 32 % 2 ^ 32 % 2 ^ 64 % 2 ^ 64 = (a : ℤ) - (a : ℤ) / b * b := by
          rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
            Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
        have d64 : ((a : ℤ) - (a : ℤ) / b * b) % 2 ^ 64 = (a : ℤ) - (a : ℤ) / b * b := Int.emod_eq_of_lt (by omega) (by omega)
        rw [d32, d64]
    · -- the slow path taken: its value
      have hne : toSigned .w64 (((a ||| b) &&& 18446744069414584320 : ℕ) : ℤ) ≠ 0 := fun e => hz (tsz _ hand e)
      simp only [hne, decide_false, Bool.false_eq_true, ite_false, Int.reduceEq]
  · simp at hd

/-- A fast path `mk3` folds (`fastDivOf?`, `fastRemOf?`): the choice's value. -/
theorem eval_fastPath (env : Var → Option ℤ) {c x y d : SymTerm}
    (hd : (fastDivOf? c x y <|> fastRemOf? c x y) = some d) : (app3 .selp c x y).eval env = d.eval env := by
  cases hdiv : fastDivOf? c x y with
  | some d' => rw [hdiv] at hd; cases hd; exact eval_fastDivOf env hdiv
  | none => rw [hdiv] at hd; exact eval_fastRemOf env hd

theorem eval_mk3 (env : Var → Option ℤ) (f : Fn3) (a b c : SymTerm) {v : ℤ}
    (h : (app3 f a b c).eval env = some v) : (mk3 f a b c).eval env = some v := by
  unfold mk3
  split
  · split_ifs <;> simp_all [eval, Fn1.evalIn]
  · split
    · next d hd => rw [← eval_fastPath env hd]; exact h
    · split_ifs with hbc
      · subst hbc
        cases ha : a.eval env <;> simp_all [eval, Fn1.evalIn]
      · exact h
  · simp_all [eval, Fn1.evalIn]
  · rw [eval_madLo_consts]; exact h
  · rw [eval_madWide_consts]; exact h
  · split_ifs with hu
    · rcases hu with rfl | rfl | rfl <;> simp_all [eval, Fn1.evalIn]
    · exact h
theorem _root_.PtxSem.Symbolic.Fn1.eval_of_isData {f : Fn1} (hf : f.isData) (x : ℤ) : f.eval x = none := by
  cases f <;> simp_all [Fn1.isData, Fn1.eval]

/-- A data symbol of two operands has no integer value, a mathematical integer operation or comparison aside
(`Fn2.isMathInteger`, whose `ZBin.evalInt` or comparison gives one). -/
theorem _root_.PtxSem.Symbolic.Fn2.eval_of_isData {f : Fn2} (hf : f.isData) (hz : f.isMathInteger = false) (x y : ℤ) :
    f.eval x y = none := by
  cases f <;> simp_all [Fn2.isData, Fn2.isMathInteger, Fn2.eval]

theorem _root_.PtxSem.Symbolic.Fn3.eval_of_isData {f : Fn3} (hf : f.isData) (x y z : ℤ) : f.eval x y z = none := by
  cases f <;> simp_all [Fn3.isData, Fn3.eval]

theorem eval_mk2_of_isData (env : Var → Option ℤ) {f : Fn2} (hf : f.isData) (a b : SymTerm)
    (hz : f.isMathInteger = false := by rfl) :
    (mk2 f a b).eval env = none := by
  rw [eval_mk2_of_not_pbin _ (by intro op h; subst h; simp [Fn2.isData] at hf)]
  cases h : a.eval env <;> cases h' : b.eval env <;> simp [eval, h, h', Fn2.eval_of_isData hf hz, Fn1.evalIn]

theorem eval_mk3_of_isData (env : Var → Option ℤ) {f : Fn3} (hf : f.isData) (a b c : SymTerm) :
    (mk3 f a b c).eval env = none := by
  rw [eval_mk3_of_ne_selp _ (by intro h; subst h; simp [Fn3.isData] at hf)]
  cases f <;> simp only [Fn3.isData, Bool.false_eq_true] at hf
  all_goals cases h : a.eval env <;> cases h' : b.eval env <;> cases h'' : c.eval env <;> simp [eval, h, h', h'', Fn3.eval, Fn1.evalIn]

/-- A data symbol's application has no integer value, the cell of memory at launch aside (its value
`env`'s). -/
theorem eval_app1_of_isData (env : Var → Option ℤ) {f : Fn1} (hf : f.isData) (a : SymTerm)
    (hc : ∀ w, f ≠ .initCell w := by intro w h; cases h) :
    (app1 f a).eval env = none := by
  cases h : a.eval env <;> simp [eval, h, Fn1.evalIn_of_ne env hc, Fn1.eval_of_isData hf]

theorem eval_app2_of_isData (env : Var → Option ℤ) {f : Fn2} (hf : f.isData) (a b : SymTerm)
    (hz : f.isMathInteger = false := by rfl) :
    (app2 f a b).eval env = none := by
  cases h : a.eval env <;> cases h' : b.eval env <;> simp [eval, h, h', Fn2.eval_of_isData hf hz, Fn1.evalIn]

theorem eval_app3_of_isData (env : Var → Option ℤ) {f : Fn3} (hf : f.isData) (a b c : SymTerm) :
    (app3 f a b c).eval env = none := by
  cases f <;> simp [Fn3.isData] at hf
  all_goals cases h : a.eval env <;> cases h' : b.eval env <;> cases h'' : c.eval env <;> simp [eval, h, h', h'', Fn3.eval, Fn1.evalIn]

theorem eval_app1_of_eval_none (env : Var → Option ℤ) (f : Fn1) {a : SymTerm} (h : a.eval env = none) :
    (app1 f a).eval env = none := by
  simp [eval, h, Fn1.evalIn]

/-- A data symbol's application has no integer value. -/
theorem eval_of_dataRoot (env : Var → Option ℤ) {x : SymTerm} (h : x.dataRoot) : x.eval env = none := by
  induction x with
  | app1 f a _ =>
    cases f <;> simp only [dataRoot, Bool.false_eq_true] at h
    all_goals exact eval_app1_of_isData env h _
  | app2 f a b _ _ =>
    have h' : f.isData = true ∧ f.isMathInteger = false := by simpa [dataRoot] using h
    exact eval_app2_of_isData env h'.1 _ _ h'.2
  | app3 f c a b _ iha ihb =>
    cases f
    case selp =>
      simp only [dataRoot, Bool.and_eq_true] at h
      cases hc : c.eval env <;> simp only [eval, hc, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Fn1.evalIn]
      split <;> simp [iha h.1, ihb h.2]
    all_goals exact eval_app3_of_isData env (by simpa [dataRoot] using h) _ _ _
  | _ => simp [dataRoot] at h

theorem eval_of_zextOf (env : Var → Option ℤ) {x a : SymTerm} (h : zextOf? x = some a) : x.eval env = none := by
  unfold zextOf? at h
  split at h
  · exact eval_app1_of_isData env (by simp [Fn1.isData]) _
  · simp at h

theorem eval_of_shiftedOf (env : Var → Option ℤ) {x b : SymTerm} (h : shiftedOf? x = some b) : x.eval env = none := by
  unfold shiftedOf? at h
  split at h
  · rename_i b' _
    have := eval_of_zextOf env h
    simp [eval, this, Fn1.evalIn]
  · simp at h

/-- A pair built by integer instructions from a data value has no integer value. -/
theorem eval_of_pairOfOr (env : Var → Option ℤ) (t : ITy) {x y : SymTerm} {p : SymTerm × SymTerm} (h : pairOfOr x y = some p) :
    (app2 (.ibin .or t) x y).eval env = none := by
  unfold pairOfOr at h
  split at h
  · rename_i a b hx _
    simp [eval, eval_of_zextOf env hx, Fn1.evalIn]
  · split at h
    · rename_i b a hx _
      simp [eval, eval_of_shiftedOf env hx, Fn1.evalIn]
    · simp at h

/-- A term `x`'s value needs has a value where `x` has one. -/
theorem eval_some_of_neededBy (env : Var → Option ℤ) {y x : SymTerm} (h : y.neededBy x = true) {v : ℤ}
    (hx : x.eval env = some v) : ∃ u, y.eval env = some u := by
  induction x generalizing v with
  | const z => simp only [neededBy, beq_iff_eq] at h; subst h; exact ⟨_, hx⟩
  | var w => simp only [neededBy, beq_iff_eq] at h; subst h; exact ⟨_, hx⟩
  | unknown => simp [eval] at hx
  | app1 f a iha =>
    simp only [neededBy, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact ⟨_, hx⟩
    · cases ha : a.eval env
      · simp [eval, ha] at hx
      · exact iha h ha
  | app2 f a b iha ihb =>
    simp only [neededBy, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | h) | h
    · exact ⟨_, hx⟩
    all_goals
      cases ha : a.eval env <;> cases hb : b.eval env
      all_goals first
        | (simp [eval, ha, hb] at hx; done)
        | exact iha h ha | exact ihb h hb
  | app3 f a b c iha ihb ihc =>
    cases f
    case selp =>
      simp only [neededBy, Bool.or_eq_true, beq_iff_eq] at h
      cases ha : a.eval env
      · simp [eval, ha] at hx
      rcases h with rfl | h
      · exact ⟨_, hx⟩
      · exact iha h ha
    all_goals
      simp only [neededBy, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with ((rfl | h) | h) | h
      · exact ⟨_, hx⟩
      all_goals
        cases ha : a.eval env <;> cases hb : b.eval env <;> cases hc : c.eval env
        all_goals first
          | (simp [eval, ha, hb, hc] at hx; done)
          | exact iha h ha | exact ihb h hb | exact ihc h hc

theorem _root_.PtxSem.Symbolic.Fn1.evalIn_some_of_valued (env : Var → Option ℤ) {f : Fn1} (hf : f.valued = true)
    (x : ℤ) : ∃ z, f.evalIn env x = some z := by
  cases f <;> simp [Fn1.valued] at hf <;> simp [Fn1.evalIn, Fn1.eval]

theorem _root_.PtxSem.Symbolic.Fn2.eval_some_of_valued {f : Fn2} (hf : f.valued = true) (x y : ℤ) :
    ∃ z, f.eval x y = some z := by
  cases f <;> simp [Fn2.valued] at hf
  case ibin op t => cases op <;> simp [Fn2.valued] at hf <;> simp [Fn2.eval, IBin.eval]
  case mulWide t =>
    simp only [Fn2.eval]
    cases hw : t.width <;> simp [hw] at hf ⊢
  all_goals simp [Fn2.eval]

theorem _root_.PtxSem.Symbolic.Fn3.eval_some_of_valued {f : Fn3} (hf : f.valued = true) (x y z : ℤ) :
    ∃ r, f.eval x y z = some r := by
  cases f <;> simp [Fn3.valued] at hf
  case madWide t =>
    simp only [Fn3.eval]
    cases hw : t.width <;> simp [hw] at hf ⊢
  all_goals simp [Fn3.eval]

/-- `y` has a value where `x` has one when `x.valuedWhere y`. -/
theorem eval_some_of_valuedWhere (env : Var → Option ℤ) {x y : SymTerm} (h : x.valuedWhere y = true) {v : ℤ}
    (hx : x.eval env = some v) : ∃ u, y.eval env = some u := by
  induction y with
  | const z => exact ⟨z, rfl⟩
  | var w => exact eval_some_of_neededBy env (by simpa [valuedWhere] using h) hx
  | unknown => exact eval_some_of_neededBy env (by simpa [valuedWhere] using h) hx
  | app1 f a iha =>
    simp only [valuedWhere, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hf, ha⟩
    · exact eval_some_of_neededBy env h hx
    · obtain ⟨za, hza⟩ := iha ha
      obtain ⟨z, hz⟩ := Fn1.evalIn_some_of_valued env hf za
      exact ⟨z, by simp only [eval, hza, Option.bind_eq_bind, Option.bind_some, hz]⟩
  | app2 f a b iha ihb =>
    simp only [valuedWhere, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨hf, ha⟩, hb⟩
    · exact eval_some_of_neededBy env h hx
    · obtain ⟨za, hza⟩ := iha ha
      obtain ⟨zb, hzb⟩ := ihb hb
      obtain ⟨z, hz⟩ := Fn2.eval_some_of_valued hf za zb
      exact ⟨z, by simp only [eval, hza, hzb, Option.bind_eq_bind, Option.bind_some, hz]⟩
  | app3 f a b c iha ihb ihc =>
    simp only [valuedWhere, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩
    · exact eval_some_of_neededBy env h hx
    · obtain ⟨za, hza⟩ := iha ha
      obtain ⟨zb, hzb⟩ := ihb hb
      obtain ⟨zc, hzc⟩ := ihc hc
      cases f
      case selp => exact ⟨if za = 1 then zb else zc, by simp only [eval, hza, Option.bind_eq_bind, Option.bind_some]; split <;> simp_all⟩
      all_goals
        obtain ⟨z, hz⟩ := Fn3.eval_some_of_valued hf za zb zc
        exact ⟨z, by simp only [eval, hza, hzb, hzc, Option.bind_eq_bind, Option.bind_some, hz]⟩

/-- A `b`-bit mask of a `b`-bit and keeps an integer's low `b` bits. -/
theorem and_mask_emod (z : ℤ) (b : ℕ) :
    ((((z % 2 ^ b).toNat &&& ((2 ^ b - 1 : ℤ) % 2 ^ b).toNat : ℕ) : ℤ) % 2 ^ b) = z % 2 ^ b := by
  have hpos : (0 : ℤ) < 2 ^ b := by positivity
  have hm : ((2 ^ b - 1 : ℤ) % 2 ^ b).toNat = 2 ^ b - 1 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have : ((2 : ℤ) ^ b) = ((2 ^ b : ℕ) : ℤ) := by push_cast; rfl
    rw [this]; omega
  have hz0 : 0 ≤ z % 2 ^ b := Int.emod_nonneg _ (by omega)
  have hz1 : z % 2 ^ b < 2 ^ b := Int.emod_lt_of_pos _ hpos
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : (z % 2 ^ b).toNat < 2 ^ b := by
    have : ((2 : ℤ) ^ b) = ((2 ^ b : ℕ) : ℤ) := by push_cast; rfl
    rw [this] at hz1; omega
  rw [Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hz0, Int.emod_emod_of_dvd _ (dvd_refl _)]

/-- The low half of a pack whose high half has a value where the low one has: the low half's low bits. -/
theorem eval_lowBits_lo (env : Var → Option ℤ) (p : PackTy) {x y : SymTerm} (h : x.valuedWhere y = true) :
    (app2 (.ibin .and ⟨.b, p.part⟩) x (.const ((2 : ℤ) ^ p.part.bits - 1))).eval env
      = (app1 (.lo p) (app2 (.pack p) x y)).eval env := by
  cases hx : x.eval env with
  | none => simp [eval, hx]
  | some ex =>
    obtain ⟨ey, hy⟩ := eval_some_of_valuedWhere env h hx
    simp only [eval, hx, hy, Option.bind_eq_bind, Option.bind_some, Fn2.eval, IBin.eval, Option.map_some,
      Fn1.evalIn, Fn1.eval, ITy.read, bitsOf]
    simp only [show ((⟨.b, p.part⟩ : ITy).basic = .s) = False by simp, if_false]
    rw [and_mask_emod]
    congr 1
    rw [Int.add_mul_emod_self_right, Int.emod_emod_of_dvd _ (dvd_refl _)]

/-- The high half of a pack whose low half has a value where the high one has: the high half's low bits. -/
theorem eval_lowBits_hi (env : Var → Option ℤ) (p : PackTy) {x y : SymTerm} (h : y.valuedWhere x = true) :
    (app2 (.ibin .and ⟨.b, p.part⟩) y (.const ((2 : ℤ) ^ p.part.bits - 1))).eval env
      = (app1 (.hi p) (app2 (.pack p) x y)).eval env := by
  cases hy : y.eval env with
  | none =>
    cases hx : x.eval env <;> simp [eval, hx, hy]
  | some ey =>
    obtain ⟨ex, hx⟩ := eval_some_of_valuedWhere env h hy
    simp only [eval, hx, hy, Option.bind_eq_bind, Option.bind_some, Fn2.eval, IBin.eval, Option.map_some,
      Fn1.evalIn, Fn1.eval, ITy.read, bitsOf]
    simp only [show ((⟨.b, p.part⟩ : ITy).basic = .s) = False by simp, if_false]
    rw [and_mask_emod]
    congr 1
    have hpos : (0 : ℤ) < 2 ^ p.part.bits := by positivity
    have h0 : 0 ≤ ex % 2 ^ p.part.bits := Int.emod_nonneg _ (by omega)
    have h1 : ex % 2 ^ p.part.bits < 2 ^ p.part.bits := Int.emod_lt_of_pos _ hpos
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt h0 h1, zero_add,
      Int.emod_emod_of_dvd _ (dvd_refl _)]

theorem eval_mk1 (env : Var → Option ℤ) (f : Fn1) (a : SymTerm) : (mk1 f a).eval env = (app1 f a).eval env := by
  unfold mk1
  split
  · rename_i x
    cases h : f.eval x with
    | none =>
      simp only [h]; split
      · rfl
      · rename_i hd
        have hd' : ¬f.isData = true := fun hdata => hd (by simp [hdata])
        simp [eval, -Fn1.evalIn, Fn1.evalIn_of_not_isData env hd', h]
    | some z => simp [eval, -Fn1.evalIn, Fn1.evalIn_of_eval_some env h]
  · simp [eval]
  · rename_i q x y
    simp only [halfOfPack]
    split
    · rename_i p
      by_cases hpq : p = q
      · subst hpq
        simp only [beq_self_eq_true, if_true]
        by_cases hd : x.dataRoot = true
        · simp [hd, eval, eval_of_dataRoot env hd, Fn1.evalIn]
        · simp only [hd, Bool.false_eq_true, if_false]
          split
          · rename_i hv; exact eval_lowBits_lo env p hv
          · rfl
      · simp [hpq]
    · rename_i p
      by_cases hpq : p = q
      · subst hpq
        simp only [beq_self_eq_true, if_true]
        by_cases hd : y.dataRoot = true
        · simp [hd, eval, eval_of_dataRoot env hd, Fn1.evalIn]
        · simp only [hd, Bool.false_eq_true, if_false]
          split
          · rename_i hv; exact eval_lowBits_hi env p hv
          · rfl
      · simp [hpq]
    · rfl
  · rename_i t x y
    unfold halfOfOr
    split <;> (try split) <;> (try rfl)
    all_goals
      rename_i hp hc
      rw [eval_of_dataRoot env hc, eval_app1_of_eval_none env _ (eval_of_pairOfOr env t hp)]
  · rename_i op s t x y
    split
    · rw [eval_mk2_of_isData env (by simp [Fn2.isData]),
        eval_app1_of_eval_none env f (eval_app2_of_isData env (f := .fbin op s t) (by simp [Fn2.isData]) x y)]
    · rfl
  · rename_i s t x y z
    split
    · rw [eval_mk3_of_isData env (by simp [Fn3.isData]),
        eval_app1_of_eval_none env f (eval_app3_of_isData env (f := .ffma s t) (by simp [Fn3.isData]) x y z)]
    · rfl
  · rename_i op s t x
    have hr : (app1 f (app1 (.fun1 op s t) x)).eval env = none :=
      eval_app1_of_eval_none env f (eval_app1_of_isData env (f := .fun1 op s t) (by simp [Fn1.isData]) x)
    split
    · split
      · rw [hr]; rfl
      · rw [hr, eval_app1_of_isData env (f := .fun1 op s t.lane) (by simp [Fn1.isData])]
    · rfl
  · rename_i g x
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp [eval, eval_of_dataRoot env hc.2, Fn1.evalIn]
    · rfl
  · rfl

/-- A pack keeping an `unknown` half has the plain pack's value: none. -/
theorem eval_mkPack (env : Var → Option ℤ) (p : PackTy) (lo hi : SymTerm) :
    (mkPack p lo hi).eval env = (app2 (.pack p) lo hi).eval env := by
  unfold mkPack
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    simp [eval, Fn1.evalIn]
  · split
    · rfl
    · exact eval_mk2_of_not_pbin env (by intro op; simp) _ _

/-- A data symbol's term has no integer value. -/
theorem eval_mk1_of_isData (env : Var → Option ℤ) {f : Fn1} (hf : f.isData) (a : SymTerm)
    (hc : ∀ w, f ≠ .initCell w := by intro w h; cases h) :
    (mk1 f a).eval env = none := by
  rw [eval_mk1]
  exact eval_app1_of_isData env hf a hc

/-- A renamed variable, not a cell of memory at launch (which `initCell` reads, never named in a term),
reads the value of the one it is renamed to. -/
theorem eval_renameVar (env : Var → Option ℤ) (v w : Var) (hv : ∀ x w', v ≠ .initCell x w') :
    ∀ (x : SymTerm), (x.renameVar v w).eval env = x.eval (fun u => if u = v then env w else env u) := by
  intro x
  induction x with
  | var u => by_cases h : u = v <;> simp [renameVar, eval, h]
  | app1 f a ih =>
    simp only [renameVar, eval, ih]
    congr 1; funext z
    cases f <;> simp [Fn1.evalIn, Ne.symm (hv _ _)]
  | app2 f a b iha ihb => simp [renameVar, eval, iha, ihb, Fn1.evalIn]
  | app3 f a b c iha ihb ihc => cases f <;> simp [renameVar, eval, iha, ihb, ihc, Fn1.evalIn]
  | _ => rfl

end PtxSem.Symbolic.SymTerm
