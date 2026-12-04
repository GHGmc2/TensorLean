import PtxSem.Symbolic.SymTerm

/-! Terms as integers: the value a term stands for when an operation reads it as type `rd`,
computed on integers, nothing wrapped. Each operation's result must lie in the range its reader
reads, else `none`: those checks are the conditions under which nothing wraps. Under them the
term's bits read as `rd` are exactly that value (`toInt?_eval`), so a VC about terms becomes plain
integer arithmetic, with no `mod 2^w` and no signed reads but at the leaves. -/

namespace PtxSem.Symbolic
open PtxSem.Semantics

/-- The values type `t` reads: `[-2^(w-1), 2^(w-1))` signed, `[0, 2^w)` otherwise. -/
def _root_.PtxSem.Semantics.ITy.lo (t : ITy) : ℤ := if t.basic = .s then -2 ^ (t.width.bits - 1) else 0
def _root_.PtxSem.Semantics.ITy.hi (t : ITy) : ℤ := if t.basic = .s then 2 ^ (t.width.bits - 1) else 2 ^ t.width.bits

/-- `r`, if it lies in the range `rd` reads. -/
def _root_.PtxSem.Semantics.ITy.inRange? (rd : ITy) (r : ℤ) : Option ℤ := if rd.lo ≤ r ∧ r < rd.hi then some r else none

/-- A value of `w` bits read as `rd`. -/
def _root_.PtxSem.Semantics.ITy.readBits? (rd : ITy) (z : ℤ) : Option ℤ := if 0 ≤ z ∧ z < 2 ^ rd.width.bits then some (rd.read z) else none

namespace SymTerm

variable (env : Var → Option ℤ)

/-- What `x` stands for read as `rd`; `none` where an operation's result leaves the range its reader
reads, or for an operation not covered here. -/
def toInt? (rd : ITy) : SymTerm → Option ℤ
  | .const z => rd.readBits? z
  | .var v => (env v).bind rd.readBits?
  | .app2 (.ibin op t) a b =>
    if t.width = rd.width then
      (toInt? t a).bind fun x => (toInt? t b).bind fun y => (op.eval t x y).bind rd.inRange?
    else none
  -- a widening conversion: the source read as its type
  | .app1 (.cvt ss st _ dt dw) a =>
    if dt = dw ∧ dw = rd.width then (toInt? ⟨if ss then .s else .u, st⟩ a).bind rd.inRange? else none
  | .app2 (.shl t) a b =>
    if t.width = rd.width then
      (toInt? ⟨.u, .w32⟩ b).bind fun n => (toInt? t a).bind fun x => rd.inRange? (x * 2 ^ (min n.toNat t.width.bits))
    else none
  | .app2 (.shr t) a b =>
    if t.width = rd.width then
      (toInt? ⟨.u, .w32⟩ b).bind fun n => (toInt? t a).bind fun x => rd.inRange? (x / 2 ^ (min n.toNat t.width.bits))
    else none
  | .app2 (.setp c t) a b =>
    (toInt? t a).bind fun x => (toInt? t b).bind fun y => rd.inRange? (if c.eval x y then 1 else 0)
  | .app3 .selp c a b => (toInt? ⟨.b, .w32⟩ c).bind fun p => if p = 1 then toInt? rd a else toInt? rd b
  | _ => none

/-- The integer `x` stands for read as `rd`, total: what `toInt?` gives where nothing wraps. -/
def toInt (rd : ITy) : SymTerm → ℤ
  | .const z => rd.read z
  | .var v => rd.read ((env v).getD 0)
  | .app1 (.cvt ss st _ _ _) a => toInt ⟨if ss then .s else .u, st⟩ a
  | .app2 (.ibin op t) a b => (op.eval t (toInt t a) (toInt t b)).getD 0
  | .app2 (.shl t) a b => toInt t a * 2 ^ (min (toInt ⟨.u, .w32⟩ b).toNat t.width.bits)
  | .app2 (.shr t) a b => toInt t a / 2 ^ (min (toInt ⟨.u, .w32⟩ b).toNat t.width.bits)
  | .app2 (.setp c t) a b => if c.eval (toInt t a) (toInt t b) then 1 else 0
  | .app3 .selp c a b => if toInt ⟨.b, .w32⟩ c = 1 then toInt rd a else toInt rd b
  | _ => 0

/-- Nothing in `x` read as `rd` wraps: each result lies in the range its reader reads (the
conditions `toInt?` checks). -/
def noWrap (rd : ITy) : SymTerm → Prop
  | .const z => 0 ≤ z ∧ z < 2 ^ rd.width.bits
  | .var v => ∃ z, env v = some z ∧ 0 ≤ z ∧ z < 2 ^ rd.width.bits
  | .app1 (.cvt ss st _ dt dw) a =>
    dt = dw ∧ dw = rd.width ∧ noWrap ⟨if ss then .s else .u, st⟩ a ∧
      rd.lo ≤ toInt env ⟨if ss then .s else .u, st⟩ a ∧ toInt env ⟨if ss then .s else .u, st⟩ a < rd.hi
  | .app2 (.ibin op t) a b =>
    t.width = rd.width ∧ noWrap t a ∧ noWrap t b ∧ ∃ r, op.eval t (toInt env t a) (toInt env t b) = some r ∧ rd.lo ≤ r ∧ r < rd.hi
  | .app2 (.shl t) a b =>
    t.width = rd.width ∧ noWrap ⟨.u, .w32⟩ b ∧ noWrap t a ∧
      rd.lo ≤ toInt env t a * 2 ^ (min (toInt env ⟨.u, .w32⟩ b).toNat t.width.bits) ∧
      toInt env t a * 2 ^ (min (toInt env ⟨.u, .w32⟩ b).toNat t.width.bits) < rd.hi
  | .app2 (.shr t) a b =>
    t.width = rd.width ∧ noWrap ⟨.u, .w32⟩ b ∧ noWrap t a ∧
      rd.lo ≤ toInt env t a / 2 ^ (min (toInt env ⟨.u, .w32⟩ b).toNat t.width.bits) ∧
      toInt env t a / 2 ^ (min (toInt env ⟨.u, .w32⟩ b).toNat t.width.bits) < rd.hi
  | .app2 (.setp _ t) a b => noWrap t a ∧ noWrap t b ∧ rd.lo ≤ 0 ∧ 1 < rd.hi
  | .app3 .selp c a b => noWrap ⟨.b, .w32⟩ c ∧ if toInt env ⟨.b, .w32⟩ c = 1 then noWrap rd a else noWrap rd b
  | _ => False

end SymTerm

theorem _root_.PtxSem.Semantics.ITy.read_fit {rd : ITy} {r : ℤ} (h : rd.lo ≤ r ∧ r < rd.hi) : rd.read (r % 2 ^ rd.width.bits) = r := by
  obtain ⟨bt, w⟩ := rd
  simp only [ITy.lo, ITy.hi, ITy.read] at h ⊢
  cases w <;> cases bt <;> simp_all [Width.bits, toSigned] <;> (try split_ifs) <;> omega

theorem _root_.PtxSem.Semantics.ITy.bits_lt {rd : ITy} {r : ℤ} (h : rd.lo ≤ r ∧ r < rd.hi) :
    0 ≤ r % 2 ^ rd.width.bits ∧ r % 2 ^ rd.width.bits < 2 ^ rd.width.bits := by
  obtain ⟨bt, w⟩ := rd
  cases w <;> simp [Width.bits] <;> omega

/-- A value's bits, read, and its bits again. -/
theorem _root_.PtxSem.Semantics.ITy.read_emod {t : ITy} {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ t.width.bits) :
    t.read z % 2 ^ t.width.bits = z := by
  obtain ⟨bt, w⟩ := t
  cases w <;> cases bt <;> simp_all [ITy.read, Width.bits, toSigned] <;> (try split_ifs) <;> omega

theorem _root_.PtxSem.Semantics.ITy.read_mul_emod {t : ITy} {z c : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ t.width.bits) :
    t.read z * c % 2 ^ t.width.bits = z * c % 2 ^ t.width.bits := by
  rw [Int.mul_emod, ITy.read_emod h0 h1, Int.mul_emod z c, Int.emod_eq_of_lt h0 h1]

theorem _root_.PtxSem.Semantics.ITy.read_small {rd : ITy} {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    rd.read v = v ∧ v < 2 ^ rd.width.bits := by
  obtain ⟨bt, w⟩ := rd
  cases w <;> cases bt <;> simp [ITy.read, Width.bits, toSigned] <;> (try split_ifs) <;> omega

/-- Xor of two bits. -/
theorem Nat.xor_bit {a b : ℕ} (ha : a < 2) (hb : b < 2) : a ^^^ b = (a + b) % 2 := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> rfl

/-- Where `toInt?` gives a value, the term's bits, read as `rd`, are that value. -/
theorem SymTerm.toInt?_eval (env : Var → Option ℤ) {rd : ITy} {x : SymTerm} {r : ℤ} (h : x.toInt? env rd = some r) :
    ∃ z, x.eval env = some z ∧ 0 ≤ z ∧ z < 2 ^ rd.width.bits ∧ rd.read z = r := by
  induction x generalizing rd r with
  | const z =>
    simp only [SymTerm.toInt?, ITy.readBits?] at h; split_ifs at h with hz
    exact ⟨z, rfl, hz.1, hz.2, Option.some.inj h⟩
  | var v =>
    simp only [SymTerm.toInt?, Option.bind_eq_some_iff, ITy.readBits?] at h
    obtain ⟨z, hv, h⟩ := h; split_ifs at h with hz
    exact ⟨z, by simp [SymTerm.eval, hv], hz.1, hz.2, Option.some.inj h⟩
  | unknown => simp [SymTerm.toInt?] at h
  | app1 f a iha =>
    cases f with
    | cvt ss st sd dt dw =>
      simp only [SymTerm.toInt?] at h
      by_cases hw : dt = dw ∧ dw = rd.width
      swap; · simp only [iff_false_intro hw, ite_false] at h; cases h
      simp only [iff_true_intro hw, ite_true] at h
      obtain ⟨hd, hw⟩ := hw
      subst hw; subst hd
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      obtain ⟨zx, ex, z0, z1, rx⟩ := iha hx
      simp only [ITy.inRange?] at h; split_ifs at h with hr; cases h
      have hb := ITy.bits_lt hr
      refine ⟨r % 2 ^ rd.width.bits, ?_, hb.1, hb.2, ITy.read_fit hr⟩
      have z1' : zx < 2 ^ st.bits := by cases ss <;> exact z1
      simp only [SymTerm.eval, ex, Fn1.evalIn, Fn1.eval, ne_eq, not_true_eq_false, and_false, ite_false]
      rw [← rx]; cases ss <;> simp [ITy.read, Int.emod_eq_of_lt z0 z1']
    | _ => simp [SymTerm.toInt?] at h
  | app2 f a b iha ihb =>
    cases f with
    | ibin op t =>
      simp only [SymTerm.toInt?] at h; split_ifs at h with hw
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, s, hs, h⟩ := h
      obtain ⟨zx, ex, -, -, rx⟩ := iha hx
      obtain ⟨zy, ey, -, -, ry⟩ := ihb hy
      simp only [ITy.inRange?] at h; split_ifs at h with hr; cases h
      have hb := ITy.bits_lt hr
      exact ⟨r % 2 ^ rd.width.bits, by simp [SymTerm.eval, ex, ey, Fn2.eval, rx, ry, hs, hw], hb.1, hb.2, ITy.read_fit hr⟩
    | shl t =>
      simp only [SymTerm.toInt?] at h; split_ifs at h with hw
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨n, hn, x, hx, h⟩ := h
      obtain ⟨zx, ex, z0, z1, rx⟩ := iha hx
      obtain ⟨zn, en, -, -, rn⟩ := ihb hn
      simp only [ITy.inRange?] at h; split_ifs at h with hr; cases h
      have : zn = n := by simpa [ITy.read] using rn
      subst this
      have hb := ITy.bits_lt hr
      have e : eval env (app2 (Fn2.shl t) a b) = some (zx * 2 ^ (min zn.toNat t.width.bits) % 2 ^ t.width.bits) := by
        simp [SymTerm.eval, ex, en, Fn2.eval]
      have hv : zx * 2 ^ (min zn.toNat t.width.bits) % 2 ^ t.width.bits =
          x * 2 ^ (min zn.toNat t.width.bits) % 2 ^ rd.width.bits := by
        rw [← hw, ← rx, ITy.read_mul_emod z0 z1]
      exact ⟨_, e, hv ▸ hb.1, hv ▸ hb.2, hv ▸ ITy.read_fit hr⟩
    | shr t =>
      simp only [SymTerm.toInt?] at h; split_ifs at h with hw
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨n, hn, x, hx, h⟩ := h
      obtain ⟨zx, ex, -, -, rx⟩ := iha hx
      obtain ⟨zn, en, hn0, hn1, rn⟩ := ihb hn
      simp only [ITy.inRange?] at h; split_ifs at h with hr; cases h
      have : zn = n := by simpa [ITy.read] using rn
      subst this
      have hb := ITy.bits_lt hr
      exact ⟨_, by simp [SymTerm.eval, ex, en, Fn2.eval, rx, hw], hb.1, hb.2, ITy.read_fit hr⟩
    | setp c t =>
      simp only [SymTerm.toInt?, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      obtain ⟨zx, ex, -, -, rx⟩ := iha hx
      obtain ⟨zy, ey, -, -, ry⟩ := ihb hy
      have he : eval env (app2 (Fn2.setp c t) a b) = some (if c.eval x y = true then 1 else 0) := by
        simp only [SymTerm.eval, ex, ey, Fn2.eval]
        rw [← rx, ← ry]; simp [ITy.read]; split <;> rfl
      cases hc : c.eval x y <;> simp only [hc, ITy.inRange?, Bool.false_eq_true, ite_true, ite_false] at h he <;>
        split_ifs at h <;> cases h
      · have := ITy.read_small (rd := rd) (v := 0) le_rfl (by omega); exact ⟨0, he, le_rfl, this.2, this.1⟩
      · have := ITy.read_small (rd := rd) (v := 1) (by omega) le_rfl; exact ⟨1, he, by omega, this.2, this.1⟩
    | _ => simp [SymTerm.toInt?] at h
  | app3 f a b c iha ihb ihc =>
    cases f with
    | selp =>
      simp only [SymTerm.toInt?, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      obtain ⟨zp, ep, -, -, rp⟩ := iha hp
      have : zp = p := by simpa [ITy.read] using rp
      subst this
      split_ifs at h with hc
      · obtain ⟨z, e, h0, h1, hr⟩ := ihb h; exact ⟨z, by simp [SymTerm.eval, ep, hc, e], h0, h1, hr⟩
      · obtain ⟨z, e, h0, h1, hr⟩ := ihc h; exact ⟨z, by simp [SymTerm.eval, ep, hc, e], h0, h1, hr⟩
    | _ => simp [SymTerm.toInt?] at h

/-- Where nothing wraps, `toInt?` gives `toInt`. -/
theorem SymTerm.toInt?_of_noWrap (env : Var → Option ℤ) {rd : ITy} {x : SymTerm} (h : x.noWrap env rd) :
    x.toInt? env rd = some (x.toInt env rd) := by
  induction x generalizing rd with
  | const z => simp only [SymTerm.noWrap] at h; simp [SymTerm.toInt?, SymTerm.toInt, ITy.readBits?, h]
  | var v =>
    obtain ⟨z, hz, h0, h1⟩ := h
    simp [SymTerm.toInt?, SymTerm.toInt, ITy.readBits?, hz, h0, h1]
  | unknown => simp [SymTerm.noWrap] at h
  | app1 f a iha =>
    cases f with
    | cvt ss st sd dt dw =>
      obtain ⟨hd, hw, ha, hlo, hhi⟩ := h
      simp [SymTerm.toInt?, SymTerm.toInt, hd, hw, iha ha, ITy.inRange?, hlo, hhi]
    | _ => simp [SymTerm.noWrap] at h
  | app2 f a b iha ihb =>
    cases f with
    | ibin op t =>
      obtain ⟨hw, ha, hb, r, hr, hlo, hhi⟩ := h
      simp [SymTerm.toInt?, SymTerm.toInt, hw, iha ha, ihb hb, hr, ITy.inRange?, hlo, hhi]
    | shl t =>
      obtain ⟨hw, hb, ha, hlo, hhi⟩ := h
      rw [hw] at hlo hhi
      simp [SymTerm.toInt?, SymTerm.toInt, hw, iha ha, ihb hb, ITy.inRange?, hlo, hhi]
    | shr t =>
      obtain ⟨hw, hb, ha, hlo, hhi⟩ := h
      rw [hw] at hlo hhi
      simp [SymTerm.toInt?, SymTerm.toInt, hw, iha ha, ihb hb, ITy.inRange?, hlo, hhi]
    | setp c t =>
      obtain ⟨ha, hb, hlo, hhi⟩ := h
      simp only [SymTerm.toInt?, SymTerm.toInt, iha ha, ihb hb, Option.bind_some, ITy.inRange?]
      split <;> simp <;> omega
    | _ => simp [SymTerm.noWrap] at h
  | app3 f a b c iha ihb ihc =>
    cases f with
    | selp =>
      obtain ⟨ha, h⟩ := h
      simp only [SymTerm.toInt?, SymTerm.toInt, iha ha, Option.bind_some]
      split_ifs at h ⊢ with hc
      · exact ihb h
      · exact ihc h
    | _ => simp [SymTerm.noWrap] at h

/-- Where nothing wraps, the term's bits read as `rd` are `toInt`. -/
theorem SymTerm.eval_of_noWrap (env : Var → Option ℤ) {rd : ITy} {x : SymTerm} (h : x.noWrap env rd) :
    ∃ z, x.eval env = some z ∧ rd.read z = x.toInt env rd :=
  let ⟨z, e, _, _, r⟩ := SymTerm.toInt?_eval env (SymTerm.toInt?_of_noWrap env h)
  ⟨z, e, r⟩

end PtxSem.Symbolic
