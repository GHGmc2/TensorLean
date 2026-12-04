module

public import PtxSem.Semantics.Launch
public import PtxSem.Semantics.Tcgen05

@[expose] public section

/-! Per-thread semantics: one instruction, one thread, against the shared state. -/

namespace PtxSem.Semantics

inductive Outcome (𝕜 : Type) where
  | next (t : Thread 𝕜) (sh : CTAShared 𝕜)
  /-- the instruction cannot complete yet: the thread waits (no step) -/
  | block
  | wrong (why : String)

def Cmp.eval {α : Type} [LinearOrder α] : Cmp → α → α → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (b < a)
  | .ge, a, b => decide (b ≤ a)
  | .num, _, _ => true
  | .nan, _, _ => false

/-- `setp`'s comparison `c` of element `hi` of two values of float type `t` (PTX ISA, `setp`, floating
point): of two numbers, `c`; where either is a NaN (`FP.isNaN`), false for an ordered `c` (`eq`, `lt`, …)
and true for an unordered one (`equ`, `ltu`, …); `none` where an element is neither. -/
def FP.setp {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜]
    (c : Cmp) (unordered : Bool) (t : FTy) (hi : Bool) (a b : Val 𝕜) : Option Bool :=
  match FP.elem t hi a, FP.elem t hi b with
  | some x, some y => some (c.eval x y)
  | _, _ => if FP.isNaN t hi a || FP.isNaN t hi b then some unordered else none

/-- The signed reading of a `w`-bit unsigned representative. -/
def toSigned (w : Width) (z : ℤ) : ℤ := if 2 ^ (w.bits - 1) ≤ z then z - 2 ^ w.bits else z

/-- An integer operand read by type `t`: signed for `.s`. -/
def ITy.read (t : ITy) (z : ℤ) : ℤ := if t.basic = .s then toSigned t.width z else z

/-- The `w` bits of an integer, as a natural number. -/
def bitsOf (w : Width) (z : ℤ) : ℕ := (z % 2 ^ w.bits).toNat

/-- A loaded `t` value in a `w`-bit register: as is when `w` is `t`'s width; an integer is extended
(sign-extended for `.s`); anything else, or a narrower register, is UB. -/
def ITy.widen {𝕜 : Type} (t : ITy) (w : Width) (v : Val 𝕜) : Option (Val 𝕜) :=
  if w = t.width then some v
  else match v with
    | .int z => if t.width.bits < w.bits then some (.int (t.read z % 2 ^ w.bits)) else none
    | _ => none

/-- A binary integer operation on operands read by type; `none` is UB (division by zero, or the
signed overflow `MIN / -1`). The caller reduces the result modulo `2^w`. -/
def IBin.eval (op : IBin) (t : ITy) (x y : ℤ) : Option ℤ :=
  match op with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mulLo => some (x * y)
  | .mulHi => some (x * y / 2 ^ t.width.bits)
  | .div | .rem =>
    if y = 0 ∨ (t.basic = .s ∧ x = -2 ^ (t.width.bits - 1) ∧ y = -1) then none
    else some (if op = .div then x.tdiv y else x.tmod y)
  | .min => some (Min.min x y)
  | .max => some (Max.max x y)
  | .maxRelu => some (Max.max (Max.max x y) 0)
  | .and => some (bitsOf t.width x &&& bitsOf t.width y : ℕ)
  | .or => some (bitsOf t.width x ||| bitsOf t.width y : ℕ)
  | .xor => some (bitsOf t.width x ^^^ bitsOf t.width y : ℕ)

/-- `bfe`: `len` bits of `a` from `pos` (both taken mod 256), within the `w` bits; for `.s` the bits
above are copies of the field's top bit (or of `a`'s sign bit if the field is past the top). -/
def bfe (t : ITy) (a pos len : ℕ) : ℤ :=
  let w := t.width.bits
  let n := min len (w - pos)
  let sbit := t.basic = .s ∧ len ≠ 0 ∧ a.testBit (min (pos + len - 1) (w - 1))
  (a / 2 ^ pos % 2 ^ n : ℕ) - (if sbit then 2 ^ n else 0)

/-- `prmt`'s default mode (§9.7.8.7) on 32-bit `a`, `b`, `c`: byte `i` is byte `c_i & 7` of `b:a`,
or its sign replicated where `c_i & 8`. -/
def prmtBits (a b c : ℕ) : ℕ :=
  let v := b * 2 ^ 32 + a
  (List.range 4).foldl (init := 0) fun acc i =>
    let sel := c / 16 ^ i % 16
    let byte := v / 256 ^ (sel % 8) % 256
    acc + (if sel ≥ 8 then (if byte ≥ 128 then 255 else 0) else byte) * 256 ^ i

/-- The 16-bit halves of `a` and `b` added (`b`'s subtracted if `sub`), each wrapping. -/
def addHalves (sub : Bool) (a b : ℕ) : ℕ :=
  let h (x y : ℕ) : ℕ := ((if sub then (x : ℤ) - y else x + y) % 2 ^ 16).toNat
  h (a % 2 ^ 16) (b % 2 ^ 16) + h (a / 2 ^ 16 % 2 ^ 16) (b / 2 ^ 16 % 2 ^ 16) * 2 ^ 16

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Continue with an operand's bits: an integer, or a float's code; a float without exact bits (an
f32 value not representable in f32) is UB. -/
def withInt {w : Width} (th : Thread 𝕜) (a : Operand (.bits w)) (k : ℤ → Outcome 𝕜) : Outcome 𝕜 :=
  match (th.eval a).bits? w with
  | some z => k z
  | none => .wrong "integer operand holds a float without exact bits"

/-- `or` of `w`-wide values half by half: a half whose other side is 0 stays as it is (how two
floats are packed into one register), other halves go by their bits; all-integer halves give an
integer. `none` if a value has no halves (a single float). -/
def orHalves (w : Width) (x y : Val 𝕜) : Option (Val 𝕜) := do
  let h ← w.half?
  let half (hi : Bool) : Option (Val 𝕜) := do
    let a ← x.half h hi
    let b ← y.half h hi
    if b = .int 0 then pure a
    else if a = .int 0 then pure b
    else pure (.int (bitsOf h (← a.bits? h) ||| bitsOf h (← b.bits? h) : ℕ))
  match ← half false, ← half true with
  | .int lo, .int hi => pure (.int (lo + hi * 2 ^ h.bits))
  | lo, hi => pure (.pair lo hi)

/-! Integer instructions on registers holding floats. A float is an exact number, which may have no
code in its format; an integer instruction that only moves whole elements or touches only their sign
bits is read on the numbers (`laneBin`, `laneShift`, `lanePrmt`, `floatCodeCmp`), lane by lane at the
width of the narrowest float element, where an operand has no code (`withIntOr`). -/

/-- The width of a value's narrowest float element; `none` without a float. -/
def Val.floatWidth? : Val 𝕜 → Option Width
  | .int _ => none
  | .num f _ => f.regWidth?
  | .pair lo hi => match lo.floatWidth?, hi.floatWidth? with
    | some a, some b => some (if a.bits ≤ b.bits then a else b)
    | a, b => a <|> b

/-- A `w`-wide value as its lanes of width `g`, low first: an integer's `g`-bit pieces, a pair's
halves split further, a value as wide as a lane whole; `none` where a float is wider than a lane. -/
def Val.lanes (g : Width) : Width → Val 𝕜 → Option (List (Val 𝕜))
  | w, v => if w = g then some [v] else match v with
    | .int z => if g.bits ≤ w.bits then
        some ((List.range (w.bits / g.bits)).map fun i => .int (z / 2 ^ (i * g.bits) % 2 ^ g.bits)) else none
    | .pair lo hi => do
      let h ← w.half?
      pure ((← Val.lanes g h lo) ++ (← Val.lanes g h hi))
    | .num _ _ => none

/-- Lanes of width `g`, low first, as one `w`-wide value: halves paired, two integer halves one
integer (`fuel` halvings at most). -/
def Val.ofLanes (g : Width) : Nat → Width → List (Val 𝕜) → Option (Val 𝕜)
  | _, w, [v] => if w = g then some v else none
  | fuel + 1, w, ls => do
    let h ← w.half?
    let n := ls.length / 2
    match ← Val.ofLanes g fuel h (ls.take n), ← Val.ofLanes g fuel h (ls.drop n) with
    | .int lo, .int hi => pure (.int (lo % 2 ^ h.bits + hi % 2 ^ h.bits * 2 ^ h.bits))
    | lo, hi => pure (.pair lo hi)
  | 0, _, _ => none

/-- A `g`-bit mask with only the sign bit. -/
def signMask (g : Width) : ℤ := 2 ^ (g.bits - 1)

/-- The sign and exponent fields of `y` in format `f`, its mantissa field 0: the bits of a float
without a code read on its number, its sign and its binade (exponent field 0 below the normals). Its
code would add a mantissa strictly between 0 and `2^mbits`; which binade the hardware's rounded
value falls in is the error analysis's. -/
def signExpBits (f : Spec.Numerics.FloatFormat) (y : 𝕜) : ℕ :=
  let sign : ℕ := if y < 0 then 2 ^ (f.ebits + f.mbits) else 0
  let exp : ℕ := if |y| < 2 ^ f.emin then 0 else (Int.log 2 |y| + f.bias).toNat
  sign + exp * 2 ^ f.mbits

/-- `op` (`and`, `or`, `xor`) of a float lane `x` of format `f` with a `g`-bit integer lane `m`, on
the number: `and` with all ones keeps it, with 0 clears it, with the sign mask gives its sign bit,
with the rest of the bits its magnitude, with a mask of no mantissa bits its sign and exponent fields
(`signExpBits`); `or` with the sign mask sets its sign, `xor` flips it. -/
def floatMask (op : IBin) (g : Width) (f : Spec.Numerics.FloatFormat) (x : ExtReal 𝕜) (m : ℤ) : Option (Val 𝕜) :=
  let m := m % 2 ^ g.bits
  let s := signMask g
  match op with
  | .and =>
    if m = 2 ^ g.bits - 1 then some (.num f x)
    else if m = 0 then some (.int 0)
    else if m = s then some (.int (if x < 0 then s else 0))
    else if m = s - 1 then (FP.un .abs x).map (.num f)
    else if m % 2 ^ f.mbits = 0 then x.toReal?.map fun y => .int ((signExpBits f y &&& m.toNat : ℕ) : ℤ)
    else none
  | .or =>
    if m = 0 then some (.num f x)
    else if m = s then some (.num f (match x.toReal? with | some y => ((-|y| : 𝕜) : ExtReal 𝕜) | none => ⊥))
    else none
  | .xor =>
    if m = 0 then some (.num f x)
    else if m = s then (FP.un .neg x).map (.num f)
    else none
  | _ => none

/-- `op` (`and`, `or`, `xor`) of two `g`-bit lanes: two integers by their bits, a float and an integer
by `floatMask`, two floats by `or` where one is 0 (whose code is 0). -/
def laneLogic (op : IBin) (g : Width) : Val 𝕜 → Val 𝕜 → Option (Val 𝕜)
  | .int x, .int y => (op.eval ⟨.b, g⟩ x y).map fun r => .int (r % 2 ^ g.bits)
  | .num f x, .int m | .int m, .num f x => floatMask op g f x m
  | .num f x, .num f' y =>
    if op = .or ∧ x = ((0 : 𝕜) : ExtReal 𝕜) then some (.num f' y)
    else if op = .or ∧ y = ((0 : 𝕜) : ExtReal 𝕜) then some (.num f x) else none
  | _, _ => none

/-- The narrower float element width of two values. -/
def laneWidth? (u v : Val 𝕜) : Option Width :=
  match u.floatWidth?, v.floatWidth? with
  | some a, some b => some (if a.bits ≤ b.bits then a else b)
  | a, b => a <|> b

/-- `op` (`and`, `or`, `xor`) of two `w`-wide values holding floats, lane by lane (`laneLogic`). -/
def laneBin (op : IBin) (w : Width) (u v : Val 𝕜) : Option (Val 𝕜) := do
  let g ← laneWidth? u v
  let ls ← u.lanes g w
  let ms ← v.lanes g w
  Val.ofLanes g 4 w (← (ls.zip ms).mapM fun (a, b) => laneLogic op g a b)

/-- A `w`-wide value holding floats shifted by `k` bits (left, or right logically), whole lanes. -/
def laneShift (left : Bool) (w : Width) (u : Val 𝕜) (k : ℕ) : Option (Val 𝕜) := do
  let g ← u.floatWidth?
  if k % g.bits ≠ 0 ∨ w.bits < k then none
  let ls ← u.lanes g w
  let n := k / g.bits
  let z := List.replicate n (Val.int 0)
  Val.ofLanes g 4 w (if left then z ++ ls.take (ls.length - n) else ls.drop n ++ z)

/-- `prmt` (default mode) of two words holding floats, its selector `c` choosing whole elements of
`b:a`: one byte each for 8-bit elements, two consecutive (even first) for 16-bit, four for 32-bit;
`none` where a selector splits an element or replicates a sign. -/
def lanePrmt (u v : Val 𝕜) (c : ℕ) : Option (Val 𝕜) := do
  let g ← laneWidth? u v
  let ls := (← u.lanes g .w32) ++ (← v.lanes g .w32)
  let k := g.bits / 8
  let nib (i : ℕ) : ℕ := c / 16 ^ i % 16
  let pick (j : ℕ) : Option (Val 𝕜) := do
    let first := nib (j * k)
    if first % k ≠ 0 ∨ 8 ≤ first then none
    if (List.range k).any fun i => nib (j * k + i) ≠ first + i then none
    ls[first / k]?
  Val.ofLanes g 4 .w32 (← (List.range (4 / k)).mapM pick)

/-- A float without a code shifted right by `k` at least its mantissa width, `w` bits wide, on the number:
its sign and exponent fields shifted (arithmetically for `signed`). -/
def floatShr (signed : Bool) (w : Width) (u : Val 𝕜) (k : ℕ) : Option (Val 𝕜) :=
  match u with
  | .num f x => do
    if f.regWidth? ≠ some w ∨ k < f.mbits then none
    let y ← x.toReal?
    let z : ℤ := if signed then toSigned w (signExpBits f y) else signExpBits f y
    pure (.int (z / 2 ^ (min k w.bits) % 2 ^ w.bits))
  | _ => none

/-- `bfe` of a float without a code, its field starting at or above its mantissa, on the number: of its
sign and exponent fields. -/
def floatBfe (t : ITy) (u : Val 𝕜) (pos len : ℕ) : Option (Val 𝕜) :=
  match u with
  | .num f x => do
    if f.regWidth? ≠ some t.width ∨ pos < f.mbits then none
    let y ← x.toReal?
    pure (.int (bfe t (signExpBits f y) pos len % 2 ^ t.width.bits))
  | _ => none

/-- An integer comparison of a float's code with 0 (`.s`: its sign; otherwise whether it is 0), with
`-inf`'s code (whether it is `-inf`), or with a constant of no mantissa bits, read on the number of
`t`'s width: the code is its sign and exponent fields plus a mantissa strictly between 0 and
`2^mbits`. -/
def floatCodeCmp (c : Cmp) (t : ITy) (u v : Val 𝕜) : Option Bool :=
  match u, v with
  | .num f x, .int m =>
    if f.regWidth? ≠ some t.width then none
    else
      let m := m % 2 ^ t.width.bits
      if m = 0 then
        let code : ℤ := if x = ((0 : 𝕜) : ExtReal 𝕜) then 0 else if t.basic = .s ∧ x < 0 then -1 else 1
        some (c.eval code 0)
      else if m = FP.negInf f ∧ (c = .eq ∨ c = .ne) then some (c.eval (if x = ⊥ then 0 else 1) (0 : ℤ))
      else if m % 2 ^ f.mbits = 0 then x.toReal?.map fun y =>
        let rd (z : ℤ) : ℤ := if t.basic = .s then toSigned t.width z else z
        let (code, n) := (rd (signExpBits f y), rd m)
        match c with
        | .lt | .le => decide (code < n)
        | .gt | .ge => decide (n ≤ code)
        | .eq | .nan => false
        | .ne | .num => true
      else none
  | _, _ => none

/-- Continue with the bits of `a`; where it has none (a float without a code), with `fb`. -/
def withIntOr {w : Width} (th : Thread 𝕜) (a : Operand (.bits w)) (fb : Outcome 𝕜) (k : ℤ → Outcome 𝕜) : Outcome 𝕜 :=
  match (th.eval a).bits? w with
  | some z => k z
  | none => fb

/-- Continue with `x`; `none` is UB, for reason `why`. -/
def withSome {α : Type} (x : Option α) (why : String) (k : α → Outcome 𝕜) : Outcome 𝕜 :=
  match x with
  | some v => k v
  | none => .wrong why

/-- UB of an operand in a wider register (`st`, `cvt`): its low bits are not exactly known. -/
def noLowBits : String := "operand in a wider register without exact low bits"

/-- UB of a float instruction: an operand that is not a float of its format (`+inf`/NaN bits, a
packed pair where a scalar is expected), or an IEEE result of `+inf` or NaN. -/
def badFloat : String := "float operand not of its format, or result +inf or NaN"

/-- Continue with an address operand's value. -/
def withAddr {w : Width} (th : Thread 𝕜) (a : Address (.bits w)) (k : Addr → Outcome 𝕜) : Outcome 𝕜 :=
  withSome (th.addr? a) "address operand holds a non-integer value" k

/-- The value atomic operation `op` of type `t` leaves at its location, from the value `r` there and
the operand `v` (and `u` for `cas`), as the ISA's semantics give it (§9.7.15.5): `inc r s = r ≥ s ? 0 :
r + 1`, `dec r s = r = 0 ∨ r > s ? s : r - 1`, `exch r s = s`, `cas r s u = r = s ? u : r`, `min` and
`max` signed for `.s`; an integer modulo `2^w`, a float exactly (`add`; the rounding is the error
analysis's). None where a value is not of its type. -/
def atomNew (op : AtomOp) (t : AtomTy) (r v : Val 𝕜) (u : Option (Val 𝕜)) : Option (Val 𝕜) :=
  match t with
  | .float t =>
    match op with
    | .add => do (FP.add (← FP.scalar t r) (← FP.scalar t v)).map (Val.num t.fmt)
    | _ => none
  | .int t => do
    let w := t.width
    let x := (← r.bits? w) % 2 ^ w.bits
    let y := (← v.bits? w) % 2 ^ w.bits
    let z : ℤ ← match op with
      | .add => pure (x + y)
      | .inc => pure (if x ≥ y then 0 else x + 1)
      | .dec => pure (if x = 0 ∨ x > y then y else x - 1)
      | .min => pure (if t.read x ≤ t.read y then x else y)
      | .max => pure (if t.read x ≥ t.read y then x else y)
      | .and => pure (bitsOf w x &&& bitsOf w y : ℕ)
      | .or => pure (bitsOf w x ||| bitsOf w y : ℕ)
      | .xor => pure (bitsOf w x ^^^ bitsOf w y : ℕ)
      | .exch => pure y
      | .cas => do
        let c ← (← u).bits? w
        pure (if x = y then c else x)
    pure (.int (z % 2 ^ w.bits))

/-- A generic access reaching into the shared window: shared memory through a generic address is
not modelled yet (UB here, though the ISA defines it). -/
def genericShared : String := "generic access to the shared window (not modelled)"

/-- UB of a shared address that names no cell (`Launch.sharedCell`): a `.shared::cta` address past the
CTA's shared memory, or a rank outside the cluster. -/
def sharedPast : String := "a shared address outside its CTA's shared memory or the cluster"

/-- Continue with the cell of thread `tid`'s `.shared::cta` (`cluster` false) or `.shared::cluster`
shared address `p` (`Launch.sharedCell`); UB where it names none. -/
def withCell (L : Launch 𝕜) (tid : Nat) (cluster : Bool) (p : Nat) (k : Nat → Outcome 𝕜) : Outcome 𝕜 :=
  withSome (L.sharedCell tid cluster p) sharedPast k

/-- A 128-bit register's value as the integer it holds: a pair of 64-bit integers (low first), or an
integer. -/
def clcResponseOf : Val 𝕜 → Option Nat
  | .pair (.int lo) (.int hi) => some ((lo % 2 ^ 64).toNat + 2 ^ 64 * (hi % 2 ^ 64).toNat)
  | .int z => some (z % 2 ^ 128).toNat
  | _ => none

/-- `tid` is the executing thread's index in the cluster (in the CTA, in a cluster of one). -/
def exec (L : Launch 𝕜) (tid : Nat) : Instr → Thread 𝕜 → CTAShared 𝕜 → Outcome 𝕜
  -- ld: naturally aligned load of a `t.width` value from space `sp` into a `w`-bit register (an
  -- integer is extended); UB on a shared mbarrier object. A generic address is placed first
  -- (`Launch.spaceAt`), here and in the other accesses; one reaching into the shared window is not
  -- modelled (`genericShared`)
  | .ld sp t w dst a, th, sh =>
    match th.addrIn? sp a with
    | none => .wrong "address operand holds a non-integer value"
    | some p => withSome (L.placeOf tid sp p t.width.bytes) sharedPast fun q =>
      if p % t.width.bytes ≠ 0 then .wrong "misaligned ld"
      else if sp = .generic ∧ L.inSharedWindow p t.width.bytes then .wrong genericShared
      else if sp = .shared ∧ (sh.mbarAt q).isSome then .wrong "ld on mbarrier object"
      else match (L.read sh (L.spaceAt sp p t.width.bytes)).load q t.width with
        | some v => withSome (t.widen w v) "ld of a non-integer into a wider register" fun v =>
          .next (th.set dst v).next sh
        | none => .wrong "ld of unwritten or reinterpreted memory"
  -- ld.v2/v4: `n` consecutive elements in one access, aligned to the whole vector; each into a
  -- `w`-bit register as for `ld`
  | .ldv sp t w dst a, th, sh =>
    let sz := t.width.bytes
    match th.addrIn? sp a with
    | none => .wrong "address operand holds a non-integer value"
    | some p => withSome (L.placeOf tid sp p (dst.length * sz)) sharedPast fun q =>
      if p % (dst.length * sz) ≠ 0 then .wrong "misaligned vector ld"
      else if sp = .generic ∧ L.inSharedWindow p (dst.length * sz) then .wrong genericShared
      else if sp = .shared ∧ (List.range dst.length).any (fun i => (sh.mbarAt (q + i * sz)).isSome) then
        .wrong "ld on mbarrier object"
      else match (List.range dst.length).mapM fun i => (L.read sh (L.spaceAt sp p (dst.length * sz))).load (q + i * sz) t.width with
        | some vs => withSome (vs.mapM (t.widen w)) "ld of a non-integer into a wider register" fun vs =>
          .next ((dst.zip vs).foldl (fun th (r, v) => th.set r v) th).next sh
        | none => .wrong "ld of unwritten or reinterpreted memory"
  -- st: naturally aligned store of a `t.width` value (the low bits of a `w`-bit register) to space
  -- `sp`; UB on `.param` or a shared mbarrier object
  | .st sp t w a v, th, sh =>
    match th.addrIn? sp a with
    | none => .wrong "address operand holds a non-integer value"
    | some p => withSome (L.placeOf tid sp p t.width.bytes) sharedPast fun q =>
      if p % t.width.bytes ≠ 0 then .wrong "misaligned st"
      else if sp = .generic ∧ L.inSharedWindow p t.width.bytes then .wrong genericShared
      else if sp = .shared ∧ (sh.mbarAt q).isSome then .wrong "st on mbarrier object"
      else withSome (Val.chop w t.width (th.eval v)) noLowBits fun x =>
        match sh.write (L.spaceAt sp p t.width.bytes) q t.width x with
        | some sh' => .next th.next sh'
        | none => .wrong "st to read-only .param"
  -- st.v2/v4: `n` consecutive elements in one access, aligned to the whole vector; each from a
  -- `w`-bit register as for `st`
  | .stv sp t w a src, th, sh =>
    let sz := t.width.bytes
    match th.addrIn? sp a with
    | none => .wrong "address operand holds a non-integer value"
    | some p => withSome (L.placeOf tid sp p (src.length * sz)) sharedPast fun q =>
      if p % (src.length * sz) ≠ 0 then .wrong "misaligned vector st"
      else if sp = .generic ∧ L.inSharedWindow p (src.length * sz) then .wrong genericShared
      else if sp = .shared ∧ (List.range src.length).any (fun i => (sh.mbarAt (q + i * sz)).isSome) then
        .wrong "st on mbarrier object"
      else withSome (src.mapM fun v => Val.chop w t.width (th.eval v)) noLowBits fun xs =>
        match (List.range xs.length).zip xs |>.foldlM (fun sh (i, x) => sh.write (L.spaceAt sp p (src.length * sz)) (q + i * sz) t.width x) sh with
        | some sh' => .next th.next sh'
        | none => .wrong "st to read-only .param"
  -- st.bulk: the `size` bytes of shared memory from the address zero (§9.7.10.14); UB where `size` is not
  -- a multiple of 8 or above 16777216, or the bytes hold a shared mbarrier object (as `st`)
  | .stBulk a w n, th, sh =>
    withAddr th a fun p => withInt th n fun z =>
    let size := (z % 2 ^ w.bits).toNat
    if size % 8 ≠ 0 then .wrong "st.bulk: size not a multiple of 8"
    else if 16777216 < size then .wrong "st.bulk: size above 16777216"
    else withSome (L.placeOf tid .shared p size) sharedPast fun q =>
      if sh.mbarIn (q - q % 8) (q % 8 + size) then .wrong "st.bulk on mbarrier object"
      else .next th.next { sh with shared := sh.shared.zero q size }
  -- atom, red: in one step, the elements at the address read (one per operand), their new values
  -- written (`atomNew`), the old ones into `d`; aligned to them all, UB on a shared mbarrier object,
  -- on `.param` and as `ld`/`st`
  | .atom sp op t d a vs u, th, sh =>
    let n := t.width.bytes
    let size := vs.length * n
    match th.addrIn? sp a with
    | none => .wrong "address operand holds a non-integer value"
    | some p => withSome (L.placeOf tid sp p size) sharedPast fun q =>
      if p % size ≠ 0 then .wrong "misaligned atom"
      else if sp = .generic ∧ L.inSharedWindow p size then .wrong genericShared
      else if sp = .shared ∧ (List.range vs.length).any (fun i => (sh.mbarAt (q + i * n)).isSome) then
        .wrong "atom on mbarrier object"
      else
        let space := L.spaceAt sp p size
        match (List.range vs.length).mapM fun i => (L.read sh space).load (q + i * n) t.width with
        | none => .wrong "atom on unwritten or reinterpreted memory"
        | some rs => withSome ((rs.zip vs).mapM fun (r, v) => atomNew op t r (th.eval v) (u.map th.eval))
            "atom: a value not of its type" fun xs =>
          match (List.range xs.length).zip xs |>.foldlM (fun sh (i, x) => sh.write space (q + i * n) t.width x) sh with
          | some sh' => .next ((d.zip rs).foldl (fun th (r, v) => th.set r v) th).next sh'
          | none => .wrong "atom on read-only .param"
  -- cvta.to.global: generic → global address; identity until address windows are modeled
  | .cvtaToGlobal dst a, th, sh => withInt th a fun z => .next (th.setInt dst z).next sh
  -- mbarrier.init: a fresh object with `count` expected arrivals
  | .mbarInit a cnt, th, sh =>
    withAddr th a fun p => withCell L tid false p fun p => withInt th cnt fun c =>
    if p % 8 ≠ 0 then .wrong "misaligned mbarrier.init"
    else if (sh.mbar p).isSome then .wrong "mbarrier.init on a live mbarrier"
    else if c = 0 ∨ MBar.countMax < c.toNat then .wrong "mbarrier.init: count out of range"
    else .next th.next { sh with mbar := upd sh.mbar p (some (MBar.init c.toNat)) }
  -- mbarrier.arrive{.expect_tx}: tx += txCount, then pending − count (may complete the phase);
  -- returns the old phase. One that returns none may be remote (`.shared::cluster`): its address is
  -- read as a cluster's (a `.shared::cta` one with no state past its CTA is not UB here)
  | .mbarArrive st a cnt tx, th, sh =>
    withAddr th a fun p => withCell L tid st.isNone p fun p => withInt th cnt fun c =>
    match sh.mbar p with
    | none => .wrong "mbarrier.arrive on uninitialized mbarrier"
    | some m =>
      let arrive (txc : ℕ) : Outcome 𝕜 :=
        let m' := m.expectTx txc
        let th' := match st with
          | none => th
          | some r => th.setInt r m.phase
        if c = 0 ∨ MBar.countMax < c.toNat then .wrong "mbarrier.arrive: count out of range"
        else if m.pending < c.toNat then .wrong "mbarrier.arrive: too many arrivals"
        else if MBar.countMax < m'.tx.natAbs then .wrong "mbarrier.arrive: tx-count out of range"
        else .next th'.next { sh with mbar := upd sh.mbar p (some (m'.arrive c.toNat)) }
      match tx with
      | none => arrive 0
      | some t => withInt th t fun n => arrive n.toNat
  -- mbarrier.expect_tx: tx += txCount, without an arrival
  | .mbarExpectTx a tx, th, sh =>
    withAddr th a fun p => withCell L tid false p fun p => withInt th tx fun n =>
    match sh.mbar p with
    | none => .wrong "mbarrier.expect_tx on uninitialized mbarrier"
    | some m =>
      if MBar.countMax < (m.expectTx n.toNat).tx.natAbs then .wrong "mbarrier.expect_tx: tx-count out of range"
      else .next th.next { sh with mbar := upd sh.mbar p (some (m.expectTx n.toNat)) }
  -- mbarrier.inval: the object ends; using it again is UB
  | .mbarInval a, th, sh =>
    withAddr th a fun p => withCell L tid false p fun p =>
    match sh.mbar p with
    | none => .wrong "mbarrier.inval on uninitialized mbarrier"
    | some _ => .next th.next { sh with mbar := upd sh.mbar p none }
  -- mbarrier.try_wait/test_wait.parity: has the phase with this parity completed? (a test)
  | .mbarTryWaitParity w a par, th, sh =>
    withAddr th a fun p => withCell L tid false p fun p => withInt th par fun q =>
    match sh.mbar p with
    | none => .wrong "mbarrier.try_wait on uninitialized mbarrier"
    | some m => .next (th.set w (m.parityComplete q.toNat)).next sh
  -- cp.async.bulk: issue a TMA copy; the CTA-level `asyncComplete` step performs it later. Its
  -- destination and mbarrier `.shared::cluster` addresses, in one CTA
  | .cpAsyncBulk d s n b, th, sh =>
    withAddr th d fun dst => withCell L tid true dst fun dst => withAddr th s fun src => withInt th n fun z =>
    withAddr th b fun bar => withCell L tid true bar fun bar =>
    let size := z.toNat
    if size % 16 ≠ 0 then .wrong "cp.async.bulk: size not a multiple of 16"
    else if dst % 16 ≠ 0 ∨ src % 16 ≠ 0 then .wrong "cp.async.bulk: misaligned address"
    else if L.cellRank bar ≠ L.cellRank dst then .wrong "cp.async.bulk: the mbarrier in another CTA than the destination"
    else if (sh.mbar bar).isNone then .wrong "cp.async.bulk: no live mbarrier"
    else if sh.mbarIn dst size then .wrong "cp.async.bulk: destination overlaps an mbarrier object"
    else .next th.next { sh with inflight := sh.inflight ++ [.bulkCopy src dst size bar] }
  -- cvta.param: a parameter's address stays its `.param` offset (generic windows are not modelled)
  | .cvtaParam dst a, th, sh => withInt th a fun z => .next (th.setInt dst z).next sh
  -- cvta.shared: a shared address plus the shared window's base (§6.4.1.1)
  | .cvtaShared dst a, th, sh => withInt th a fun z => .next (th.setInt dst (L.sharedWindow + z)).next sh
  -- cvta.to.shared: a generic address in the shared window less its base; outside the CTA's part of
  -- it (its shared addresses', from `sharedBase`) the ISA leaves the result undefined (§9.7.10.23): UB here
  | .cvtaToShared dst a, th, sh => withInt th a fun z =>
    let g := z % 2 ^ 64
    let base : ℤ := L.sharedWindow + L.sharedBase tid
    if base ≤ g ∧ g < base + L.sharedBytes then .next (th.setInt dst (g - L.sharedWindow)).next sh
    else .wrong "cvta.to.shared of an address outside the shared window"
  -- cp.async.bulk.tensor (load): issue a TMA box load; the CTA-level `asyncComplete` performs it. Its
  -- destination and mbarrier `.shared::cluster` addresses: the mbarrier in the destination's CTA, or
  -- with `pair` (`.cta_group::2`) in its peer's (the rank differing in the last bit). With
  -- `.multicast::cluster` (§9.7.9.25.5.1), a load to each CTA of `mask` (bit `r` the CTA of
  -- `%cluster_ctarank` `r`), at the same CTA-relative offset as `dst`; its mbarrier at `bar`'s offset in
  -- that CTA, or with `pair` in the CTA of its pair of `bar`'s rank's parity
  | .tmaLoad d tm cs b pair mask gather4, th, sh =>
    withAddr th d fun dst => withCell L tid true dst fun dst => withInt th tm fun p =>
    withAddr th b fun bar => withCell L tid true bar fun bar =>
    let off (c : Nat) : Nat := if L.clustered then c % 2 ^ 24 else c
    let ctas := if L.clustered then L.cluster.size else 1
    let withTargets (k : List (Nat × Nat) → Outcome 𝕜) : Outcome 𝕜 := match mask with
      | none =>
        if !(L.cellRank bar = L.cellRank dst ∨ pair ∧ L.cellRank bar = L.cellRank dst ^^^ 1) then
          .wrong "cp.async.bulk.tensor: the mbarrier in neither the destination's CTA nor (cta_group::2) its peer"
        else k [(dst, bar)]
      | some mk => withInt th mk fun z =>
        let ranks := (List.range 16).filter (z % 2 ^ 16).toNat.testBit
        if ranks.any (ctas ≤ ·) then .wrong "cp.async.bulk.tensor: a ctaMask bit of no CTA of the cluster"
        else k (ranks.map fun r =>
          (L.cellAt r (off dst), L.cellAt (if pair then r - r % 2 + L.cellRank bar % 2 else r) (off bar)))
    withTargets fun targets =>
    withSome (cs.mapM fun c => (th.int? c).map (toSigned .w32)) "integer operand holds a non-integer value" fun xs =>
    match L.tmaps p.toNat with
    | none => .wrong "cp.async.bulk.tensor: no tensor map at this address"
    | some m =>
      let ok := if gather4 then m.wellFormedGather4 ∧ xs.length = 5 else m.wellFormed ∧ xs.length = m.dims.length
      let bytes := if gather4 then m.gather4Bytes else m.boxBytes
      if !ok then .wrong "cp.async.bulk.tensor: tensor map does not fit"
      else if dst % m.swizzle.align ≠ 0 then .wrong "cp.async.bulk.tensor: misaligned shared address"
      else if targets.any fun (_, bar) => (sh.mbar bar).isNone then .wrong "cp.async.bulk.tensor: no live mbarrier"
      else if targets.any fun (dst, _) => sh.mbarIn dst bytes then .wrong "cp.async.bulk.tensor: box overlaps an mbarrier object"
      else .next th.next { sh with inflight := sh.inflight ++ targets.map fun (dst, bar) => .tensorLoad m xs dst bar gather4 }
  -- cp.async.bulk.tensor (store): issue a TMA box store, uncommitted in this thread's bulk groups
  | .tmaStore tm cs s add, th, sh =>
    withInt th tm fun p => withAddr th s fun src => withCell L tid false src fun src =>
    withSome (cs.mapM fun c => (th.int? c).map (toSigned .w32)) "integer operand holds a non-integer value" fun xs =>
    match L.tmaps p.toNat with
    | none => .wrong "cp.async.bulk.tensor: no tensor map at this address"
    | some m =>
      if !m.wellFormed ∨ xs.length ≠ m.dims.length then .wrong "cp.async.bulk.tensor: tensor map does not fit"
      else if src % m.swizzle.align ≠ 0 then .wrong "cp.async.bulk.tensor: misaligned shared address"
      else if sh.mbarIn src m.boxBytes then .wrong "cp.async.bulk.tensor: box overlaps an mbarrier object"
      else .next th.next { sh with inflight := sh.inflight ++ [.tensorStore m xs src add tid none] }
  -- cp.reduce.async.bulk: issue the reduction, uncommitted in this thread's bulk groups; its size a
  -- multiple of 16 and its addresses aligned to 16 (UB otherwise), its source no mbarrier object
  | .bulkReduce op t d s n, th, sh =>
    withAddr th d fun dst => withAddr th s fun src => withCell L tid false src fun src => withInt th n fun z =>
    let size := (z % 2 ^ 32).toNat
    if size % 16 ≠ 0 then .wrong "cp.reduce.async.bulk: size not a multiple of 16"
    else if dst % 16 ≠ 0 ∨ src % 16 ≠ 0 then .wrong "cp.reduce.async.bulk: misaligned address"
    else if sh.mbarIn src size then .wrong "cp.reduce.async.bulk: source overlaps an mbarrier object"
    else .next th.next { sh with inflight := sh.inflight ++ [.bulkReduce op t dst src size tid none] }
  -- cp.async.bulk (shared::cta to global): issue the copy, uncommitted in this thread's bulk groups; its
  -- size a multiple of 16 and its addresses aligned to 16 (UB otherwise, §9.7.10.28.4.1), its source no
  -- mbarrier object
  | .bulkStore d s n, th, sh =>
    withAddr th d fun dst => withAddr th s fun src => withInt th n fun z =>
    let size := (z % 2 ^ 32).toNat
    if size % 16 ≠ 0 then .wrong "cp.async.bulk: size not a multiple of 16"
    else if dst % 16 ≠ 0 ∨ src % 16 ≠ 0 then .wrong "cp.async.bulk: misaligned address"
    else if sh.mbarIn src size then .wrong "cp.async.bulk: source overlaps an mbarrier object"
    else .next th.next { sh with inflight := sh.inflight ++ [.bulkStore dst src size tid none] }
  -- cp.async (Ampere): issue a copy of `size` bytes, the first `srcSize` from global and zeros
  -- after, uncommitted in this thread's cp.async-groups; the CTA-level `asyncComplete` performs it
  | .cpAsync d s size ss, th, sh =>
    withAddr th d fun dst => withCell L tid false dst fun dst => withAddr th s fun src =>
    let issue (n : ℕ) : Outcome 𝕜 :=
      if size ∉ [4, 8, 16] then .wrong "cp.async: size not 4, 8 or 16"
      else if dst % size ≠ 0 ∨ src % size ≠ 0 then .wrong "cp.async: misaligned address"
      else if size < n then .wrong "cp.async: src-size above the copy's size"
      else if sh.mbarIn dst size then .wrong "cp.async: destination overlaps an mbarrier object"
      else .next th.next { sh with inflight := sh.inflight ++ [.asyncCopy src dst size n tid none] }
    match ss with
    | none => issue size
    | some o => withInt th o fun z => issue z.toNat
  -- cp.async.commit_group: this thread's uncommitted cp.async copies form its next group (possibly
  -- empty)
  -- cp.async.mbarrier.arrive: the arrival waits for the thread's earlier copies; without .noinc the
  -- pending count goes up by 1 first, so that it does not count toward the phase's arrivals
  | .cpAsyncArrive noinc a, th, sh =>
    withAddr th a fun p => withCell L tid false p fun p =>
    match sh.mbar p with
    | none => .wrong "cp.async.mbarrier.arrive on an uninitialized mbarrier"
    | some m =>
      if !noinc ∧ MBar.countMax < m.pending + 1 then .wrong "cp.async.mbarrier.arrive: pending count out of range"
      else .next th.next { sh with
        mbar := if noinc then sh.mbar else upd sh.mbar p (some { m with pending := m.pending + 1 })
        inflight := sh.inflight ++ [.cpAsyncArrive tid p] }
  -- cp.async.wait_all: wait for all the thread's copies (then an empty group is committed)
  | .cpAsyncWaitAll, th, sh =>
    if sh.inflight.any fun op => match op with
        | .asyncCopy _ _ _ _ t _ => t = tid
        | _ => false then .block
    else .next { th.next with cpGroups := th.cpGroups + 1 } sh
  | .cpAsyncCommit, th, sh =>
    .next { th.next with cpGroups := th.cpGroups + 1 } { sh with inflight := sh.inflight.map fun op =>
      match op with
      | .asyncCopy s d n k t none => .asyncCopy s d n k t (if t = tid then some th.cpGroups else none)
      | op => op }
  -- cp.async.wait_group n: wait until no group of this thread older than its `n` most recent is
  -- pending
  | .cpAsyncWait n, th, sh =>
    if sh.inflight.any fun op => match op with
        | .asyncCopy _ _ _ _ t (some g) => t = tid ∧ g + n < th.cpGroups
        | _ => false then .block
    else .next th.next sh
  -- cp.async.bulk.commit_group: this thread's uncommitted bulk copies form its next group
  | .bulkCommit, th, sh =>
    .next { th.next with groups := th.groups + 1 } { sh with inflight := sh.inflight.map fun op =>
      match op with
      | .tensorStore m xs s add t none => .tensorStore m xs s add t (if t = tid then some th.groups else none)
      | .bulkReduce op t' d s n t none => .bulkReduce op t' d s n t (if t = tid then some th.groups else none)
      | .bulkStore d s n t none => .bulkStore d s n t (if t = tid then some th.groups else none)
      | op => op }
  -- cp.async.bulk.wait_group n: wait until no group of this thread older than its `n` most recent
  -- is pending (a copy reads and writes in one step, so `.read` waits the same)
  | .bulkWait n, th, sh =>
    if sh.inflight.any fun op => match op with
        | .tensorStore _ _ _ _ t (some g) | .bulkReduce _ _ _ _ _ t (some g) | .bulkStore _ _ _ t (some g) =>
          t = tid ∧ g + n < th.groups
        | _ => false then .block
    else .next th.next sh
  -- fence.proxy.async: no effect (the model is sequentially consistent, the program race-free)
  | .fenceProxyAsync _, th, sh => .next th.next sh
  -- warp collectives wait; the CTA-level `warp` step performs them (a lane outside its mask is UB)
  | .shfl _ _ _ _ _ _ m, th, _ | .elect _ _ m, th, _ | .warpSync m, th, _ | .vote _ _ _ m, th, _
  | .ballot _ _ m, th, _ | .redux _ _ _ _ _ m, th, _ =>
    withInt th m fun z =>
    if z.toNat.testBit (tid % 32) then .block else .wrong "warp collective: the lane is not in its member mask"
  | .ldmatrix .., _, _ | .stmatrix .., _, _ | .bar .., _, _ | .wgmma .., _, _ | .wgmmaFence, _, _ | .wgmmaCommit, _, _
  | .wgmmaWait _, _, _ | .mmaSync .., _, _ | .tcAlloc .., _, _ | .tcDealloc .., _, _ | .tcRelinquish _, _, _ | .tcLd .., _, _
  | .tcSt .., _, _ | .tcWait _, _, _ | .clusterArrive _, _, _ | .clusterWait, _, _ => .block
  -- tcgen05.mma: issue; an async agent performs it, after the thread's earlier ones. With `pair`
  -- (`cta_group::2`), in a cluster of CTA pairs
  | .tcMma pair k d a b idesc en dis sc ws, th, sh =>
    if pair ∧ !(L.clustered ∧ L.cluster.size % 2 = 0) then .wrong "tcgen05.mma.cta_group::2 outside a cluster of CTA pairs" else
    withAddr th d fun pd => withInt th b fun zb => withInt th idesc fun zi =>
    -- the disable-output-lane mask: register j holds lanes 32 j …
    withSome (dis.mapM th.int?) "integer operand holds a non-integer value" fun ms =>
    let mask := (ms.zipIdx.map fun (z, j) => bitsOf .w32 z * 2 ^ (32 * j)).sum
    let issue (pa : Nat) (aTmem : Bool) (scales : Option (Nat × Nat)) : Outcome 𝕜 :=
      .next th.next { sh with inflight := sh.inflight ++
        [.tcMma tid k pd pa aTmem zb.toNat zi.toNat (th.eval en) mask pair (L.rankOf tid) scales ws] }
    -- (a block-scaled kind's scale factors' tensor-memory addresses)
    let withScales (f : Option (Nat × Nat) → Outcome 𝕜) : Outcome 𝕜 := match sc with
      | none => f none
      | some (sa, sb) => withAddr th sa fun psa => withAddr th sb fun psb => f (some (psa, psb))
    withScales fun scales =>
    match a with
    | .desc o => withInt th o fun za => issue za.toNat false scales
    | .tmem x => withAddr th x fun pa => issue pa true scales
  -- tcgen05.cp (§9.7.18.9.2): issue; an async agent performs it, in the thread's order with its tcgen05.mma
  | .tcCp pair shape a desc, th, sh =>
    if pair then .wrong "tcgen05.cp.cta_group::2 is not modelled" else
    withAddr th a fun pa => withInt th desc fun zd =>
    .next th.next { sh with inflight := sh.inflight ++ [.tcCp tid shape pa zd.toNat (L.rankOf tid)] }
  -- add.cc, addc, sub.cc, subc (§9.7.2): the carry flag in and out; for sub, a borrow
  | .addc sub cin cout t d a b, th, sh =>
    withInt th a fun x => withInt th b fun y =>
    let (x, y) := ((bitsOf t.width x : ℤ), (bitsOf t.width y : ℤ))
    let c : ℤ := if cin ∧ th.carry then 1 else 0
    let r := if sub then x - y - c else x + y + c
    let flag := if sub then decide (r < 0) else decide (2 ^ t.width.bits ≤ r)
    .next { (th.setInt d r).next with carry := if cout then flag else th.carry } sh
  -- lop3 (§9.7.8.6): bit i of the result is bit `4 a_i + 2 b_i + c_i` of the table
  | .lop3 d a b c lut, th, sh =>
    withInt th a fun x => withInt th b fun y => withInt th c fun z =>
    let (x, y, z) := (bitsOf .w32 x, bitsOf .w32 y, bitsOf .w32 z)
    let r := (List.range 32).foldl (fun (acc : ℕ) i =>
      if lut.testBit (4 * (x.testBit i).toNat + 2 * (y.testBit i).toNat + (z.testBit i).toNat) then acc ||| 2 ^ i else acc) 0
    .next (th.setInt d (r : ℕ)).next sh
  -- prmt (§9.7.8.7), the default mode: bytes of `b:a` chosen by the nibbles of `c`; on floats without a
  -- code, whole elements (`lanePrmt`)
  | .prmt d a b c, th, sh =>
    let fb := withInt th c fun z => withSome (lanePrmt (th.eval a) (th.eval b) (bitsOf .w32 z)) "integer operand holds a float without exact bits" fun r =>
      .next (th.set d r).next sh
    withIntOr th a fb fun x => withIntOr th b fb fun y => withInt th c fun z =>
    .next (th.setInt d (prmtBits (bitsOf .w32 x) (bitsOf .w32 y) (bitsOf .w32 z) : ℕ)).next sh
  -- add|sub.s16x2|u16x2 (§9.7.1.1): half by half, wrapping
  | .addx2 sub d a b, th, sh =>
    withInt th a fun x => withInt th b fun y =>
    .next (th.setInt d (addHalves sub (bitsOf .w32 x) (bitsOf .w32 y) : ℕ)).next sh
  -- shf (§9.7.8.8): `b:a` shifted by `c` (mod 32, or at most 32 with .clamp): .l its upper, .r its
  -- lower 32 bits
  | .shf left clamp d a b c, th, sh =>
    withInt th a fun x => withInt th b fun y => withInt th c fun n =>
    let n := if clamp then min (bitsOf .w32 n) 32 else bitsOf .w32 n % 32
    let v : ℕ := bitsOf .w32 y * 2 ^ 32 + bitsOf .w32 x
    .next (th.setInt d ((if left then v * 2 ^ n / 2 ^ 32 else v / 2 ^ n : ℕ) : ℤ)).next sh
  -- bfi (§9.7.1.16): `b` with bits pos … pos + len - 1 (within the width) from `a`; pos, len: 8 bits
  | .bfi t d a b p l, th, sh =>
    withInt th a fun x => withInt th b fun y => withInt th p fun p => withInt th l fun l =>
    let (p, l, x, y) := (bitsOf .w8 p, bitsOf .w8 l, bitsOf t.width x, bitsOf t.width y)
    let r := (List.range t.width.bits).foldl (fun (acc : ℕ) i =>
      if (if p ≤ i ∧ i < p + l then x.testBit (i - p) else y.testBit i) then acc ||| 2 ^ i else acc) 0
    .next (th.setInt d (r : ℕ)).next sh
  -- brev (§9.7.1.18): the bits reversed
  | .brev t d a, th, sh =>
    withInt th a fun x =>
    let (w, x) := (t.width.bits, bitsOf t.width x)
    .next (th.setInt d ((List.range w).foldl (fun (acc : ℕ) i => if x.testBit i then acc ||| 2 ^ (w - 1 - i) else acc) 0 : ℕ)).next sh
  -- clz (§9.7.1.13): the leading zeros
  | .clz t d a, th, sh =>
    withInt th a fun x =>
    let (w, x) := (t.width.bits, bitsOf t.width x)
    .next (th.setInt d ((if x = 0 then w else w - 1 - x.log2 : ℕ) : ℤ)).next sh
  -- bfind (§9.7.1.15): the most significant bit that differs from the sign (signed) or is 1
  -- (unsigned), 0xffffffff if none; with .shiftamt, as a left shift
  | .bfind t sa d a, th, sh =>
    withInt th a fun x =>
    let (w, x) := (t.width.bits, bitsOf t.width x)
    let x := if t.basic = .s ∧ x.testBit (w - 1) then 2 ^ w - 1 - x else x
    .next (th.setInt d ((if x = 0 then 0xffffffff else if sa then w - 1 - x.log2 else x.log2 : ℕ) : ℤ)).next sh
  -- trap (§9.7.19.3): the kernel aborts (an error state)
  | .trap, _, _ => .wrong "trap: the kernel aborts"
  -- nanosleep, membar, prefetches: no effect on the state modelled
  | .noEffect _, th, sh => .next th.next sh
  -- tcgen05.commit: an arrive-on the mbarrier once the thread's earlier tcgen05.mma and cp are performed; with
  -- a mask (`.multicast::cluster`), on the mbarrier at its offset in each CTA whose rank's bit is set
  | .tcCommit pair m mask, th, sh =>
    if pair ∧ !(L.clustered ∧ L.cluster.size % 2 = 0) then .wrong "tcgen05.commit.cta_group::2 outside a cluster of CTA pairs" else
    withAddr th m fun p => withCell L tid true p fun p =>
    let commit (ps : List Nat) : Outcome 𝕜 := .next th.next { sh with inflight := sh.inflight ++ [.tcCommit tid ps] }
    match mask with
    | none => commit [p]
    | some k => withInt th k fun z =>
      commit (((List.range L.cluster.size).filter fun r => (bitsOf .w16 z).testBit r).map fun r => L.cellAt r (p % 2 ^ 24))
  -- mov of a special register: the thread's index, the CTA's index, or the grid size
  | .movSReg dst r, th, sh =>
    if r.width = .w32 then
      withSome (L.sreg tid r) "a special register of the CTA's extent, which the launch does not give" fun v =>
      .next (th.setInt dst v).next sh
    else .wrong "mov.u32 of a 64-bit special register"
  -- the grid's identifier, 64 bits
  | .movSReg64 dst r, th, sh =>
    if r.width = .w64 then
      withSome (L.sreg tid r) "a special register the launch does not give" fun v =>
      .next (th.setInt dst v).next sh
    else .wrong "mov.u64 of a 32-bit special register"
  -- mapa: CTA `rank`'s location of `a` (`Launch.mapa`); in a cluster of one CTA, rank 0's is `a`
  | .mapa dst a rank, th, sh =>
    withInt th rank fun r =>
    if !L.clustered then (if r ≠ 0 then .wrong "mapa: a CTA outside the cluster" else .next (th.set dst (th.eval a)).next sh)
    else withInt th a fun z => withSome (L.mapa tid (bitsOf .w32 z) (bitsOf .w32 r)) "mapa: a CTA outside the cluster" fun v =>
      .next (th.setInt dst v).next sh
  -- cp.async.bulk.shared::cluster.shared::cta: issue a copy of the CTA's shared memory to another
  -- CTA's of the cluster, its mbarrier in the destination's CTA; the size a multiple of 16 and the
  -- addresses aligned to 16 (UB otherwise), no mbarrier object in either
  | .cpAsyncBulkCluster d s n b, th, sh =>
    withAddr th d fun dst => withCell L tid true dst fun dst => withAddr th s fun src => withCell L tid false src fun src =>
    withInt th n fun z => withAddr th b fun bar => withCell L tid true bar fun bar =>
    let size := (z % 2 ^ 32).toNat
    if size % 16 ≠ 0 then .wrong "cp.async.bulk: size not a multiple of 16"
    else if dst % 16 ≠ 0 ∨ src % 16 ≠ 0 then .wrong "cp.async.bulk: misaligned address"
    else if L.cellRank dst = L.rankOf tid then .wrong "cp.async.bulk.shared::cluster.shared::cta: the destination in the issuing CTA"
    else if L.cellRank bar ≠ L.cellRank dst then .wrong "cp.async.bulk: the mbarrier in another CTA than the destination"
    else if (sh.mbar bar).isNone then .wrong "cp.async.bulk: no live mbarrier"
    else if sh.mbarIn dst size ∨ sh.mbarIn src size then .wrong "cp.async.bulk: a copy overlapping an mbarrier object"
    else .next th.next { sh with inflight := sh.inflight ++ [.smemCopy src dst size bar] }
  -- clusterlaunchcontrol.try_cancel (§9.7.15.18): issue the request; the grid performs it
  -- (`GridStep.clc`). Its response to the CTA's 16-aligned `addr` (with `multicast`, to `addr` of each
  -- CTA of the cluster), its completion on the mbarrier at `mbar` of the same CTA; UB once the CTA has
  -- observed a failed request, and on an mbarrier object in the response's 16 bytes
  | .clcTryCancel a b multicast, th, sh =>
    withAddr th a fun dst => withCell L tid false dst fun dst => withAddr th b fun bar => withCell L tid false bar fun bar =>
    let off (c : Nat) : Nat := if L.clustered then c % 2 ^ 24 else c
    let ranks := if multicast && L.clustered then List.range L.cluster.size else [L.rankOf tid]
    let targets := ranks.map fun r => (L.cellAt r (off dst), L.cellAt r (off bar))
    if sh.clcFailed (L.rankOf tid) then .wrong "clusterlaunchcontrol.try_cancel after the CTA observed a failed request"
    else if dst % 16 ≠ 0 then .wrong "clusterlaunchcontrol.try_cancel: the response's address not aligned to 16"
    else if targets.any fun (_, m) => (sh.mbar m).isNone then .wrong "clusterlaunchcontrol.try_cancel: no live mbarrier"
    else if targets.any fun (d, _) => sh.mbarIn d 16 then .wrong "clusterlaunchcontrol.try_cancel: the response over an mbarrier object"
    else .next th.next { sh with inflight := sh.inflight ++ [.clcCancel (L.rankOf tid) targets multicast] }
  -- clusterlaunchcontrol.query_cancel.is_canceled (§9.7.15.19): whether the response canceled a
  -- cluster; a failed one observed by the CTA (`clcFailed`)
  | .clcIsCanceled p h, th, sh =>
    withSome (clcResponseOf (th.eval h)) "query_cancel of a value that is no integer" fun z =>
    match L.clcDecode z with
    | some none => .next (th.set p false).next { sh with clcFailed := upd sh.clcFailed (L.rankOf tid) true }
    | some (some _) => .next (th.set p true).next sh
    | none => .wrong "clusterlaunchcontrol.query_cancel of no response of the launch"
  -- clusterlaunchcontrol.query_cancel.get_first_ctaid::{x,y,z} (§9.7.15.19): a coordinate of the
  -- canceled cluster's first CTA; UB on a failed request's response
  | .clcFirstCtaid dim d h, th, sh =>
    withSome (clcResponseOf (th.eval h)) "query_cancel of a value that is no integer" fun z =>
    match L.clcDecode z with
    | some (some c) => .next (th.set d (.int (match dim with | 0 => c.x | 1 => c.y | _ => c.z))).next sh
    | some none => .wrong "clusterlaunchcontrol.query_cancel.get_first_ctaid of a failed request's response"
    | none => .wrong "clusterlaunchcontrol.query_cancel of no response of the launch"
  -- max of three floats (§9.7.4.12, sm_100): the largest, as two `max`
  | .fmax3 _ t dst a b c, th, sh =>
    let opnd (i : Bool) (x : Operand (.bits t.width)) := FP.elem t i (th.eval x)
    withSome (FP.exactLanes t fun i => do FP.bin .max (← FP.bin .max (← opnd i a) (← opnd i b)) (← opnd i c))
      badFloat fun r => .next (th.set dst r).next sh
  -- setp: compare two integers into a predicate; `.s` reads them signed (floats use `fsetp`)
  | .setp c t dst a b, th, sh =>
    if t.basic = .f then .wrong "float setp is fsetp"
    else
      -- a float without a code compared with 0, `-inf`'s code or a constant of no mantissa bits: on the
      -- number (`floatCodeCmp`)
      let fb := withSome (floatCodeCmp c t (th.eval a) (th.eval b)) "integer operand holds a float without exact bits" fun r => .next (th.set dst r).next sh
      withIntOr th a fb fun x => withIntOr th b fb fun y =>
      let (x, y) := if t.basic = .s then (toSigned t.width x, toSigned t.width y) else (x, y)
      .next (th.set dst (c.eval x y)).next sh
  -- setp on floats: exact compare, ordered or unordered on a NaN (`FP.setp`; `.ftz` the error
  -- analysis's); `q = !p`, or for a packed type `p`/`q` take the low/high halves
  | .fsetp c u _ t p q a b, th, sh =>
    let cmp (i : Bool) : Option Bool := FP.setp c u t i (th.eval a) (th.eval b)
    withSome (cmp false) badFloat fun lo =>
    if t.packed then withSome (cmp true) badFloat fun hi => .next ((th.set p lo).setOpt q hi).next sh
    else .next ((th.set p lo).setOpt q !lo).next sh
  -- integer add/sub/mul.lo/mul.hi/div/rem/min/max/and/or/xor: read signed for `.s`; the result
  -- wraps. An `or` with a float operand goes half by half when it can (`orHalves`); `and`, `or`, `xor`
  -- of floats without a code, lane by lane (`laneBin`)
  | .ibin op t dst a b, th, sh =>
    let halves : Option (Val 𝕜) := match th.eval a, th.eval b with
      | .int _, .int _ => none
      | u, v => if op = .or then orHalves t.width u v else none
    match halves with
    | some r => .next (th.set dst r).next sh
    | none =>
      let fb := withSome (laneBin op t.width (th.eval a) (th.eval b)) "integer operand holds a float without exact bits" fun r => .next (th.set dst r).next sh
      withIntOr th a fb fun x => withIntOr th b fb fun y =>
      withSome (op.eval t (t.read x) (t.read y)) "integer division by zero or overflow" fun r =>
      .next (th.setInt dst r).next sh
  -- integer neg/abs/not: wraps (`abs` of the minimum is the minimum)
  | .iun op t dst a, th, sh =>
    withInt th a fun x =>
    .next (th.setInt dst (match op with | .neg => -x | .abs => |t.read x| | .not => -x - 1)).next sh
  -- shl: amounts past the width clamp, giving 0; by half the width, a float in the low half moves
  -- up as it is; floats without a code by whole lanes (`laneShift`)
  | .shl t dst a n, th, sh =>
    withInt th n fun k =>
    let fb := withSome (laneShift true t.width (th.eval a) k.toNat) "integer operand holds a float without exact bits" fun r => .next (th.set dst r).next sh
    let byBits := withIntOr th a fb fun x => .next (th.setInt dst (x * 2 ^ (min k.toNat t.width.bits))).next sh
    match th.eval a, t.width.half? with
    | .pair lo@(.num ..) _, some h => if k = h.bits then .next (th.set dst (.pair (.int 0) lo)).next sh else byBits
    | _, _ => byBits
  -- shr: arithmetic for `.s` (fills with the sign), logical otherwise; amounts past the width clamp;
  -- floats without a code by whole lanes, logically (`laneShift`), or past their mantissa on the number
  -- (`floatShr`)
  | .shr t dst a n, th, sh =>
    let fb := withInt th n fun k =>
      withSome ((if t.basic = .s then none else laneShift false t.width (th.eval a) k.toNat) <|>
          floatShr (t.basic = .s) t.width (th.eval a) k.toNat) "integer operand holds a float without exact bits" fun r =>
        .next (th.set dst r).next sh
    withIntOr th a fb fun x => withInt th n fun k =>
    .next (th.setInt dst (t.read x / 2 ^ (min k.toNat t.width.bits))).next sh
  -- bfe: extract a bit field (of a float without a code, above its mantissa: on the number)
  | .bfe t dst a p l, th, sh =>
    let fb := withInt th p fun i => withInt th l fun j =>
      withSome (floatBfe t (th.eval a) (i.toNat % 256) (j.toNat % 256)) "integer operand holds a float without exact bits"
        fun r => .next (th.set dst r).next sh
    withIntOr th a fb fun x => withInt th p fun i => withInt th l fun j =>
    .next (th.setInt dst (bfe t (bitsOf t.width x) (i.toNat % 256) (j.toNat % 256))).next sh
  -- popc: count the one bits
  | .popc t dst a, th, sh =>
    withInt th a fun x =>
    .next (th.setInt dst ((List.range t.width.bits).countP (bitsOf t.width x).testBit)).next sh
  -- mul.wide: the whole product of operands read by type, in a register twice as wide
  | .mulWide t dst a b, th, sh =>
    if t.width = .w64 then .wrong "no 128-bit mul.wide"
    else withInt th a fun x => withInt th b fun y => .next (th.setInt dst (t.read x * t.read y)).next sh
  -- mad.lo: a * b + c, wrapping
  | .madLo _ dst a b c, th, sh =>
    withInt th a fun x => withInt th b fun y => withInt th c fun z => .next (th.setInt dst (x * y + z)).next sh
  -- mad.wide: the whole product plus a wide c, wrapping at twice the width
  | .madWide t dst a b c, th, sh =>
    if t.width = .w64 then .wrong "no 128-bit mad.wide"
    else withInt th a fun x => withInt th b fun y => withInt th c fun z =>
      .next (th.setInt dst (t.read x * t.read y + z)).next sh
  -- mov: copy any value
  | .mov _ dst src, th, sh => .next (th.set dst (th.eval src)).next sh
  -- selp: one of two values, by a predicate
  | .selp _ dst a b c, th, sh => .next (th.set dst (if th.eval c then th.eval a else th.eval b)).next sh
  -- and/or/xor/not on predicates
  | .pbin op dst a b, th, sh =>
    let (x, y) := (th.eval a, th.eval b)
    .next (th.set dst (match op with | .and => x && y | .or => x || y | .xor => x != y)).next sh
  | .pnot dst a, th, sh => .next (th.set dst !(th.eval a)).next sh
  -- float add/sub/mul/div/min/max: exact, per half if packed (the rounding mode and `.ftz` the error
  -- analysis's); `.sat` clamps to [0, 1]
  | .fbin op m t dst a b, th, sh =>
    let opnd (i : Bool) (x : Operand (.bits t.width)) := FP.elem t i (th.eval x)
    withSome (FP.exactLanes t fun i => do
      let r ← FP.bin op (← opnd i a) (← opnd i b)
      pure (if m.sat then FP.sat r else r)) badFloat fun r => .next (th.set dst r).next sh
  -- float fma: exact a * b + c, per half if packed
  | .ffma m t dst a b c, th, sh =>
    let opnd (i : Bool) (x : Operand (.bits t.width)) := FP.elem t i (th.eval x)
    withSome (FP.exactLanes t fun i => do
      let r ← FP.fma (← opnd i a) (← opnd i b) (← opnd i c)
      pure (if m.sat then FP.sat r else r)) badFloat fun r => .next (th.set dst r).next sh
  -- mixed precision fma: exact a * b + c, `a` and `b` read in their format
  | .ffmaMix m t s dst a b c, th, sh =>
    withSome (do
      let r ← FP.fma (← FP.elem s false (th.eval a)) (← FP.elem s false (th.eval b)) (← FP.elem t false (th.eval c))
      pure (Val.num t.fmt (if m.sat then FP.sat r else r))) badFloat fun r => .next (th.set dst r).next sh
  -- float neg/abs/ex2/lg2/rcp/sqrt/rsqrt/tanh: exact, per half if packed
  | .fun1 op _ t dst a, th, sh =>
    withSome (FP.exactLanes t fun i => do FP.un op (← FP.elem t i (th.eval a))) badFloat fun r =>
    .next (th.set dst r).next sh
  -- cvt: the source's low bits if its register is wider; integers are re-read (sign-extended if
  -- signed) at the new width; float to integer rounds by `irnd` (required) and clamps; to a float,
  -- the value exact in the destination's format, `irnd` rounding it to a whole number and `sat`
  -- clamping it to [0, 1]; a wider destination register is filled as by `ld`
  | .cvt irnd m dt st dw sw dst a, th, sh =>
    let put (v : Val 𝕜) : Outcome 𝕜 :=
      withSome (dt.ity.widen dw v) "cvt of a non-integer into a wider register" fun v => .next (th.set dst v).next sh
    let putInt (z : ℤ) : Outcome 𝕜 := put (.int (z % 2 ^ dt.width.bits))
    let fl (t : FTy) (x : ExtReal 𝕜) : Outcome 𝕜 := put (.num t.fmt (if m.sat then FP.sat x else x))
    withSome (Val.chop sw st.width (th.eval a)) noLowBits fun v =>
    let withBits (k : ℤ → Outcome 𝕜) : Outcome 𝕜 :=
      withSome (v.bits? st.width) "integer operand holds a float without exact bits" k
    match dt, st with
    | .int _ dw', .int s w =>
      if m.sat then .wrong "cvt.sat between integers is not modelled"
      else
        let byBits := withBits fun z => putInt (if s then toSigned w z else z)
        match v with
        -- zero-extension to twice the width keeps a float as it is, in the low half
        | .num f _ => if s = false ∧ f.regWidth? = some w ∧ w.double? = some dw' then put (.pair v (.int 0)) else byBits
        -- truncation to half the width keeps a pair's low half
        | .pair lo _ => if dw'.double? = some w then put lo else byBits
        | _ => byBits
    | .flt t, .int s w =>
      if t.packed then .wrong "cvt to a packed type"
      else withBits fun z => fl t (((if s then toSigned w z else z : ℤ) : 𝕜) : ExtReal 𝕜)
    | .int s w, .flt t =>
      withSome irnd "float-to-integer cvt needs .rzi/.rni/.rmi/.rpi" fun r =>
      withSome (FP.scalar t v) badFloat fun x => putInt (FP.toInt r s w x)
    | .flt t, .flt u =>
      if t.packed then .wrong "cvt to a packed type"
      else withSome (FP.scalar u v) badFloat fun x =>
        fl t (match irnd with | some r => FP.roundF r x | none => x)
  -- cvt.rn.{f16,bf16}x2.f32: two f32 values, exact in `t`, packed, `a` in the high half
  | .cvtPack t dst a b, th, sh =>
    if !t.packed then .wrong "cvt.x2 to a scalar type"
    else withSome (FP.ofVal .fp32 (th.eval a)) badFloat fun x =>
      withSome (FP.ofVal .fp32 (th.eval b)) badFloat fun y =>
      withSome (FP.exactLanes t fun hi => some (if hi then x else y)) badFloat fun v => .next (th.set dst v).next sh
  -- cvt.rn.satfinite.e4m3x2|e5m2x2.f32: two f32 values to fp8, exact, saturating at its largest finite
  -- value (`FP.clampFinite`), `a` in the high byte
  | .cvtToF8x2 f dst a b, th, sh =>
    withSome (FP.ofVal .fp32 (th.eval a)) badFloat fun x =>
    withSome (FP.ofVal .fp32 (th.eval b)) badFloat fun y =>
    .next (th.set dst (.pair (.num f.fmt (FP.clampFinite f.fmt y)) (.num f.fmt (FP.clampFinite f.fmt x)))).next sh
  -- cvt.rn.f16x2.e4m3x2|e5m2x2: two fp8 codes (low byte first) to two f16, exactly
  | .cvtFromF8x2 f dst a, th, sh =>
    withSome (FP.exactLanes .f16x2 fun hi => ((th.eval a).half .w8 hi).bind (FP.ofVal f.fmt)) badFloat fun v =>
    .next (th.set dst v).next sh
  -- mov pack: two halves into one register, `lo` in the low half
  | .pack _ dst lo hi, th, sh => .next (th.set dst (.pair (th.eval lo) (th.eval hi))).next sh
  -- mov unpack: the halves of a `pair`, or the low and high bits of an integer
  | .unpack p lo hi src, th, sh =>
    withSome ((th.eval src).half p.part false) "unpack of a single float value" fun l =>
    withSome ((th.eval src).half p.part true) "unpack of a single float value" fun h =>
    .next ((th.setOpt lo l).setOpt hi h).next sh
  -- bra: jump to the target index
  | .bra tgt, th, sh => .next { th with pc := tgt } sh
  -- ret: the thread exits
  | .ret, th, sh => .next { th with status := .exited } sh

/-- An async agent completes a `clusterlaunchcontrol.try_cancel` with response `z` (§9.7.15.18): at
each target's cell the response's 16 bytes (two 64-bit words, the low first), then complete-tx(16) on
the target's mbarrier. -/
def performClc (z : Nat) (targets : List (Addr × Addr)) (sh : CTAShared 𝕜) : Except String (CTAShared 𝕜) :=
  targets.foldlM (m := Except String) (init := sh) fun sh (dst, bar) =>
    match sh.mbar bar with
    | none => .error "complete_tx on a missing mbarrier"
    | some m =>
      let m' := m.completeTx 16
      if MBar.countMax < m'.tx.natAbs then .error "complete_tx: tx-count out of range"
      else .ok { sh with
        shared := (sh.shared.store dst .w64 (.int (z % 2 ^ 64 : Nat))).store (dst + 8) .w64 (.int (z / 2 ^ 64 % 2 ^ 64 : Nat))
        mbar := upd sh.mbar bar (some m') }

/-- An async agent performs an in-flight operation (§9.7.10.28, §9.7.15.16.6.2), given each thread's
registers by index: the register files it writes, and the new CTA-shared state. -/
def performAsync : AsyncOp → (Nat → Option (RegFile 𝕜)) → CTAShared 𝕜 →
    Except String (List (Nat × RegFile 𝕜) × CTAShared 𝕜)
  -- TMA bulk copy: copy the cells, then complete-tx(size) on the mbarrier
  | .bulkCopy src dst size bar, _, sh =>
    match sh.mbar bar with
    | none => .error "complete_tx on a missing mbarrier"
    | some m =>
      let m' := m.completeTx size
      if MBar.countMax < m'.tx.natAbs then .error "complete_tx: tx-count out of range"
      else .ok ([], { sh with shared := sh.shared.copy dst sh.global src size
                              mbar := upd sh.mbar bar (some m') })
  -- TMA tensor load: the box (zeros outside the tensor), then complete-tx of the whole box's bytes
  | .tensorLoad m xs dst bar gather4, _, sh =>
    match sh.mbar bar with
    | none => .error "complete_tx on a missing mbarrier"
    | some mb =>
      let bytes := if gather4 then m.gather4Bytes else m.boxBytes
      let mb' := mb.completeTx bytes
      if MBar.countMax < mb'.tx.natAbs then .error "complete_tx: tx-count out of range"
      else .ok ([], { sh with shared := if gather4 then m.loadGather4 xs dst sh.global sh.shared else m.load xs dst sh.global sh.shared
                              mbar := upd sh.mbar bar (some mb') })
  -- TMA tensor store: the box's elements inside the tensor (with `add`, each added to the global one)
  | .tensorStore m xs src add _ _, _, sh =>
    .ok ([], { sh with global := if add then m.reduceAdd xs src sh.shared sh.global else m.store xs src sh.shared sh.global })
  -- cp.reduce.async.bulk: each element of the global array its reduction with the shared one's
  | .bulkReduce op t dst src size _ _, _, sh =>
    let n := t.width.bytes
    match (List.range (size / n)).foldlM (init := sh.global) fun g i => do
        pure (g.store (dst + i * n) t.width
          (← atomNew op t.atomTy (← g.load (dst + i * n) t.width) (← sh.shared.load (src + i * n) t.width) none)) with
    | some g => .ok ([], { sh with global := g })
    | none => .error "cp.reduce.async.bulk: an element unwritten or not of its type"
  -- cp.async.bulk (shared::cta to global): the bytes at shared `src` copied to global `dst`
  | .bulkStore dst src size _ _, _, sh => .ok ([], { sh with global := sh.global.copy dst sh.shared src size })
  -- cp.async: the first `srcSize` bytes from global, zeros after
  | .asyncCopy src dst size n _ _, _, sh =>
    .ok ([], { sh with shared := (sh.shared.copy dst sh.global src n).zero (dst + n) (size - n) })
  -- tcgen05: the product into tensor memory; the commit's arrival; a warp's load and store
  | .tcMma _ k d a aTmem b idesc en dis pair r scales ws, _, sh =>
    (if ws then Tc.performMmaWs k d a aTmem b idesc en r sh else Tc.performMma k d a aTmem b idesc en dis pair r sh scales).map ([], ·)
  | .tcCp _ shape t d r, _, sh => (Tc.performCp shape t d r sh).map ([], ·)
  -- a copy between CTAs' shared memory, then complete-tx(size) on the mbarrier
  -- performed by the grid, which knows the clusters not started (`GridStep.clc`); never ready here
  | .clcCancel .., _, _ => .error "clusterlaunchcontrol.try_cancel performed by a CTA"
  | .smemCopy src dst size bar, _, sh =>
    match sh.mbar bar with
    | none => .error "complete_tx on a missing mbarrier"
    | some m =>
      let m' := m.completeTx size
      if MBar.countMax < m'.tx.natAbs then .error "complete_tx: tx-count out of range"
      else .ok ([], { sh with shared := sh.shared.copy dst sh.shared src size
                              mbar := upd sh.mbar bar (some m') })
  | .cpAsyncArrive _ p, _, sh =>
    match sh.mbar p with
    | none => .error "cp.async.mbarrier.arrive on an uninitialized mbarrier"
    | some m => if m.pending < 1 then .error "cp.async.mbarrier.arrive: too many arrivals"
      else .ok ([], { sh with mbar := upd sh.mbar p (some m.arrive) })
  | .tcCommit _ ps, _, sh =>
    (ps.foldlM (m := Except String) (init := sh) fun (sh : CTAShared 𝕜) p => match sh.mbar p with
      | none => .error "tcgen05.commit on an uninitialized mbarrier"
      | some m => if m.pending < 1 then .error "tcgen05.commit: too many arrivals"
        else .ok { sh with mbar := upd sh.mbar p (some m.arrive) }).map ([], ·)
  | .tcLd w shape a split ds r, regs, sh => (Tc.performLd w shape a split ds r regs sh).map (·, sh)
  | .tcSt w shape a split ss r, regs, sh => (Tc.performSt w shape a split ss r regs sh).map ([], ·)
  -- wgmma: the warpgroup's accumulators get the product (its quarters agree: checked at issue)
  | .wgmma wg _ spec parts, regs, sh =>
    match parts.head? with
    | some p => (performWgmma spec p wg regs sh.shared).map (·, sh)
    | none => .error "wgmma: no warp issued it"

/-- `exec` as an access of the instruction's registers: UB on an accumulator or a register of A of a
wgmma that no `wgmma.wait_group` covered, noted for the next wgmma (§9.7.17.7); UB on writing a register of a
tcgen05.ld or st before its `tcgen05.wait`, and a read of a tcgen05.ld's register waits for it
(§9.7.18.6.4.5). -/
def execAccess (L : Launch 𝕜) (tid : Nat) (i : Instr) (th : Thread 𝕜) (sh : CTAShared 𝕜) : Outcome 𝕜 :=
  if th.wg.clash i then .wrong "access to an accumulator or a register of A of a wgmma that no wgmma.wait_group covered"
  else if th.tc.hazard i then .wrong "a register written before the tcgen05.wait that covers its tcgen05.ld or st"
  else if th.tc.awaits tid i sh.inflight then .block
  else match exec L tid i th sh with
    | .next th' sh' => .next { th' with wg := th'.wg.note i } sh'
    | o => o

/-- Check the guard, then `execAccess`; a false guard only advances `pc`. -/
def execG (L : Launch 𝕜) (tid : Nat) (g : GInstr) (th : Thread 𝕜) (sh : CTAShared 𝕜) : Outcome 𝕜 :=
  match g.guard with
  | none => execAccess L tid g.instr th sh
  | some c => if c.holds th.regs then execAccess L tid g.instr th sh else .next th.next sh

end PtxSem.Semantics
