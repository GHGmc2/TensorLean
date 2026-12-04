import Spec.Lowering.LoweredSpec
import Spec.TensorOps.Pointwise

/-!
# Lowered specs as arithmetic

What a proof about a lowered spec rewrites it by (`lowered_simp`), so that it sees arithmetic on
the launch's parameters, memory's cells and the spec's tensors:

* each index of a view one bound variable per dimension (`∀ i : [n, d].Index` is `∀ (a : Fin n)
  (b : Fin d)`), the views' casts to their shape and their element accesses gone;
* the binding's lookups and `⟪e⟫` computed, a read of memory the load it decodes (`SrcType.decode`);
* the source's value of a spec's entry its constructor (`⌞x⌟ = some (.real x)` for a real);
* a tolerance that compares element by element, a property of each element (`ElemHolds`);
* the spec's tensors at an element: the library's pointwise operations unfolded (a tensor and a
  scalar, functions of each entry), down to their entries' arithmetic.

A kernel's terms give a view's element by integer indices: `Index.toInts`, and `InShape` for
integers that index a shape.
-/

namespace Spec

/-! ## Indices -/

theorem Shape.forall_index_scalar {P : Shape.scalar.Index → Prop} : (∀ i, P i) ↔ P () :=
  ⟨fun h => h (), fun h _ => h⟩

theorem Shape.forall_index_dim {size : ℕ} {rest : Fin size → Shape} {P : (Shape.dim size rest).Index → Prop} :
    (∀ i, P i) ↔ ∀ (a : Fin size) (j : (rest a).Index), P ⟨a, j⟩ :=
  ⟨fun h a j => h ⟨a, j⟩, fun h ⟨a, j⟩ => h a j⟩

theorem Shape.exists_index_scalar {P : Shape.scalar.Index → Prop} : (∃ i, P i) ↔ P () :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem Shape.exists_index_dim {size : ℕ} {rest : Fin size → Shape} {P : (Shape.dim size rest).Index → Prop} :
    (∃ i, P i) ↔ ∃ (a : Fin size) (j : (rest a).Index), P ⟨a, j⟩ :=
  ⟨fun ⟨⟨a, j⟩, h⟩ => ⟨a, j, h⟩, fun ⟨a, j, h⟩ => ⟨⟨a, j⟩, h⟩⟩

/-- The shape of a tensor's type, by its instance: of an element, and of a dimension. -/
theorem HasShape.shape_scalar {α : Type} : HasShape.shape (τ := α) (α := α) (exprs := Layout.Expr) = .scalar := rfl

theorem HasShape.shape_dim {size : ℕ} {τ : Fin size → Type} {α : Type} {exprs : Fin size → Type}
    [shapeOf : ∀ i, HasShape (τ i) α (exprs i)] :
    HasShape.shape (τ := (i : Fin size) → τ i) = .dim size fun i => (shapeOf i).shape := rfl

theorem Shape.getElem_eq_at {α : Type} {shape : Shape} (x : shape.Tensor α) (i : shape.Index) :
    x[i] = shape.at x i := rfl

/-- The indices of `i`, outermost first, as integers. -/
def Shape.Index.toInts : {shape : Shape} → shape.Index → List ℤ
  | .scalar, _ => []
  | .dim _ _, ⟨a, j⟩ => ((a : ℕ) : ℤ) :: Shape.Index.toInts j

@[simp] theorem Shape.Index.toInts_scalar (i : Shape.scalar.Index) : i.toInts = [] := rfl

@[simp] theorem Shape.Index.toInts_dim {size : ℕ} {rest : Fin size → Shape} (a : Fin size) (j : (rest a).Index) :
    Shape.Index.toInts (shape := .dim size rest) ⟨a, j⟩ = ((a : ℕ) : ℤ) :: j.toInts := rfl

/-- Integers `idx` index `shape`: one for each dimension, each within its size. -/
def Shape.InShape : Shape → List ℤ → Prop
  | .scalar, [] => True
  | .dim size rest, a :: idx => ∃ h : 0 ≤ a ∧ a < size, (rest ⟨a.toNat, by omega⟩).InShape idx
  | _, _ => False

theorem Shape.inShape_scalar_nil : Shape.scalar.InShape [] ↔ True := Iff.rfl
theorem Shape.inShape_scalar_cons {a : ℤ} {idx : List ℤ} : Shape.scalar.InShape (a :: idx) ↔ False := Iff.rfl
theorem Shape.inShape_dim_nil {size : ℕ} {rest : Fin size → Shape} : (Shape.dim size rest).InShape [] ↔ False := Iff.rfl
theorem Shape.inShape_dim_cons {size : ℕ} {rest : Fin size → Shape} {a : ℤ} {idx : List ℤ} :
    (Shape.dim size rest).InShape (a :: idx) ↔ ∃ h : 0 ≤ a ∧ a < size, (rest ⟨a.toNat, by omega⟩).InShape idx := Iff.rfl

theorem Shape.inShape_toInts : {shape : Shape} → (i : shape.Index) → shape.InShape i.toInts
  | .scalar, _ => trivial
  | .dim _ rest, ⟨a, j⟩ => ⟨⟨by omega, by simp⟩, by simpa using Shape.inShape_toInts (shape := rest a) j⟩

theorem Shape.InShape.exists_toInts : {shape : Shape} → {idx : List ℤ} → shape.InShape idx →
    ∃ i : shape.Index, i.toInts = idx
  | .scalar, [], _ => ⟨(), rfl⟩
  | .dim _ _, a :: _, ⟨h, hin⟩ =>
    let ⟨j, hj⟩ := Shape.InShape.exists_toInts hin
    ⟨⟨⟨a.toNat, by omega⟩, j⟩, by simp [hj]; omega⟩

theorem Shape.Index.toInts_injective : {shape : Shape} → {i j : shape.Index} → i.toInts = j.toInts → i = j
  | .scalar, (), (), _ => rfl
  | .dim _ _, ⟨a, i⟩, ⟨b, j⟩, h => by
    simp only [toInts_dim, List.cons.injEq, Nat.cast_inj] at h
    obtain ⟨hab, h⟩ := h
    have hab : a = b := Fin.ext hab
    subst hab
    rw [Shape.Index.toInts_injective h]

/-- Each view of a layout, by its place: of a list written out, each element at its place. -/
theorem _root_.List.forall_getElem?_eq_some_cons.{u} {α : Type u} {a : α} {l : List α} {P : ℕ → α → Prop} :
    (∀ k b, (a :: l)[k]? = some b → P k b) ↔ P 0 a ∧ ∀ k b, l[k]? = some b → P (k + 1) b := by
  constructor
  · intro h
    exact ⟨h 0 a rfl, fun k b hb => h (k + 1) b (by simpa using hb)⟩
  · rintro ⟨h0, h⟩ (_ | k) b hb
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      exact hb ▸ h0
    · exact h k b (by simpa using hb)

theorem _root_.List.forall_getElem?_eq_some_nil.{u} {α : Type u} {P : ℕ → α → Prop} :
    (∀ k b, ([] : List α)[k]? = some b → P k b) ↔ True := by
  simp

/-! A layout expression's operators as its constructors: `eval`'s cases match the constructors, which
a term built with the operators (`a - b`, `a / b`, `a[i]`, a literal) shows only once unfolded. -/

namespace Layout.Expr

theorem add_eq (a b : Expr) : a + b = .add a b := rfl
theorem sub_eq (a b : Expr) : a - b = .sub a b := rfl
theorem mul_eq (a b : Expr) : a * b = .mul a b := rfl
theorem div_eq (a b : Expr) : a / b = .div a b := rfl
theorem mod_eq (a b : Expr) : a % b = .mod a b := rfl
theorem pow_eq (a b : Expr) : a ^ b = .pow a b := rfl
theorem natCast_eq (k : ℕ) : (k : Expr) = .lit k := rfl
theorem ofNat_eq (n : ℕ) : (OfNat.ofNat n : Expr) = .lit n := rfl
theorem getElem_eq (a i : Expr) : a[i] = .get a i := rfl
theorem getElem_nat_eq (a : Expr) (i : ℕ) : a[i] = .get a i := rfl

end Layout.Expr

end Spec

namespace Spec.Lowering
open PtxSem.Semantics Frontend

variable {𝕜 : Type}

/-! ## Entries' values -/

theorem srcValue_real (x : 𝕜) : srcValue (𝕜 := 𝕜) x = some (.real ((x : 𝕜) : ExtReal 𝕜)) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_extendedReal (x : WithBot 𝕜) :
    srcValue (𝕜 := 𝕜) x = some (.real (WithBot.map (fun y : 𝕜 => (y : WithTop 𝕜)) x)) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_upperExtendedReal (x : WithTop 𝕜) : srcValue (𝕜 := 𝕜) x = some (.real (WithBot.some x)) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_int (k : ℤ) : srcValue (𝕜 := 𝕜) k = some (.int k) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_nat (k : ℕ) : srcValue (𝕜 := 𝕜) k = some (.int k) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_fin {size : ℕ} (k : Fin size) : srcValue (𝕜 := 𝕜) k = some (.int ((k : ℕ) : ℤ)) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_bool (b : Bool) : srcValue (𝕜 := 𝕜) b = some (.int (if b then 1 else 0)) := by
  cases b <;> exact (dite_eq_left_of_eq_true (eq_self _)).trans rfl

/-- An entry of a type no optional tensor's (`absent`): never absent. -/
theorem absent_real (x : 𝕜) : absent (𝕜 := 𝕜) x = false := rfl
theorem absent_extendedReal (x : WithBot 𝕜) : absent (𝕜 := 𝕜) x = false := rfl
theorem absent_upperExtendedReal (x : WithTop 𝕜) : absent (𝕜 := 𝕜) x = false := rfl
theorem absent_int (k : ℤ) : absent (𝕜 := 𝕜) k = false := rfl
theorem absent_nat (k : ℕ) : absent (𝕜 := 𝕜) k = false := rfl
theorem absent_fin {size : ℕ} (k : Fin size) : absent (𝕜 := 𝕜) k = false := rfl
theorem absent_bool (b : Bool) : absent (𝕜 := 𝕜) b = false := rfl

/-! ## Reads -/

/-- The widths of the formats kernels keep in memory. -/
theorem regWidth_bf16 : Numerics.FloatFormat.bf16.regWidth? = some .w16 := rfl
theorem regWidth_fp16 : Numerics.FloatFormat.fp16.regWidth? = some .w16 := rfl
theorem regWidth_fp32 : Numerics.FloatFormat.fp32.regWidth? = some .w32 := rfl
theorem regWidth_e4m3fn : Numerics.FloatFormat.e4m3fn.regWidth? = some .w8 := rfl
theorem regWidth_e5m2 : Numerics.FloatFormat.e5m2.regWidth? = some .w8 := rfl

/-- A tensor of no dimensions is its element (an element's type as a view records it). -/
theorem tensor_nil (α : Type) : Tensor α [] = α := rfl

/-- A size the layout equates to a literal, the size first: what it rewrites is the size. -/
theorem int_ofNat_eq_natCast (k n : ℕ) : ((no_index (OfNat.ofNat k) : ℤ) = (n : ℤ)) ↔ n = OfNat.ofNat k := by
  constructor <;> intro h <;> omega

/-- A condition as the source's integer: 1 where it holds. -/
theorem ite_one_zero_eq_one {p : Prop} [Decidable p] : ((if p then 1 else 0 : ℤ) = 1) ↔ p := by
  by_cases hp : p <;> simp [hp]

/-- A condition as the source's integer: 0 where it fails. -/
theorem ite_one_zero_eq_zero {p : Prop} [Decidable p] : ((if p then 1 else 0 : ℤ) = 0) ↔ ¬p := by
  by_cases hp : p <;> simp [hp]

/-- A value under a condition (`&&` gives `0` where its left fails): the branch the condition takes. -/
theorem ite_some_eq_some {α : Type} {p : Prop} [Decidable p] {a x : α} {b : Option α} :
    ((if p then some a else b) = some x) ↔ (p ∧ a = x) ∨ (¬p ∧ b = some x) := by
  by_cases hp : p <;> simp [hp]

/-- A value under a condition, then a computation on it: the computation in each branch (a source
condition's value, read as an integer). -/
theorem ite_bind {α β : Type} {p : Prop} [Decidable p] (a b : Option α) (f : α → Option β) :
    (if p then a else b).bind f = if p then a.bind f else b.bind f := by
  split <;> rfl

/-- `%` truncates (C's): a remainder of 0 is divisibility. -/
theorem tmod_eq_zero_iff_dvd {a b : ℤ} : a.tmod b = 0 ↔ b ∣ a := Int.dvd_iff_tmod_eq_zero.symm

theorem read_eq {μ : Type} [MemRead μ 𝕜] (memory : μ) (address : ℤ) (type : SrcType) :
    read memory address type =
      if address < 0 then none else (type.ptxWidth.bind (MemRead.load memory address.toNat)).bind type.decode := rfl

/-- An integer's bits read as signed, of a width, as `SrcType.decode` reads them (named, so that a
proof relates it to the kernel's reading once). -/
def signedBits (width : Width) (bits : ℤ) : ℤ :=
  if bits < 2 ^ (width.bits - 1) then bits else bits - 2 ^ width.bits

/-- A read of an integer, a pointer or a flag: the integer its cell holds, as its type reads it. -/
theorem load_bind_decode_int {μ : Type} [MemRead μ 𝕜] (memory : μ) (address : ℕ) (w width : Width) (signed : Bool) :
    (MemRead.load memory address w).bind (SrcType.int width signed).decode =
      (MemRead.intAt? memory address w).map fun bits => .int (if signed then signedBits width bits else bits) := by
  unfold MemRead.intAt?
  cases MemRead.load memory address w with
  | none => rfl
  | some v => cases v <;> cases signed <;> rfl

theorem load_bind_decode_pointer {μ : Type} [MemRead μ 𝕜] (memory : μ) (address : ℕ) (w : Width) (target : SrcType) :
    (MemRead.load memory address w).bind (SrcType.pointer target).decode =
      (MemRead.intAt? memory address w).map (.pointer · target) := by
  unfold MemRead.intAt?
  cases MemRead.load memory address w with
  | none => rfl
  | some v => cases v <;> rfl

theorem load_bind_decode_bool {μ : Type} [MemRead μ 𝕜] (memory : μ) (address : ℕ) (w : Width) :
    (MemRead.load memory address w).bind SrcType.bool.decode = (MemRead.intAt? memory address w).map .int := by
  unfold MemRead.intAt?
  cases MemRead.load memory address w with
  | none => rfl
  | some v => cases v <;> rfl

/-- A read of a real: a cell of its format holds it. -/
theorem read_eq_real {μ : Type} [MemRead μ 𝕜] {memory : μ} {address : ℤ} {format : Numerics.FloatFormat}
    {w : Width} (hw : format.regWidth? = some w) {x : ExtReal 𝕜} :
    read memory address (.float format) = some (.real x) ↔
      0 ≤ address ∧ MemRead.load memory address.toNat w = some (.num format x) := by
  rw [read_eq, SrcType.ptxWidth, hw]
  by_cases ha : address < 0
  · simp [ha]
  · simp only [ha, ↓reduceIte, Option.bind_some, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨v, hv, hd⟩
      refine ⟨by omega, ?_⟩
      cases v <;> simp_all [SrcType.decode]
    · rintro ⟨_, hv⟩
      exact ⟨_, hv, by simp [SrcType.decode]⟩

/-- A read of a memory where a cell of the read's width starts at its place: the cell's value,
decoded as the read's type. -/
theorem read_of_cell {M : CellFnMem 𝕜} {p : ℤ} {target : SrcType} {w : Width} {v : Val 𝕜}
    (hp : 0 ≤ p) (hw : target.ptxWidth = some w) (hc : M.cell p.toNat = some ⟨w, v⟩) :
    read M p target = target.decode v := by
  have hload : MemRead.load M p.toNat w = some v := by
    simp [MemRead.load, MemRead.cellAt?, hc]
  simp [read_eq, hw, hload, not_lt.mpr hp]

/-! ## The same value -/

/-- A stored value is the same as a known one: that value, or the integer or real of its number. -/
theorem SrcValue.same_real [IntCast 𝕜] (stored : Option (SrcValue 𝕜)) (x : ExtReal 𝕜) :
    SrcValue.Same stored (some (.real x)) ↔ stored = some (.real x) ∨ ∃ k : ℤ, stored = some (.int k) ∧ x = ((k : 𝕜) : ExtReal 𝕜) := by
  rcases stored with _ | (k | r | _ | _) <;> simp [SrcValue.Same, eq_comm]

theorem SrcValue.same_int [IntCast 𝕜] (stored : Option (SrcValue 𝕜)) (k : ℤ) :
    SrcValue.Same stored (some (.int k)) ↔ stored = some (.int k) ∨ ∃ r : ExtReal 𝕜, stored = some (.real r) ∧ r = ((k : 𝕜) : ExtReal 𝕜) := by
  rcases stored with _ | (k | r | _ | _) <;> simp [SrcValue.Same]

theorem SrcValue.same_pointer [IntCast 𝕜] (stored : Option (SrcValue 𝕜)) (p : ℤ) (target : SrcType) :
    SrcValue.Same stored (some (.pointer p target)) ↔ stored = some (.pointer p target) := by
  rcases stored with _ | (k | r | _ | _) <;> simp [SrcValue.Same]

theorem SrcValue.same_none [IntCast 𝕜] (stored : Option (SrcValue 𝕜)) :
    SrcValue.Same stored none ↔ stored = none := by
  rcases stored with _ | (k | r | _ | _) <;> simp [SrcValue.Same]

/-- A value decoded as a float (a load's, a run's element): a value of its format, never an
integer. -/
theorem bind_decode_float_real (stored : Option (Val 𝕜)) (format : Numerics.FloatFormat) (x : ExtReal 𝕜) :
    stored.bind (SrcType.float format).decode = some (.real x) ↔ stored = some (.num format x) := by
  cases stored with
  | none => simp
  | some v => cases v <;> simp [SrcType.decode, eq_comm]

theorem bind_decode_float_int (stored : Option (Val 𝕜)) (format : Numerics.FloatFormat) (k : ℤ) :
    stored.bind (SrcType.float format).decode = some (.int k) ↔ False := by
  cases stored with
  | none => simp
  | some v => cases v <;> simp [SrcType.decode]

/-- A value decoded as a float and read as a real: a value of its format, that real. -/
theorem bind_decode_float_toReal [IntCast 𝕜] (stored : Option (Val 𝕜)) (format : Numerics.FloatFormat)
    (r : 𝕜) :
    (stored.bind (SrcType.float format).decode).bind SrcValue.toReal? = some r ↔
      stored = some (.num format ((r : 𝕜) : ExtReal 𝕜)) := by
  cases stored with
  | none => simp
  | some v =>
    rw [Option.bind_some, Option.some.injEq]
    cases v with
    | num f x =>
      by_cases hf : f = format
      · subst hf
        simp only [SrcType.decode, SrcValue.toReal?, Val.num.injEq, true_and]
        exact ExtReal.toReal?_eq_some
      · simp [SrcType.decode, hf]
    | int z => simp [SrcType.decode]
    | pair a b => simp [SrcType.decode]

/-- A finite real as an extended one, and as an option. -/
theorem withBot_coe_eq_some (x b : 𝕜) : @Eq (Option 𝕜) (WithBot.some x) (some b) ↔ x = b := Option.some_inj

theorem withBot_coe_eq_none (x : 𝕜) : @Eq (Option 𝕜) (WithBot.some x) none ↔ False :=
  iff_false_intro fun h => nomatch h

/-! ## Tolerances -/

variable [Field 𝕜] [LinearOrder 𝕜]

/-- Element `stored` is the spec's `exact` to `tolerance`, for a tolerance that compares element by
element: the same (`≈`) without one; with `allclose`, a real within `atol + rtol · |exact|` where the
spec has a finite real, else the same (and `atol` not negative, as `Holds` asks of every element). -/
def Tolerance.ElemHolds : Option Tolerance → Option (SrcValue 𝕜) → Option (SrcValue 𝕜) → Prop
  | some (.allclose atol rtol), stored, exact =>
    (∀ b, exact.bind SrcValue.toReal? = some b →
      ∃ a, stored.bind SrcValue.toReal? = some a ∧ |a - b| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b|) ∧
    (exact.bind SrcValue.toReal? = none → SrcValue.Same stored exact ∧ (0 : 𝕜) ≤ atol)
  | _, stored, exact => SrcValue.Same stored exact

theorem Tolerance.elemHolds_none (stored exact : Option (SrcValue 𝕜)) :
    Tolerance.ElemHolds none stored exact ↔ SrcValue.Same stored exact := Iff.rfl

theorem Tolerance.elemHolds_allclose' (atol rtol : ℚ) (stored exact : Option (SrcValue 𝕜)) :
    Tolerance.ElemHolds (some (.allclose atol rtol)) stored exact ↔
      (∀ b, exact.bind SrcValue.toReal? = some b →
        ∃ a, stored.bind SrcValue.toReal? = some a ∧ |a - b| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b|) ∧
      (exact.bind SrcValue.toReal? = none → SrcValue.Same stored exact ∧ (0 : 𝕜) ≤ atol) := Iff.rfl

theorem Tolerance.holds_none {ι : Type} [Fintype ι] (stored exact scale : ι → Option (SrcValue 𝕜))
    (format : ι → Option Numerics.FloatFormat) :
    Tolerance.Holds none stored exact scale format ↔ ∀ i, Tolerance.ElemHolds none (stored i) (exact i) := Iff.rfl

theorem Tolerance.holds_intermediate {ι : Type} [Fintype ι] (stored exact scale : ι → Option (SrcValue 𝕜))
    (format : ι → Option Numerics.FloatFormat) :
    Tolerance.Holds (some .intermediate) stored exact scale format ↔
      ∀ i, Tolerance.ElemHolds (some .intermediate) (stored i) (exact i) := Iff.rfl

/-- What `Holds` asks of one element with `allclose`, as `ElemHolds` states it. -/
private theorem Tolerance.allclose_elem (atol rtol : ℚ) (stored exact : Option (SrcValue 𝕜)) :
    ((if (exact.bind SrcValue.toReal?).isSome then (stored.bind SrcValue.toReal?).isSome = true
        else SrcValue.Same stored exact) ∧
      |(if (exact.bind SrcValue.toReal?).isSome then (stored.bind SrcValue.toReal?).getD 0 else 0) -
          (if (exact.bind SrcValue.toReal?).isSome then (exact.bind SrcValue.toReal?).getD 0 else 0)| ≤
        (atol : 𝕜) + (rtol : 𝕜) *
          |if (exact.bind SrcValue.toReal?).isSome then (exact.bind SrcValue.toReal?).getD 0 else 0|) ↔
      Tolerance.ElemHolds (some (.allclose atol rtol)) stored exact := by
  rw [Tolerance.elemHolds_allclose']
  cases hb : exact.bind SrcValue.toReal? with
  | none => simp [abs, max_self]
  | some b =>
    cases ha : stored.bind SrcValue.toReal? with
    | none => simp
    | some a => simp

theorem Tolerance.holds_allclose {ι : Type} [Fintype ι] (atol rtol : ℚ)
    (stored exact scale : ι → Option (SrcValue 𝕜)) (format : ι → Option Numerics.FloatFormat) :
    Tolerance.Holds (some (.allclose atol rtol)) stored exact scale format ↔
      ∀ i, Tolerance.ElemHolds (some (.allclose atol rtol)) (stored i) (exact i) := by
  simp only [Tolerance.Holds, ← forall_and, Tolerance.allclose_elem]

end Spec.Lowering

/-- Rewrites a lowered spec's Props to arithmetic (the module's doc), unfolding `defs` (the spec,
the entry's `params` and `binding`): its views each element's own Prop, the source's expressions
and the binding computed, the launch's special registers read. -/
syntax "lowered_simp" "[" Lean.Parser.Tactic.simpArg,* "]" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| lowered_simp [$defs,*] $[$loc]?) => `(tactic| iterate 3 (
    try simp (config := { maxSteps := 4000000 }) only [Spec.Lowering.LoweredSpec.of, Spec.Lowering.LoweredSpec.toProp, Spec.Lowering.lower,
      Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq,
      Spec.Layout.Expr.mod_eq, Spec.Layout.Expr.pow_eq, Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq,
      Spec.Layout.Expr.getElem_eq, Spec.Layout.Expr.getElem_nat_eq,
      Spec.TensorLayout.of, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBuffer, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, true_and, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      List.forall_getElem?_eq_some_cons, List.forall_getElem?_eq_some_nil,
      exists_eq_left', exists_and_left, List.filter_cons, List.filter_nil, Bool.not_false, eq_self_iff_true, ite_true, $defs,*] $[$loc]?
    try dsimp only [Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] $[$loc]?
    try simp (config := { maxSteps := 4000000 }) only [Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.holds_allclose, cast_eq,
      Option.map_some, Option.map_none, Spec.Shape.forall_index_dim, Spec.Shape.forall_index_scalar,
      Spec.Shape.exists_index_dim, Spec.Shape.exists_index_scalar, Spec.Shape.Index.toInts, Spec.Shape.inShape_scalar_nil, Spec.Shape.inShape_scalar_cons,
      Spec.Shape.inShape_dim_nil, Spec.Shape.inShape_dim_cons, exists_prop,
      Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, and_true] $[$loc]?
    try dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Layout.Expr.ofExtents, Spec.Lowering.tensor_nil,
      Spec.TensorLayout.of, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBuffer, Spec.Lowering.instHasSpecEntryTypeα] $[$loc]?
    try simp (config := { maxSteps := 4000000 }) only [Spec.Lowering.eval, Spec.Lowering.srcVar, Spec.Lowering.deref, List.lookup, List.find?,
      String.reduceBEq, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_some,
      Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.mul,
      Spec.Lowering.SrcValue.toInt, Spec.Lowering.SrcValue.toReal?, Spec.Lowering.intOp, Spec.Lowering.cmpOp,
      PtxSem.Semantics.Launch.sreg, Spec.Lowering.srcValue_real, Spec.Lowering.srcValue_extendedReal,
      Spec.Lowering.srcValue_int, Spec.Lowering.srcValue_nat, Spec.Lowering.srcValue_fin,
      Spec.Lowering.srcValue_bool, Spec.Lowering.absent_real, Spec.Lowering.absent_extendedReal,
      Spec.Lowering.absent_upperExtendedReal, Spec.Lowering.absent_int, Spec.Lowering.absent_nat,
      Spec.Lowering.absent_fin, Spec.Lowering.absent_bool, Bool.false_eq_true, true_and, Spec.Lowering.Tolerance.elemHolds_none,
      Spec.Lowering.Tolerance.elemHolds_allclose', Spec.Lowering.SrcValue.same_real,
      Spec.Lowering.SrcValue.same_int, Spec.Lowering.SrcValue.same_pointer, Spec.Lowering.SrcValue.same_none,
      Spec.Lowering.bind_decode_float_real, Spec.Lowering.bind_decode_float_int,
      Spec.Lowering.bind_decode_float_toReal,
      Spec.Lowering.withBot_coe_eq_some, Spec.Lowering.withBot_coe_eq_none, PtxSem.Semantics.ExtReal.toReal?_coe, Option.ite_none_left_eq_some, forall_eq', reduceCtorEq, false_or, or_false, true_or, and_false,
      false_and, exists_false, exists_const, exists_eq_left, exists_eq_left', exists_and_left, and_assoc,
      false_implies, implies_true, not_lt, and_true,
      add_zero, zero_add, mul_one, one_mul,
      Spec.Lowering.read_eq, Spec.Lowering.regWidth_bf16, Spec.Lowering.regWidth_fp16,
      Spec.Lowering.regWidth_fp32, Spec.Lowering.regWidth_e4m3fn, Spec.Lowering.regWidth_e5m2,
      Spec.Lowering.ite_one_zero_eq_one, Spec.Lowering.ite_one_zero_eq_zero, Spec.Lowering.ite_some_eq_some,
      Spec.Lowering.ite_bind, Spec.Lowering.tmod_eq_zero_iff_dvd, ne_eq, not_not, not_true_eq_false,
      not_false_eq_true, Int.reduceEq, Spec.Lowering.int_ofNat_eq_natCast, Nat.cast_inj, Nat.cast_one,
      Int.reduceLE,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Spec.Lowering.load_bind_decode_pointer,
      Spec.Lowering.load_bind_decode_bool, PtxSem.Semantics.Width.bytes, Frontend.Param.name,
      Frontend.Param.offset, PtxSem.Semantics.Width.bits, Nat.cast_ofNat, Nat.cast_zero, Int.reduceAdd,
      Int.reduceMul, Int.reduceSub, Int.reduceLT, Int.reduceToNat, Int.reducePow, Nat.reduceSub, Nat.reducePow,
      Option.pure_def,
      Option.map_some, Option.some.injEq, Spec.Lowering.SrcValue.int.injEq,
      Spec.Lowering.SrcValue.real.injEq, Spec.Lowering.SrcValue.pointer.injEq, ite_true, ite_false,
      $defs,*] $[$loc]?
    -- the spec's tensors at an element: the library's pointwise operations, their instances included
    try dsimp (config := { instances := true }) only [Spec.instScalarMul, Spec.instMulScalar, Spec.instDivScalar,
      Spec.instAddScalar, Spec.instSubScalar, Spec.instScalarMulFun, Spec.instDivScalarFun, Spec.instErfPi,
      Spec.instTrigPi, Spec.instTranscendentalPi, Spec.instOfScientificPi, Spec.withScalarRight,
      Spec.withScalarLeft, Spec.Tensor.instEntrywise, Spec.Tensor.instEntrywiseForallFin, Spec.Tensor.relu,
      Spec.Tensor.clamp, Spec.Tensor.clamp_min, Spec.Tensor.clamp_max, Spec.Tensor.sign, Spec.Tensor.softplus,
      Spec.Tensor.rsqrt, Spec.Tensor.sigmoid, Spec.Tensor.silu, Spec.Tensor.gelu_tanh, Spec.Tensor.gelu,
      id] $[$loc]?))
