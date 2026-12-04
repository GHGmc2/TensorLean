import PtxSem.Semantics.Memory

/-! How cells of different widths read: a cell of pairs wider than an element, read element by
element (each its part); two adjacent element cells, read together as their pair. A memory whose cells do not
overlap (`CellsDisjoint`) is memory as bytes; stores keep it so. -/

namespace PtxSem.Semantics.MemRead
variable {μ 𝕜 : Type} [MemRead μ 𝕜]

/-- No two cells overlap: memory as bytes, each byte in at most one cell (what stores keep, clearing
the cells they overlap). -/
def CellsDisjoint (m : μ) : Prop :=
  ∀ (a b : Nat) ca cb, rd m a = some ca → rd m b = some cb → a ≠ b → a + ca.w.bytes ≤ b ∨ b + cb.w.bytes ≤ a

theorem zeroAt_of_none {m : μ} {a n : Nat} (h : rd m a = none) (hn : 0 < n) : zeroAt m a n = false := by
  unfold zeroAt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [zeroAt.go, h]

/-- `[a, a + n)` starting with a cell that is no zero, or is wider than it: not zero cells only. -/
theorem zeroAt_of_cell {m : μ} {a n : Nat} {c : Cell 𝕜} (hn : 0 < n) (h : rd m a = some c)
    (hc : c.v ≠ .int 0 ∨ n < c.w.bytes) : zeroAt m a n = false := by
  unfold zeroAt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨cw, v⟩ := c
  simp only [zeroAt.go, Nat.add_zero, h]
  split
  · dsimp only [Addr] at *; omega
  · split
    · rename_i heq
      simp only [Option.some.injEq, Cell.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [ne_eq, not_true_eq_false, false_or] at hc
      simp; omega
    · rfl

theorem _root_.PtxSem.Semantics.Width.bytes_of_double {h d : Width} (hd : h.double? = some d) :
    d.bytes = 2 * h.bytes := by
  cases h <;> simp [Width.double?] at hd <;> subst hd <;> rfl

theorem _root_.PtxSem.Semantics.Width.half_of_double {h d : Width} (hd : h.double? = some d) :
    d.half? = some h := by
  cases h <;> simp [Width.double?] at hd <;> subst hd <;> rfl

/-- The wider widths, each by its halvings down to `w`: every one there is. -/
theorem _root_.PtxSem.Semantics.Width.mem_wider {w c : Width} {d : Nat} (h : (d, c) ∈ w.wider) :
    (w = .w8 ∧ (d = 1 ∧ c = .w16 ∨ d = 2 ∧ c = .w32 ∨ d = 3 ∧ c = .w64 ∨ d = 4 ∧ c = .w128)) ∨
    (w = .w16 ∧ (d = 1 ∧ c = .w32 ∨ d = 2 ∧ c = .w64 ∨ d = 3 ∧ c = .w128)) ∨
    (w = .w32 ∧ (d = 1 ∧ c = .w64 ∨ d = 2 ∧ c = .w128)) ∨ (w = .w64 ∧ d = 1 ∧ c = .w128) := by
  cases w <;> simp_all [Width.wider]

/-- A wider width: `2^d` times as wide, `d` at least one. -/
theorem _root_.PtxSem.Semantics.Width.bytes_of_wider {w c : Width} {d : Nat} (h : (d, c) ∈ w.wider) :
    c.bytes = 2 ^ d * w.bytes ∧ 0 < d := by
  rcases Width.mem_wider h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

/-- The wider widths are listed narrowest first. -/
theorem _root_.PtxSem.Semantics.Width.wider_sorted (w : Width) :
    w.wider.Pairwise (fun x y => x.2.bytes < y.2.bytes) := by
  cases w <;> decide

/-- The first value `f` gives along a list ranked increasingly, where it gives none before `x` and `u`
at `x`: `u`. -/
theorem _root_.List.findSome?_of_ranked {α β : Type} {f : α → Option β} (r : α → Nat) :
    ∀ {l : List α}, l.Pairwise (fun y z => r y < r z) → ∀ {x : α} {u : β}, x ∈ l → f x = some u →
      (∀ y ∈ l, r y < r x → f y = none) → l.findSome? f = some u
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | y :: l, hp, x, u, hx, hfx, hb => by
    rw [List.findSome?_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hfx]
    · rw [hb y List.mem_cons_self (List.rel_of_pairwise_cons hp hx')]
      exact List.findSome?_of_ranked r (List.pairwise_cons.mp hp).2 hx' hfx fun z hz =>
        hb z (List.mem_cons_of_mem _ hz)

theorem rd_of_cellAt? {m : μ} {a : Nat} {w : Width} {v : Val 𝕜} (h : cellAt? m a w = some v) :
    rd m a = some ⟨w, v⟩ := by
  unfold cellAt? at h
  split at h
  · rename_i c hc
    split at h
    · rename_i hw
      simp only [Option.some.injEq] at h
      rw [hc, ← hw, ← h]
    · simp at h
  · simp at h

theorem cellAt?_of_rd {m : μ} {a : Nat} {w : Width} {v : Val 𝕜} (h : rd m a = some ⟨w, v⟩) :
    cellAt? m a w = some v := by
  simp [cellAt?, h]

/-- At `a + j` inside a cell starting at `a` (no cell starting inside it): no cell of another width. -/
theorem cellAt?_in_cell {m : μ} {a j : Nat} {c c' : Width} {v : Val 𝕜} (hc : rd m a = some ⟨c, v⟩)
    (hinside : ∀ n, 0 < n → n < c.bytes → rd m (a + n) = none) (hj : j < c.bytes) (hne : c' ≠ c) :
    cellAt? m (a + j) c' = none := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [cellAt?, hc, Ne.symm hne]
  · simp [cellAt?, hinside j hj0 hj]

/-- A cell of pairs wider than `w`, `2^d` elements of it, aligned to its width (no cell starting
inside it): its part `k` read at `w`, at `k` elements in. -/
theorem load_part_cell {m : μ} {a k : Nat} {w c : Width} {d : Nat} {v u : Val 𝕜}
    (hd : (d, c) ∈ w.wider) (hc : rd m a = some ⟨c, v⟩) (ha : a % c.bytes = 0)
    (hinside : ∀ n, 0 < n → n < c.bytes → rd m (a + n) = none) (hk : k < 2 ^ d)
    (hu : v.partAt d k = some u) :
    load m (a + k * w.bytes) w = some u := by
  obtain ⟨hcb, hd0⟩ := Width.bytes_of_wider hd
  have hpos := w.bytes_pos
  have hp2 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd0
  have hwc : w.bytes < c.bytes := by
    have := Nat.mul_le_mul_right w.bytes hp2
    omega
  have hj : k * w.bytes < c.bytes := by rw [hcb]; exact Nat.mul_lt_mul_of_pos_right hk hpos
  have hne : w ≠ c := fun h => by subst h; omega
  -- not the cell of the width, nor zero cells, nor two halves
  have h1 : cellAt? m (a + k * w.bytes) w = none := cellAt?_in_cell hc hinside hj hne
  have h2 : zeroAt m (a + k * w.bytes) w.bytes = false := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [zero_mul, add_zero]; exact zeroAt_of_cell hpos hc (.inr hwc)
    · exact zeroAt_of_none (hinside _ (Nat.mul_pos hk0 hpos) hj) hpos
  have h3 : (do let h ← w.half?
                let lo ← cellAt? m (a + k * w.bytes) h
                let hi ← cellAt? m (a + k * w.bytes + h.bytes) h
                pure (Val.pair lo hi) : Option (Val 𝕜)) = none := by
    cases hh : w.half? with
    | none => rfl
    | some h =>
      have : h ≠ c := fun e => by
        subst e; cases w <;> simp [Width.half?] at hh <;> subst hh <;> simp [Width.bytes] at hwc
      simp [cellAt?_in_cell hc hinside hj this]
  -- the narrowest wider cell holding it: this one, at `a`
  have h4 : w.wider.findSome? (fun (x : Nat × Width) =>
      if (a + k * w.bytes) % x.2.bytes % w.bytes = 0 then
        (cellAt? m (a + k * w.bytes - (a + k * w.bytes) % x.2.bytes) x.2).bind fun v =>
          Val.partAt x.1 ((a + k * w.bytes) % x.2.bytes / w.bytes) v <|>
          Val.intSliceAt x.1 x.2 w ((a + k * w.bytes) % x.2.bytes / w.bytes) v
      else none) = some u := by
    refine List.findSome?_of_ranked (fun x => x.2.bytes) w.wider_sorted hd ?_ ?_
    · have hmod : (a + k * w.bytes) % c.bytes = k * w.bytes := by
        rw [Nat.add_mod, ha, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
      simp only [hmod, Nat.mul_mod_left, ↓reduceIte, Nat.add_sub_cancel, Nat.mul_div_cancel _ hpos,
        cellAt?_of_rd hc, Option.bind_some, hu, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or]
    · rintro ⟨d', c'⟩ hy hlt
      obtain ⟨hcb', -⟩ := Width.bytes_of_wider hy
      dsimp only at hlt ⊢
      have hdvd : c'.bytes ∣ c.bytes := by
        rw [hcb, hcb']
        exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by
          by_contra hle
          have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_le hle)
          have := Nat.mul_le_mul_right w.bytes this
          omega)) _
      have hac : a % c'.bytes = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero ha))
      have heq : a + k * w.bytes - (a + k * w.bytes) % c'.bytes = a + (k * w.bytes - k * w.bytes % c'.bytes) := by
        rw [Nat.add_mod, hac, zero_add, Nat.mod_mod]; have := Nat.mod_le (k * w.bytes) c'.bytes; omega
      have hne' : c' ≠ c := fun e => by subst e; omega
      rw [heq, cellAt?_in_cell hc hinside (by have := Nat.sub_le (k * w.bytes) (k * w.bytes % c'.bytes); omega) hne']
      simp
  unfold load
  rw [h1, h2, h3, h4]
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- What `loadParts` gives is a pair. -/
theorem loadParts_isPair {m : μ} {n a : Nat} {w : Width} {v : Val 𝕜} (h : loadParts m n a w = some v) :
    ∃ lo hi, v = .pair lo hi := by
  cases n with
  | zero => simp [loadParts] at h
  | succ n =>
    simp only [loadParts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, _, -, _, -, rfl⟩ := h
    exact ⟨_, _, rfl⟩

/-- `Val.intSliceAt` never produces a floating-point value. -/
theorem _root_.PtxSem.Semantics.Val.intSliceAt_ne_num {f : Spec.Numerics.FloatFormat} {x : ExtReal 𝕜} :
    ∀ {d : Nat} {c w : Width} {k : Nat} {v : Val 𝕜},
      Val.intSliceAt d c w k v ≠ some (.num f x)
  | 0, _, _, _, .int _ => by simp [Val.intSliceAt]
  | 0, _, _, _, .num _ _ => by simp [Val.intSliceAt]
  | 0, _, _, _, .pair _ _ => by simp [Val.intSliceAt]
  | d + 1, c, w, k, .pair lo hi => by
    simp only [Val.intSliceAt]
    cases c.half? with
    | none => simp
    | some h =>
      split_ifs
      · exact Val.intSliceAt_ne_num
      · exact Val.intSliceAt_ne_num
  | _ + 1, _, _, _, .int _ => by simp [Val.intSliceAt]
  | _ + 1, _, _, _, .num _ _ => by simp [Val.intSliceAt]

/-- A load that gives a single float: the cell of its width there, or a part of a wider cell of pairs
holding it (zero cells give an integer and two cells a pair). -/
theorem load_num_cases {m : μ} {a : Nat} {w : Width} {f : Spec.Numerics.FloatFormat} {x : ExtReal 𝕜}
    (hl : load m a w = some (.num f x)) :
    cellAt? m a w = some (.num f x) ∨
    ∃ d c, (d, c) ∈ w.wider ∧ a % c.bytes % w.bytes = 0 ∧ ∃ v, cellAt? m (a - a % c.bytes) c = some v ∧
      v.partAt d (a % c.bytes / w.bytes) = some (.num f x) := by
  unfold load at hl
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at hl
  rcases hl with hc | ⟨-, hz | ⟨-, hh | ⟨-, hw | ⟨-, hp⟩⟩⟩⟩
  · exact .inl hc
  · split at hz <;> simp at hz
  · exfalso
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hh
    obtain ⟨_, -, _, -, _, -, hp⟩ := hh
    cases hp
  · right
    obtain ⟨⟨d, c⟩, hmem, hfx⟩ := List.exists_of_findSome?_eq_some hw
    dsimp only at hfx
    split at hfx
    · obtain ⟨v, hv, hp⟩ := Option.bind_eq_some_iff.mp hfx
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at hp
      rcases hp with hp | ⟨-, hi⟩
      · exact ⟨d, c, hmem, by assumption, v, hv, hp⟩
      · exact absurd hi Val.intSliceAt_ne_num
    · simp at hfx
  · exfalso
    obtain ⟨_, _, hpair⟩ := loadParts_isPair hp
    cases hpair

/-- Two adjacent parts of a value of pairs, an even one and the next: the part one level up, their pair. -/
theorem _root_.PtxSem.Semantics.Val.partAt_pair : ∀ {d j : Nat} {v lo hi : Val 𝕜},
    v.partAt (d + 1) (2 * j) = some lo → v.partAt (d + 1) (2 * j + 1) = some hi → v.partAt d j = some (.pair lo hi)
  | 0, j, v, lo, hi, h₀, h₁ => by
    cases v with
    | pair l h =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [Val.partAt] at h₀ h₁; simp [Val.partAt, h₀, h₁]
      · simp [Val.partAt, show ¬ 2 * j < 1 by omega, show 2 * j - 1 ≠ 0 by omega] at h₀
    | int _ => simp [Val.partAt] at h₀
    | num _ _ => simp [Val.partAt] at h₀
  | d + 1, j, v, lo, hi, h₀, h₁ => by
    cases v with
    | pair l h =>
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      simp only [Val.partAt] at h₀ h₁ ⊢
      by_cases hj : j < 2 ^ d
      · rw [if_pos (by omega)] at h₀ h₁; rw [if_pos hj]
        exact Val.partAt_pair h₀ h₁
      · rw [if_neg (by omega)] at h₀ h₁; rw [if_neg hj]
        rw [show 2 * j - 2 ^ (d + 1) = 2 * (j - 2 ^ d) by omega] at h₀
        rw [show 2 * j + 1 - 2 ^ (d + 1) = 2 * (j - 2 ^ d) + 1 by omega] at h₁
        exact Val.partAt_pair h₀ h₁
    | int _ => simp [Val.partAt] at h₀
    | num _ _ => simp [Val.partAt] at h₀

/-- No cell starts strictly inside another (cells not overlapping). -/
theorem rd_inside_none {m : μ} (hm : CellsDisjoint m) {A b : Nat} {c : Cell 𝕜} (hc : rd m A = some c)
    (h1 : A < b) (h2 : b < A + c.w.bytes) : rd m b = none := by
  cases hb : rd m b with
  | none => rfl
  | some cb => rcases hm A b c cb hc hb (by omega) with h | h <;> omega

/-- Two multiples of `d`, one less than the other: at least `d` apart. -/
theorem add_le_of_mod_eq_zero {x y d : Nat} (hx : x % d = 0) (hy : y % d = 0) (h : x < y) : x + d ≤ y := by
  obtain ⟨p, rfl⟩ := Nat.dvd_of_mod_eq_zero hx
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hy
  have : p < q := Nat.lt_of_mul_lt_mul_left h
  calc d * p + d = d * (p + 1) := by rw [Nat.mul_succ]
    _ ≤ d * q := Nat.mul_le_mul_left d (Nat.succ_le_of_lt this)

/-- A wider width than `h`: a multiple of `h`'s double. -/
theorem _root_.PtxSem.Semantics.Width.double_dvd_of_wider {h d c : Width} {e : Nat} (hd : h.double? = some d)
    (hc : (e, c) ∈ h.wider) : d.bytes ∣ c.bytes := by
  obtain ⟨hcb, he⟩ := Width.bytes_of_wider hc
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [hcb, Width.bytes_of_double hd, Nat.pow_succ, Nat.mul_assoc]
  exact Nat.dvd_mul_left _ _

/-- A width wider than `h`'s double, `e` halvings down to `h`: wider than the double, `e - 1` halvings
down to it. -/
theorem _root_.PtxSem.Semantics.Width.wider_of_double {h d c : Width} {e : Nat} (hd : h.double? = some d)
    (hc : (e, c) ∈ h.wider) (hne : c ≠ d) : (e - 1, c) ∈ d.wider := by
  cases h <;> cases c <;> simp_all [Width.wider, Width.double?] <;> subst hd <;> simp_all

/-- Two cells of a width holding single floats, each at its place, aligned to twice the width (or
two adjacent parts of a wider cell of pairs): read at twice the width, their pair; where cells do
not overlap. -/
theorem load_double_of_halves {m : μ} (hm : CellsDisjoint m) {a : Nat} {h d : Width} (hd : h.double? = some d)
    (ha : a % d.bytes = 0) {f₀ f₁ : Spec.Numerics.FloatFormat} {x₀ x₁ : ExtReal 𝕜}
    (h₀ : load m a h = some (.num f₀ x₀)) (h₁ : load m (a + h.bytes) h = some (.num f₁ x₁)) :
    load m a d = some (.pair (.num f₀ x₀) (.num f₁ x₁)) := by
  have hpos := h.bytes_pos
  have hdb := Width.bytes_of_double hd
  have hne : h ≠ d := fun e => by subst e; omega
  -- a wider cell holding `a`, or `a + h.bytes`: a multiple of the double, holding both
  have hcover : ∀ {e c}, (e, c) ∈ h.wider → ∀ x, x % d.bytes = 0 →
      x - x % c.bytes ≤ x ∧ x + h.bytes < x - x % c.bytes + c.bytes ∧ (x - x % c.bytes) % d.bytes = 0 := by
    intro e c hc x hx
    have hdvd := Width.double_dvd_of_wider hd hc
    have hcpos := c.bytes_pos
    have hlt := Nat.mod_lt x hcpos
    have hmm : x % c.bytes % d.bytes = 0 := by rw [Nat.mod_mod_of_dvd _ hdvd]; exact hx
    have hcd : c.bytes % d.bytes = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := add_le_of_mod_eq_zero hmm hcd hlt
    have hle := Nat.mod_le x c.bytes
    refine ⟨Nat.sub_le _ _, by omega, ?_⟩
    have : (x - x % c.bytes) % c.bytes = 0 := Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero this))
  -- a wider cell holding `a + h.bytes`
  have hcover₁ : ∀ {e c}, (e, c) ∈ h.wider → a + h.bytes - (a + h.bytes) % c.bytes ≤ a + h.bytes ∧
      a + h.bytes < a + h.bytes - (a + h.bytes) % c.bytes + c.bytes ∧
      (a + h.bytes - (a + h.bytes) % c.bytes) % d.bytes = 0 := by
    intro e c hc
    have hdvd := Width.double_dvd_of_wider hd hc
    have hlt := Nat.mod_lt (a + h.bytes) c.bytes_pos
    have hle := Nat.mod_le (a + h.bytes) c.bytes
    refine ⟨Nat.sub_le _ _, by omega, ?_⟩
    have : (a + h.bytes - (a + h.bytes) % c.bytes) % c.bytes = 0 :=
      Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero this))
  have hwne : ∀ {e c}, (e, c) ∈ h.wider → c ≠ h := fun {e c} hc heq => by
    obtain ⟨hb, he⟩ := Width.bytes_of_wider hc
    rw [heq] at hb
    have : 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    have := Nat.mul_le_mul_right h.bytes this
    omega
  rcases load_num_cases h₀ with c₀ | ⟨e₀, w₀, hm₀, -, v₀, c₀, hp₀⟩ <;>
    rcases load_num_cases h₁ with c₁ | ⟨e₁, w₁, hm₁, -, v₁, c₁, hp₁⟩
  · -- two cells of the width: their pair
    have hrd := rd_of_cellAt? c₀
    have hz : zeroAt m a d.bytes = false := zeroAt_of_cell (by omega) hrd (.inl (by simp))
    have hcd : cellAt? m a d = none := by simp [cellAt?, hrd, hne]
    simp [load, hcd, hz, Width.half_of_double hd, c₀, c₁]
  · -- a cell at `a`, and a wider cell holding the next element: it holds `a` too
    exfalso
    have hr₀ := rd_of_cellAt? c₀
    have hr₁ := rd_of_cellAt? c₁
    obtain ⟨hA, hA', hAd⟩ := hcover₁ hm₁
    by_cases heq : a + h.bytes - (a + h.bytes) % w₁.bytes = a
    · rw [heq, hr₀, Option.some.injEq, Cell.mk.injEq] at hr₁
      exact hwne hm₁ hr₁.1.symm
    · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · rcases hm _ _ _ _ hr₁ hr₀ heq with hx | hx <;> simp only at hx <;> omega
      · have := add_le_of_mod_eq_zero ha hAd hgt
        omega
  · -- a wider cell holding `a` holds the next element, where a cell starts
    exfalso
    have hr₀ := rd_of_cellAt? c₀
    have hr₁ := rd_of_cellAt? c₁
    obtain ⟨hA, hA', -⟩ := hcover hm₀ a ha
    rcases hm _ _ _ _ hr₀ hr₁ (by omega) with hx | hx <;> simp only at hx <;> omega
  · -- one wider cell holding both: their pair, its part
    have hr₀ := rd_of_cellAt? c₀
    have hr₁ := rd_of_cellAt? c₁
    obtain ⟨hA, hA', hAd⟩ := hcover hm₀ a ha
    obtain ⟨hB, hB', -⟩ := hcover₁ hm₁
    have hsame : a - a % w₀.bytes = a + h.bytes - (a + h.bytes) % w₁.bytes := by
      by_contra hneq
      rcases hm _ _ _ _ hr₀ hr₁ hneq with hx | hx <;> simp only at hx <;> omega
    rw [← hsame, hr₀, Option.some.injEq, Cell.mk.injEq] at hr₁
    obtain ⟨rfl, rfl⟩ := hr₁
    have he : e₀ = e₁ := by
      have h0 := (Width.bytes_of_wider hm₀).1
      have h1 := (Width.bytes_of_wider hm₁).1
      exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right hpos (h0.symm.trans h1))
    subst he
    -- the two parts: an even one and the next
    have hdvd := Width.double_dvd_of_wider hd hm₀
    have hmd : a % w₀.bytes % d.bytes = 0 := by rw [Nat.mod_mod_of_dvd _ hdvd]; exact ha
    obtain ⟨p, hp⟩ := Nat.dvd_of_mod_eq_zero hmd
    have hnext : (a + h.bytes) % w₀.bytes = a % w₀.bytes + h.bytes := by
      have := Nat.mod_le a w₀.bytes
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show h.bytes < w₀.bytes by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hj₀ : a % w₀.bytes / h.bytes = 2 * p := by
      rw [hp, hdb, Nat.mul_right_comm, Nat.mul_div_cancel _ hpos]
    have hj₁ : (a + h.bytes) % w₀.bytes / h.bytes = 2 * p + 1 := by
      rw [hnext, hp, hdb, show 2 * h.bytes * p + h.bytes = (2 * p + 1) * h.bytes by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm], Nat.mul_div_cancel _ hpos]
    rw [hj₀] at hp₀
    rw [hj₁] at hp₁
    obtain ⟨e, rfl⟩ : ∃ e, e₀ = e + 1 := ⟨e₀ - 1, by have := (Width.bytes_of_wider hm₀).2; omega⟩
    have hpair := Val.partAt_pair hp₀ hp₁
    by_cases hwd : w₀ = d
    · -- the double itself: its value, the pair
      subst hwd
      have hA0 : a % w₀.bytes = 0 := ha
      have he0 : e = 0 := by
        have h0 := (Width.bytes_of_wider hm₀).1
        rw [hdb] at h0
        have h2 : 2 ^ (e + 1) = 2 ^ 1 := Nat.eq_of_mul_eq_mul_right hpos h0.symm
        have := Nat.pow_right_injective (le_refl 2) h2
        omega
      subst he0
      have hp0 : p = 0 := by rw [hA0] at hp; have := Nat.mul_eq_zero.mp hp.symm; omega
      subst hp0
      simp only [hA0, Nat.sub_zero] at hr₀
      simp only [Val.partAt, ↓reduceIte, Option.some.injEq] at hpair
      subst hpair
      simp [load, cellAt?_of_rd hr₀]
    · -- a wider cell: its part at `a`, read at the double width
      have hmem := Width.wider_of_double hd hm₀ hwd
      simp only [Nat.add_sub_cancel] at hmem
      have hinside : ∀ n, 0 < n → n < w₀.bytes → rd m (a - a % w₀.bytes + n) = none := fun n hn hn' =>
        rd_inside_none hm hr₀ (by omega) (by simpa using (by omega : a - a % w₀.bytes + n < a - a % w₀.bytes + w₀.bytes))
      have hA0 : (a - a % w₀.bytes) % w₀.bytes = 0 := Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm
      have hk : p < 2 ^ e := by
        have h0 := (Width.bytes_of_wider hmem).1
        have hlt := Nat.mod_lt a w₀.bytes_pos
        rw [hp, h0] at hlt
        exact Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_comm]; exact hlt)
      have := load_part_cell hmem hr₀ hA0 hinside hk hpair
      rwa [show a - a % w₀.bytes + p * d.bytes = a by
        have := Nat.mod_le a w₀.bytes; rw [Nat.mul_comm p, ← hp]; omega] at this

/-- An aligned integer cell of width `c` wider than `w`, read at its base at width `w`:
little-endian low `w.bits` bits of the `c`-bit integer. -/
theorem load_int_slice_zero {m : μ} {a : Nat} {w c : Width} {d : Nat} {z : ℤ}
    (hd : (d, c) ∈ w.wider) (hc : cellAt? m a c = some (.int z)) (ha : a % c.bytes = 0) :
    load m a w = some (.int (z % (2 ^ w.bits : ℤ))) := by
  have hrd := rd_of_cellAt? hc
  obtain ⟨hcb, hd0⟩ := Width.bytes_of_wider hd
  have hpos := w.bytes_pos
  have hp2 : 2 ≤ 2 ^ d := calc
    2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd0
  have hwc : w.bytes < c.bytes := by
    have := Nat.mul_le_mul_right w.bytes hp2; omega
  have hne : w ≠ c := fun h => by subst h; omega
  have h1 : cellAt? m a w = none := by simp [cellAt?, hrd, Ne.symm hne]
  have h2 : zeroAt m a w.bytes = false := zeroAt_of_cell hpos hrd (.inr hwc)
  have h3 : (do let h ← w.half?
                let lo ← cellAt? m a h
                let hi ← cellAt? m (a + h.bytes) h
                pure (Val.pair lo hi) : Option (Val 𝕜)) = none := by
    cases hh : w.half? with
    | none => rfl
    | some h =>
      have hne' : h ≠ c := fun e => by
        subst e; cases w <;> simp [Width.half?] at hh <;> subst hh <;> simp [Width.bytes] at hwc
      simp [cellAt?, hrd, Ne.symm hne']
  have hmod_dvd : (z % (2 ^ c.bits : ℤ)) % (2 ^ w.bits : ℤ) = z % (2 ^ w.bits : ℤ) := by
    apply Int.emod_emod_of_dvd
    have hwle : w.bits ≤ c.bits := by
      rcases Width.mem_wider hd with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    exact pow_dvd_pow (2 : ℤ) hwle
  have hcbits_pos : 0 < c.bits := by cases c <;> decide
  have h4 : w.wider.findSome? (fun (x : Nat × Width) =>
      if a % x.2.bytes % w.bytes = 0 then
        (cellAt? m (a - a % x.2.bytes) x.2).bind fun v =>
          Val.partAt x.1 (a % x.2.bytes / w.bytes) v <|>
          Val.intSliceAt x.1 x.2 w (a % x.2.bytes / w.bytes) v
      else none) = some (.int (z % (2 ^ w.bits : ℤ))) := by
    refine List.findSome?_of_ranked (fun x => x.2.bytes) w.wider_sorted hd ?_ ?_
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      simp only [ha, Nat.zero_mod, Nat.sub_zero, Nat.zero_div, ↓reduceIte, hc, Option.bind_some,
        Val.partAt, Val.intSliceAt, Nat.zero_mul, hcbits_pos, pow_zero, Int.ediv_one,
        Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, hmod_dvd]
    · rintro ⟨d', c'⟩ hy hlt
      obtain ⟨hcb', -⟩ := Width.bytes_of_wider hy
      dsimp only at hlt ⊢
      have hdvd : c'.bytes ∣ c.bytes := by
        rw [hcb, hcb']
        exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by
          by_contra hle
          have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_le hle)
          have := Nat.mul_le_mul_right w.bytes this
          omega)) _
      have hac : a % c'.bytes = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero ha))
      have hne' : c' ≠ c := fun e => by subst e; omega
      simp only [hac, Nat.zero_mod, Nat.sub_zero, ↓reduceIte, cellAt?, hrd, Ne.symm hne',
        Option.bind_none]
  unfold load
  rw [h1, h2, h3, h4]
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem zeroAt_rd_zero {m : μ} {a n : Nat} (hn : 0 < n) (hz : zeroAt m a n = true) :
    ∃ cw, rd m a = some ⟨cw, .int 0⟩ ∧ cw.bytes ≤ n := by
  unfold zeroAt at hz
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold zeroAt.go at hz
  simp only [show ¬ k + 1 ≤ 0 by omega, ↓reduceIte, Nat.add_zero] at hz
  cases hrd : rd m a with
  | none => simp [hrd] at hz
  | some cell =>
    cases cell with
    | mk cw v =>
      cases v with
      | int z =>
        by_cases h0 : z = 0
        · subst h0
          simp only [hrd, Bool.and_eq_true, decide_eq_true_eq] at hz
          exact ⟨cw, rfl, by omega⟩
        · simp [hrd, h0] at hz
      | num _ _ => simp [hrd] at hz
      | pair _ _ => simp [hrd] at hz

/-- In a cell-disjoint memory, reading an 8-byte-aligned address at `.w64` and `.w32`
as integers yields the little-endian low 32 bits of the 64-bit integer. -/
theorem load_w32_eq_mod_of_load_w64 {m : μ} {a : Nat} {z64 z32 : ℤ}
    (hm : CellsDisjoint m) (ha : a % 8 = 0)
    (h64 : load m a .w64 = some (.int z64))
    (h32 : load m a .w32 = some (.int z32)) :
    z32 = z64 % 2 ^ 32 := by
  have hno128_of_rd : ∀ {cw v}, rd m a = some ⟨cw, v⟩ → cw ≠ .w128 →
      cellAt? m (a - a % 16) .w128 = none := by
    intro cw v hrd hne
    cases hc128 : cellAt? m (a - a % 16) .w128 with
    | none => rfl
    | some v128 =>
      exfalso
      have hr128 := rd_of_cellAt? hc128
      by_cases heq : a - a % 16 = a
      · rw [heq, hrd, Option.some.injEq, Cell.mk.injEq] at hr128
        exact hne hr128.1
      · rcases hm (a - a % 16) a _ _ hr128 hrd heq with hx | hx <;>
          simp only [Width.bytes] at hx <;> omega
  unfold load at h64
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at h64
  rcases h64 with hc64 | ⟨-, hz64 | ⟨-, hh64 | ⟨-, hw64 | ⟨-, hp64⟩⟩⟩⟩
  · -- Branch 1: `.w64` cell at `a`
    have h := load_int_slice_zero (w := .w32) (c := .w64) (d := 1) (by decide) hc64 ha
    rw [h, Option.some.injEq, Val.int.injEq] at h32
    simpa [Width.bits] using h32.symm
  · -- Branch 2: `zeroAt m a 8 = true` (`z64 = 0`)
    split at hz64
    · rename_i hza
      simp only [Option.some.injEq, Val.int.injEq] at hz64
      subst hz64
      obtain ⟨cw, hrd, hcw8⟩ := zeroAt_rd_zero (by decide) hza
      have hne128 : cw ≠ .w128 := fun h => by subst h; simp [Width.bytes] at hcw8
      have h128 := hno128_of_rd hrd hne128
      unfold load at h32
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at h32
      rcases h32 with hc32 | ⟨-, hz32 | ⟨-, hh32 | ⟨-, hw32 | ⟨-, hp32⟩⟩⟩⟩
      · have hrd' := rd_of_cellAt? hc32
        rw [hrd, Option.some.injEq, Cell.mk.injEq] at hrd'
        cases hrd'.2; simp
      · split at hz32 <;> simp at hz32
        subst hz32; simp
      · exfalso
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hh32
        obtain ⟨_, -, _, -, _, -, hp⟩ := hh32; cases hp
      · simp only [Width.wider, Width.bytes, ha, Nat.zero_mod, Nat.sub_zero, Nat.zero_div, ↓reduceIte,
          List.findSome?_cons, List.findSome?_nil, h128, Option.bind_none, ite_self] at hw32
        cases hc64' : cellAt? m a .w64 with
        | none => simp [hc64'] at hw32
        | some v64 =>
          have hrd' := rd_of_cellAt? hc64'
          rw [hrd, Option.some.injEq, Cell.mk.injEq] at hrd'
          cases hrd'.2
          simp only [hc64', Option.bind_some, Val.partAt, Val.intSliceAt, Width.bits,
            Nat.zero_mul, show 0 < 64 by decide, ↓reduceIte, pow_zero, Int.ediv_one,
            Int.zero_emod, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or,
            Option.some.injEq, Val.int.injEq] at hw32
          omega
      · exfalso; obtain ⟨_, _, hp⟩ := loadParts_isPair hp32; cases hp
    · simp at hz64
  · -- Branch 3: `half?` produces `.pair`, impossible
    exfalso
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hh64
    obtain ⟨_, -, _, -, _, -, hp⟩ := hh64; cases hp
  · -- Branch 4: `.w128` cell at `a - a % 16`
    simp only [Width.wider, Width.bytes, List.findSome?_cons, List.findSome?_nil] at hw64
    have hmod8 : a % 16 % 8 = 0 := by omega
    simp only [hmod8, ↓reduceIte] at hw64
    cases hc128 : cellAt? m (a - a % 16) .w128 with
    | none => simp [hc128] at hw64
    | some v128 =>
      rw [hc128] at hw64
      have hr128 := rd_of_cellAt? hc128
      have hno_a : ∀ cw, cw ≠ .w128 → cellAt? m a cw = none := by
        intro cw hne
        cases hc : cellAt? m a cw with
        | none => rfl
        | some vc =>
          exfalso
          have hra := rd_of_cellAt? hc
          by_cases heq : a - a % 16 = a
          · rw [heq, hra, Option.some.injEq, Cell.mk.injEq] at hr128
            exact hne hr128.1
          · rcases hm (a - a % 16) a _ _ hr128 hra heq with hx | hx <;>
              simp only [Width.bytes] at hx <;> omega
      have hza32 : zeroAt m a Width.w32.bytes = false := by
        by_cases heq : a - a % 16 = a
        · rw [heq] at hr128
          exact zeroAt_of_cell (by decide) hr128 (.inr (show Width.w32.bytes < Width.w128.bytes by decide))
        · have hrd_none : rd m a = none := by
            cases hra : rd m a with
            | none => rfl
            | some ca =>
              exfalso
              rcases hm (a - a % 16) a _ _ hr128 hra heq with hx | hx <;>
                simp only [Width.bytes] at hx <;> omega
          exact zeroAt_of_none hrd_none (by decide)
      have hc32 : cellAt? m a .w32 = none := hno_a .w32 (by decide)
      have hc16 : cellAt? m a .w16 = none := hno_a .w16 (by decide)
      have hc64 : cellAt? m a .w64 = none := hno_a .w64 (by decide)
      unfold load at h32
      rw [hc32, hza32] at h32
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Bool.false_eq_true, ↓reduceIte,
        Width.half?, Width.bytes, Option.bind_eq_bind, Option.bind_some] at h32
      rw [hc16] at h32
      simp only [Option.bind_none, Option.none_or, Width.wider, Width.bytes, ha, Nat.zero_mod, Nat.sub_zero,
        hc64, show a % 16 % 4 = 0 by omega, ↓reduceIte, hc128, List.findSome?_cons, List.findSome?_nil] at h32
      simp only [Option.bind_some] at hw64 h32
      have hdvd_128_64 : (2 ^ 64 : ℤ) ∣ 2 ^ 128 := by decide
      have hdvd_128_32 : (2 ^ 32 : ℤ) ∣ 2 ^ 128 := by decide
      have hdvd_64_32 : (2 ^ 32 : ℤ) ∣ 2 ^ 64 := by decide
      rcases (show a % 16 = 0 ∨ a % 16 = 8 by omega) with h0 | h8
      · simp only [h0, Nat.zero_div] at hw64 h32
        cases v128 with
        | int Z =>
          simp only [Val.partAt, Val.intSliceAt, Width.bits, Nat.zero_mul, show 0 < 128 by decide, ↓reduceIte,
            pow_zero, Int.ediv_one, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or,
            Option.some_or, Option.some.injEq, Val.int.injEq] at hw64 h32
          subst hw64; subst h32
          rw [Int.emod_emod_of_dvd Z hdvd_128_64, Int.emod_emod_of_dvd Z hdvd_128_32,
            Int.emod_emod_of_dvd Z hdvd_64_32]
        | num _ _ => simp [Val.partAt, Val.intSliceAt] at hw64
        | pair lo hi =>
          simp only [Val.partAt, Val.intSliceAt, Width.half?, Nat.pow_zero, Nat.pow_one,
            show 0 < 1 by decide, show 0 < 2 by decide, ↓reduceIte,
            Option.some_or, Option.some.injEq] at hw64 h32
          subst hw64
          simp only [Val.partAt, Val.intSliceAt, Width.bits, Nat.zero_mul, show 0 < 64 by decide, ↓reduceIte,
            pow_zero, Int.ediv_one, Option.none_or, Option.some_or, Option.some.injEq, Val.int.injEq] at h32
          rw [← h32, Int.emod_emod_of_dvd _ hdvd_64_32]
      · simp only [h8, show (8 : Nat) / 8 = 1 by decide, show (8 : Nat) / 4 = 2 by decide] at hw64 h32
        cases v128 with
        | int Z =>
          simp only [Val.partAt, Val.intSliceAt, Width.bits, show 1 * 64 < 128 by decide,
            show 2 * 32 < 128 by decide, ↓reduceIte, Option.orElse_eq_orElse, Option.orElse_eq_or,
            Option.none_or, Option.some_or, Option.some.injEq, Val.int.injEq] at hw64 h32
          subst hw64; subst h32
          simp only [show 1 * 64 = 64 by decide, show 2 * 32 = 64 by decide]
          exact (Int.emod_emod_of_dvd _ hdvd_64_32).symm
        | num _ _ => simp [Val.partAt, Val.intSliceAt] at hw64
        | pair lo hi =>
          simp only [Val.partAt, Val.intSliceAt, Width.half?, Nat.pow_zero, Nat.pow_one,
            show ¬ 1 < 1 by decide, show 1 - 1 = 0 by decide, show ¬ 2 < 2 by decide,
            show 2 - 2 = 0 by decide, ↓reduceIte, Option.orElse_eq_orElse, Option.orElse_eq_or,
            Option.some_or, Option.some.injEq] at hw64 h32
          subst hw64
          simp only [Val.partAt, Val.intSliceAt, Width.bits, Nat.zero_mul, show 0 < 64 by decide, ↓reduceIte,
            pow_zero, Int.ediv_one, Option.none_or, Option.some_or, Option.some.injEq, Val.int.injEq] at h32
          rw [← h32, Int.emod_emod_of_dvd _ hdvd_64_32]
  · -- Branch 5: `loadParts` produces `.pair`, impossible
    exfalso; obtain ⟨_, _, hp⟩ := loadParts_isPair hp64; cases hp

end PtxSem.Semantics.MemRead
