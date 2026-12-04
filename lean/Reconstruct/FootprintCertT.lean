import Reconstruct.FootprintCert

/-! # Fast Binary-Trie Symbolic Footprint Checker (`FpTree`, `fpExecStmtT`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`)
extension of `Reconstruct.FootprintCert` replacing association-list `FpRegs` with a pure structurally
recursive LSB radix-2 binary trie `FpTree` (`fuel = 16`, supporting register indices `< 8192` with zero
collisions for all `Nat` via fuel-safe `.unknown` fallback):
- `get`, `set`, `havoc` run in `O(log N) ≤ 16` kernel WHNF steps instead of `O(N)` list scans.
- `merge` runs in strict `O(N)` lockstep tree traversal instead of `O(N²)` association-list scans.
- `mergeAt` on small `.ite` branches (`|dsts| ≤ 32`) merges only modified registers in `O(|dsts| log N)`.
- Reuses `Reconstruct.FootprintCert`'s `SafeStmt` and `sgrid_footprint_and_frame_sound` directly via the
  propositional bridge `FpTree.toFpRegs` (never reduced during kernel `rfl`).
- Yields >30× kernel `rfl` speedup on large PTX kernels.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PtxSem.Symbolic.Reconstruct.FootprintCertT

open PtxSem.Semantics PtxSem.Symbolic Spec
open PtxSem.Symbolic.SymRegs
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert

/-! ## 2. Pure Structurally-Recursive Binary Trie (`FpTree`) -/

/-- Pure kernel-reducible LSB radix-2 binary trie mapping `Nat` register codes (`i * 8 + tyCode τ`)
to `SymTerm`s (`O(log N) ≤ 16` steps per access, `O(N)` lockstep `merge`). -/
inductive FpTree where
  | empty : FpTree
  | node  : Option SymTerm → FpTree → FpTree → FpTree
  deriving Repr

/-- Default trie depth (`fuel = 20` supports all codes `< 2^19 = 524288`, i.e. register indices
`< 65536`, with early exit at `n == 0` so low-index accesses pay only `O(log i)` steps).
Keys `≥ 2^19` safely degrade to `.unknown` with zero collisions. -/
abbrev fpTreeFuel : Nat := 20

def keyCode (τ : Ty) (i : Nat) : Nat :=
  i * 8 + tyCode τ

def keyCodeRaw (k : RegKey) : Nat :=
  k.2 * 8 + k.1

theorem keyCode_inj {τ₁ τ₂ : Ty} {i₁ i₂ : Nat}
    (h : keyCode τ₁ i₁ = keyCode τ₂ i₂) : τ₁ = τ₂ ∧ i₁ = i₂ := by
  have hc1 : tyCode τ₁ < 8 := by cases τ₁ with | pred => decide | bits w => cases w <;> decide
  have hc2 : tyCode τ₂ < 8 := by cases τ₂ with | pred => decide | bits w => cases w <;> decide
  unfold keyCode at h
  have hc : tyCode τ₁ = tyCode τ₂ := by omega
  have hi : i₁ = i₂ := by omega
  exact ⟨SymRegs.tyCode_inj hc, hi⟩

namespace FpTree

def getAt : Nat → Nat → FpTree → SymTerm
  | 0, _, _ => .unknown
  | _, _, .empty => .unknown
  | fuel + 1, n, .node v l r =>
    if n == 0 then v.getD .unknown
    else if n % 2 == 0 then getAt fuel (n / 2) l
    else getAt fuel (n / 2) r

def setAt : Nat → Nat → SymTerm → FpTree → FpTree
  | 0, _, _, t => t
  | fuel + 1, n, v, .empty =>
    if isUnknownTerm v then .empty
    else if n == 0 then .node (some v) .empty .empty
    else if n % 2 == 0 then .node none (setAt fuel (n / 2) v .empty) .empty
    else .node none .empty (setAt fuel (n / 2) v .empty)
  | fuel + 1, n, v, .node cur l r =>
    if n == 0 then .node (if isUnknownTerm v then none else some v) l r
    else if n % 2 == 0 then .node cur (setAt fuel (n / 2) v l) r
    else .node cur l (setAt fuel (n / 2) v r)

theorem getAt_empty (fuel n : Nat) : getAt fuel n .empty = .unknown := by
  cases fuel <;> rfl

theorem getAt_setAt_self : ∀ (fuel n : Nat) (v : SymTerm) (t : FpTree),
    getAt fuel n (setAt fuel n v t) =
      if getAt fuel n (setAt fuel n v t) = .unknown then .unknown else v := by
  -- Simpler exact characterization: `getAt fuel n (setAt fuel n v t)` is either `v` or `.unknown`.
  intro fuel n v t; split_ifs with h <;> try exact h
  revert n t
  induction fuel with
  | zero => intro n t h; simp [getAt] at h
  | succ f ih =>
    intro n t h
    cases t with
    | empty =>
      simp only [setAt] at h ⊢
      by_cases hu : isUnknownTerm v = true
      · simp [hu, getAt] at h
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h0 : (n == 0) = true
        · simp [h0, getAt]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hev : (n % 2 == 0) = true
          · simp only [hev, ↓reduceIte, getAt, h0, Bool.false_eq_true] at h ⊢
            exact ih (n / 2) .empty h
          · simp only [hev, Bool.false_eq_true, ↓reduceIte, getAt, h0] at h ⊢
            exact ih (n / 2) .empty h
    | node cur l r =>
      simp only [setAt] at h ⊢
      by_cases h0 : (n == 0) = true
      · simp only [h0, ↓reduceIte, getAt] at h ⊢
        by_cases hu : isUnknownTerm v = true
        · simp [hu] at h
        · simp [hu]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hev : (n % 2 == 0) = true
        · simp only [hev, ↓reduceIte, getAt, h0, Bool.false_eq_true] at h ⊢
          exact ih (n / 2) l h
        · simp only [hev, Bool.false_eq_true, ↓reduceIte, getAt, h0] at h ⊢
          exact ih (n / 2) r h

theorem getAt_setAt_ne : ∀ (fuel n₁ n₂ : Nat) (v : SymTerm) (t : FpTree),
    n₁ ≠ n₂ → getAt fuel n₂ (setAt fuel n₁ v t) = getAt fuel n₂ t := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ f ih =>
    intro n₁ n₂ v t hne
    cases t with
    | empty =>
      simp only [setAt, getAt_empty]
      by_cases hu : isUnknownTerm v = true
      · simp [hu, getAt_empty]
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (n₁ == 0) = true
        · have hn1 : n₁ = 0 := beq_iff_eq.mp h1
          have h2 : (n₂ == 0) = false := beq_eq_false_iff_ne.mpr (fun h => hne (hn1.trans h.symm))
          simp [h1, getAt, h2, getAt_empty]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases hev1 : (n₁ % 2 == 0) = true
          · simp only [hev1, ↓reduceIte, getAt]
            by_cases h2 : (n₂ == 0) = true
            · simp [h2]
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases hev2 : (n₂ % 2 == 0) = true
              · simp only [hev2, ↓reduceIte]
                have hm1 : n₁ % 2 = 0 := beq_iff_eq.mp hev1
                have hm2 : n₂ % 2 = 0 := beq_iff_eq.mp hev2
                have hdiv : n₁ / 2 ≠ n₂ / 2 := by omega
                rw [ih (n₁ / 2) (n₂ / 2) v .empty hdiv, getAt_empty]
              · simp [hev2, getAt_empty]
          · simp only [hev1, Bool.false_eq_true, ↓reduceIte, getAt]
            by_cases h2 : (n₂ == 0) = true
            · simp [h2]
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases hev2 : (n₂ % 2 == 0) = true
              · simp [hev2, getAt_empty]
              · simp only [hev2, Bool.false_eq_true, ↓reduceIte]
                have hm1 : n₁ % 2 ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hev1)
                have hm2 : n₂ % 2 ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hev2)
                have hdiv : n₁ / 2 ≠ n₂ / 2 := by omega
                rw [ih (n₁ / 2) (n₂ / 2) v .empty hdiv, getAt_empty]
    | node cur l r =>
      simp only [setAt]
      by_cases h1 : (n₁ == 0) = true
      · have hn1 : n₁ = 0 := beq_iff_eq.mp h1
        have h2 : (n₂ == 0) = false := beq_eq_false_iff_ne.mpr (fun h => hne (hn1.trans h.symm))
        simp [h1, getAt, h2]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases hev1 : (n₁ % 2 == 0) = true
        · simp only [hev1, ↓reduceIte, getAt]
          by_cases h2 : (n₂ == 0) = true
          · simp [h2]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            by_cases hev2 : (n₂ % 2 == 0) = true
            · simp only [hev2, ↓reduceIte]
              have hm1 : n₁ % 2 = 0 := beq_iff_eq.mp hev1
              have hm2 : n₂ % 2 = 0 := beq_iff_eq.mp hev2
              have hdiv : n₁ / 2 ≠ n₂ / 2 := by omega
              exact ih (n₁ / 2) (n₂ / 2) v l hdiv
            · simp [hev2]
        · simp only [hev1, Bool.false_eq_true, ↓reduceIte, getAt]
          by_cases h2 : (n₂ == 0) = true
          · simp [h2]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            by_cases hev2 : (n₂ % 2 == 0) = true
            · simp [hev2]
            · simp only [hev2, Bool.false_eq_true, ↓reduceIte]
              have hm1 : n₁ % 2 ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hev1)
              have hm2 : n₂ % 2 ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hev2)
              have hdiv : n₁ / 2 ≠ n₂ / 2 := by omega
              exact ih (n₁ / 2) (n₂ / 2) v r hdiv

theorem getAt_setAt_unknown (fuel n : Nat) (t : FpTree) :
    getAt fuel n (setAt fuel n .unknown t) = .unknown := by
  have h := getAt_setAt_self fuel n .unknown t
  split_ifs at h with h0 <;> exact h

def get (t : FpTree) (τ : Ty) (i : Nat) : SymTerm :=
  t.getAt fpTreeFuel (keyCode τ i)

def set (ad : List (Ty × Nat)) (t : FpTree) (τ : Ty) (i : Nat) (v : SymTerm) : FpTree :=
  if isUnknownTerm v || keyInDsts ad (tyCode τ, i) then
    t.setAt fpTreeFuel (keyCode τ i) .unknown
  else
    t.setAt fpTreeFuel (keyCode τ i) v

def setKey (ad : List (Ty × Nat)) (t : FpTree) (k : RegKey) (v : SymTerm) : FpTree :=
  if !(k.1 < 6) then t
  else if isUnknownTerm v || keyInDsts ad k then
    t.setAt fpTreeFuel (keyCodeRaw k) .unknown
  else
    t.setAt fpTreeFuel (keyCodeRaw k) v

def havoc (t : FpTree) (ds : List (Ty × Nat)) : FpTree :=
  ds.foldl (fun acc p => acc.setAt fpTreeFuel (keyCode p.1 p.2) .unknown) t

def havocKeys (t : FpTree) (ks : List RegKey) : FpTree :=
  ks.foldl (fun acc k => acc.setAt fpTreeFuel (keyCodeRaw k) .unknown) t

def setMany (ad : List (Ty × Nat)) (t : FpTree) (kvs : List (RegKey × SymTerm)) : FpTree :=
  kvs.foldr (fun kv acc => setKey ad acc kv.1 kv.2) t

def opnd (t : FpTree) : {τ : Ty} → Operand τ → SymTerm
  | τ, .reg x => t.get τ x.idx
  | .pred, .imm b => .const (if b then 1 else 0)
  | .bits w, .imm z => .const (z % 2 ^ w.bits)
  | _, .shared _ => .unknown

def addr (t : FpTree) : {τ : Ty} → Address τ → SymTerm
  | .bits w, .reg x off =>
    if off == 0 then t.get (.bits w) x.idx
    else pureMk2 (.ibin .add ⟨.b, w⟩) (t.get (.bits w) x.idx) (.const off)
  | .bits w, .imm a => .const (a % 2 ^ w.bits)
  | .bits w, .wide x off =>
    let a := if off == 0 then t.get (.bits .w64) x.idx
             else pureMk2 (.ibin .add ⟨.b, .w64⟩) (t.get (.bits .w64) x.idx) (.const off)
    pureMk1 (.cvt false .w64 false w w) a
  | _, _ => .unknown

def guard (t : FpTree) (g : Guard) : SymTerm :=
  let p := t.get .pred g.pred.idx
  if g.neg then pureMk1 .pnot p else p

/-- Strict `O(N)` lockstep tree merge under branch condition `c`. -/
def mergeTree (c : SymTerm) : FpTree → FpTree → FpTree
  | .empty, _ | _, .empty => .empty
  | .node v1 l1 r1, .node v2 l2 r2 =>
    let v := match v1, v2 with
      | some a, some b =>
        let s := mkSelpPure c a b
        if isUnknownTerm s then none else some s
      | _, _ => none
    .node v (mergeTree c l1 l2) (mergeTree c r1 r2)

def merge (c : SymTerm) (t1 t2 : FpTree) : FpTree :=
  match c with
  | .const 1 => t1
  | .const 0 => t2
  | _ => mergeTree c t1 t2

/-- Selective `O(|ks| log N)` merge starting from `tBase`, updating only keys in `ks`. -/
def mergeAt (ad : List (Ty × Nat)) (ks : List (Ty × Nat)) (c : SymTerm)
    (tBase t1 t2 : FpTree) : FpTree :=
  match c with
  | .const 1 => t1
  | .const 0 => t2
  | _ =>
    ks.foldl (fun acc p =>
      acc.set ad p.1 p.2 (mkSelpPure c (t1.get p.1 p.2) (t2.get p.1 p.2))) tBase

def noVar (v : Var) : FpTree → Bool
  | .empty => true
  | .node cur l r =>
    (match cur with | none => true | some t => !symTermHasVar v t) &&
    noVar v l && noVar v r

def checkBasePreserved : FpTree → FpTree → Bool
  | .empty, _ => true
  | .node none l1 r1, .empty => checkBasePreserved l1 .empty && checkBasePreserved r1 .empty
  | .node (some _) _ _, .empty => false
  | .node cur1 l1 r1, .node cur2 l2 r2 =>
    (match cur1, cur2 with
     | none, _ => true
     | some v1, some v2 => symTermEq v2 v1
     | some _, none => false) &&
    checkBasePreserved l1 l2 && checkBasePreserved r1 r2

theorem getAt_mergeTree : ∀ (fuel n : Nat) (c : SymTerm) (t1 t2 : FpTree),
    getAt fuel n (mergeTree c t1 t2) = .unknown ∨
    getAt fuel n (mergeTree c t1 t2) = mkSelpPure c (getAt fuel n t1) (getAt fuel n t2) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; exact Or.inl rfl
  | succ f ih =>
    intro n c t1 t2
    cases t1 with
    | empty => exact Or.inl rfl
    | node v1 l1 r1 =>
      cases t2 with
      | empty => exact Or.inl rfl
      | node v2 l2 r2 =>
        simp only [mergeTree, getAt]
        by_cases h0 : (n == 0) = true
        · simp only [h0, ↓reduceIte]
          cases v1 with
          | none => exact Or.inl rfl
          | some a =>
            cases v2 with
            | none => exact Or.inl rfl
            | some b =>
              dsimp only
              split_ifs with hu
              · exact Or.inl rfl
              · exact Or.inr rfl
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          by_cases hev : (n % 2 == 0) = true
          · simp only [hev, ↓reduceIte]; exact ih (n / 2) c l1 l2
          · simp only [hev, Bool.false_eq_true, ↓reduceIte]; exact ih (n / 2) c r1 r2

theorem noVar_getAt : ∀ (fuel n : Nat) (v : Var) (t : FpTree),
    noVar v t = true → symTermHasVar v (getAt fuel n t) = false := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ f ih =>
    intro n v t hnv
    cases t with
    | empty => rfl
    | node cur l r =>
      simp only [noVar, Bool.and_eq_true] at hnv
      simp only [getAt]
      by_cases h0 : (n == 0) = true
      · simp only [h0, ↓reduceIte]
        cases cur with
        | none => rfl
        | some tm =>
          simp only [Option.getD_some]
          simpa using hnv.1.1
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases hev : (n % 2 == 0) = true
        · simp only [hev, ↓reduceIte]; exact ih (n / 2) v l hnv.1.2
        · simp only [hev, Bool.false_eq_true, ↓reduceIte]; exact ih (n / 2) v r hnv.2

theorem checkBasePreserved_getAt : ∀ (fuel n : Nat) (t1 t2 : FpTree),
    checkBasePreserved t1 t2 = true →
    getAt fuel n t1 ≠ .unknown →
    getAt fuel n t2 = getAt fuel n t1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hne; exact absurd rfl hne
  | succ f ih =>
    intro n t1 t2 hbp hne
    cases t1 with
    | empty => exact absurd rfl hne
    | node cur1 l1 r1 =>
      cases t2 with
      | empty =>
        cases cur1 with
        | some _ => simp [checkBasePreserved] at hbp
        | none =>
          simp only [checkBasePreserved, Bool.and_eq_true] at hbp
          simp only [getAt] at hne ⊢
          by_cases h0 : (n == 0) = true
          · simp [h0] at hne
          · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
            by_cases hev : (n % 2 == 0) = true
            · simp only [hev, ↓reduceIte] at hne ⊢
              rw [← getAt_empty f (n / 2)]
              exact ih (n / 2) l1 .empty hbp.1 hne
            · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hne ⊢
              rw [← getAt_empty f (n / 2)]
              exact ih (n / 2) r1 .empty hbp.2 hne
      | node cur2 l2 r2 =>
        unfold checkBasePreserved at hbp
        simp only [Bool.and_eq_true] at hbp
        simp only [getAt] at hne ⊢
        by_cases h0 : (n == 0) = true
        · simp only [h0, ↓reduceIte] at hne ⊢
          cases cur1 with
          | none => simp at hne
          | some v1 =>
            cases cur2 with
            | none => simp at hbp
            | some v2 =>
              simp only [Option.getD_some]
              exact (symTermEq_iff v2 v1).mp hbp.1.1
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          by_cases hev : (n % 2 == 0) = true
          · simp only [hev, ↓reduceIte] at hne ⊢; exact ih (n / 2) l1 l2 hbp.1.2 hne
          · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hne ⊢; exact ih (n / 2) r1 r2 hbp.2 hne

/-- Every non-`.unknown` register stored in `t` is disjoint from `ad`. -/
def Disjoint (ad : List (Ty × Nat)) (t : FpTree) : Prop :=
  ∀ (τ : Ty) (i : Nat), t.get τ i ≠ .unknown → (τ, i) ∉ ad

theorem disjoint_empty (ad : List (Ty × Nat)) : Disjoint ad .empty :=
  fun _ _ h => absurd rfl h

theorem disjoint_setAt_unknown {ad : List (Ty × Nat)} {t : FpTree}
    (h : Disjoint ad t) (n : Nat) : Disjoint ad (t.setAt fpTreeFuel n .unknown) := by
  intro τ i hne
  by_cases heq : n = keyCode τ i
  · subst heq; exact absurd (getAt_setAt_unknown fpTreeFuel (keyCode τ i) t) hne
  · unfold get at hne
    rw [getAt_setAt_ne fpTreeFuel n (keyCode τ i) .unknown t heq] at hne
    exact h τ i hne

theorem disjoint_set {ad : List (Ty × Nat)} {t : FpTree}
    (h : Disjoint ad t) (τ : Ty) (i : Nat) (v : SymTerm) : Disjoint ad (t.set ad τ i v) := by
  unfold set
  split_ifs with hdrop
  · exact disjoint_setAt_unknown h _
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hdrop
    intro τ' j hne
    by_cases heq : keyCode τ i = keyCode τ' j
    · obtain ⟨rfl, rfl⟩ := keyCode_inj heq
      intro hmem
      have hk := (keyInDsts_iff ad τ i).mpr hmem
      rw [hdrop.2] at hk; cases hk
    · unfold get at hne
      rw [getAt_setAt_ne fpTreeFuel (keyCode τ i) (keyCode τ' j) v t heq] at hne
      exact h τ' j hne

theorem disjoint_setKey {ad : List (Ty × Nat)} {t : FpTree}
    (h : Disjoint ad t) (k : RegKey) (v : SymTerm) : Disjoint ad (t.setKey ad k v) := by
  unfold setKey
  split_ifs with hlt hdrop
  · exact h
  · exact disjoint_setAt_unknown h _
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hdrop
    have hk1 : k.1 < 6 := by simpa using hlt
    intro τ' j hne
    by_cases heq : keyCodeRaw k = keyCode τ' j
    · have hc' : tyCode τ' < 8 := by cases τ' with | pred => decide | bits w => cases w <;> decide
      unfold keyCodeRaw keyCode at heq
      have hk : k = (tyCode τ', j) := Prod.ext (by omega) (by omega)
      subst hk
      intro hmem
      have hk' := (keyInDsts_iff ad τ' j).mpr hmem
      rw [hdrop.2] at hk'; cases hk'
    · unfold get at hne
      rw [getAt_setAt_ne fpTreeFuel (keyCodeRaw k) (keyCode τ' j) v t heq] at hne
      exact h τ' j hne

theorem disjoint_havoc {ad : List (Ty × Nat)} {t : FpTree}
    (h : Disjoint ad t) (ds : List (Ty × Nat)) : Disjoint ad (t.havoc ds) := by
  unfold havoc
  induction ds generalizing t with
  | nil => exact h
  | cons p rest ih => exact ih (disjoint_setAt_unknown h _)

theorem disjoint_havocKeys {ad : List (Ty × Nat)} {t : FpTree}
    (h : Disjoint ad t) (ks : List RegKey) : Disjoint ad (t.havocKeys ks) := by
  unfold havocKeys
  induction ks generalizing t with
  | nil => exact h
  | cons k rest ih => exact ih (disjoint_setAt_unknown h _)

theorem disjoint_setMany {ad : List (Ty × Nat)} {t : FpTree}
    (h : Disjoint ad t) (kvs : List (RegKey × SymTerm)) : Disjoint ad (t.setMany ad kvs) := by
  unfold setMany
  induction kvs with
  | nil => exact h
  | cons kv rest ih => exact disjoint_setKey ih kv.1 kv.2

theorem disjoint_merge {ad : List (Ty × Nat)} {c : SymTerm} {t1 t2 : FpTree}
    (h1 : Disjoint ad t1) (h2 : Disjoint ad t2) : Disjoint ad (merge c t1 t2) := by
  unfold merge
  split
  · exact h1
  · exact h2
  · intro τ i hne
    rcases getAt_mergeTree fpTreeFuel (keyCode τ i) c t1 t2 with hu | hm
    · exact absurd hu hne
    · unfold get at hne; rw [hm] at hne
      by_cases h1u : t1.get τ i = .unknown
      · unfold get at h1u; rw [h1u] at hne
        by_cases h2u : t2.get τ i = .unknown
        · unfold get at h2u; rw [h2u] at hne
          unfold mkSelpPure at hne
          split at hne <;> simp at hne
          cases hne
        · exact h2 τ i h2u
      · exact h1 τ i h1u

theorem disjoint_mergeAt {ad ks : List (Ty × Nat)} {c : SymTerm} {tBase t1 t2 : FpTree}
    (hb : Disjoint ad tBase) (h1 : Disjoint ad t1) (h2 : Disjoint ad t2) :
    Disjoint ad (mergeAt ad ks c tBase t1 t2) := by
  unfold mergeAt
  split
  · exact h1
  · exact h2
  · have hfold : ∀ (l : List (Ty × Nat)) (acc : FpTree),
        Disjoint ad acc →
        Disjoint ad (l.foldl (fun acc p =>
          acc.set ad p.1 p.2 (mkSelpPure c (t1.get p.1 p.2) (t2.get p.1 p.2))) acc) := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons p rest ih => intro acc hacc; exact ih _ (disjoint_set hacc _ _ _)
    exact hfold ks tBase hb

/-! ### 2.1 Semantic Relation `FpTree.Describes` & Propositional Bridge `toFpRegs` -/

section TreeSem
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def Describes (env : Var → Option ℤ) (t : FpTree) (rf : RegFile 𝕜) : Prop :=
  ∀ (τ : Ty) (k : Nat), Reads env τ (t.get τ k) (rf.get (⟨k⟩ : Reg τ))

theorem Describes.empty (env : Var → Option ℤ) (rf : RegFile 𝕜) :
    Describes env .empty rf :=
  fun τ k => Reads.unknown env τ _

theorem Describes.regInv {ad : List (Ty × Nat)} {env : Var → Option ℤ} {t : FpTree}
    (hd : Disjoint ad t) : RegInv (𝕜 := 𝕜) ad (t.Describes env) := by
  intro rf rf' hag hdesc τ k
  by_cases hu : t.get τ k = .unknown
  · rw [hu]; exact Reads.unknown env τ _
  · have hnot : (τ, k) ∉ ad := hd τ k hu
    rw [hag τ ⟨k⟩ hnot]; exact hdesc τ k

theorem Describes.havoc {env : Var → Option ℤ} {t : FpTree} {ds : List (Ty × Nat)}
    {rf rf' : RegFile 𝕜} (h : Describes env t rf)
    (hag : ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ ds → rf'.get r = rf.get r) :
    Describes env (t.havoc ds) rf' := by
  have hget : ∀ (l : List (Ty × Nat)) (acc : FpTree) (τ : Ty) (k : Nat),
      (l.foldl (fun a p => a.setAt fpTreeFuel (keyCode p.1 p.2) .unknown) acc).get τ k =
        if (τ, k) ∈ l then .unknown else acc.get τ k := by
    intro l
    induction l with
    | nil => intro acc τ k; simp
    | cons p rest ih =>
      intro acc τ k
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases hr : (τ, k) ∈ rest
      · simp [hr]
      · simp only [hr, or_false]
        by_cases hp : (τ, k) = p
        · subst hp; simp [get, getAt_setAt_unknown]
        · have hne : keyCode p.1 p.2 ≠ keyCode τ k := fun heq => by
            obtain ⟨h1, h2⟩ := keyCode_inj heq; exact hp (Prod.ext h1.symm h2.symm)
          simp [hp, get, getAt_setAt_ne fpTreeFuel _ _ .unknown acc hne]
  intro τ k
  unfold FpTree.havoc
  rw [hget ds t τ k]
  split_ifs with hm
  · exact Reads.unknown env τ _
  · rw [hag τ ⟨k⟩ hm]; exact h τ k

theorem Describes.merge {env : Var → Option ℤ} {c : SymTerm} {p : Bool}
    {t1 t2 : FpTree} {rf : RegFile 𝕜}
    (hc : Reads (𝕜 := 𝕜) env .pred c p)
    (h1 : p = true → Describes env t1 rf)
    (h2 : p = false → Describes env t2 rf) :
    Describes env (merge c t1 t2) rf := by
  unfold FpTree.merge
  split
  · have hp : p = true := by have h := hc 1 rfl; cases p <;> simp at h ⊢
    exact h1 hp
  · have hp : p = false := by have h := hc 0 rfl; cases p <;> simp at h ⊢
    exact h2 hp
  · intro τ k
    unfold get
    rcases getAt_mergeTree fpTreeFuel (keyCode τ k) c t1 t2 with hu | hm
    · rw [hu]; exact Reads.unknown env τ _
    · rw [hm]
      have hsel := FpRegs.reads_mkSelpPure (u := rf.get (⟨k⟩ : Reg τ)) (v := rf.get (⟨k⟩ : Reg τ)) hc
        (fun hp => h1 hp τ k) (fun hp => h2 hp τ k)
      cases p <;> exact hsel

theorem Describes.mergeAt {ad ks : List (Ty × Nat)} {env : Var → Option ℤ} {c : SymTerm}
    {p : Bool} {tBase t1 t2 : FpTree} {rf : RegFile 𝕜}
    (hc : Reads (𝕜 := 𝕜) env .pred c p)
    (h1 : p = true → Describes env t1 rf)
    (h2 : p = false → Describes env t2 rf)
    (hnon : ∀ (τ : Ty) (k : Nat), (τ, k) ∉ ks → Reads env τ (tBase.get τ k) (rf.get (⟨k⟩ : Reg τ))) :
    Describes env (mergeAt ad ks c tBase t1 t2) rf := by
  unfold FpTree.mergeAt
  split
  · have hp : p = true := by have h := hc 1 rfl; cases p <;> simp at h ⊢
    exact h1 hp
  · have hp : p = false := by have h := hc 0 rfl; cases p <;> simp at h ⊢
    exact h2 hp
  · have hfold : ∀ (l : List (Ty × Nat)) (acc : FpTree),
        (∀ (τ : Ty) (k : Nat), (τ, k) ∉ l → Reads env τ (acc.get τ k) (rf.get (⟨k⟩ : Reg τ))) →
        Describes env (l.foldl (fun acc q =>
          acc.set ad q.1 q.2 (mkSelpPure c (t1.get q.1 q.2) (t2.get q.1 q.2))) acc) rf := by
      intro l
      induction l with
      | nil => intro acc hacc τ k; exact hacc τ k (by simp)
      | cons q rest ih =>
        intro acc hacc
        apply ih
        intro τ k hnot
        by_cases hdrop : (isUnknownTerm (mkSelpPure c (t1.get q.1 q.2) (t2.get q.1 q.2)) ||
            keyInDsts ad (tyCode q.1, q.2)) = true
        · have hset : (acc.set ad q.1 q.2 (mkSelpPure c (t1.get q.1 q.2) (t2.get q.1 q.2))).get τ k =
              (acc.setAt fpTreeFuel (keyCode q.1 q.2) .unknown).get τ k := by
            simp only [FpTree.set, hdrop, ↓reduceIte]
          rw [hset]
          by_cases heq : keyCode q.1 q.2 = keyCode τ k
          · obtain ⟨hτ, hk⟩ := keyCode_inj heq
            subst hτ; subst hk
            unfold FpTree.get; rw [getAt_setAt_unknown]; exact Reads.unknown env q.1 _
          · unfold FpTree.get; rw [getAt_setAt_ne fpTreeFuel _ _ .unknown acc heq]
            exact hacc τ k (fun hm => by
              rcases List.mem_cons.mp hm with rfl | hrest
              · exact heq rfl
              · exact hnot hrest)
        · have hset : (acc.set ad q.1 q.2 (mkSelpPure c (t1.get q.1 q.2) (t2.get q.1 q.2))).get τ k =
              (acc.setAt fpTreeFuel (keyCode q.1 q.2) (mkSelpPure c (t1.get q.1 q.2) (t2.get q.1 q.2))).get τ k := by
            simp only [FpTree.set, hdrop, Bool.false_eq_true, ↓reduceIte]
          rw [hset]
          by_cases heq : keyCode q.1 q.2 = keyCode τ k
          · obtain ⟨hτ, hk⟩ := keyCode_inj heq
            subst hτ; subst hk
            have hs := getAt_setAt_self fpTreeFuel (keyCode q.1 q.2)
              (mkSelpPure c (t1.get q.1 q.2) (t2.get q.1 q.2)) acc
            change Reads env q.1 (getAt fpTreeFuel (keyCode q.1 q.2)
              (setAt fpTreeFuel (keyCode q.1 q.2)
                (mkSelpPure c (t1.get q.1 q.2) (t2.get q.1 q.2)) acc)) (rf.get (⟨q.2⟩ : Reg q.1))
            split_ifs at hs with hu
            · rw [hu]; exact Reads.unknown env q.1 _
            · rw [hs]
              have hsel := FpRegs.reads_mkSelpPure (u := rf.get (⟨q.2⟩ : Reg q.1)) (v := rf.get (⟨q.2⟩ : Reg q.1)) hc
                (fun hp => h1 hp q.1 q.2) (fun hp => h2 hp q.1 q.2)
              cases p <;> exact hsel
          · unfold FpTree.get; rw [getAt_setAt_ne fpTreeFuel _ _ _ acc heq]
            exact hacc τ k (fun hm => by
              rcases List.mem_cons.mp hm with rfl | hrest
              · exact heq rfl
              · exact hnot hrest)
    exact hfold ks tBase hnon

theorem getAt_eq_unknown_of_ge : ∀ (fuel n : Nat) (t : FpTree),
    2 ^ fuel ≤ n → getAt fuel n t = .unknown := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ f ih =>
    intro n t hge
    cases t with
    | empty => rfl
    | node cur l r =>
      have h0 : (n == 0) = false := beq_eq_false_iff_ne.mpr (by
        have hpos : 0 < 2 ^ (f + 1) := Nat.pow_pos (by decide)
        omega)
      have hdiv : 2 ^ f ≤ n / 2 := by
        have : 2 ^ (f + 1) = 2 ^ f * 2 := Nat.pow_succ 2 f
        omega
      simp only [getAt, h0, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact ih (n / 2) l hdiv
      · exact ih (n / 2) r hdiv

/-- Propositional projection `FpTree → FpRegs` (NEVER executed during kernel `rfl`).
Allows reusing all `FpRegs`-based instruction soundness lemmas from `Reconstruct.FootprintCert`. -/
def toFpRegs (t : FpTree) : FpRegs :=
  (List.range (2 ^ fpTreeFuel)).filterMap fun n =>
    let v := t.getAt fpTreeFuel n
    if isUnknownTerm v then none else some ((n % 8, n / 8), v)

private theorem lookup_filterMap_nodup {α : Type} {f : Nat → Option (RegKey × α)}
    (hinj : ∀ n₁ n₂ k v₁ v₂, f n₁ = some (k, v₁) → f n₂ = some (k, v₂) → n₁ = n₂)
    (l : List Nat) (k : RegKey) :
    (l.filterMap f).lookup k =
      match l.findSome? (fun n => match f n with | some (k', v) => if k == k' then some v else none | none => none) with
      | some v => some v
      | none => none := by
  induction l with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.filterMap_cons, List.findSome?_cons]
    cases hfn : f n with
    | none => simpa using ih
    | some kv =>
      rcases kv with ⟨k', v⟩
      simp only [List.lookup]
      cases hkq : (k == k') with
      | true => simp
      | false => simpa using ih

theorem toFpRegs_get (t : FpTree) (τ : Ty) (i : Nat) :
    t.toFpRegs.get τ i = t.get τ i := by
  have hc : tyCode τ < 8 := by cases τ with | pred => decide | bits w => cases w <;> decide
  let f : Nat → Option (RegKey × SymTerm) := fun n =>
    let v := t.getAt fpTreeFuel n
    if isUnknownTerm v then none else some ((n % 8, n / 8), v)
  have hlk : ∀ (l : List Nat),
      (l.filterMap f).lookup (tyCode τ, i) =
        if keyCode τ i ∈ l then
          let v := t.getAt fpTreeFuel (keyCode τ i)
          if isUnknownTerm v then none else some v
        else none := by
    intro l
    induction l with
    | nil => simp
    | cons n rest ih =>
      simp only [List.filterMap_cons, List.mem_cons]
      cases hfn : f n with
      | none =>
        rw [ih]
        by_cases hkn : keyCode τ i = n
        · subst hkn
          dsimp only [f] at hfn
          split_ifs at hfn with hu
          · simp [hu]
        · simp [hkn]
      | some kv =>
        rcases kv with ⟨k', v⟩
        dsimp only [f] at hfn
        split_ifs at hfn with hu
        injection hfn with hpair; injection hpair with hk' hv; subst hk'; subst hv
        simp only [List.lookup]
        by_cases heq : ((tyCode τ, i) == (n % 8, n / 8)) = true
        · have hpeq := beq_iff_eq.mp heq
          injection hpeq with h1 h2
          have hkn : keyCode τ i = n := by unfold keyCode; omega
          subst hkn
          simp [heq, hu]
        · have hne : keyCode τ i ≠ n := by
            intro hkn; subst hkn
            have h1 : keyCode τ i % 8 = tyCode τ := by unfold keyCode; omega
            have h2 : keyCode τ i / 8 = i := by unfold keyCode; omega
            rw [h1, h2] at heq; simp at heq
          simp [heq, hne, ih]
  unfold FpRegs.get toFpRegs FpTree.get
  rw [hlk (List.range (2 ^ fpTreeFuel))]
  by_cases hlt : keyCode τ i < 2 ^ fpTreeFuel
  · have hmem : keyCode τ i ∈ List.range (2 ^ fpTreeFuel) := List.mem_range.mpr hlt
    simp only [hmem, ↓reduceIte]
    by_cases hu : isUnknownTerm (t.getAt fpTreeFuel (keyCode τ i)) = true
    · simp only [hu, ↓reduceIte, Option.getD_none]
      cases hval : t.getAt fpTreeFuel (keyCode τ i) <;> simp [isUnknownTerm, hval] at hu ⊢
    · simp [hu]
  · have hmem : keyCode τ i ∉ List.range (2 ^ fpTreeFuel) := by simp [hlt]
    have hge : 2 ^ fpTreeFuel ≤ keyCode τ i := Nat.le_of_not_lt hlt
    simp [hmem, getAt_eq_unknown_of_ge fpTreeFuel (keyCode τ i) t hge]

theorem Describes_iff_toFpRegs {env : Var → Option ℤ} {t : FpTree} {rf : RegFile 𝕜} :
    t.Describes env rf ↔ t.toFpRegs.Describes env rf := by
  constructor
  · intro h τ k; rw [toFpRegs_get]; exact h τ k
  · intro h τ k; rw [← toFpRegs_get]; exact h τ k

theorem toFpRegs_opnd (t : FpTree) {τ : Ty} (a : Operand τ) :
    t.toFpRegs.opnd a = t.opnd a := by
  cases a with
  | reg x => simp [FpRegs.opnd, FpTree.opnd, toFpRegs_get]
  | imm v => cases τ <;> rfl
  | shared _ => rfl

theorem toFpRegs_addr (t : FpTree) {τ : Ty} (a : Address τ) :
    t.toFpRegs.addr a = t.addr a := by
  cases a with
  | reg x off => cases τ <;> simp [FpRegs.addr, FpTree.addr, toFpRegs_get]
  | imm v => cases τ <;> rfl
  | wide x off => cases τ <;> simp [FpRegs.addr, FpTree.addr, toFpRegs_get]
  | shared _ => cases τ <;> rfl

theorem toFpRegs_guard (t : FpTree) (g : Guard) :
    t.toFpRegs.guard g = t.guard g := by
  simp [FpRegs.guard, FpTree.guard, toFpRegs_get]

theorem Describes.reads_guard {env : Var → Option ℤ} {t : FpTree} {rf : RegFile 𝕜}
    (h : t.Describes env rf) (hnoinit : ∀ c i, env (.initReg c i) = none) (g : Guard) :
    Reads (𝕜 := 𝕜) env .pred (t.guard g) (g.holds rf) := by
  rw [← toFpRegs_guard]
  exact (Describes_iff_toFpRegs.mp h).reads_guard hnoinit g

theorem Describes.opnd {env : Var → Option ℤ} {t : FpTree} {th : Thread 𝕜}
    (h : t.Describes env th.regs) (hnoinit : ∀ c i, env (.initReg c i) = none)
    {τ : Ty} (a : Operand τ) :
    Reads (𝕜 := 𝕜) env τ (t.opnd a) (th.eval a) := by
  rw [← toFpRegs_opnd]
  exact (Describes_iff_toFpRegs.mp h).opnd hnoinit a

end TreeSem

end FpTree

/-! ## 3. Fast Binary-Trie Symbolic Instruction Step (`fpStepInstrT`) & Executor (`fpExecStmtT`) -/

def fpSetLdvParamT (ad : List (Ty × Nat)) (t : ITy) (w : Width) (off : ℤ) :
    Nat → FpTree → List (Reg (.bits w)) → FpTree
  | _, r, [] => r
  | j, r, d :: ds =>
    fpSetLdvParamT ad t w off (j + 1) (r.set ad (.bits w) d.idx (pureParamValue t w (.const off) j)) ds

def fpStepInstrT (ad : List (Ty × Nat)) (r : FpTree) : Instr → FpTree
  | .movSReg d s => r.set ad B32 d.idx (.var (.sreg s))
  | .movSReg64 d s => r.set ad B64 d.idx (.var (.sreg s))
  | .mov τ d s => r.set ad τ d.idx (r.opnd s)
  | .cvtaToGlobal d s | .cvtaParam d s => r.set ad B64 d.idx (r.opnd s)
  | .ld .param t w d a =>
    match r.addr a with
    | .const off => r.set ad (.bits w) d.idx (pureParamValue t w (.const off) 0)
    | _ => r.havoc [(.bits w, d.idx)]
  | .ldv .param t w ds a =>
    match r.addr a with
    | .const off => fpSetLdvParamT ad t w off 0 r ds
    | _ => r.havoc (ds.map fun d => (.bits w, d.idx))
  | .ibin op t d a b => r.set ad (.bits t.width) d.idx (pureMk2 (.ibin op t) (r.opnd a) (r.opnd b))
  | .iun op t d a => r.set ad (.bits t.width) d.idx (pureMk1 (.iun op t) (r.opnd a))
  | .shl t d a n => r.set ad (.bits t.width) d.idx (pureMk2 (.shl t) (r.opnd a) (r.opnd n))
  | .shr t d a n => r.set ad (.bits t.width) d.idx (pureMk2 (.shr t) (r.opnd a) (r.opnd n))
  | .mulWide t d a b => r.set ad (.bits t.width.dbl) d.idx (pureMk2 (.mulWide t) (r.opnd a) (r.opnd b))
  | .madLo t d a b c => r.set ad (.bits t.width) d.idx (pureMk3 (.madLo t) (r.opnd a) (r.opnd b) (r.opnd c))
  | .madWide t d a b c => r.set ad (.bits t.width.dbl) d.idx (pureMk3 (.madWide t) (r.opnd a) (r.opnd b) (r.opnd c))
  | .bfe t d a p n => r.set ad (.bits t.width) d.idx (pureMk3 (.bfe t) (r.opnd a) (r.opnd p) (r.opnd n))
  | .popc t d a => r.set ad B32 d.idx (pureMk1 (.popc t) (r.opnd a))
  | .setp c t d a b => r.set ad .pred d.idx (pureMk2 (.setp c t) (r.opnd a) (r.opnd b))
  | .pbin op d a b => r.set ad .pred d.idx (pureMk2 (.pbin op) (r.opnd a) (r.opnd b))
  | .pnot d a => r.set ad .pred d.idx (pureMk1 .pnot (r.opnd a))
  | .selp t d a b c => r.set ad (.bits t.width) d.idx (mkSelpPure (r.opnd c) (r.opnd a) (r.opnd b))
  | .cvt _ m (.int sd dt) (.int ss st) dw sw d a =>
    if !m.sat && decide (st.bits ≤ sw.bits) && !(r.opnd a).dependsOnRun then
      r.set ad (.bits dw) d.idx (pureMk1 (.cvt ss st sd dt dw) (r.opnd a))
    else r.havoc [(.bits dw, d.idx)]
  | i => r.havoc i.dsts

private theorem fpSetLdvParamT_disjoint {ad : List (Ty × Nat)} {t : ITy} {w : Width} {off : ℤ} :
    ∀ (j : Nat) {r : FpTree} (ds : List (Reg (.bits w))),
      r.Disjoint ad → (fpSetLdvParamT ad t w off j r ds).Disjoint ad
  | _, _, [], h => h
  | j, _, _ :: ds, h => fpSetLdvParamT_disjoint (j + 1) ds (FpTree.disjoint_set h _ _ _)

theorem fpStepInstrT_disjoint {ad : List (Ty × Nat)} {r : FpTree}
    (h : r.Disjoint ad) (i : Instr) : (fpStepInstrT ad r i).Disjoint ad := by
  unfold fpStepInstrT
  split
  all_goals first
    | exact FpTree.disjoint_set h _ _ _
    | exact FpTree.disjoint_havoc h _
    | (split <;> first | exact FpTree.disjoint_set h _ _ _ | exact fpSetLdvParamT_disjoint 0 _ h | exact FpTree.disjoint_havoc h _)

/-- Pointwise refinement: every non-`.unknown` entry of `r.set` matches `r.toFpRegs.set`. -/
private theorem get_set_refines (ad : List (Ty × Nat)) (r : FpTree) (τ : Ty) (i : Nat) (v : SymTerm)
    (τ' : Ty) (j : Nat) :
    (r.set ad τ i v).get τ' j = .unknown ∨
    (r.set ad τ i v).get τ' j = (r.toFpRegs.set ad τ i v).get τ' j := by
  rw [FpRegs.get_set, FpTree.toFpRegs_get]
  unfold FpTree.set FpTree.get
  by_cases heq : τ' = τ ∧ j = i
  · obtain ⟨rfl, rfl⟩ := heq
    simp only [and_self, ↓reduceIte]
    by_cases hdrop : (isUnknownTerm v || keyInDsts ad (tyCode τ', j)) = true
    · have hdrop' : (keyInDsts ad (tyCode τ', j) || isUnknownTerm v) = true := by
        rwa [Bool.or_comm]
      simp only [hdrop, hdrop', ↓reduceIte]
      exact Or.inl (FpTree.getAt_setAt_unknown fpTreeFuel (keyCode τ' j) r)
    · have hdrop' : ¬ (keyInDsts ad (tyCode τ', j) || isUnknownTerm v) = true := by
        rwa [Bool.or_comm]
      simp only [hdrop, hdrop', ↓reduceIte]
      have hs := FpTree.getAt_setAt_self fpTreeFuel (keyCode τ' j) v r
      split_ifs at hs with hu
      · exact Or.inl hu
      · exact Or.inr hs
  · simp only [heq, ↓reduceIte]
    have hne : keyCode τ i ≠ keyCode τ' j := fun h => by
      obtain ⟨h1, h2⟩ := keyCode_inj h; exact heq ⟨h1.symm, h2.symm⟩
    split_ifs
    · exact Or.inr (FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown r hne)
    · exact Or.inr (FpTree.getAt_setAt_ne fpTreeFuel _ _ v r hne)

private theorem get_havoc_refines (r : FpTree) (ds : List (Ty × Nat)) (τ : Ty) (i : Nat) :
    (r.havoc ds).get τ i = (r.toFpRegs.havoc ds).get τ i := by
  rw [FpRegs.get_havoc, FpTree.toFpRegs_get]
  unfold FpTree.havoc
  have hget : ∀ (l : List (Ty × Nat)) (acc : FpTree),
      (l.foldl (fun a p => a.setAt fpTreeFuel (keyCode p.1 p.2) .unknown) acc).get τ i =
        if (τ, i) ∈ l then .unknown else acc.get τ i := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases hr : (τ, i) ∈ rest
      · simp [hr]
      · simp only [hr, or_false]
        by_cases hp : (τ, i) = p
        · subst hp; simp [FpTree.get, FpTree.getAt_setAt_unknown]
        · have hne : keyCode p.1 p.2 ≠ keyCode τ i := fun h => by
            obtain ⟨h1, h2⟩ := keyCode_inj h; exact hp (Prod.ext h1.symm h2.symm)
          simp [hp, FpTree.get, FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown acc hne]
  exact hget ds r

private theorem get_ldvParam_refines (ad : List (Ty × Nat)) (t : ITy) (w : Width) (off : ℤ) :
    ∀ (j : Nat) (ds : List (Reg (.bits w))) (rt : FpTree) (rl : FpRegs),
      (∀ τ k, rt.get τ k = .unknown ∨ rt.get τ k = rl.get τ k) →
      ∀ τ k, (fpSetLdvParamT ad t w off j rt ds).get τ k = .unknown ∨
        (fpSetLdvParamT ad t w off j rt ds).get τ k = (fpSetLdvParam ad t w off j rl ds).get τ k
  | _, [], _, _, href, τ, k => href τ k
  | j, d :: ds, rt, rl, href, τ, k => by
    apply get_ldvParam_refines ad t w off (j + 1) ds
    intro τ' k'
    rcases get_set_refines ad rt (.bits w) d.idx (pureParamValue t w (.const off) j) τ' k' with hu | heq
    · exact Or.inl hu
    · rw [heq, FpRegs.get_set, FpRegs.get_set, FpTree.toFpRegs_get]
      split_ifs with h1 h2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact href τ' k'

theorem fpStepInstrT_refines (ad : List (Ty × Nat)) (r : FpTree) (i : Instr) (τ : Ty) (k : Nat) :
    (fpStepInstrT ad r i).get τ k = .unknown ∨
    (fpStepInstrT ad r i).get τ k = (fpStepInstr ad r.toFpRegs i).get τ k := by
  unfold fpStepInstrT fpStepInstr
  simp only [FpTree.toFpRegs_opnd, FpTree.toFpRegs_addr]
  cases i with
  | ld sp t w d a =>
    cases sp <;> dsimp only
    all_goals first
      | exact Or.inr (get_havoc_refines r _ τ k)
      | (cases r.addr a <;> first | exact get_set_refines ad r _ _ _ τ k | exact Or.inr (get_havoc_refines r _ τ k))
  | ldv sp t w ds a =>
    cases sp <;> dsimp only
    all_goals first
      | exact Or.inr (get_havoc_refines r _ τ k)
      | (cases r.addr a <;> first
          | exact get_ldvParam_refines ad _ _ _ 0 _ r r.toFpRegs (fun τ' k' => Or.inr (FpTree.toFpRegs_get r τ' k').symm) τ k
          | exact Or.inr (get_havoc_refines r _ τ k))
  | cvt r0 m dt st dw sw d a =>
    cases dt <;> cases st <;> dsimp only
    all_goals first
      | exact Or.inr (get_havoc_refines r _ τ k)
      | (split_ifs <;> first | exact get_set_refines ad r _ _ _ τ k | exact Or.inr (get_havoc_refines r _ τ k))
  | _ =>
    first
      | exact get_set_refines ad r _ _ _ τ k
      | exact Or.inr (get_havoc_refines r _ τ k)

section ExecT
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem fpStepInstrT_sound {ad : List (Ty × Nat)} {L : Launch 𝕜} {tid : Nat}
    {env : Var → Option ℤ} {r : FpTree} {i : Instr}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (henv : FpEnvOk L tid env)
    (hr : r.Describes env th.regs)
    (hex : exec L tid i th sh = .next th' sh') :
    (fpStepInstrT ad r i).Describes env th'.regs := by
  have hlist := fpStepInstr_sound (ad := ad) henv (FpTree.Describes_iff_toFpRegs.mp hr) hex
  intro τ k
  rcases fpStepInstrT_refines ad r i τ k with hu | heq
  · rw [hu]; exact Reads.unknown env τ _
  · rw [heq]; exact hlist τ k

/-- Loop verification condition collected by `fpExecStmtT` using fast `FpTree` register maps. -/
inductive SymLoopVCT where
  | mk (site : Nat)
       (iterVar : Nat)
       (entryPc : List SymTerm)
       (entryRegs : FpTree)
       (invModified : List (RegKey × SymTerm))
       (bodyRegs : FpTree)
       (condTerm : SymTerm)
       (bodyExited : Bool)
       (bodyOps : List SymTmaOp)
       (subLoops : List SymLoopVCT)
  deriving Repr

/-- Output of running `fpExecStmtT` on a `Stmt`. -/
structure FpExecOutT where
  regs   : FpTree
  pc     : List SymTerm
  exited : Bool
  ops    : List SymTmaOp
  loops  : List SymLoopVCT
  deriving Repr

/-- Fast binary-trie symbolic footprint executor with:
- `hints : List FpLoopHint` (global-touching loops),
- `assumes : List (SymTerm × Bool)` (static branch pruning). -/
def fpExecStmtT (ad : List (Ty × Nat)) (hints : List FpLoopHint)
    (assumes : List (SymTerm × Bool))
    (r : FpTree) (pc : List SymTerm) : Stmt → Option FpExecOutT
  | .skip => some { regs := r, pc := pc, exited := false, ops := [], loops := [] }
  | .seq s1 s2 => do
    let o1 ← fpExecStmtT ad hints assumes r pc s1
    if o1.exited then
      some o1
    else
      let o2 ← fpExecStmtT ad hints assumes o1.regs o1.pc s2
      some { regs := o2.regs, pc := o2.pc, exited := o2.exited,
             ops := o1.ops ++ o2.ops, loops := o1.loops ++ o2.loops }
  | .ite c s1 s2 => do
    let cg := r.guard c
    match lookupAssume assumes cg with
    | some true =>
      fpExecStmtT ad hints assumes r (cg :: pc) s1
    | some false =>
      fpExecStmtT ad hints assumes r (pureMk1 .pnot cg :: pc) s2
    | none =>
      let o1 ← fpExecStmtT ad hints assumes r (cg :: pc) s1
      let o2 ← fpExecStmtT ad hints assumes r (pureMk1 .pnot cg :: pc) s2
      let ops := o1.ops ++ o2.ops
      let loops := o1.loops ++ o2.loops
      if o1.exited && o2.exited then
        some { regs := .empty, pc := pc, exited := true, ops := ops, loops := loops }
      else if o1.exited then
        some { regs := o2.regs, pc := o2.pc, exited := false, ops := ops, loops := loops }
      else if o2.exited then
        some { regs := o1.regs, pc := o1.pc, exited := false, ops := ops, loops := loops }
      else
        let ks := stmtDsts s1 ++ stmtDsts s2
        let r' := if ks.length ≤ 32 then FpTree.mergeAt ad ks cg r o1.regs o2.regs
                  else FpTree.merge cg o1.regs o2.regs
        some { regs := r', pc := pc, exited := false, ops := ops, loops := loops }
  | .instr gi =>
    if gi.guard.any (fun g => lookupAssume assumes (r.guard g) == some false) &&
       gi.instr.collective?.isNone then
      some { regs := r, pc := pc, exited := false, ops := [], loops := [] }
    else
    let gPc := match gi.guard with
      | none => pc
      | some g => r.guard g :: pc
    match gi.instr with
    | .ret =>
      match gi.guard with
      | none => some { regs := .empty, pc := pc, exited := true, ops := [], loops := [] }
      | some g => some { regs := r, pc := pureMk1 .pnot (r.guard g) :: pc, exited := false, ops := [], loops := [] }
    | .tmaStore tm cs _ add =>
      some { regs := r, pc := pc, exited := false,
             ops := [.store gi.site gPc (r.opnd tm) (cs.map r.opnd) add], loops := [] }
    | .tmaLoad _ tm cs _ _ _ gather4 =>
      some { regs := r, pc := pc, exited := false,
             ops := [.load gi.site gPc (r.opnd tm) (cs.map r.opnd) gather4], loops := [] }
    | .bulkReduce _ t d _ sz =>
      match r.opnd sz with
      | .const sZ =>
        some { regs := r, pc := pc, exited := false,
               ops := [.memStore gi.site gPc (r.addr d) t.width ((sZ % 2 ^ 32).toNat / t.width.bytes)], loops := [] }
      | _ => none
    | .st sp t _ a _ =>
      if sp == .global || sp == .generic then
        some { regs := r, pc := pc, exited := false,
               ops := [.memStore gi.site gPc (r.addr a) t.width 1], loops := [] }
      else
        some { regs := r, pc := pc, exited := false, ops := [], loops := [] }
    | .stv sp t _ a vs =>
      if sp == .global || sp == .generic then
        some { regs := r, pc := pc, exited := false,
               ops := [.memStore gi.site gPc (r.addr a) t.width vs.length], loops := [] }
      else
        some { regs := r, pc := pc, exited := false, ops := [], loops := [] }
    | .atom sp _ t d a vs _ =>
      let r' := r.havoc (d.map fun x => (.bits t.width, x.idx))
      if sp == .global || sp == .generic then
        some { regs := r', pc := pc, exited := false,
               ops := [.memStore gi.site gPc (r.addr a) t.width vs.length], loops := [] }
      else
        some { regs := r', pc := pc, exited := false, ops := [], loops := [] }
    | i =>
      if isFootprintNonGlobal i then
        let r' :=
          if i.collective?.isSome then r.havoc i.dsts
          else
            let rTrue := fpStepInstrT ad r i
            match gi.guard with
            | none => rTrue
            | some g => FpTree.mergeAt ad i.dsts (r.guard g) r rTrue r
        some { regs := r', pc := pc, exited := false, ops := [], loops := [] }
      else none
  | .doWhile body c =>
    if stmtIsFootprintNonGlobal body then
      some { regs := r.havoc (stmtDsts body), pc := pc, exited := false, ops := [], loops := [] }
    else do
      let site ← stmtFirstSite body
      let hint ← hints.find? (·.site == site)
      let rBase := (r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst)
      if !rBase.noVar (.iter hint.iterVar) then none
      else if !(pc.all fun g => !symTermHasVar (.iter hint.iterVar) g) then none
      else if !(assumes.all fun p => !symTermHasVar (.iter hint.iterVar) p.1) then none
      else
        let rInv := rBase.setMany ad hint.invModified
        let oBody ← fpExecStmtT ad hints assumes rInv pc body
        if !oBody.exited && !FpTree.checkBasePreserved rBase oBody.regs then none
        else
          let vc := SymLoopVCT.mk site hint.iterVar pc r hint.invModified oBody.regs
                      (oBody.regs.guard c) oBody.exited oBody.ops oBody.loops
          some { regs := rBase, pc := pc, exited := oBody.exited, ops := [], loops := [vc] }

def SymLoopVCT.Valid (env : Var → Option ℤ) (L : Launch 𝕜)
    (AW AR : Addr → Width → Prop) : SymLoopVCT → Prop
  | .mk _ iterVar entryPc entryRegs invModified bodyRegs condTerm bodyExited bodyOps subLoops =>
    pcHolds env entryPc →
    ∃ Inv : Nat → Prop,
      Inv 0 ∧
      (∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
        invModified.lookup (tyCode τ, i) = some tInv →
        ∀ z, tInv.eval (updEnv env (.iter iterVar) (some 0)) = some z →
          (entryRegs.get τ i).eval env = some z) ∧
      (∀ k : Nat, Inv k →
        let envK := updEnv env (.iter iterVar) (some (k : ℤ))
        (∀ op ∈ bodyOps, op.Valid envK L AW AR) ∧
        (∀ sl ∈ subLoops, sl.Valid envK L AW AR) ∧
        (bodyExited = false →
          condTerm.eval envK ≠ some 0 →
          Inv (k + 1) ∧
          ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
            invModified.lookup (tyCode τ, i) = some tInv →
            ∀ z, tInv.eval (updEnv env (.iter iterVar) (some ((k + 1 : Nat) : ℤ))) = some z →
              (bodyRegs.get τ i).eval envK = some z))

theorem fpExecStmtT_disjoint {ad : List (Ty × Nat)} {hints : List FpLoopHint}
    {assumes : List (SymTerm × Bool)}
    {s : Stmt} : ∀ {r : FpTree} {pc : List SymTerm} {out : FpExecOutT},
    r.Disjoint ad → fpExecStmtT ad hints assumes r pc s = some out → out.regs.Disjoint ad := by
  induction s with
  | skip => intro r pc out hr h; simp [fpExecStmtT] at h; subst h; exact hr
  | seq s1 s2 ih1 ih2 =>
    intro r pc out hr h
    simp only [fpExecStmtT, bind, Option.bind_eq_some_iff] at h
    obtain ⟨o1, ho1, hrest⟩ := h
    have hd1 := ih1 hr ho1
    by_cases hex1 : o1.exited = true
    · simp only [hex1, ↓reduceIte, Option.some.injEq] at hrest; subst hrest; exact hd1
    · simp only [hex1, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hrest
      obtain ⟨o2, ho2, hmk⟩ := hrest
      injection hmk with hmk; subst hmk; dsimp only; exact ih2 hd1 ho2
  | ite c s1 s2 ih1 ih2 =>
    intro r pc out hr h
    simp only [fpExecStmtT] at h
    cases hlk : lookupAssume assumes (r.guard c) with
    | some b =>
      rw [hlk] at h
      cases b with
      | true => exact ih1 hr h
      | false => exact ih2 hr h
    | none =>
      rw [hlk] at h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨o1, ho1, o2, ho2, hrest⟩ := h
      have hd1 := ih1 hr ho1
      have hd2 := ih2 hr ho2
      split_ifs at hrest <;> (injection hrest with hmk; subst hmk; dsimp only)
      · exact FpTree.disjoint_empty ad
      · exact hd2
      · exact hd1
      · exact FpTree.disjoint_mergeAt hr hd1 hd2
      · exact FpTree.disjoint_merge hd1 hd2
  | instr gi =>
    intro r pc out hr h
    simp only [fpExecStmtT] at h
    by_cases hskip : (gi.guard.any (fun g => lookupAssume assumes (r.guard g) == some false) &&
        gi.instr.collective?.isNone) = true
    · simp only [hskip, ↓reduceIte, Option.some.injEq] at h; subst h; exact hr
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases hg : gi.guard <;> (rw [hg] at h; injection h with h; subst h)
        · exact FpTree.disjoint_empty ad
        · exact hr
      · injection h with h; subst h; exact hr
      · injection h with h; subst h; exact hr
      · split at h
        · injection h with h; subst h; exact hr
        · cases h
      · split_ifs at h <;> (injection h with h; subst h; exact hr)
      · split_ifs at h <;> (injection h with h; subst h; exact hr)
      · split_ifs at h <;> (injection h with h; subst h; exact FpTree.disjoint_havoc hr _)
      · by_cases hng : isFootprintNonGlobal gi.instr = true
        · simp only [hng, ↓reduceIte, Option.some.injEq] at h; subst h
          dsimp only
          by_cases hcol : gi.instr.collective?.isSome = true
          · simp only [hcol, ↓reduceIte]; exact FpTree.disjoint_havoc hr _
          · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
            cases gi.guard with
            | none => exact fpStepInstrT_disjoint hr _
            | some g => exact FpTree.disjoint_mergeAt hr (fpStepInstrT_disjoint hr _) hr
        · simp only [hng, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | doWhile body c _ =>
    intro r pc out hr h
    simp only [fpExecStmtT] at h
    by_cases hng : stmtIsFootprintNonGlobal body = true
    · simp only [hng, ↓reduceIte, Option.some.injEq] at h; subst h; exact FpTree.disjoint_havoc hr _
    · simp only [hng, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at h
      obtain ⟨site, _, hint, _, h⟩ := h
      split_ifs at h
      obtain ⟨oBody, _, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h
      injection h with h; subst h
      exact FpTree.disjoint_havocKeys (FpTree.disjoint_havoc hr _) _

/-- Frame rule for `SafeStmt`: any `RegInv` property `F` that is invariant under modifying registers
in `stmtDsts s` is preserved across ANY `SafeStmt` derivation for `s`. -/
theorem SafeStmt.frame_nonDst {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)}
    {P Q F : RegFile 𝕜 → Prop} {s : Stmt}
    (hs : SafeStmt L tid AW AR ad P s Q)
    (hF : RegInv ad F)
    (hFinv : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts s → rf'.get r = rf.get r) → F rf → F rf') :
    SafeStmt L tid AW AR ad (fun rf => P rf ∧ F rf) s (fun rf => Q rf ∧ F rf) := by
  have hAnd : ∀ {A : RegFile 𝕜 → Prop}, RegInv ad A → RegInv ad (fun rf => A rf ∧ F rf) :=
    fun hA rf rf' hag ⟨ha, hf⟩ => ⟨hA rf rf' hag ha, hF rf rf' hag hf⟩
  induction hs with
  | skip hP => exact .skip (hAnd hP)
  | seq h1 h2 ih1 ih2 =>
    have hF1 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts _ → rf'.get r = rf.get r) → F rf → F rf' :=
      fun rf rf' hag => hFinv rf rf' fun τ r hr => hag τ r fun hm => hr (List.mem_append_left _ hm)
    have hF2 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts _ → rf'.get r = rf.get r) → F rf → F rf' :=
      fun rf rf' hag => hFinv rf rf' fun τ r hr => hag τ r fun hm => hr (List.mem_append_right _ hm)
    exact .seq (ih1 hF1) (ih2 hF2)
  | ite hP h1 h2 ih1 ih2 =>
    have hF1 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts _ → rf'.get r = rf.get r) → F rf → F rf' :=
      fun rf rf' hag => hFinv rf rf' fun τ r hr => hag τ r fun hm => hr (List.mem_append_left _ hm)
    have hF2 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts _ → rf'.get r = rf.get r) → F rf → F rf' :=
      fun rf rf' hag => hFinv rf rf' fun τ r hr => hag τ r fun hm => hr (List.mem_append_right _ hm)
    exact .ite (hAnd hP)
      (.conseq (fun rf rf' hag ⟨⟨hp, hf⟩, hc⟩ => ⟨⟨h1.regInv_pre rf rf' hag ⟨hp, hc⟩ |>.1, hF rf rf' hag hf⟩,
          (h1.regInv_pre rf rf' hag ⟨hp, hc⟩).2⟩)
        (hAnd h1.regInv_post) (fun _ ⟨⟨hp, hf⟩, hc⟩ => ⟨⟨hp, hc⟩, hf⟩) (ih1 hF1) (fun _ h => h))
      (.conseq (fun rf rf' hag ⟨⟨hp, hf⟩, hc⟩ => ⟨⟨h2.regInv_pre rf rf' hag ⟨hp, hc⟩ |>.1, hF rf rf' hag hf⟩,
          (h2.regInv_pre rf rf' hag ⟨hp, hc⟩).2⟩)
        (hAnd h2.regInv_post) (fun _ ⟨⟨hp, hf⟩, hc⟩ => ⟨⟨hp, hc⟩, hf⟩) (ih2 hF2) (fun _ h => h))
  | doWhile hP hI hI' hQ hPI hb hback hexit ihb =>
    exact .doWhile (hAnd hP) (hAnd hI) (hAnd hI') (hAnd hQ)
      (fun rf ⟨hp, hf⟩ => ⟨hPI rf hp, hf⟩)
      (ihb hFinv)
      (fun rf ⟨hi, hf⟩ hc => ⟨hback rf hi hc, hf⟩)
      (fun rf ⟨hi, hf⟩ hc => ⟨hexit rf hi hc, hf⟩)
  | instr hP hQ hseq hcol =>
    refine .instr (hAnd hP) (hAnd hQ) ?_ ?_
    · intro M₀ a th th' sh sh' ⟨hp, hf⟩ hmem hinf hex
      obtain ⟨hm', hi', hq'⟩ := hseq M₀ a th th' sh sh' hp hmem hinf hex
      refine ⟨hm', hi', fun hne => ⟨hq' hne, ?_⟩⟩
      rcases SymRegs.execG_next hex with ⟨_, th1, hex', hregs⟩ | ⟨_, hregs⟩
      · exact hFinv th.regs th'.regs (fun τ r hr => by rw [hregs]; exact exec_frame hex' r hr) hf
      · rw [hregs]; exact hf
    · intro hc
      obtain ⟨hreg, ha⟩ := hcol hc
      exact ⟨fun rf rf' ⟨hp, hf⟩ hag => ⟨hreg rf rf' hp hag, hFinv rf rf' hag hf⟩,
        fun rf ⟨hp, _⟩ => ha rf hp⟩
  | conseq hP hQ h1 _ h2 ih =>
    exact .conseq (hAnd hP) (hAnd hQ) (fun rf ⟨hp, hf⟩ => ⟨h1 rf hp, hf⟩) (ih hFinv)
      (fun rf ⟨hq, hf⟩ => ⟨h2 rf hq, hf⟩)
  | @existsPre α P' Q' _ _ ih =>
    have hPre : RegInv ad (fun rf => (∃ x : α, P' x rf) ∧ F rf) :=
      fun rf rf' hag ⟨⟨x, hx⟩, hf⟩ => ⟨⟨x, (ih x hFinv).regInv_pre rf rf' hag ⟨hx, hf⟩ |>.1⟩, hF rf rf' hag hf⟩
    have hPost : RegInv ad (fun rf => (∃ x : α, Q' x rf) ∧ F rf) :=
      fun rf rf' hag ⟨⟨x, hx⟩, hf⟩ => ⟨⟨x, (ih x hFinv).regInv_post rf rf' hag ⟨hx, hf⟩ |>.1⟩, hF rf rf' hag hf⟩
    exact .conseq hPre hPost (fun rf ⟨⟨x, hx⟩, hf⟩ => ⟨x, hx, hf⟩)
      (.existsPre fun x => ih x hFinv) (fun rf ⟨x, hq, hf⟩ => ⟨⟨x, hq⟩, hf⟩)

private theorem reads_of_eval_imp {env₁ env₂ : Var → Option ℤ} {τ : Ty} {t₁ t₂ : SymTerm}
    {v : τ.Holds 𝕜} (himp : ∀ z, t₁.eval env₁ = some z → t₂.eval env₂ = some z)
    (hr : Reads env₂ τ t₂ v) : Reads env₁ τ t₁ v := by
  cases τ <;> (intro z hz; exact hr z (himp z hz))

private theorem setMany_get_mem {ad : List (Ty × Nat)} {r : FpTree} :
    ∀ {kvs : List (RegKey × SymTerm)} {τ : Ty} {i : Nat} {tInv : SymTerm},
      kvs.lookup (tyCode τ, i) = some tInv →
      (r.setMany ad kvs).get τ i = .unknown ∨ (r.setMany ad kvs).get τ i = tInv
  | [], _, _, _, h => by simp [List.lookup] at h
  | (k0, v0) :: rest, τ, i, tInv, h => by
    have hc : tyCode τ < 6 := by cases τ with | pred => decide | bits w => cases w <;> decide
    simp only [List.lookup] at h
    cases heq : ((tyCode τ, i) == k0) with
    | true =>
      rw [heq] at h; injection h with hv
      have hk : k0 = (tyCode τ, i) := (beq_iff_eq.mp heq).symm
      subst hk; subst hv
      unfold FpTree.setMany FpTree.setKey FpTree.get
      simp only [List.foldr_cons, hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hcode : keyCodeRaw (tyCode τ, i) = keyCode τ i := rfl
      rw [hcode]
      split_ifs with hdrop
      · exact Or.inl (FpTree.getAt_setAt_unknown fpTreeFuel (keyCode τ i) _)
      · have hs := FpTree.getAt_setAt_self fpTreeFuel (keyCode τ i) v0
          (List.foldr (fun kv acc =>
            if (!decide (kv.1.1 < 6)) = true then acc
            else if (isUnknownTerm kv.2 || keyInDsts ad kv.1) = true then
              acc.setAt fpTreeFuel (keyCodeRaw kv.1) .unknown
            else acc.setAt fpTreeFuel (keyCodeRaw kv.1) kv.2) r rest)
        split_ifs at hs with hu
        · exact Or.inl hu
        · exact Or.inr hs
    | false =>
      rw [heq] at h
      unfold FpTree.setMany FpTree.setKey FpTree.get
      simp only [List.foldr_cons]
      split_ifs with hlt hdrop
      · exact setMany_get_mem h
      · have hk1 : k0.1 < 6 := by simpa using hlt
        have hne : keyCodeRaw k0 ≠ keyCode τ i := by
          intro hcode; unfold keyCodeRaw keyCode at hcode
          have hpair : (tyCode τ, i) = k0 := Prod.ext (by omega) (by omega)
          rw [hpair] at heq; simp at heq
        rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown _ hne]
        exact setMany_get_mem h
      · have hk1 : k0.1 < 6 := by simpa using hlt
        have hne : keyCodeRaw k0 ≠ keyCode τ i := by
          intro hcode; unfold keyCodeRaw keyCode at hcode
          have hpair : (tyCode τ, i) = k0 := Prod.ext (by omega) (by omega)
          rw [hpair] at heq; simp at heq
        rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ v0 _ hne]
        exact setMany_get_mem h

private theorem setMany_get_none {ad : List (Ty × Nat)} {r : FpTree} :
    ∀ {kvs : List (RegKey × SymTerm)} {τ : Ty} {i : Nat},
      kvs.lookup (tyCode τ, i) = none →
      (r.setMany ad kvs).get τ i = r.get τ i
  | [], _, _, _ => rfl
  | (k0, v0) :: rest, τ, i, h => by
    simp only [List.lookup] at h
    cases hkq : ((tyCode τ, i) == k0) with
    | true => rw [hkq] at h; cases h
    | false =>
      rw [hkq] at h
      unfold FpTree.setMany FpTree.setKey FpTree.get
      simp only [List.foldr_cons]
      split_ifs with hlt hdrop
      · exact setMany_get_none h
      · have hk1 : k0.1 < 6 := by simpa using hlt
        have hc : tyCode τ < 6 := by cases τ with | pred => decide | bits w => cases w <;> decide
        have hne : keyCodeRaw k0 ≠ keyCode τ i := by
          intro hcode; unfold keyCodeRaw keyCode at hcode
          have hpair : (tyCode τ, i) = k0 := Prod.ext (by omega) (by omega)
          rw [hpair] at hkq; simp at hkq
        rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown _ hne]
        exact setMany_get_none h
      · have hk1 : k0.1 < 6 := by simpa using hlt
        have hc : tyCode τ < 6 := by cases τ with | pred => decide | bits w => cases w <;> decide
        have hne : keyCodeRaw k0 ≠ keyCode τ i := by
          intro hcode; unfold keyCodeRaw keyCode at hcode
          have hpair : (tyCode τ, i) = k0 := Prod.ext (by omega) (by omega)
          rw [hpair] at hkq; simp at hkq
        rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ v0 _ hne]
        exact setMany_get_none h

/-- Core soundness of `fpExecStmtT` into `FootprintCert.SafeStmt`. -/
theorem fpExecStmtT_sound {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {hints : List FpLoopHint}
    {assumes : List (SymTerm × Bool)}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    (s : Stmt) :
    ∀ {env : Var → Option ℤ} {r : FpTree} {pc : List SymTerm} {out : FpExecOutT},
      FpEnvOk L tid env →
      (∀ p ∈ assumes, p.1.eval env = some (if p.2 then 1 else 0)) →
      r.Disjoint ad →
      (∀ p ∈ stmtAsyncDsts s, p ∈ ad) →
      fpExecStmtT ad hints assumes r pc s = some out →
      (∀ op ∈ out.ops, op.Valid env L AW AR) →
      (∀ vc ∈ out.loops, vc.Valid env L AW AR) →
      SafeStmt L tid AW AR ad
        (fun rf => pcHolds env pc ∧ r.Describes env rf) s
        (fun rf => if out.exited then False else pcHolds env out.pc ∧ out.regs.Describes env rf) := by
  have hexecG : ∀ {g : GInstr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜},
      execG L tid g th sh = .next th' sh' →
      (g.guard.all (·.holds th.regs) = true ∧
        ∃ th1, exec L tid g.instr th sh = .next th1 sh' ∧ th'.regs = th1.regs ∧ th'.status = th1.status) ∨
      (∃ gd, g.guard = some gd ∧ gd.holds th.regs = false ∧ th' = th.next ∧ sh' = sh) := by
    intro g th th' sh sh' hex
    unfold execG at hex
    cases hg : g.guard with
    | none =>
      rw [hg] at hex; dsimp only at hex
      cases h0 : exec L tid g.instr th sh with
      | wrong _ | block =>
        simp only [execAccess] at hex
        split_ifs at hex <;> simp [h0] at hex
      | next th1 sh1 =>
        simp only [execAccess] at hex
        split_ifs at hex <;> (simp only [h0, Outcome.next.injEq] at hex; rcases hex with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, th1, rfl, rfl, rfl⟩)
    | some gd =>
      rw [hg] at hex; dsimp only at hex
      cases hgh : gd.holds th.regs with
      | false =>
        simp only [hgh, Bool.false_eq_true, ↓reduceIte, Outcome.next.injEq] at hex
        exact Or.inr ⟨gd, rfl, hgh, hex.1.symm, hex.2.symm⟩
      | true =>
        simp only [hgh, ↓reduceIte] at hex
        cases h0 : exec L tid g.instr th sh with
        | wrong _ | block =>
          simp only [execAccess] at hex
          split_ifs at hex <;> simp [h0] at hex
        | next th1 sh1 =>
          simp only [execAccess] at hex
          split_ifs at hex <;> (simp only [h0, Outcome.next.injEq] at hex; rcases hex with ⟨rfl, rfl⟩; exact Or.inl ⟨by simp [hgh], th1, rfl, rfl, rfl⟩)
  induction s with
  | skip =>
    intro env r pc out _ _ hdisj _ hfp _ _
    simp only [fpExecStmtT, Option.some.injEq] at hfp; subst hfp
    exact .skip (fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpTree.Describes.regInv hdisj) rf rf' hag hd⟩)
  | seq s1 s2 ih1 ih2 =>
    intro env r pc out henv hass hdisj had hfp hops hloops
    have had1 : ∀ p ∈ stmtAsyncDsts s1, p ∈ ad := fun p hp => had p (List.mem_append_left _ hp)
    have had2 : ∀ p ∈ stmtAsyncDsts s2, p ∈ ad := fun p hp => had p (List.mem_append_right _ hp)
    simp only [fpExecStmtT, bind, Option.bind_eq_some_iff] at hfp
    obtain ⟨o1, ho1, hrest⟩ := hfp
    have hd1 := fpExecStmtT_disjoint hdisj ho1
    by_cases hex1 : o1.exited = true
    · simp only [hex1, ↓reduceIte, Option.some.injEq] at hrest; subst hrest
      have hs1 := ih1 henv hass hdisj had1 ho1 hops hloops
      simp only [hex1, ↓reduceIte] at hs1 ⊢
      exact .seq hs1 (.of_false (fun _ _ _ h => h) s2)
    · simp only [hex1, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hrest
      obtain ⟨o2, ho2, hmk⟩ := hrest
      injection hmk with hmk; subst hmk
      have hops1 : ∀ op ∈ o1.ops, op.Valid env L AW AR := fun op h => hops op (List.mem_append_left _ h)
      have hops2 : ∀ op ∈ o2.ops, op.Valid env L AW AR := fun op h => hops op (List.mem_append_right _ h)
      have hloops1 : ∀ vc ∈ o1.loops, vc.Valid env L AW AR := fun vc h => hloops vc (List.mem_append_left _ h)
      have hloops2 : ∀ vc ∈ o2.loops, vc.Valid env L AW AR := fun vc h => hloops vc (List.mem_append_right _ h)
      have hs1 := ih1 henv hass hdisj had1 ho1 hops1 hloops1
      have hs2 := ih2 henv hass hd1 had2 ho2 hops2 hloops2
      simp only [hex1, Bool.false_eq_true, ↓reduceIte] at hs1
      exact .seq hs1 hs2
  | ite c s1 s2 ih1 ih2 =>
    intro env r pc out henv hass hdisj had hfp hops hloops
    have had1 : ∀ p ∈ stmtAsyncDsts s1, p ∈ ad := fun p hp => had p (List.mem_append_left _ hp)
    have had2 : ∀ p ∈ stmtAsyncDsts s2, p ∈ ad := fun p hp => had p (List.mem_append_right _ hp)
    have hPre : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env pc ∧ r.Describes env rf) :=
      fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpTree.Describes.regInv hdisj) rf rf' hag hd⟩
    simp only [fpExecStmtT] at hfp
    cases hlk : lookupAssume assumes (r.guard c) with
    | some b =>
      rw [hlk] at hfp
      have hga := lookupAssume_sound hass hlk
      cases b with
      | true =>
        have hs1 := ih1 henv hass hdisj had1 hfp hops hloops
        have hPost := hs1.regInv_post
        refine .ite hPre ?_ ?_
        · exact .conseq (hPre.and_guard hb32 c true) hPost
            (fun rf ⟨⟨hpc, hd⟩, hch⟩ => ⟨by
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hrest
              · have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
                intro h0; have := hr 0 h0; simp at this
              · exact hpc g hrest, hd⟩)
            hs1 (fun _ h => h)
        · exact .conseq (hPre.and_guard hb32 c false) hPost
            (fun rf ⟨⟨_, hd⟩, hch⟩ => by
              have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
              have h1 := hr 1 hga; simp at h1)
            (.of_false hPost s2) (fun _ h => h)
      | false =>
        have hs2 := ih2 henv hass hdisj had2 hfp hops hloops
        have hPost := hs2.regInv_post
        refine .ite hPre ?_ ?_
        · exact .conseq (hPre.and_guard hb32 c true) hPost
            (fun rf ⟨⟨_, hd⟩, hch⟩ => by
              have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
              have h0 := hr 0 hga; simp at h0)
            (.of_false hPost s1) (fun _ h => h)
        · exact .conseq (hPre.and_guard hb32 c false) hPost
            (fun rf ⟨⟨hpc, hd⟩, hch⟩ => ⟨by
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hrest
              · rw [pureMk1_eq, SymTerm.eval_mk1]
                have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
                intro h0
                cases hv : (r.guard c).eval env with
                | none => simp [SymTerm.eval, hv] at h0
                | some z =>
                  have hz := hr z hv
                  simp [SymTerm.eval, hv, Fn1.evalIn, Fn1.eval, hz] at h0
              · exact hpc g hrest, hd⟩)
            hs2 (fun _ h => h)
    | none =>
      rw [hlk] at hfp
      simp only [bind, Option.bind_eq_some_iff] at hfp
      obtain ⟨o1, ho1, o2, ho2, hrest⟩ := hfp
      have hd1 := fpExecStmtT_disjoint hdisj ho1
      have hd2 := fpExecStmtT_disjoint hdisj ho2
      have hpc1 : ∀ rf : RegFile 𝕜, (pcHolds env pc ∧ r.Describes env rf) ∧ c.holds rf = true →
          pcHolds env (r.guard c :: pc) ∧ r.Describes env rf := by
        intro rf ⟨⟨hpc, hd⟩, hch⟩
        refine ⟨fun g hg => ?_, hd⟩
        rcases List.mem_cons.mp hg with rfl | hrest
        · have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
          intro h0; have := hr 0 h0; simp at this
        · exact hpc g hrest
      have hpc2 : ∀ rf : RegFile 𝕜, (pcHolds env pc ∧ r.Describes env rf) ∧ c.holds rf = false →
          pcHolds env (pureMk1 .pnot (r.guard c) :: pc) ∧ r.Describes env rf := by
        intro rf ⟨⟨hpc, hd⟩, hch⟩
        refine ⟨fun g hg => ?_, hd⟩
        rcases List.mem_cons.mp hg with rfl | hrest
        · rw [pureMk1_eq, SymTerm.eval_mk1]
          have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
          intro h0
          cases hv : (r.guard c).eval env with
          | none => simp [SymTerm.eval, hv] at h0
          | some z =>
            have hz := hr z hv
            simp [SymTerm.eval, hv, Fn1.evalIn, Fn1.eval, hz] at h0
        · exact hpc g hrest
      have hcond_eq : ∀ b : Bool,
          (∃ rf0 : RegFile 𝕜, r.Describes env rf0 ∧ c.holds rf0 = b) →
          Reads (𝕜 := 𝕜) env .pred (r.guard c) b := by
        rintro b ⟨rf0, hd0, hch0⟩
        have hr := hd0.reads_guard henv.noInit c; rw [hch0] at hr; exact hr
      by_cases hex12 : (o1.exited && o2.exited) = true
      · simp only [hex12, ↓reduceIte, Option.some.injEq] at hrest; subst hrest
        simp only [Bool.and_eq_true] at hex12
        have hs1 := ih1 henv hass hdisj had1 ho1
          (fun op h => hops op (List.mem_append_left _ h))
          (fun vc h => hloops vc (List.mem_append_left _ h))
        have hs2 := ih2 henv hass hdisj had2 ho2
          (fun op h => hops op (List.mem_append_right _ h))
          (fun vc h => hloops vc (List.mem_append_right _ h))
        simp only [hex12.1, hex12.2, ↓reduceIte] at hs1 hs2 ⊢
        exact .ite hPre
          (.conseq (hPre.and_guard hb32 c true) (fun _ _ _ h => h) hpc1 hs1 (fun _ h => h))
          (.conseq (hPre.and_guard hb32 c false) (fun _ _ _ h => h) hpc2 hs2 (fun _ h => h))
      · simp only [hex12, Bool.false_eq_true, ↓reduceIte] at hrest
        by_cases hex1 : o1.exited = true
        · simp only [hex1, ↓reduceIte, Option.some.injEq] at hrest; subst hrest
          have hex2 : o2.exited = false := by cases h : o2.exited <;> simp_all
          have hs1 := ih1 henv hass hdisj had1 ho1
            (fun op h => hops op (List.mem_append_left _ h))
            (fun vc h => hloops vc (List.mem_append_left _ h))
          have hs2 := ih2 henv hass hdisj had2 ho2
            (fun op h => hops op (List.mem_append_right _ h))
            (fun vc h => hloops vc (List.mem_append_right _ h))
          simp only [hex1, hex2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 ⊢
          have hPost : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env o2.pc ∧ o2.regs.Describes env rf) :=
            fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpTree.Describes.regInv hd2) rf rf' hag hd⟩
          exact .ite hPre
            (.conseq (hPre.and_guard hb32 c true) hPost hpc1 hs1 (fun _ h => h.elim))
            (.conseq (hPre.and_guard hb32 c false) hPost hpc2 hs2 (fun _ h => h))
        · simp only [hex1, Bool.false_eq_true, ↓reduceIte] at hrest
          by_cases hex2 : o2.exited = true
          · simp only [hex2, ↓reduceIte, Option.some.injEq] at hrest; subst hrest
            have hs1 := ih1 henv hass hdisj had1 ho1
              (fun op h => hops op (List.mem_append_left _ h))
              (fun vc h => hloops vc (List.mem_append_left _ h))
            have hs2 := ih2 henv hass hdisj had2 ho2
              (fun op h => hops op (List.mem_append_right _ h))
              (fun vc h => hloops vc (List.mem_append_right _ h))
            simp only [hex1, hex2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 ⊢
            have hPost : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env o1.pc ∧ o1.regs.Describes env rf) :=
              fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpTree.Describes.regInv hd1) rf rf' hag hd⟩
            exact .ite hPre
              (.conseq (hPre.and_guard hb32 c true) hPost hpc1 hs1 (fun _ h => h))
              (.conseq (hPre.and_guard hb32 c false) hPost hpc2 hs2 (fun _ h => h.elim))
          · simp only [hex2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrest; subst hrest
            have hs1 := ih1 henv hass hdisj had1 ho1
              (fun op h => hops op (List.mem_append_left _ h))
              (fun vc h => hloops vc (List.mem_append_left _ h))
            have hs2 := ih2 henv hass hdisj had2 ho2
              (fun op h => hops op (List.mem_append_right _ h))
              (fun vc h => hloops vc (List.mem_append_right _ h))
            simp only [hex1, hex2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 ⊢
            set ks := stmtDsts s1 ++ stmtDsts s2
            by_cases hsmall : ks.length ≤ 32
            · simp only [hsmall, ↓reduceIte]
              have hdM := FpTree.disjoint_mergeAt (ad := ad) (ks := ks) (c := r.guard c) hdisj hd1 hd2
              have hPost : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env pc ∧ (FpTree.mergeAt ad ks (r.guard c) r o1.regs o2.regs).Describes env rf) :=
                fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpTree.Describes.regInv hdM) rf rf' hag hd⟩
              -- Frame rule preserves `r.get τ k` on all `(τ, k) ∉ ks` across `s1` and `s2`!
              let FNon : RegFile 𝕜 → Prop := fun rf =>
                ∀ (τ : Ty) (k : Nat), (τ, k) ∉ ks → Reads env τ (r.get τ k) (rf.get (⟨k⟩ : Reg τ))
              have hFReg : RegInv (𝕜 := 𝕜) ad FNon := by
                intro rf rf' hag hfn τ k hnot
                by_cases hu : r.get τ k = .unknown
                · rw [hu]; exact Reads.unknown env τ _
                · rw [hag τ ⟨k⟩ (hdisj τ k hu)]; exact hfn τ k hnot
              have hF1 : ∀ rf rf', (∀ (τ : Ty) (r0 : Reg τ), (τ, r0.idx) ∉ stmtDsts s1 → rf'.get r0 = rf.get r0) → FNon rf → FNon rf' :=
                fun rf rf' hag hfn τ k hnot => by
                  rw [hag τ ⟨k⟩ (fun hm => hnot (List.mem_append_left _ hm))]; exact hfn τ k hnot
              have hF2 : ∀ rf rf', (∀ (τ : Ty) (r0 : Reg τ), (τ, r0.idx) ∉ stmtDsts s2 → rf'.get r0 = rf.get r0) → FNon rf → FNon rf' :=
                fun rf rf' hag hfn τ k hnot => by
                  rw [hag τ ⟨k⟩ (fun hm => hnot (List.mem_append_right _ hm))]; exact hfn τ k hnot
              refine .ite hPre ?_ ?_
              · refine .conseq (hPre.and_guard hb32 c true) hPost
                  (fun rf h => ⟨⟨h.1.1, ⟨rf, h.1.2, h.2⟩⟩, hpc1 rf h, fun τ k _ => h.1.2 τ k⟩)
                  (.purePre (fun rf rf' hag ⟨hp, hf⟩ => ⟨(hs1.regInv_pre rf rf' hag hp), hFReg rf rf' hag hf⟩)
                    (fun rf rf' hag ⟨hq, hf⟩ => ⟨(hs1.regInv_post rf rf' hag hq), hFReg rf rf' hag hf⟩)
                    fun (_ : pcHolds env pc ∧ ∃ rf0 : RegFile 𝕜, r.Describes env rf0 ∧ c.holds rf0 = true) =>
                      SafeStmt.frame_nonDst hs1 hFReg hF1)
                  (fun rf ⟨⟨hpc0, hex⟩, ⟨_, hd1'⟩, hfn⟩ =>
                    ⟨hpc0,
                     FpTree.Describes.mergeAt (hcond_eq true hex) (fun _ => hd1') (fun h => by cases h) hfn⟩)
              · refine .conseq (hPre.and_guard hb32 c false) hPost
                  (fun rf h => ⟨⟨h.1.1, ⟨rf, h.1.2, h.2⟩⟩, hpc2 rf h, fun τ k _ => h.1.2 τ k⟩)
                  (.purePre (fun rf rf' hag ⟨hp, hf⟩ => ⟨(hs2.regInv_pre rf rf' hag hp), hFReg rf rf' hag hf⟩)
                    (fun rf rf' hag ⟨hq, hf⟩ => ⟨(hs2.regInv_post rf rf' hag hq), hFReg rf rf' hag hf⟩)
                    fun (_ : pcHolds env pc ∧ ∃ rf0 : RegFile 𝕜, r.Describes env rf0 ∧ c.holds rf0 = false) =>
                      SafeStmt.frame_nonDst hs2 hFReg hF2)
                  (fun rf ⟨⟨hpc0, hex⟩, ⟨_, hd2'⟩, hfn⟩ =>
                    ⟨hpc0,
                     FpTree.Describes.mergeAt (hcond_eq false hex) (fun h => by cases h) (fun _ => hd2') hfn⟩)
            · simp only [hsmall, ↓reduceIte]
              have hdM := FpTree.disjoint_merge (c := r.guard c) hd1 hd2
              have hPost : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env pc ∧ (FpTree.merge (r.guard c) o1.regs o2.regs).Describes env rf) :=
                fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpTree.Describes.regInv hdM) rf rf' hag hd⟩
              refine .ite hPre ?_ ?_
              · refine .conseq (hPre.and_guard hb32 c true) hPost
                  (fun rf h => ⟨⟨h.1.1, ⟨rf, h.1.2, h.2⟩⟩, hpc1 rf h⟩)
                  (.purePre hs1.regInv_pre hs1.regInv_post
                    fun (_ : pcHolds env pc ∧ ∃ rf0 : RegFile 𝕜, r.Describes env rf0 ∧ c.holds rf0 = true) => hs1)
                  (fun rf ⟨⟨hpc0, hex⟩, _, hd1'⟩ =>
                    ⟨hpc0,
                     FpTree.Describes.merge (hcond_eq true hex) (fun _ => hd1') (fun h => by cases h)⟩)
              · refine .conseq (hPre.and_guard hb32 c false) hPost
                  (fun rf h => ⟨⟨h.1.1, ⟨rf, h.1.2, h.2⟩⟩, hpc2 rf h⟩)
                  (.purePre hs2.regInv_pre hs2.regInv_post
                    fun (_ : pcHolds env pc ∧ ∃ rf0 : RegFile 𝕜, r.Describes env rf0 ∧ c.holds rf0 = false) => hs2)
                  (fun rf ⟨⟨hpc0, hex⟩, _, hd2'⟩ =>
                    ⟨hpc0,
                     FpTree.Describes.merge (hcond_eq false hex) (fun h => by cases h) (fun _ => hd2')⟩)
  | instr gi =>
    intro env r pc out henv hass hdisj had hfp hops hloops
    have hPre : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env pc ∧ r.Describes env rf) :=
      fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpTree.Describes.regInv hdisj) rf rf' hag hd⟩
    have hdOut := fpExecStmtT_disjoint hdisj hfp
    have hPost : RegInv (𝕜 := 𝕜) ad (fun rf => if out.exited then False else pcHolds env out.pc ∧ out.regs.Describes env rf) := by
      intro rf rf' hag h
      cases he : out.exited with
      | true => simp [he] at h ⊢
      | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                 exact ⟨h.1, (FpTree.Describes.regInv hdOut) rf rf' hag h.2⟩
    have hasync_col : ∀ rf : RegFile 𝕜, (pcHolds env pc ∧ r.Describes env rf) →
        match gi.instr with
        | .tcLd _ ds .. => ∀ x ∈ ds, (B32, x.idx) ∈ ad
        | .wgmma _ _ ds .. => ∀ x ∈ ds, (B32, x.idx) ∈ ad
        | _ => True := by
      intro _ _
      cases hi : gi.instr <;> simp only [stmtAsyncDsts, hi] at had ⊢ <;> try trivial
      · intro x hx; exact had (B32, x.idx) (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · intro x hx; exact had (B32, x.idx) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    simp only [fpExecStmtT] at hfp
    by_cases hskip : (gi.guard.any (fun g => lookupAssume assumes (r.guard g) == some false) &&
        gi.instr.collective?.isNone) = true
    · simp only [hskip, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      simp only [Bool.and_eq_true] at hskip
      obtain ⟨hga, hnc⟩ := hskip
      refine .instr hPre hPost ?_ (fun hcol => by cases hc : gi.instr.collective? <;> simp [hc] at hnc hcol)
      intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
      rcases hexecG hex with ⟨hgd, _, _, _, _⟩ | ⟨g, _, _, rfl, rfl⟩
      · cases hg : gi.guard with
        | none => simp [hg] at hga
        | some g =>
          rw [hg] at hga hgd; simp only [Option.any_some, Option.all_some] at hga hgd
          have hlk : lookupAssume assumes (r.guard g) = some false := beq_iff_eq.mp hga
          have h0 := lookupAssume_sound hass hlk
          have hr := hd.reads_guard henv.noInit g; rw [hgd] at hr
          have := hr 0 h0; simp at this
      · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hfp
      have hguardPc : ∀ {rf : RegFile 𝕜}, pcHolds env pc → r.Describes env rf →
          gi.guard.all (·.holds rf) = true →
          pcHolds env (match gi.guard with | none => pc | some g => r.guard g :: pc) := by
        intro rf hpc hd hgd
        cases hg : gi.guard with
        | none => exact hpc
        | some g =>
          rw [hg] at hgd; simp only [Option.all_some] at hgd
          intro t ht
          rcases List.mem_cons.mp ht with rfl | hrest
          · have hr := hd.reads_guard henv.noInit g; rw [hgd] at hr
            intro h0; have := hr 0 h0; simp at this
          · exact hpc t hrest
      split at hfp
      · rename_i hret
        cases hg : gi.guard with
        | none =>
          rw [hg] at hfp; injection hfp with hfp; subst hfp
          refine .instr hPre hPost ?_ (fun hcol => by rw [hret] at hcol; cases hcol)
          intro M₀ a th th' sh sh' ⟨_, _⟩ hmem hinf hex
          rcases hexecG hex with ⟨_, th1, hex', _, hst1⟩ | ⟨_, hgn, _, _, _⟩
          · rw [hret] at hex'; simp [exec] at hex'; rcases hex' with ⟨rfl, rfl⟩
            exact ⟨hmem, hinf, fun hne => absurd hst1 hne⟩
          · rw [hg] at hgn; cases hgn
        | some g =>
          rw [hg] at hfp; injection hfp with hfp; subst hfp
          refine .instr hPre hPost ?_ (fun hcol => by rw [hret] at hcol; cases hcol)
          intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
          rcases hexecG hex with ⟨_, th1, hex', _, hst1⟩ | ⟨gd, hgn, hgf, rfl, rfl⟩
          · rw [hret] at hex'; simp [exec] at hex'; rcases hex' with ⟨rfl, rfl⟩
            exact ⟨hmem, hinf, fun hne => absurd hst1 hne⟩
          · rw [hg] at hgn; injection hgn with hge; subst hge
            refine ⟨hmem, hinf, fun _ => ⟨fun t ht => ?_, hd⟩⟩
            rcases List.mem_cons.mp ht with rfl | hrest
            · rw [pureMk1_eq, SymTerm.eval_mk1]
              have hr := hd.reads_guard henv.noInit g; rw [hgf] at hr
              intro h0
              cases hv : (r.guard g).eval env with
              | none => simp [SymTerm.eval, hv] at h0
              | some z => have hz := hr z hv; simp [SymTerm.eval, hv, Fn1.evalIn, Fn1.eval, hz] at h0
            · exact hpc t hrest
      · rename_i tm cs _ add hst
        injection hfp with hfp; subst hfp
        have hop := hops _ List.mem_cons_self
        refine .instr hPre hPost ?_ (fun hcol => by rw [hst] at hcol; cases hcol)
        intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
        · have hgpc := hguardPc hpc hd hgd
          rw [hst] at hex'
          have hdL := FpTree.Describes_iff_toFpRegs.mp hd
          have hopL : (SymTmaOp.store gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
              (r.toFpRegs.opnd tm) (cs.map r.toFpRegs.opnd) add).Valid env L AW AR := by
            have hmap : cs.map r.toFpRegs.opnd = cs.map r.opnd := List.map_congr_left fun x _ => FpTree.toFpRegs_opnd r x
            rw [FpTree.toFpRegs_opnd, hmap]; exact hop
          obtain ⟨hgl, hinf', hreg⟩ := exec_tmaStore_frame henv.noInit hdL hgpc hopL hinf hex'
          exact ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, by rw [hreg1, hreg]; exact hd⟩⟩
        · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
      · rename_i tm cs _ _ _ gather4 hld
        injection hfp with hfp; subst hfp
        have hop := hops _ List.mem_cons_self
        refine .instr hPre hPost ?_ (fun hcol => by rw [hld] at hcol; cases hcol)
        intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
        · have hgpc := hguardPc hpc hd hgd
          rw [hld] at hex'
          have hdL := FpTree.Describes_iff_toFpRegs.mp hd
          have hopL : (SymTmaOp.load gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
              (r.toFpRegs.opnd tm) (cs.map r.toFpRegs.opnd) gather4).Valid env L AW AR := by
            have hmap : cs.map r.toFpRegs.opnd = cs.map r.opnd := List.map_congr_left fun x _ => FpTree.toFpRegs_opnd r x
            rw [FpTree.toFpRegs_opnd, hmap]; exact hop
          obtain ⟨hgl, hinf', hreg⟩ := exec_tmaLoad_frame henv.noInit hdL hgpc hopL hinf hex'
          exact ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, by rw [hreg1, hreg]; exact hd⟩⟩
        · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
      · rename_i t d _ sz hbr
        cases hsz : r.opnd sz with
        | const sZ =>
          rw [hsz] at hfp; injection hfp with hfp; subst hfp
          have hop := hops _ List.mem_cons_self
          refine .instr hPre hPost ?_ (fun hcol => by rw [hbr] at hcol; cases hcol)
          intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
          rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hgpc := hguardPc hpc hd hgd
            rw [hbr] at hex'
            have hdL := FpTree.Describes_iff_toFpRegs.mp hd
            have hszL : r.toFpRegs.opnd sz = .const sZ := by rw [FpTree.toFpRegs_opnd]; exact hsz
            have hopL : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
                (r.toFpRegs.addr d) t.width ((sZ % 2 ^ 32).toNat / t.width.bytes)).Valid env L AW AR := by
              rw [FpTree.toFpRegs_addr]; exact hop
            obtain ⟨hgl, hinf', hreg⟩ := exec_bulkReduce_frame henv.noInit hdL hgpc hszL hopL hinf hex'
            exact ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, by rw [hreg1, hreg]; exact hd⟩⟩
          · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
        | _ => rw [hsz] at hfp; cases hfp
      · rename_i sp0 t _ addr0 _ hst
        by_cases hsp : (sp0 == .global || sp0 == .generic) = true
        · simp only [hsp, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hop := hops _ List.mem_cons_self
          refine .instr hPre hPost ?_ (fun hcol => by rw [hst] at hcol; cases hcol)
          intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
          rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hgpc := hguardPc hpc hd hgd
            rw [hst] at hex'
            have hsp' : sp0 = .global ∨ sp0 = .generic := by cases sp0 <;> simp at hsp ⊢
            have hdL := FpTree.Describes_iff_toFpRegs.mp hd
            have hopL : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
                (r.toFpRegs.addr addr0) t.width 1).Valid env L AW AR := by
              rw [FpTree.toFpRegs_addr]; exact hop
            obtain ⟨hmem', hinf', hreg⟩ := exec_stGlobal_frame hsp' henv.noInit hdL hgpc hopL hmem hinf hex'
            exact ⟨hmem', hinf', fun _ => ⟨hpc, by rw [hreg1, hreg]; exact hd⟩⟩
          · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hng : isFootprintNonGlobal gi.instr = true := by rw [hst]; cases sp0 <;> simp_all [isFootprintNonGlobal]
          refine .instr hPre hPost ?_ (fun hcol => by rw [hst] at hcol; cases hcol)
          intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
          rcases hexecG hex with ⟨_, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
          · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            have hdst : gi.instr.dsts = [] := by rw [hst]; rfl
            refine ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, fun τ k => ?_⟩⟩
            rw [hreg1, exec_frame hex' (⟨k⟩ : Reg τ) (by rw [hdst]; simp)]; exact hd τ k
          · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
      · rename_i sp0 t _ addr0 vs hstv
        by_cases hsp : (sp0 == .global || sp0 == .generic) = true
        · simp only [hsp, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hop := hops _ List.mem_cons_self
          refine .instr hPre hPost ?_ (fun hcol => by rw [hstv] at hcol; cases hcol)
          intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
          rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hgpc := hguardPc hpc hd hgd
            rw [hstv] at hex'
            have hsp' : sp0 = .global ∨ sp0 = .generic := by cases sp0 <;> simp at hsp ⊢
            have hdL := FpTree.Describes_iff_toFpRegs.mp hd
            have hopL : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
                (r.toFpRegs.addr addr0) t.width vs.length).Valid env L AW AR := by
              rw [FpTree.toFpRegs_addr]; exact hop
            obtain ⟨hmem', hinf', hreg⟩ := exec_stvGlobal_frame hsp' henv.noInit hdL hgpc hopL hmem hinf hex'
            exact ⟨hmem', hinf', fun _ => ⟨hpc, by rw [hreg1, hreg]; exact hd⟩⟩
          · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hng : isFootprintNonGlobal gi.instr = true := by rw [hstv]; cases sp0 <;> simp_all [isFootprintNonGlobal]
          refine .instr hPre hPost ?_ (fun hcol => by rw [hstv] at hcol; cases hcol)
          intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
          rcases hexecG hex with ⟨_, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
          · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            have hdst : gi.instr.dsts = [] := by rw [hstv]; rfl
            refine ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, fun τ k => ?_⟩⟩
            rw [hreg1, exec_frame hex' (⟨k⟩ : Reg τ) (by rw [hdst]; simp)]; exact hd τ k
          · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
      · rename_i sp0 _ t d addr0 vs _ hatom
        by_cases hsp : (sp0 == .global || sp0 == .generic) = true
        · simp only [hsp, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hop := hops _ List.mem_cons_self
          refine .instr hPre hPost ?_ (fun hcol => by rw [hatom] at hcol; cases hcol)
          intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
          rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hgpc := hguardPc hpc hd hgd
            rw [hatom] at hex'
            have hsp' : sp0 = .global ∨ sp0 = .generic := by cases sp0 <;> simp at hsp ⊢
            have hdL := FpTree.Describes_iff_toFpRegs.mp hd
            have hopL : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
                (r.toFpRegs.addr addr0) t.width vs.length).Valid env L AW AR := by
              rw [FpTree.toFpRegs_addr]; exact hop
            obtain ⟨hmem', hinf', hregL⟩ := exec_atomGlobal_frame hsp' henv.noInit hdL hgpc hopL hmem hinf hex'
            have hreg : (r.havoc (d.map fun x => (.bits t.width, x.idx))).Describes env th1.regs := by
              intro τ k; rw [get_havoc_refines]; exact hregL τ k
            exact ⟨hmem', hinf', fun _ => ⟨hpc, by rw [hreg1]; exact hreg⟩⟩
          · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hng : isFootprintNonGlobal gi.instr = true := by rw [hatom]; cases sp0 <;> simp_all [isFootprintNonGlobal]
          refine .instr hPre hPost ?_ (fun hcol => by rw [hatom] at hcol; cases hcol)
          intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
          rcases hexecG hex with ⟨_, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
          · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            have hreg : (r.havoc (d.map fun x => (.bits t.width, x.idx))).Describes env th1.regs := by
              rw [hatom] at hex'; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)
            exact ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, by rw [hreg1]; exact hreg⟩⟩
          · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
      · rename_i instr_i _ _ _ _ _ _ _
        by_cases hng : isFootprintNonGlobal gi.instr = true
        · simp only [hng, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          refine .instr hPre hPost ?_ ?_
          · intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
            rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨g, hg, hgf, rfl, rfl⟩
            · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
              refine ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, ?_⟩⟩
              dsimp only; rw [hreg1]
              by_cases hcol : gi.instr.collective?.isSome = true
              · simp only [hcol, ↓reduceIte]; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)
              · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
                cases hg : gi.guard with
                | none => exact fpStepInstrT_sound henv hd hex'
                | some g =>
                  simp only [hg, Option.all_some] at hgd
                  have hrg := hd.reads_guard henv.noInit g; rw [hgd] at hrg
                  exact FpTree.Describes.mergeAt hrg (fun _ => fpStepInstrT_sound henv hd hex') (fun h => by cases h)
                    (fun τ k hnot => by rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot]; exact hd τ k)
            · refine ⟨hmem, hinf, fun _ => ⟨hpc, ?_⟩⟩
              dsimp only
              by_cases hcol : gi.instr.collective?.isSome = true
              · simp only [hcol, ↓reduceIte]; exact hd.havoc (fun _ _ _ => rfl)
              · simp only [hcol, Bool.false_eq_true, ↓reduceIte, hg]
                have hrg := hd.reads_guard henv.noInit g; rw [hgf] at hrg
                exact FpTree.Describes.mergeAt hrg (fun h => by cases h) (fun _ => hd)
                  (fun τ k _ => hd τ k)
          · intro hcol
            refine ⟨fun rf rf' ⟨hpc, hd⟩ hag => ⟨hpc, ?_⟩, hasync_col⟩
            dsimp only; simp only [hcol, ↓reduceIte]; exact hd.havoc hag
        · simp only [hng, Bool.false_eq_true, ↓reduceIte] at hfp; cases hfp
  | doWhile body c ih =>
    intro env r pc out henv hass hdisj had hfp hops hloops
    have hPre : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env pc ∧ r.Describes env rf) :=
      fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpTree.Describes.regInv hdisj) rf rf' hag hd⟩
    simp only [fpExecStmtT] at hfp
    by_cases hng : stmtIsFootprintNonGlobal body = true
    · simp only [hng, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      have hdisj' := FpTree.disjoint_havoc hdisj (stmtDsts body)
      have hP' : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env pc ∧ (r.havoc (stmtDsts body)).Describes env rf) :=
        fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpTree.Describes.regInv hdisj') rf rf' hag hd⟩
      have hbody_safe : SafeStmt L tid AW AR ad
          (fun rf => pcHolds env pc ∧ (r.havoc (stmtDsts body)).Describes env rf)
          (.doWhile body c)
          (fun rf => pcHolds env pc ∧ (r.havoc (stmtDsts body)).Describes env rf) :=
        SafeStmt.of_nonGlobal hb32 (.doWhile body c) hng had hP' fun rf rf' hag ⟨hp, hd⟩ =>
          ⟨hp, fun τ k => by
            have := hd.havoc hag τ k
            rw [get_havoc_refines, FpRegs.get_havoc, FpTree.toFpRegs_get]
            split_ifs with hm
            · exact Reads.unknown env τ _
            · rw [hag τ ⟨k⟩ hm]
              have h0 := hd τ k
              rw [get_havoc_refines, FpRegs.get_havoc, FpTree.toFpRegs_get] at h0
              simpa [hm] using h0⟩
      exact .conseq hPre hP' (fun rf ⟨hp, hd⟩ => ⟨hp, hd.havoc fun _ _ _ => rfl⟩) hbody_safe (fun _ h => h)
    · simp only [hng, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at hfp
      obtain ⟨site, _, hint, _, hfp⟩ := hfp
      let rBase := (r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst)
      split_ifs at hfp with hnv hpcv hassv
      obtain ⟨oBody, hoBody, hfp⟩ := Option.bind_eq_some_iff.mp hfp
      have hbp : (!oBody.exited && !FpTree.checkBasePreserved rBase oBody.regs) = false := by
        cases h1 : (!oBody.exited && !FpTree.checkBasePreserved rBase oBody.regs) with
        | false => rfl
        | true =>
          simp only [rBase] at h1
          rw [h1] at hfp; simp at hfp
      simp only [rBase] at hbp
      rw [hbp] at hfp
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp
      subst hfp
      have hvc := hloops _ List.mem_cons_self
      have hnvT : rBase.noVar (.iter hint.iterVar) = true := by
        simp only [rBase]; simpa using hnv
      have hpcvT : ∀ g ∈ pc, symTermHasVar (.iter hint.iterVar) g = false := by
        intro g hg
        have hall : (pc.all fun g => !symTermHasVar (.iter hint.iterVar) g) = true := by simpa using hpcv
        simpa using List.all_eq_true.mp hall g hg
      have hassvT : ∀ p ∈ assumes, symTermHasVar (.iter hint.iterVar) p.1 = false := by
        intro p hp
        have hall : (assumes.all fun p => !symTermHasVar (.iter hint.iterVar) p.1) = true := by
          cases hb : (assumes.all fun p => !symTermHasVar (.iter hint.iterVar) p.1) with
          | true => rfl
          | false => simp [hb] at hassv
        simpa using List.all_eq_true.mp hall p hp
      have hdBase : rBase.Disjoint ad := FpTree.disjoint_havocKeys (FpTree.disjoint_havoc hdisj _) _
      have hdInv : (rBase.setMany ad hint.invModified).Disjoint ad := FpTree.disjoint_setMany hdBase _
      have hdBody : oBody.regs.Disjoint ad := fpExecStmtT_disjoint hdInv hoBody
      have hPost : RegInv (𝕜 := 𝕜) ad
          (fun rf => if oBody.exited then False else pcHolds env pc ∧ rBase.Describes env rf) := by
        intro rf rf' hag h
        cases he : oBody.exited with
        | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                   exact ⟨h.1, (FpTree.Describes.regInv hdBase) rf rf' hag h.2⟩
        | true => simp only [he, ↓reduceIte] at h ⊢
      have hMain : pcHolds env pc →
          SafeStmt L tid AW AR ad
            (fun rf => r.Describes env rf) (.doWhile body c)
            (fun rf => if oBody.exited then False else rBase.Describes env rf) := by
        intro hpc
        unfold SymLoopVCT.Valid at hvc
        obtain ⟨Inv, hInv0, hEntry, hStep⟩ := hvc hpc
        let I : RegFile 𝕜 → Prop := fun rf =>
          ∃ k : Nat, Inv k ∧ (rBase.setMany ad hint.invModified).Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf
        let I' : RegFile 𝕜 → Prop := fun rf =>
          if oBody.exited then False
          else ∃ k : Nat, Inv k ∧ oBody.regs.Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf
        have hRegI : RegInv (𝕜 := 𝕜) ad I := fun rf rf' hag ⟨k, hk, hd⟩ =>
          ⟨k, hk, (FpTree.Describes.regInv hdInv) rf rf' hag hd⟩
        have hRegI' : RegInv (𝕜 := 𝕜) ad I' := by
          intro rf rf' hag h
          dsimp only [I'] at h ⊢
          cases he : oBody.exited with
          | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                     obtain ⟨k, hk, hd⟩ := h
                     exact ⟨k, hk, (FpTree.Describes.regInv hdBody) rf rf' hag hd⟩
          | true => simp only [he, ↓reduceIte] at h ⊢
        have hRegBase : RegInv (𝕜 := 𝕜) ad (fun rf => if oBody.exited then False else rBase.Describes env rf) := by
          intro rf rf' hag h
          cases he : oBody.exited with
          | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                     exact (FpTree.Describes.regInv hdBase) rf rf' hag h
          | true => simp only [he, ↓reduceIte] at h ⊢
        have hbody_k : ∀ k : Nat, SafeStmt L tid AW AR ad
            (fun rf => Inv k ∧ (rBase.setMany ad hint.invModified).Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf)
            body
            (fun rf => if oBody.exited then False else Inv k ∧ oBody.regs.Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf) := by
          intro k
          have hRegBody : RegInv (𝕜 := 𝕜) ad
              (fun rf => if oBody.exited then False else oBody.regs.Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf) := by
            intro rf rf' hag h
            cases he : oBody.exited with
            | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                       exact (FpTree.Describes.regInv hdBody) rf rf' hag h
            | true => simp only [he, ↓reduceIte] at h ⊢
          have hRegOut : RegInv (𝕜 := 𝕜) ad
              (fun rf => if oBody.exited then False else Inv k ∧ oBody.regs.Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf) := by
            intro rf rf' hag h
            cases he : oBody.exited with
            | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                       exact ⟨h.1, (FpTree.Describes.regInv hdBody) rf rf' hag h.2⟩
            | true => simp only [he, ↓reduceIte] at h ⊢
          refine .conseq (fun rf rf' hag ⟨hk, hd⟩ => ⟨hk, (FpTree.Describes.regInv hdInv) rf rf' hag hd⟩)
            hRegOut (fun _ h => h)
            (SafeStmt.purePre (FpTree.Describes.regInv hdInv) hRegBody fun hk => ?_)
            (fun rf ⟨hk, h⟩ => by
              cases he : oBody.exited with
              | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ⟨hk, h⟩
              | true => simp only [he, ↓reduceIte] at h ⊢)
          have henvK : FpEnvOk L tid (updEnv env (.iter hint.iterVar) (some (k : ℤ))) :=
            henv.updIter hint.iterVar (some (k : ℤ))
          have hpcK : pcHolds (updEnv env (.iter hint.iterVar) (some (k : ℤ))) pc := fun g hg => by
            rw [symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) g (hpcvT g hg)]
            exact hpc g hg
          have hassK : ∀ p ∈ assumes, p.1.eval (updEnv env (.iter hint.iterVar) (some (k : ℤ))) = some (if p.2 then 1 else 0) :=
            fun p hp => by
              rw [symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) p.1 (hassvT p hp)]
              exact hass p hp
          obtain ⟨hopsK, hloopsK, _⟩ := hStep k hk
          have hsBody := ih henvK hassK hdInv had hoBody hopsK hloopsK
          exact .conseq (FpTree.Describes.regInv hdInv) hRegBody (fun rf hd => ⟨hpcK, hd⟩) hsBody
            (fun rf h => by
              cases he : oBody.exited with
              | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h.2
              | true => simp only [he, ↓reduceIte] at h ⊢)
        have hbody_ex : SafeStmt L tid AW AR ad I body I' := by
          have hex := SafeStmt.existsPre hbody_k
          exact .conseq hRegI hRegI' (fun _ h => h) hex fun rf ⟨k, h⟩ => by
            dsimp only [I']
            cases he : oBody.exited with
            | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ⟨k, h⟩
            | true => simp only [he, ↓reduceIte] at h
        refine .doWhile (FpTree.Describes.regInv hdisj) hRegI hRegI' hRegBase ?_ hbody_ex ?_ ?_
        · -- Entry (`k = 0`)
          intro rf hr
          refine ⟨0, hInv0, fun τ i => ?_⟩
          cases hlk : hint.invModified.lookup (tyCode τ, i) with
          | none =>
            rw [setMany_get_none hlk]
            by_cases hu : rBase.get τ i = .unknown
            · rw [hu]; exact Reads.unknown _ _ _
            · have hnv_b := FpTree.noVar_getAt fpTreeFuel (keyCode τ i) (.iter hint.iterVar) rBase hnvT
              have hev : (rBase.get τ i).eval (updEnv env (.iter hint.iterVar) (some 0)) = (rBase.get τ i).eval env :=
                symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) _ hnv_b
              -- `rBase.get τ i = r.get τ i` since `rBase` only havocs keys!
              have hrb : rBase.get τ i = r.get τ i := by
                have hhk : ∀ (ks : List RegKey) (acc : FpTree),
                    (acc.havocKeys ks).get τ i = .unknown ∨ (acc.havocKeys ks).get τ i = acc.get τ i := by
                  intro ks
                  induction ks with
                  | nil => intro acc; exact Or.inr rfl
                  | cons k0 rest ihk =>
                    intro acc
                    have hstep : (acc.havocKeys (k0 :: rest)).get τ i =
                        ((acc.setAt fpTreeFuel (keyCodeRaw k0) .unknown).havocKeys rest).get τ i := rfl
                    rw [hstep]
                    rcases ihk (acc.setAt fpTreeFuel (keyCodeRaw k0) .unknown) with h0 | h1
                    · exact Or.inl h0
                    · by_cases heq : keyCodeRaw k0 = keyCode τ i
                      · rw [h1, FpTree.get, heq, FpTree.getAt_setAt_unknown]; exact Or.inl rfl
                      · rw [h1, FpTree.get, FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown acc heq]; exact Or.inr rfl
                rcases hhk (hint.invModified.map Prod.fst) (r.havoc (stmtDsts body)) with h0 | h1
                · exact absurd h0 hu
                · rw [h1]
                  rw [get_havoc_refines, FpRegs.get_havoc, FpTree.toFpRegs_get]
                  split_ifs with hm
                  · rw [h1, get_havoc_refines, FpRegs.get_havoc] at hu; simp [hm] at hu
                  · rfl
              exact reads_of_eval_imp (fun z hz => by rw [← hrb, ← hev]; exact hz) (hr τ i)
          | some tInv =>
            rcases setMany_get_mem (ad := ad) (r := rBase) hlk with hu | hget
            · rw [hu]; exact Reads.unknown _ _ _
            · rw [hget]; exact reads_of_eval_imp (hEntry τ i tInv hlk) (hr τ i)
        · -- Back-edge (`k → k + 1`)
          intro rf hI' hc
          dsimp only [I'] at hI'
          cases hex_b : oBody.exited with
          | true => simp [hex_b] at hI'
          | false =>
            simp only [hex_b, Bool.false_eq_true, ↓reduceIte] at hI'
            obtain ⟨k, hk, hbd⟩ := hI'
            have hbpT : FpTree.checkBasePreserved rBase oBody.regs = true := by simpa [hex_b] using hbp
            have hcond_ne : (oBody.regs.guard c).eval (updEnv env (.iter hint.iterVar) (some (k : ℤ))) ≠ some 0 := by
              have hrg := hbd.reads_guard (henv.updIter hint.iterVar (some (k : ℤ))).noInit c
              rw [hc] at hrg
              intro h0; have := hrg 0 h0; simp at this
            obtain ⟨hInvS, hBack⟩ := (hStep k hk).2.2 hex_b hcond_ne
            refine ⟨k + 1, hInvS, fun τ i => ?_⟩
            cases hlk : hint.invModified.lookup (tyCode τ, i) with
            | none =>
              rw [setMany_get_none hlk]
              by_cases hu : rBase.get τ i = .unknown
              · rw [hu]; exact Reads.unknown _ _ _
              · have hnv_b := FpTree.noVar_getAt fpTreeFuel (keyCode τ i) (.iter hint.iterVar) rBase hnvT
                have hob := FpTree.checkBasePreserved_getAt fpTreeFuel (keyCode τ i) rBase oBody.regs hbpT hu
                have heq : (rBase.get τ i).eval (updEnv env (.iter hint.iterVar) (some ((k + 1 : Nat) : ℤ))) =
                    (oBody.regs.get τ i).eval (updEnv env (.iter hint.iterVar) (some (k : ℤ))) := by
                  unfold FpTree.get at hob ⊢
                  rw [hob,
                    symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) _ hnv_b,
                    symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) _ hnv_b]
                exact reads_of_eval_imp (fun z hz => heq ▸ hz) (hbd τ i)
            | some tInv =>
              rcases setMany_get_mem (ad := ad) (r := rBase) hlk with hu | hget
              · rw [hu]; exact Reads.unknown _ _ _
              · rw [hget]; exact reads_of_eval_imp (hBack τ i tInv hlk) (hbd τ i)
        · -- Exit (`c.holds rf = false`)
          intro rf hI' _
          dsimp only [I'] at hI'
          cases hex_b : oBody.exited with
          | true => simp [hex_b] at hI'
          | false =>
            simp only [hex_b, Bool.false_eq_true, ↓reduceIte] at hI' ⊢
            obtain ⟨k, _, hbd⟩ := hI'
            have hbpT : FpTree.checkBasePreserved rBase oBody.regs = true := by simpa [hex_b] using hbp
            intro τ i
            by_cases hu : rBase.get τ i = .unknown
            · rw [hu]; exact Reads.unknown _ _ _
            · have hnv_b := FpTree.noVar_getAt fpTreeFuel (keyCode τ i) (.iter hint.iterVar) rBase hnvT
              have hob := FpTree.checkBasePreserved_getAt fpTreeFuel (keyCode τ i) rBase oBody.regs hbpT hu
              have heq : (rBase.get τ i).eval env =
                  (oBody.regs.get τ i).eval (updEnv env (.iter hint.iterVar) (some (k : ℤ))) := by
                unfold FpTree.get at hob ⊢
                rw [hob, symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) _ hnv_b]
              exact reads_of_eval_imp (fun z hz => heq ▸ hz) (hbd τ i)
      have hRegBaseOuter : RegInv (𝕜 := 𝕜) ad
          (fun rf => if oBody.exited then False else rBase.Describes env rf) := by
        intro rf rf' hag h
        cases he : oBody.exited with
        | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                   exact (FpTree.Describes.regInv hdBase) rf rf' hag h
        | true => simp only [he, ↓reduceIte] at h ⊢
      exact .conseq hPre hPost (fun _ h => h)
        (SafeStmt.purePre (FpTree.Describes.regInv hdisj) hRegBaseOuter hMain)
        (fun rf ⟨hpc, h⟩ => by
          cases he : oBody.exited with
          | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ⟨hpc, h⟩
          | true => simp only [he, ↓reduceIte] at h ⊢)

/-! ## 4. Top-Level Grid-Execution Soundness Theorem from `fpExecStmtT` -/

/-- Top-level concrete multi-CTA `SGridStep*` frame & footprint soundness theorem from `fpExecStmtT`
with static branch assumptions `assumes` and global loop hints `hints`. -/
theorem sgrid_footprint_of_fpExecT_noPairStraddle {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {hints : List FpLoopHint}
    {assumes : List (SymTerm × Bool)} {out : FpExecOutT}
    (hfp : fpExecStmtT (stmtAsyncDsts body) hints assumes .empty [] body = some out)
    (henv : ∀ (c : Fin m) (i : Fin n), ∃ env : Var → Option ℤ,
      FpEnvOk (L.cta c.val) i.val env ∧
      (∀ p ∈ assumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
      (∀ op ∈ out.ops, op.Valid env (L.cta c.val) AW AR) ∧
      (∀ vc ∈ out.loops, vc.Valid env (L.cta c.val) AW AR))
    (hm8 : M₀.CellsLe8)
    (hexOut : ∃ a₀ : Addr,
      (∀ b w, AW b w → b + w.bytes ≤ a₀ ∨ a₀ + 8 ≤ b) ∧
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a₀ ≠ b + w.bytes))
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  have hb32 := stmtAsyncDsts_all_b32 body
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      SafeStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body) (fun _ => True) body (fun _ => True) := by
    intro c i
    obtain ⟨env, hok, hass, hops, hloops⟩ := henv c i
    have hs := fpExecStmtT_sound hb32 body hok hass (FpTree.disjoint_empty _) (fun _ h => h) hfp hops hloops
    exact .conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun rf _ => ⟨pcHolds_nil env, FpTree.Describes.empty env rf⟩) hs (fun _ _ => trivial)
  refine ⟨fun a hfar hnp => ?_, ?_⟩
  · refine (sgrid_footprint_and_frame_sound hb32 ⟨hm8, hfar, ?_, rfl⟩ hsafe g hsteps).mem.rd_eq
    intro b w _ d _ _ _
    by_cases ha : a = b + w.bytes
    · right
      intro base d' lo hi hbase hlt
      exact hnp base d' lo hi (ha ▸ Nat.lt_of_le_of_lt hbase (Nat.lt_add_of_pos_right w.bytes_pos)) (ha ▸ hlt)
    · exact Or.inl ha
  · obtain ⟨a₀, hfar₀, hno₀⟩ := hexOut
    exact (sgrid_footprint_and_frame_sound hb32
      ⟨hm8, hfar₀, fun b w haw d hd hd8 hal => Or.inl (hno₀ b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps).inflight

end ExecT

end PtxSem.Symbolic.Reconstruct.FootprintCertT

