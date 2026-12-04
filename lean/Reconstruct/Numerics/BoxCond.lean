import Reconstruct.Numerics.IntCond

/-!
# Sound DAG-Based Finite-Box Kleene-3 Dead-Branch Checker (`Reconstruct.Numerics.BoxCond`)

Pure `ProofCore`-only (zero `Check`, zero `ErrorBound`, zero SMT, zero `sorry`) dead-branch
checker for shared-memory overwrite guards involving bit-swizzled index maps (`Swizzle<a,b,c>`,
bitwise XOR/shift/mask over bounded local indices such as `(tid, iter 0)`) conjoined with
arbitrary opaque CTA-level guards `G_cta`.

Key mechanism:
1. Represent the predicate `c` as a topologically-ordered `Array BoxDagOp` where CTA-only or
   non-box subterms stay as single `.opaque t` leaves.
2. Extract `mustTrueGo dag fuel rootIdx`: all DAG node indices that MUST evaluate to `some (.int 1)`
   whenever `root` evaluates to `some (.int 1)` (conjunction splits, disjunction intersects).
3. For every integer point in the finite box (e.g., `tid ∈ [0, 255]`, `iter 0 ∈ [0, 7]`), run a
   bottom-up Kleene-3 DAG evaluation seeding all `mustTrue` nodes with `some 1`.
4. If every point in the box evaluates `root` to `some 0`, then `c.evalVal env M0 ≠ some (.int 1)`
   unconditionally for all `M0`, parameters, and special registers — eliminating the dead `then`
   branch of `selp c a b`. -/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.Numerics

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound

/-! ## 1. Topological Shared DAG Representation -/

/-- Single node in a topologically ordered `SymTerm` DAG (every child index `< node index`). -/
inductive BoxDagOp where
  | const (z : ℤ)
  | var (v : Var)
  | atom (t : SymTerm)
  | app1 (f : Fn1) (a : Nat)
  | app2 (f : Fn2) (a b : Nat)
  | app3 (f : Fn3) (a b c : Nat)
  deriving Repr

/-- Check whether `op`'s child indices are all strictly less than `i`. -/
def BoxDagOp.wfAt (i : Nat) : BoxDagOp → Bool
  | .const _ | .var _ | .atom _ => true
  | .app1 _ a => decide (a < i)
  | .app2 _ a b => decide (a < i ∧ b < i)
  | .app3 _ a b c => decide (a < i ∧ b < i ∧ c < i)

/-- Linear-time well-formedness scan over `dag.toList` (O(N) in Lean kernel `by decide`). -/
def boxDagWfAux : Nat → List BoxDagOp → Bool
  | _, [] => true
  | i, op :: rest => op.wfAt i && boxDagWfAux (i + 1) rest

/-- Check that `dag` is topologically well-formed (every node `i` references only indices `< i`). -/
def boxDagWf (dag : Array BoxDagOp) : Bool :=
  boxDagWfAux 0 dag.toList

/-- Reconstruct one node's `SymTerm` from previously reconstructed prefix `acc`. -/
def boxDagStep (acc : Array SymTerm) (op : BoxDagOp) : SymTerm :=
  match op with
  | .const z => .const z
  | .var v => .var v
  | .atom t => t
  | .app1 f a => .app1 f (acc.getD a .unknown)
  | .app2 f a b => .app2 f (acc.getD a .unknown) (acc.getD b .unknown)
  | .app3 f a b c => .app3 f (acc.getD a .unknown) (acc.getD b .unknown) (acc.getD c .unknown)

/-- Reconstruct all `SymTerm`s in topological order (preserves pointer sharing inside Lean). -/
def boxDagTerms (dag : Array BoxDagOp) : Array SymTerm :=
  dag.foldl (fun acc op => acc.push (boxDagStep acc op)) #[]

/-- Reconstructed `SymTerm` at node `idx`. -/
def boxDagTerm (dag : Array BoxDagOp) (idx : Nat) : SymTerm :=
  (boxDagTerms dag).getD idx .unknown

/-! ## 2. `mustTrue` Conjunct Extractor & Kleene-3 DAG Evaluator -/

/-- Whether a DAG node syntactically always produces `Val.int _` (never `.num` or `.pair`). -/
def BoxDagOp.alwaysInt : BoxDagOp → Bool
  | .const _ => true
  | .app1 .pnot _ => true
  | .app2 (.pbin _) _ _ => true
  | .app2 (.setp _ _) _ _ => true
  | .app2 (.zcmp _) _ _ => true
  | .atom (.app2 (.setp _ _) _ _) => true
  | .atom (.app2 (.pbin _) _ _) => true
  | .atom (.app1 .pnot _) => true
  | .atom (.app2 (.zcmp _) _ _) => true
  | _ => false

/-- Extract `(idx, z)` pairs guaranteed to evaluate to `some (.int z)` whenever `boxDagTerm dag idx`
evaluates to `some (.int want)` (`want = 1` or `want = 0`). -/
def mustValsGo (dag : Array BoxDagOp) : Nat → Nat → Bool → List (Nat × ℤ)
  | 0, idx, want => [(idx, if want then 1 else 0)]
  | fuel + 1, idx, true =>
    match dag[idx]? with
    | some (.app2 (.pbin .and) a b) =>
      (idx, 1) :: (mustValsGo dag fuel a true ++ mustValsGo dag fuel b true)
    | some (.app2 (.pbin .or) a b) =>
      let la := mustValsGo dag fuel a true
      let lb := mustValsGo dag fuel b true
      (idx, 1) :: la.filter (fun u => lb.contains u)
    | some (.app1 .pnot a) =>
      match dag[a]? with
      | some opA => if opA.alwaysInt then (idx, 1) :: mustValsGo dag fuel a false else [(idx, 1)]
      | none => [(idx, 1)]
    | _ => [(idx, 1)]
  | fuel + 1, idx, false =>
    match dag[idx]? with
    | some (.app1 .pnot a) =>
      (idx, 0) :: mustValsGo dag fuel a true
    | _ => [(idx, 0)]

/-- Evaluate one DAG node in Kleene-3 logic (`some z` = guaranteed `.int z`, `none` = unknown). -/
def evalDagOp (pt : List (Var × ℤ)) (vals : Array (Option ℤ)) (op : BoxDagOp) : Option ℤ :=
  match op with
  | .const z => some z
  | .var v => (pt.find? fun p => p.1 == v).map (·.2)
  | .atom _ => none
  | .app1 f a =>
    let va := vals.getD a none
    match f with
    | .pnot => va.map fun z => 1 - z
    | .cvt ss st sd dt dw => va.bind fun z => Fn1.eval (.cvt ss st sd dt dw) z
    | .assumed _ => va
    | _ => none
  | .app2 f a b =>
    let va := vals.getD a none
    let vb := vals.getD b none
    match f with
    | .pbin .and =>
      if va == some 0 || vb == some 0 then some 0
      else match va, vb with
        | some za, some zb => some (if za == 1 && zb == 1 then 1 else 0)
        | _, _ => none
    | .pbin .or =>
      if va == some 1 || vb == some 1 then some 1
      else match va, vb with
        | some za, some zb => some (if za == 1 || zb == 1 then 1 else 0)
        | _, _ => none
    | .pbin .xor =>
      match va, vb with
      | some za, some zb => some (if (za == 1) != (zb == 1) then 1 else 0)
      | _, _ => none
    | .ibin op ty =>
      match va, vb with
      | some za, some zb => Fn2.eval (.ibin op ty) za zb
      | _, _ => none
    | .shl ty =>
      match va, vb with
      | some za, some zb => Fn2.eval (.shl ty) za zb
      | _, _ => none
    | .shr ty =>
      match va, vb with
      | some za, some zb => Fn2.eval (.shr ty) za zb
      | _, _ => none
    | .setp cmp ty =>
      match va, vb with
      | some za, some zb => Fn2.eval (.setp cmp ty) za zb
      | _, _ => none
    | .zbin op zty =>
      match va, vb with
      | some za, some zb => op.evalInt zty za zb
      | _, _ => none
    | .zcmp cmp =>
      match va, vb with
      | some za, some zb => some (if cmp.eval za zb then 1 else 0)
      | _, _ => none
    | _ => none
  | .app3 f a b c =>
    let va := vals.getD a none
    let vb := vals.getD b none
    let vc := vals.getD c none
    match f with
    | .selp =>
      match va with
      | some z => if z == 1 then vb else vc
      | none => none
    | .madLo ty =>
      match va, vb, vc with
      | some za, some zb, some zc => Fn3.eval (.madLo ty) za zb zc
      | _, _, _ => none
    | _ => none

/-- Bottom-up Kleene-3 evaluation of `dag` at concrete box point `pt`, seeding `forced[i] = some fz`
nodes with `some fz` and recording `bad = true` whenever a forced node evaluates to a conflicting value. -/
def evalDagPoint (dag : Array BoxDagOp) (forced : Array (Option ℤ)) (pt : List (Var × ℤ)) :
    Array (Option ℤ) × Bool :=
  (List.range dag.size).foldl (init := (Array.mkEmpty dag.size, false)) fun (vals, bad) i =>
    let raw := match dag[i]? with
      | some op => evalDagOp pt vals op
      | none => none
    match forced.getD i none with
    | some fz =>
      let clash := match raw with
        | some rz => rz != fz
        | none => false
      (vals.push (some fz), bad || clash)
    | none => (vals.push raw, bad)

/-- Check that `evalDagPoint` refutes `rootIdx = 1` (either via a forced-node contradiction or
`vals[rootIdx] == some 0`) across every integer point in `box`. -/
def checkBoxGo (dag : Array BoxDagOp) (forced : Array (Option ℤ)) (rootIdx : Nat)
    (pt : List (Var × ℤ)) : List (Var × ℤ × ℤ) → Bool
  | [] =>
    let (vals, bad) := evalDagPoint dag forced pt
    bad || (vals.getD rootIdx none == some 0)
  | (v, lo, hi) :: rest =>
    if hi < lo then false
    else
      let count := (hi - lo + 1).toNat
      (List.range count).all fun k =>
        checkBoxGo dag forced rootIdx ((v, lo + (k : ℤ)) :: pt) rest

/-- Structural binary trie for O(log N) kernel-reducible DAG value storage (zero O(N²) `Array`/`List` indexing). -/
inductive ValTrie where
  | empty
  | node (v : Option ℤ) (l r : ValTrie)

def ValTrie.getAux : Nat → Nat → ValTrie → Option ℤ
  | _, _, .empty => none
  | 0, _, .node v _ _ => v
  | d + 1, n, .node _ l r =>
    if n % 2 == 0 then l.getAux d (n / 2) else r.getAux d (n / 2)

def ValTrie.setAux : Nat → Nat → Option ℤ → ValTrie → ValTrie
  | 0, _, x, _ => .node x .empty .empty
  | d + 1, n, x, .empty =>
    if n % 2 == 0 then .node none (ValTrie.empty.setAux d (n / 2) x) .empty
    else .node none .empty (ValTrie.empty.setAux d (n / 2) x)
  | d + 1, n, x, .node v l r =>
    if n % 2 == 0 then .node v (l.setAux d (n / 2) x) r
    else .node v l (r.setAux d (n / 2) x)

/-- Choose smallest trie depth `d` covering `n` (`n ≤ 2^d`, up to `4096`). -/
def trieDepth (n : Nat) : Nat :=
  if n ≤ 64 then 6
  else if n ≤ 128 then 7
  else if n ≤ 256 then 8
  else if n ≤ 512 then 9
  else if n ≤ 1024 then 10
  else if n ≤ 2048 then 11
  else 12

/-- Evaluate one DAG node in Kleene-3 logic reading operands from `ValTrie` in O(log N). -/
def evalDagOpTrie (d : Nat) (pt : List (Var × ℤ)) (vals : ValTrie) (op : BoxDagOp) : Option ℤ :=
  match op with
  | .const z => some z
  | .var v => (pt.find? fun p => p.1 == v).map (·.2)
  | .atom _ => none
  | .app1 f a =>
    let va := vals.getAux d a
    match f with
    | .pnot => va.map fun z => 1 - z
    | .cvt ss st sd dt dw => va.bind fun z => Fn1.eval (.cvt ss st sd dt dw) z
    | .assumed _ => va
    | _ => none
  | .app2 f a b =>
    let va := vals.getAux d a
    let vb := vals.getAux d b
    match f with
    | .pbin .and =>
      if va == some 0 || vb == some 0 then some 0
      else match va, vb with
        | some za, some zb => some (if za == 1 && zb == 1 then 1 else 0)
        | _, _ => none
    | .pbin .or =>
      if va == some 1 || vb == some 1 then some 1
      else match va, vb with
        | some za, some zb => some (if za == 1 || zb == 1 then 1 else 0)
        | _, _ => none
    | .pbin .xor =>
      match va, vb with
      | some za, some zb => some (if (za == 1) != (zb == 1) then 1 else 0)
      | _, _ => none
    | .ibin op ty =>
      match va, vb with
      | some za, some zb => Fn2.eval (.ibin op ty) za zb
      | _, _ => none
    | .shl ty =>
      match va, vb with
      | some za, some zb => Fn2.eval (.shl ty) za zb
      | _, _ => none
    | .shr ty =>
      match va, vb with
      | some za, some zb => Fn2.eval (.shr ty) za zb
      | _, _ => none
    | .setp cmp ty =>
      match va, vb with
      | some za, some zb => Fn2.eval (.setp cmp ty) za zb
      | _, _ => none
    | .zbin op zty =>
      match va, vb with
      | some za, some zb => op.evalInt zty za zb
      | _, _ => none
    | .zcmp cmp =>
      match va, vb with
      | some za, some zb => some (if cmp.eval za zb then 1 else 0)
      | _, _ => none
    | _ => none
  | .app3 f a b c =>
    let va := vals.getAux d a
    let vb := vals.getAux d b
    let vc := vals.getAux d c
    match f with
    | .selp =>
      match va with
      | some z => if z == 1 then vb else vc
      | none => none
    | .madLo ty =>
      match va, vb, vc with
      | some za, some zb, some zc => Fn3.eval (.madLo ty) za zb zc
      | _, _, _ => none
    | _ => none

/-- Linear-walk O(N log N) Kleene-3 DAG evaluation over `dag.toList` with optional node-value override `subOv`. -/
def evalDagPointTrieAux (d : Nat) (forced : ValTrie) (subOv : Option (Nat × ℤ))
    (pt : List (Var × ℤ)) : Nat → List BoxDagOp → ValTrie → Bool → ValTrie × Bool
  | _, [], vals, bad => (vals, bad)
  | i, op :: rest, vals, bad =>
    let raw := match subOv with
      | some (si, sz) => if i == si then some sz else evalDagOpTrie d pt vals op
      | none => evalDagOpTrie d pt vals op
    match forced.getAux d i with
    | some fz =>
      let clash := match raw with
        | some rz => rz != fz
        | none => false
      evalDagPointTrieAux d forced subOv pt (i + 1) rest (vals.setAux d i (some fz)) (bad || clash)
    | none =>
      evalDagPointTrieAux d forced subOv pt (i + 1) rest (vals.setAux d i raw) bad

def evalDagPointTrie (d : Nat) (dag : Array BoxDagOp) (forced : ValTrie)
    (subOv : Option (Nat × ℤ)) (pt : List (Var × ℤ)) : ValTrie × Bool :=
  evalDagPointTrieAux d forced subOv pt 0 dag.toList .empty false

/-- Check that `evalDagPointTrie` refutes `rootIdx = 1` across every integer point in `box` (with optional `subOv`). -/
def checkBoxGoTrie (d : Nat) (dag : Array BoxDagOp) (forced : ValTrie) (rootIdx : Nat)
    (subOv : Option (Nat × ℤ)) (pt : List (Var × ℤ)) : List (Var × ℤ × ℤ) → Bool
  | [] =>
    let (vals, bad) := evalDagPointTrie d dag forced subOv pt
    bad || (vals.getAux d rootIdx == some 0)
  | (v, lo, hi) :: rest =>
    if hi < lo then false
    else
      let count := (hi - lo + 1).toNat
      (List.range count).all fun k =>
        checkBoxGoTrie d dag forced rootIdx subOv ((v, lo + (k : ℤ)) :: pt) rest

/-- Check that `evalDagPointTrie` evaluates `subRoot` to an integer in `[subLo, subHi]` on every point in `subBox`. -/
def checkSubRangeGo (d : Nat) (subDag : Array BoxDagOp) (subRoot : Nat) (subLo subHi : ℤ)
    (pt : List (Var × ℤ)) : List (Var × ℤ × ℤ) → Bool
  | [] =>
    let (vals, _) := evalDagPointTrie d subDag .empty none pt
    match vals.getAux d subRoot with
    | some z => decide (subLo ≤ z ∧ z ≤ subHi)
    | none => false
  | (v, lo, hi) :: rest =>
    if hi < lo then false
    else
      let count := (hi - lo + 1).toNat
      (List.range count).all fun k =>
        checkSubRangeGo d subDag subRoot subLo subHi ((v, lo + (k : ℤ)) :: pt) rest

/-- Check that every box variable `(v, lo, hi)` matches `m.find v = some (lo, hi)` with `lo ≤ hi`. -/
def boxInMap (m : IntBndMap) (box : List (Var × ℤ × ℤ)) : Bool :=
  box.all fun (v, lo, hi) => decide (lo ≤ hi) && (m.find v == some (lo, hi))

/-- Top-level kernel-reducible checker verifying `(boxDagTerm dag rootIdx).evalVal env M0 ≠ some (.int 1)`
across all points in `box` (using O(N log N) `ValTrie` linear walk). -/
def checkBoxCondFalse (dag : Array BoxDagOp) (rootIdx : Nat) (fuel : Nat)
    (box : List (Var × ℤ × ℤ)) : Bool :=
  let d := trieDepth dag.size
  boxDagWf dag && decide (rootIdx < dag.size) && decide (dag.size ≤ 2 ^ d) &&
  let forcedList := mustValsGo dag fuel rootIdx true
  let forced := forcedList.foldl (fun tr p => tr.setAux d p.1 (some p.2)) .empty
  checkBoxGoTrie d dag forced rootIdx none [] box

/-- Check that `boxDagTerm subDag subRoot` always evaluates to an integer in `[subLo, subHi]` over `subBox`. -/
def checkBoxSubRange (subDag : Array BoxDagOp) (subRoot : Nat)
    (subBox : List (Var × ℤ × ℤ)) (subLo subHi : ℤ) : Bool :=
  let d := trieDepth subDag.size
  boxDagWf subDag && decide (subRoot < subDag.size) && decide (subDag.size ≤ 2 ^ d) &&
  decide (subLo ≤ subHi) &&
  checkSubRangeGo d subDag subRoot subLo subHi [] subBox

/-- Top-level kernel-reducible checker verifying `(boxDagTerm dag rootIdx).evalVal env M0 ≠ some (.int 1)`
given that node `subIdx` takes an integer value in `[subLo, subHi]`, across all points in `box`. -/
def checkBoxCondFalseSub (dag : Array BoxDagOp) (rootIdx : Nat) (fuel : Nat)
    (box : List (Var × ℤ × ℤ)) (subIdx : Nat) (subLo subHi : ℤ) : Bool :=
  let d := trieDepth dag.size
  boxDagWf dag && decide (rootIdx < dag.size) && decide (subIdx < dag.size) &&
  decide (dag.size ≤ 2 ^ d) && decide (subLo ≤ subHi) &&
  let forcedList := mustValsGo dag fuel rootIdx true
  let forced := forcedList.foldl (fun tr p => tr.setAux d p.1 (some p.2)) .empty
  let count := (subHi - subLo + 1).toNat
  (List.range count).all fun k =>
    checkBoxGoTrie d dag forced rootIdx (some (subIdx, subLo + (k : ℤ))) [] box

/-! ## 3. Soundness Proofs (Zero `sorry`) -/

section Soundness

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem array_getD_lt {α : Type*} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem array_getD_ge {α : Type*} (a : Array α) (i : Nat) (d : α) (h : ¬(i < a.size)) :
    a.getD i d = d := by
  simp [Array.getD, h]

private theorem boxDagTerms_foldl_size :
    ∀ (ops : List BoxDagOp) (acc : Array SymTerm),
      (ops.foldl (fun a op => a.push (boxDagStep a op)) acc).size = acc.size + ops.length := by
  intro ops
  induction ops with
  | nil => intro acc; simp
  | cons op rest ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons, ih, Array.size_push]; omega

private theorem boxDagTerms_foldl_props :
    ∀ (ops : List BoxDagOp) (acc : Array SymTerm),
      (∀ i (hi : i < acc.size),
        (ops.foldl (fun a op => a.push (boxDagStep a op)) acc)[i]'(by rw [boxDagTerms_foldl_size]; omega) = acc[i]) ∧
      (∀ k (hk : k < ops.length),
        (ops.foldl (fun a op => a.push (boxDagStep a op)) acc)[acc.size + k]'(by rw [boxDagTerms_foldl_size]; omega) =
          boxDagStep ((ops.take k).foldl (fun a op => a.push (boxDagStep a op)) acc) ops[k]) := by
  intro ops
  induction ops with
  | nil =>
    intro acc
    exact ⟨fun i hi => rfl, fun k hk => by simp at hk⟩
  | cons op rest ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    have ⟨hpre, hstep⟩ := ih (acc.push (boxDagStep acc op))
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi1 : i < (acc.push (boxDagStep acc op)).size := by rw [Array.size_push]; omega
      rw [hpre i hi1, Array.getElem_push_lt hi]
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.take_zero, List.foldl_nil, List.getElem_cons_zero]
        have hi1 : acc.size < (acc.push (boxDagStep acc op)).size := by rw [Array.size_push]; omega
        rw [hpre acc.size hi1, Array.getElem_push_eq]
      | succ j =>
        simp only [List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ]
        have hj : j < rest.length := Nat.lt_of_succ_lt_succ hk
        have hidx : acc.size + (j + 1) = (acc.push (boxDagStep acc op)).size + j := by
          rw [Array.size_push]; omega
        have hres := hstep j hj
        simpa only [hidx] using hres

private theorem boxDagTerms_size (dag : Array BoxDagOp) : (boxDagTerms dag).size = dag.size := by
  unfold boxDagTerms
  rw [← Array.foldl_toList, boxDagTerms_foldl_size]
  simp

private theorem boxDagWfAux_getElem :
    ∀ (ops : List BoxDagOp) (base i : Nat),
      boxDagWfAux base ops = true → (hi : i < ops.length) → ops[i].wfAt (base + i) = true := by
  intro ops
  induction ops with
  | nil => intro _ i _ hi; cases hi
  | cons op rest ih =>
    intro base i hwf hi
    simp only [boxDagWfAux, Bool.and_eq_true] at hwf
    cases i with
    | zero => simpa using hwf.1
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      have h := ih (base + 1) j hwf.2 hj
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h

private theorem boxDagWf_getElem {dag : Array BoxDagOp} {i : Nat}
    (hwf : boxDagWf dag = true) (hi : i < dag.size) :
    dag[i].wfAt i = true := by
  have h := boxDagWfAux_getElem dag.toList 0 i hwf hi
  simpa using h

theorem boxDagTerm_eq_boxDagStep {dag : Array BoxDagOp} {i : Nat}
    (hwf : boxDagWf dag = true) (hi : i < dag.size) :
    boxDagTerm dag i = boxDagStep (boxDagTerms dag) dag[i] := by
  have hopWf : dag[i].wfAt i = true := boxDagWf_getElem hwf hi
  have hprops := boxDagTerms_foldl_props dag.toList #[]
  have hpref : ∀ (ops : List BoxDagOp) (k : Nat) (hk : k < ops.length) (j : Nat) (hj : j < k),
      ((ops.take k).foldl (fun a op => a.push (boxDagStep a op)) #[]).getD j .unknown =
      (ops.foldl (fun a op => a.push (boxDagStep a op)) #[]).getD j .unknown := by
    intro ops k hk j hj
    have hsplit : ops = ops.take k ++ ops.drop k := (List.take_append_drop k ops).symm
    have hTakeSz : ((ops.take k).foldl (fun a op => a.push (boxDagStep a op)) #[]).size = k := by
      rw [boxDagTerms_foldl_size]; simp [Nat.min_eq_left hk.le]
    have hDrop := (boxDagTerms_foldl_props (ops.drop k) ((ops.take k).foldl (fun a op => a.push (boxDagStep a op)) #[])).1
    have hFoldEq : ops.foldl (fun a op => a.push (boxDagStep a op)) #[] =
        (ops.drop k).foldl (fun a op => a.push (boxDagStep a op))
          ((ops.take k).foldl (fun a op => a.push (boxDagStep a op)) #[]) := by
      conv_lhs => rw [hsplit, List.foldl_append]
    rw [hFoldEq]
    have hj1 : j < ((ops.take k).foldl (fun a op => a.push (boxDagStep a op)) #[]).size := by omega
    have hj2 : j < ((ops.drop k).foldl (fun a op => a.push (boxDagStep a op))
        ((ops.take k).foldl (fun a op => a.push (boxDagStep a op)) #[])).size := by
      rw [boxDagTerms_foldl_size]; omega
    rw [array_getD_lt _ _ _ hj1, array_getD_lt _ _ _ hj2]
    exact (hDrop j hj1).symm
  unfold boxDagTerm boxDagTerms
  rw [← Array.foldl_toList]
  have hiList : i < dag.toList.length := by simpa using hi
  have hSzRes : (dag.toList.foldl (fun a op => a.push (boxDagStep a op)) #[]).size = dag.size := by
    rw [boxDagTerms_foldl_size]; simp
  have hGet : (dag.toList.foldl (fun a op => a.push (boxDagStep a op)) #[]).getD i .unknown =
      (dag.toList.foldl (fun a op => a.push (boxDagStep a op)) #[])[i]'(by omega) :=
    array_getD_lt _ _ _ (by omega)
  rw [hGet]
  have hStepEq := hprops.2 i hiList
  simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hStepEq
  rw [hStepEq]
  cases hop : dag[i] with
  | const _ | var _ | atom _ => rfl
  | app1 f a =>
    rw [hop] at hopWf; simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hopWf
    show SymTerm.app1 f _ = SymTerm.app1 f _
    rw [hpref dag.toList i hiList a hopWf]
  | app2 f a b =>
    rw [hop] at hopWf; simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hopWf
    show SymTerm.app2 f _ _ = SymTerm.app2 f _ _
    rw [hpref dag.toList i hiList a hopWf.1, hpref dag.toList i hiList b hopWf.2]
  | app3 f a b c =>
    rw [hop] at hopWf; simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hopWf
    show SymTerm.app3 f _ _ _ = SymTerm.app3 f _ _ _
    rw [hpref dag.toList i hiList a hopWf.1, hpref dag.toList i hiList b hopWf.2.1,
      hpref dag.toList i hiList c hopWf.2.2]

private theorem pbin_and_zero_l (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (vb : Val 𝕜) :
    Fn2.evalVal env M0 (.pbin .and) (.int 0) vb = some (.int 0) := by
  cases vb <;>
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd]

private theorem pbin_and_zero_r (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (va : Val 𝕜) :
    Fn2.evalVal env M0 (.pbin .and) va (.int 0) = some (.int 0) := by
  cases va <;>
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd]

private theorem pbin_or_one_l (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (vb : Val 𝕜) :
    Fn2.evalVal env M0 (.pbin .or) (.int 1) vb = some (.int 1) := by
  cases vb <;>
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd]

private theorem pbin_or_one_r (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (va : Val 𝕜) :
    Fn2.evalVal env M0 (.pbin .or) va (.int 1) = some (.int 1) := by
  cases va <;>
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd]

private theorem pbin_and_eq_one {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {va vb : Val 𝕜}
    (h : Fn2.evalVal env M0 (.pbin .and) va vb = some (.int 1)) :
    va = .int 1 ∧ vb = .int 1 := by
  cases va with
  | int za =>
    cases vb with
    | int zb =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq, Val.int.injEq] at h
      by_cases h1 : (za == 1 && zb == 1) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact ⟨by rw [h1.1], by rw [h1.2]⟩
      · simp [h1] at h
    | _ =>
      simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread,
        Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h
  | _ =>
    simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h

private theorem pbin_or_eq_one {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {va vb : Val 𝕜}
    (h : Fn2.evalVal env M0 (.pbin .or) va vb = some (.int 1)) :
    va = .int 1 ∨ vb = .int 1 := by
  cases va with
  | int za =>
    cases vb with
    | int zb =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq, Val.int.injEq] at h
      by_cases h1 : (za == 1 || zb == 1) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp [h1] at h
    | _ =>
      simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread,
        Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h
      exact Or.inl (by rw [h])
  | _ =>
    simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h
    exact Or.inr h

private theorem pnot_eq_zero {M0 : Mem 𝕜} {va : Val 𝕜}
    (h : Fn1.evalVal M0 .pnot va = some (.int 0)) :
    va = .int 1 := by
  cases va with
  | int za =>
    simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
      Option.map_some, Option.some.injEq, Val.int.injEq] at h
    congr 1; omega
  | _ =>
    simp [Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h

private theorem pnot_int_eq_one {M0 : Mem 𝕜} {za : ℤ}
    (h : Fn1.evalVal M0 .pnot (.int za) = some (.int 1)) :
    za = 0 := by
  simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq] at h
  omega

private theorem scratch_run_pred {i : Instr} {d : Nat} {vs : List (Val 𝕜)} {v : Val 𝕜}
    (h : Scratch.run i .pred d vs = some v) : ∃ z : ℤ, v = .int z := by
  unfold Scratch.run at h
  split at h
  · simp only [Option.some.injEq] at h; exact ⟨_, h.symm⟩
  · cases h

private theorem evalVal_alwaysInt_sym {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm} {v : Val 𝕜}
    (hv : t.evalVal env M0 = some v)
    (ht : (match t with | .const _ | .app1 .pnot _ | .app2 (.pbin _) _ _ | .app2 (.setp _ _) _ _ | .app2 (.zcmp _) _ _ => true | _ => false) = true) :
    ∃ z : ℤ, v = .int z := by
  cases t with
  | const z => simp only [SymTerm.evalVal, Option.some.injEq] at hv; exact ⟨z, hv.symm⟩
  | app1 f a =>
    cases f <;> try (simp at ht)
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, _, hfn⟩ := hv
    cases va with
    | int za =>
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Option.map_some, Option.some.injEq] at hfn
      exact ⟨1 - za, hfn.symm⟩
    | _ =>
      simp only [Fn1.evalVal, Fn1.instr, Option.bind_some] at hfn
      exact scratch_run_pred hfn
  | app2 f a b =>
    cases f <;> try (simp at ht)
    · -- pbin
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, _, vb, _, hfn⟩ := hv
      unfold Fn2.evalVal at hfn
      split at hfn <;> try (simp only [reduceCtorEq] at *)
      · simp only [Fn2.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
        obtain ⟨z, _, rfl⟩ := hfn; exact ⟨z, rfl⟩
      · simp only [Fn2.instr] at hfn
        exact scratch_run_pred hfn
    · -- setp
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, _, vb, _, hfn⟩ := hv
      unfold Fn2.evalVal at hfn
      split at hfn <;> try (simp only [reduceCtorEq] at *)
      · simp only [Fn2.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
        obtain ⟨z, _, rfl⟩ := hfn; exact ⟨z, rfl⟩
      · simp only [Fn2.instr] at hfn
        exact scratch_run_pred hfn
    · -- zcmp
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, _, vb, _, hfn⟩ := hv
      cases va <;> cases vb <;> simp [Fn2.evalVal] at hfn
      subst hfn; exact ⟨_, rfl⟩
  | _ => simp at ht

private theorem boxDagOp_alwaysInt_sound {dag : Array BoxDagOp} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {a : Nat} {opA : BoxDagOp} {va : Val 𝕜}
    (hwf : boxDagWf dag = true) (ha : a < dag.size) (hopA : dag[a] = opA) (hint : opA.alwaysInt = true)
    (hva : (boxDagTerm dag a).evalVal env M0 = some va) :
    ∃ za : ℤ, va = .int za := by
  rw [boxDagTerm_eq_boxDagStep hwf ha, hopA] at hva
  cases opA with
  | const z => exact evalVal_alwaysInt_sym hva rfl
  | atom t =>
    dsimp only [boxDagStep] at hva
    cases t with
    | app1 f _ => cases f <;> first | exact evalVal_alwaysInt_sym hva rfl | simp [BoxDagOp.alwaysInt] at hint
    | app2 f _ _ => cases f <;> first | exact evalVal_alwaysInt_sym hva rfl | simp [BoxDagOp.alwaysInt] at hint
    | _ => simp [BoxDagOp.alwaysInt] at hint
  | app1 f _ => cases f <;> first | exact evalVal_alwaysInt_sym hva rfl | simp [BoxDagOp.alwaysInt] at hint
  | app2 f _ _ => cases f <;> first | exact evalVal_alwaysInt_sym hva rfl | simp [BoxDagOp.alwaysInt] at hint
  | _ => simp [BoxDagOp.alwaysInt] at hint

theorem mustValsGo_sound {dag : Array BoxDagOp} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hwf : boxDagWf dag = true) :
    ∀ (fuel idx : Nat) (want : Bool), idx < dag.size →
      (boxDagTerm dag idx).evalVal env M0 = some (.int (if want then 1 else 0)) →
      ∀ p ∈ mustValsGo dag fuel idx want, p.1 < dag.size ∧ (boxDagTerm dag p.1).evalVal env M0 = some (.int p.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx want hi h1 p hp
    simp only [mustValsGo, List.mem_singleton] at hp; subst hp
    exact ⟨hi, h1⟩
  | succ fuel ih =>
    intro idx want hi h1 p hp
    have hterm := boxDagTerm_eq_boxDagStep hwf hi
    have hopWf : dag[idx].wfAt idx = true := boxDagWf_getElem hwf hi
    cases want with
    | true =>
      simp only [↓reduceIte] at h1
      unfold mustValsGo at hp
      rw [Array.getElem?_eq_getElem hi] at hp
      cases hop : dag[idx] with
      | app1 f a =>
        rw [hop] at hp hterm hopWf
        simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hopWf
        cases f with
        | pnot =>
          have haLt : a < dag.size := by omega
          dsimp only at hp
          rw [Array.getElem?_eq_getElem haLt] at hp
          by_cases hint : dag[a].alwaysInt = true
          · simp only [hint, ↓reduceIte, List.mem_cons] at hp
            rcases hp with rfl | hmemA
            · exact ⟨hi, h1⟩
            · rw [hterm] at h1
              simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
              obtain ⟨va, hva, hfn⟩ := h1
              obtain ⟨za, rfl⟩ := boxDagOp_alwaysInt_sound hwf haLt rfl hint hva
              have hza0 := pnot_int_eq_one hfn; subst hza0
              exact ih a false haLt hva p hmemA
          · simp only [hint, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hp; subst hp; exact ⟨hi, h1⟩
        | _ =>
          simp only [List.mem_singleton] at hp; subst hp; exact ⟨hi, h1⟩
      | app2 f a b =>
        rw [hop] at hp hterm hopWf
        simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hopWf
        cases f with
        | pbin op =>
          cases op with
          | and =>
            simp only [List.mem_cons, List.mem_append] at hp
            rcases hp with rfl | hmemA | hmemB
            · exact ⟨hi, h1⟩
            · rw [hterm] at h1
              simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
              obtain ⟨va, hva, vb, _, hfn⟩ := h1
              obtain ⟨rfl, _⟩ := pbin_and_eq_one hfn
              exact ih a true (by omega) hva p hmemA
            · rw [hterm] at h1
              simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
              obtain ⟨va, _, vb, hvb, hfn⟩ := h1
              obtain ⟨_, rfl⟩ := pbin_and_eq_one hfn
              exact ih b true (by omega) hvb p hmemB
          | or =>
            simp only [List.mem_cons, List.mem_filter] at hp
            rcases hp with rfl | ⟨hmemA, hmemB⟩
            · exact ⟨hi, h1⟩
            · rw [hterm] at h1
              simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
              obtain ⟨va, hva, vb, hvb, hfn⟩ := h1
              rcases pbin_or_eq_one hfn with rfl | rfl
              · exact ih a true (by omega) hva p hmemA
              · exact ih b true (by omega) hvb p (List.contains_iff_mem.mp hmemB)
          | xor =>
            simp only [List.mem_singleton] at hp; subst hp; exact ⟨hi, h1⟩
        | _ =>
          simp only [List.mem_singleton] at hp; subst hp; exact ⟨hi, h1⟩
      | _ =>
        rw [hop] at hp
        simp only [List.mem_singleton] at hp; subst hp; exact ⟨hi, h1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      unfold mustValsGo at hp
      rw [Array.getElem?_eq_getElem hi] at hp
      cases hop : dag[idx] with
      | app1 f a =>
        rw [hop] at hp hterm hopWf
        simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hopWf
        cases f with
        | pnot =>
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hmemA
          · exact ⟨hi, h1⟩
          · rw [hterm] at h1
            simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
            obtain ⟨va, hva, hfn⟩ := h1
            have hvaEq := pnot_eq_zero hfn; subst hvaEq
            exact ih a true (by omega) hva p hmemA
        | _ =>
          simp only [List.mem_singleton] at hp; subst hp; exact ⟨hi, h1⟩
      | _ =>
        rw [hop] at hp
        simp only [List.mem_singleton] at hp; subst hp; exact ⟨hi, h1⟩

private theorem forcedArray_mem :
    ∀ (us : List (Nat × ℤ)) (arr : Array (Option ℤ)) (P : Nat → ℤ → Prop),
      (∀ i z, arr.getD i none = some z → P i z) →
      (∀ p ∈ us, P p.1 p.2) →
      ∀ i z, (us.foldl (fun a p => a.setIfInBounds p.1 (some p.2)) arr).getD i none = some z → P i z := by
  intro us
  induction us with
  | nil => intro arr P hA _ i z hi; exact hA i z hi
  | cons p rest ih =>
    intro arr P hA hUs i z hi
    simp only [List.foldl_cons] at hi
    apply ih (arr.setIfInBounds p.1 (some p.2)) P ?_ (fun w hw => hUs w (List.mem_cons_of_mem _ hw)) i z hi
    intro j z' hj
    by_cases hju : j = p.1
    · subst hju
      by_cases hlt : p.1 < arr.size
      · have hlt' : p.1 < (arr.setIfInBounds p.1 (some p.2)).size := by rw [Array.size_setIfInBounds]; exact hlt
        rw [array_getD_lt _ _ _ hlt', Array.getElem_setIfInBounds_self (xs := arr) (i := p.1) (a := some p.2) (h := hlt')] at hj
        simp only [Option.some.injEq] at hj; subst hj
        exact hUs p (List.mem_cons_self ..)
      · have hlt' : ¬(p.1 < (arr.setIfInBounds p.1 (some p.2)).size) := by rw [Array.size_setIfInBounds]; exact hlt
        rw [array_getD_ge _ _ _ hlt'] at hj; cases hj
    · apply hA j z'
      have hsz : (arr.setIfInBounds p.1 (some p.2)).size = arr.size := Array.size_setIfInBounds
      by_cases hlt : j < arr.size
      · have hlt' : j < (arr.setIfInBounds p.1 (some p.2)).size := by omega
        rw [array_getD_lt _ _ _ hlt'] at hj
        rw [array_getD_lt _ _ _ hlt]
        have hne : (arr.setIfInBounds p.1 (some p.2))[j] = arr[j] :=
          Array.getElem_setIfInBounds_ne (xs := arr) (i := p.1) (j := j) (a := some p.2) (hj := hlt) (h := Ne.symm hju)
        rwa [hne] at hj
      · have hlt' : ¬(j < (arr.setIfInBounds p.1 (some p.2)).size) := by omega
        rw [array_getD_ge _ _ _ hlt'] at hj
        cases hj

/-- Semantic invariant for concrete point assignment `pt`. -/
def PtMatches (pt : List (Var × ℤ)) (env : Var → Option (Val 𝕜)) : Prop :=
  ∀ v z, (pt.find? fun p => p.1 == v).map (·.2) = some z →
    ∀ val, env v = some val → val = .int z

/-- Semantic invariant for a single DAG node's Kleene-3 value. -/
def NodeValOk (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (t : SymTerm) (val? : Option ℤ) : Prop :=
  ∀ z, val? = some z → ∀ v, t.evalVal env M0 = some v → v = .int z

private theorem evalDagOp_sound {dag : Array BoxDagOp} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : List (Var × ℤ)} {vals : Array (Option ℤ)} {i : Nat}
    (hpt : PtMatches pt env)
    (hopWf : dag[i]?.isSome = true → ∀ op, dag[i]? = some op → op.wfAt i = true)
    (hvals : ∀ j, j < i → NodeValOk env M0 (boxDagTerm dag j) (vals.getD j none))
    (op : BoxDagOp) (hopEq : dag[i]? = some op) :
    NodeValOk env M0 (boxDagStep (boxDagTerms dag) op) (evalDagOp pt vals op) := by
  have hwfI : op.wfAt i = true := hopWf (by simp [hopEq]) op hopEq
  intro z hz v hv
  cases op with
  | const c =>
    simp only [evalDagOp, Option.some.injEq] at hz; subst hz
    simp only [boxDagStep, SymTerm.evalVal, Option.some.injEq] at hv; exact hv.symm
  | var w =>
    simp only [evalDagOp] at hz
    simp only [boxDagStep, SymTerm.evalVal] at hv
    exact hpt w z hz v hv
  | atom t => simp [evalDagOp] at hz
  | app1 f a =>
    simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hwfI
    have hA := hvals a hwfI
    simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, hfn⟩ := hv
    cases f with
    | pnot =>
      simp only [evalDagOp, Option.map_eq_some_iff] at hz
      obtain ⟨za, hza, rfl⟩ := hz
      have hvaEq := hA za hza va hva; subst hvaEq
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
        Option.map_some, Option.some.injEq] at hfn
      exact hfn.symm
    | cvt ss st sd dt dw =>
      simp only [evalDagOp, Option.bind_eq_some_iff] at hz
      obtain ⟨za, hza, hfe⟩ := hz
      have hvaEq := hA za hza va hva; subst hvaEq
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, hfe,
        Option.map_some, Option.some.injEq] at hfn
      exact hfn.symm
    | assumed _ =>
      simp only [evalDagOp] at hz
      have hvaEq := hA z hz va hva; subst hvaEq
      simp only [Fn1.evalVal, Option.some.injEq] at hfn; exact hfn.symm
    | _ => simp [evalDagOp] at hz
  | app2 f a b =>
    simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hwfI
    have hA := hvals a hwfI.1
    have hB := hvals b hwfI.2
    simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [evalDagOp] at hz
        by_cases h0 : (vals.getD a none == some 0 || vals.getD b none == some 0) = true
        · simp only [h0, ↓reduceIte, Option.some.injEq] at hz; subst hz
          simp only [Bool.or_eq_true, beq_iff_eq] at h0
          rcases h0 with ha0 | hb0
          · have hvaEq := hA 0 ha0 va hva; subst hvaEq
            rw [pbin_and_zero_l] at hfn; injection hfn with hEq; exact hEq.symm
          · have hvbEq := hB 0 hb0 vb hvb; subst hvbEq
            rw [pbin_and_zero_r] at hfn; injection hfn with hEq; exact hEq.symm
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hz
          cases hga : vals.getD a none with
          | none => simp [hga] at hz
          | some za =>
            cases hgb : vals.getD b none with
            | none => simp [hga, hgb] at hz
            | some zb =>
              simp only [hga, hgb, Option.some.injEq] at hz; subst hz
              have hvaEq := hA za hga va hva; subst hvaEq
              have hvbEq := hB zb hgb vb hvb; subst hvbEq
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Option.map_some, Option.some.injEq] at hfn
              exact hfn.symm
      | or =>
        simp only [evalDagOp] at hz
        by_cases h1 : (vals.getD a none == some 1 || vals.getD b none == some 1) = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hz; subst hz
          simp only [Bool.or_eq_true, beq_iff_eq] at h1
          rcases h1 with ha1 | hb1
          · have hvaEq := hA 1 ha1 va hva; subst hvaEq
            rw [pbin_or_one_l] at hfn; injection hfn with hEq; exact hEq.symm
          · have hvbEq := hB 1 hb1 vb hvb; subst hvbEq
            rw [pbin_or_one_r] at hfn; injection hfn with hEq; exact hEq.symm
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hz
          cases hga : vals.getD a none with
          | none => simp [hga] at hz
          | some za =>
            cases hgb : vals.getD b none with
            | none => simp [hga, hgb] at hz
            | some zb =>
              simp only [hga, hgb, Option.some.injEq] at hz; subst hz
              have hvaEq := hA za hga va hva; subst hvaEq
              have hvbEq := hB zb hgb vb hvb; subst hvbEq
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Option.map_some, Option.some.injEq] at hfn
              exact hfn.symm
      | xor =>
        simp only [evalDagOp] at hz
        cases hga : vals.getD a none with
        | none => simp [hga] at hz
        | some za =>
          cases hgb : vals.getD b none with
          | none => simp [hga, hgb] at hz
          | some zb =>
            simp only [hga, hgb, Option.some.injEq] at hz; subst hz
            have hvaEq := hA za hga va hva; subst hvaEq
            have hvbEq := hB zb hgb vb hvb; subst hvbEq
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
              Option.map_some, Option.some.injEq] at hfn
            exact hfn.symm
    | ibin op ty | shl ty | shr ty | setp cmp ty =>
      simp only [evalDagOp] at hz
      cases hga : vals.getD a none with
      | none => simp [hga] at hz
      | some za =>
        cases hgb : vals.getD b none with
        | none => simp [hga, hgb] at hz
        | some zb =>
          simp only [hga, hgb] at hz
          have hvaEq := hA za hga va hva; subst hvaEq
          have hvbEq := hB zb hgb vb hvb; subst hvbEq
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, hz,
            Option.map_some, Option.some.injEq] at hfn
          exact hfn.symm
    | zbin op zty =>
      simp only [evalDagOp] at hz
      cases hga : vals.getD a none with
      | none => simp [hga] at hz
      | some za =>
        cases hgb : vals.getD b none with
        | none => simp [hga, hgb] at hz
        | some zb =>
          simp only [hga, hgb] at hz
          have hvaEq := hA za hga va hva; subst hvaEq
          have hvbEq := hB zb hgb vb hvb; subst hvbEq
          simp only [Fn2.evalVal, hz, Option.map_some, Option.some.injEq] at hfn
          exact hfn.symm
    | zcmp cmp =>
      simp only [evalDagOp] at hz
      cases hga : vals.getD a none with
      | none => simp [hga] at hz
      | some za =>
        cases hgb : vals.getD b none with
        | none => simp [hga, hgb] at hz
        | some zb =>
          simp only [hga, hgb, Option.some.injEq] at hz; subst hz
          have hvaEq := hA za hga va hva; subst hvaEq
          have hvbEq := hB zb hgb vb hvb; subst hvbEq
          simp only [Fn2.evalVal, Option.some.injEq] at hfn
          exact hfn.symm
    | _ => simp [evalDagOp] at hz
  | app3 f a b c =>
    simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hwfI
    have hA := hvals a hwfI.1
    have hB := hvals b hwfI.2.1
    have hC := hvals c hwfI.2.2
    cases f with
    | selp =>
      simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, hbr⟩ := hv
      simp only [evalDagOp] at hz
      cases hga : vals.getD a none with
      | none => simp [hga] at hz
      | some za =>
        simp only [hga] at hz
        have hvaEq := hA za hga va hva; subst hvaEq
        by_cases h1 : za = 1
        · subst h1
          simp only [beq_self_eq_true, ↓reduceIte] at hz
          simp only [↓reduceIte] at hbr
          exact hB z hz v hbr
        · have hne : (za == 1) = false := beq_false_of_ne h1
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hz
          have hneV : (Val.int za : Val 𝕜) ≠ .int 1 := fun h => h1 (Val.int.inj h)
          simp only [hneV, ↓reduceIte] at hbr
          exact hC z hz v hbr
    | madLo ty =>
      simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, vb, hvb, vc, hvc, hfn⟩ := hv
      simp only [evalDagOp] at hz
      cases hga : vals.getD a none with
      | none => simp [hga] at hz
      | some za =>
        cases hgb : vals.getD b none with
        | none => simp [hga, hgb] at hz
        | some zb =>
          cases hgc : vals.getD c none with
          | none => simp [hga, hgb, hgc] at hz
          | some zc =>
            simp only [hga, hgb, hgc] at hz
            have hvaEq := hA za hga va hva; subst hvaEq
            have hvbEq := hB zb hgb vb hvb; subst hvbEq
            have hvcEq := hC zc hgc vc hvc; subst hvcEq
            simp only [Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, hz,
              Option.map_some, Option.some.injEq] at hfn
            exact hfn.symm
    | _ => simp [evalDagOp] at hz

private theorem evalDagPoint_sound {dag : Array BoxDagOp} {forced : Array (Option ℤ)}
    {pt : List (Var × ℤ)} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hwf : boxDagWf dag = true) (hpt : PtMatches pt env)
    (hforced : ∀ i z, forced.getD i none = some z → (boxDagTerm dag i).evalVal env M0 = some (.int z)) :
    (evalDagPoint dag forced pt).2 = false ∧
    ∀ i, i < dag.size → NodeValOk env M0 (boxDagTerm dag i) ((evalDagPoint dag forced pt).1.getD i none) := by
  unfold evalDagPoint
  suffices h : ∀ (n : Nat), n ≤ dag.size →
      let res := (List.range n).foldl (init := (Array.mkEmpty dag.size, false)) fun (vals, bad) i =>
        let raw := match dag[i]? with
          | some op => evalDagOp pt vals op
          | none => none
        match forced.getD i none with
        | some fz =>
          let clash := match raw with
            | some rz => rz != fz
            | none => false
          (vals.push (some fz), bad || clash)
        | none => (vals.push raw, bad)
      res.1.size = n ∧ res.2 = false ∧ ∀ j, j < n → NodeValOk env M0 (boxDagTerm dag j) (res.1.getD j none) by
    have ⟨_, hbad, hok⟩ := h dag.size le_rfl
    exact ⟨hbad, hok⟩
  intro n
  induction n with
  | zero => intro _; exact ⟨rfl, rfl, fun j hj => by omega⟩
  | succ k ih =>
    intro hle
    have ⟨hsz, hbad, hok⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (init := (Array.mkEmpty dag.size, false)) fun (vals, bad) i =>
      let raw := match dag[i]? with
        | some op => evalDagOp pt vals op
        | none => none
      match forced.getD i none with
      | some fz =>
        let clash := match raw with
          | some rz => rz != fz
          | none => false
        (vals.push (some fz), bad || clash)
      | none => (vals.push raw, bad)
    have hklt : k < dag.size := by omega
    have hwfK : ∀ (_ : dag[k]?.isSome = true) (op : BoxDagOp), dag[k]? = some op → op.wfAt k = true := by
      intro _ op hop
      rw [Array.getElem?_eq_getElem hklt, Option.some.injEq] at hop
      subst hop
      exact boxDagWf_getElem hwf hklt
    have hrawOk : NodeValOk env M0 (boxDagTerm dag k)
        (match dag[k]? with | some op => evalDagOp pt prev.1 op | none => none) := by
      rw [Array.getElem?_eq_getElem hklt, boxDagTerm_eq_boxDagStep hwf hklt]
      exact evalDagOp_sound hpt hwfK hok dag[k] (Array.getElem?_eq_getElem hklt)
    rcases prev with ⟨vals, bad⟩
    dsimp only at hsz hbad hok hrawOk ⊢
    cases hf : forced.getD k none with
    | none =>
      dsimp only
      refine ⟨by rw [Array.size_push, hsz], hbad, fun j hj => ?_⟩
      by_cases hjk : j < k
      · have h1 : j < vals.size := by omega
        have h2 : j < (vals.push (match dag[k]? with | some op => evalDagOp pt vals op | none => none)).size := by rw [Array.size_push]; omega
        rw [array_getD_lt _ _ _ h2, Array.getElem_push_lt h1, ← array_getD_lt _ _ _ h1]
        exact hok j hjk
      · have heq : j = k := by omega
        subst j
        have h2 : k < (vals.push (match dag[k]? with | some op => evalDagOp pt vals op | none => none)).size := by rw [Array.size_push]; omega
        rw [array_getD_lt _ _ _ h2]
        have h3 : (vals.push (match dag[k]? with | some op => evalDagOp pt vals op | none => none))[vals.size] =
            (match dag[k]? with | some op => evalDagOp pt vals op | none => none) := Array.getElem_push_eq
        rw [show (vals.push (match dag[k]? with | some op => evalDagOp pt vals op | none => none))[k] =
            (match dag[k]? with | some op => evalDagOp pt vals op | none => none) by simpa only [hsz] using h3]
        exact hrawOk
    | some fz =>
      dsimp only
      have hclashFalse : (match (match dag[k]? with | some op => evalDagOp pt vals op | none => none) with
          | some rz => rz != fz | none => false) = false := by
        cases hraw : (match dag[k]? with | some op => evalDagOp pt vals op | none => none) with
        | none => rfl
        | some rz =>
          have hv := hforced k fz hf
          have hEq := hrawOk rz hraw (.int fz) hv
          injection hEq with hEq
          simp [hEq]
      refine ⟨by rw [Array.size_push, hsz], by rw [hbad, hclashFalse]; rfl, fun j hj => ?_⟩
      by_cases hjk : j < k
      · have h1 : j < vals.size := by omega
        have h2 : j < (vals.push (some fz)).size := by rw [Array.size_push]; omega
        rw [array_getD_lt _ _ _ h2, Array.getElem_push_lt h1, ← array_getD_lt _ _ _ h1]
        exact hok j hjk
      · have heq : j = k := by omega
        subst j
        have h2 : k < (vals.push (some fz)).size := by rw [Array.size_push]; omega
        rw [array_getD_lt _ _ _ h2]
        have h3 : (vals.push (some fz))[vals.size] = some fz := Array.getElem_push_eq
        rw [show (vals.push (some fz))[k] = some fz by simpa only [hsz] using h3]
        intro z hz v hv
        simp only [Option.some.injEq] at hz; subst hz
        rw [hforced k fz hf, Option.some.injEq] at hv; exact hv.symm

private theorem ptMatches_cons {pt : List (Var × ℤ)} {env : Var → Option (Val 𝕜)} {v : Var} {z : ℤ}
    (hpt : PtMatches pt env) (hv : ∀ val, env v = some val → val = .int z) :
    PtMatches ((v, z) :: pt) env := by
  intro w z' hfind val hval
  simp only [List.find?_cons] at hfind
  cases hvw : (v == w) with
  | true =>
    have heq : v = w := beq_iff_eq.mp hvw; subst heq
    simp only [hvw, Option.map_some, Option.some.injEq] at hfind; subst hfind
    exact hv val hval
  | false =>
    simp only [hvw] at hfind
    exact hpt w z' hfind val hval

private theorem checkBoxGo_sound {dag : Array BoxDagOp} {forced : Array (Option ℤ)} {rootIdx : Nat}
    {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hwf : boxDagWf dag = true) (hroot : rootIdx < dag.size)
    (hm : IntBndsHold m env)
    (hforced : ∀ i z, forced.getD i none = some z → (boxDagTerm dag i).evalVal env M0 = some (.int z)) :
    ∀ (box : List (Var × ℤ × ℤ)) (pt : List (Var × ℤ)),
      PtMatches pt env → boxInMap m box = true →
      checkBoxGo dag forced rootIdx pt box = true →
      ∀ v, (boxDagTerm dag rootIdx).evalVal env M0 = some v → v = .int 0 := by
  intro box
  induction box with
  | nil =>
    intro pt hpt _ hchk v hv
    have ⟨hbad, hok⟩ := evalDagPoint_sound hwf hpt hforced
    simp only [checkBoxGo, hbad, Bool.false_or, beq_iff_eq] at hchk
    exact hok rootIdx hroot 0 hchk v hv
  | cons entry rest ih =>
    obtain ⟨w, lo, hi⟩ := entry
    intro pt hpt hbox hchk v hv
    simp only [boxInMap, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbox
    obtain ⟨⟨hle, hfind⟩, hrestBox⟩ := hbox
    have hnotLt : ¬(hi < lo) := by omega
    simp only [checkBoxGo, hnotLt, ↓reduceIte, List.all_eq_true] at hchk
    cases hwv : env w with
    | none =>
      have h0mem : 0 ∈ List.range (hi - lo + 1).toNat := List.mem_range.mpr (by omega)
      have hsub := hchk 0 h0mem
      have hpt' : PtMatches ((w, lo + (0 : ℤ)) :: pt) env :=
        ptMatches_cons hpt (fun val hval => by rw [hwv] at hval; cases hval)
      exact ih ((w, lo + (0 : ℤ)) :: pt) hpt' hrestBox hsub v hv
    | some val =>
      obtain ⟨z, rfl, h1, h2⟩ := hm w lo hi hfind val hwv
      let k : Nat := (z - lo).toNat
      have hkmem : k ∈ List.range (hi - lo + 1).toNat := List.mem_range.mpr (by omega)
      have hsub := hchk k hkmem
      have hzk : lo + (k : ℤ) = z := by dsimp only [k]; omega
      have hpt' : PtMatches ((w, lo + (k : ℤ)) :: pt) env :=
        ptMatches_cons hpt (fun val' hval' => by rw [hwv, Option.some.injEq] at hval'; subst hval'; rw [hzk])
      exact ih ((w, lo + (k : ℤ)) :: pt) hpt' hrestBox hsub v hv

private theorem valTrie_getAux_empty : ∀ d n, ValTrie.empty.getAux d n = none := by
  intro d; cases d <;> intro n <;> rfl

private theorem valTrie_getAux_setAux_eq :
    ∀ (d n : Nat) (x : Option ℤ) (t : ValTrie), n < 2 ^ d →
      (t.setAux d n x).getAux d n = x := by
  intro d
  induction d with
  | zero => intro n x t _; simp [ValTrie.setAux, ValTrie.getAux]
  | succ d ih =>
    intro n x t hn
    have hq : n / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    cases t with
    | empty =>
      simp only [ValTrie.setAux]
      split_ifs with he
      · simp only [ValTrie.getAux, he, ↓reduceIte]; exact ih (n / 2) x .empty hq
      · simp only [ValTrie.getAux, he, ↓reduceIte]; exact ih (n / 2) x .empty hq
    | node v l r =>
      simp only [ValTrie.setAux]
      split_ifs with he
      · simp only [ValTrie.getAux, he, ↓reduceIte]; exact ih (n / 2) x l hq
      · simp only [ValTrie.getAux, he, ↓reduceIte]; exact ih (n / 2) x r hq

private theorem valTrie_getAux_setAux_ne :
    ∀ (d m n : Nat) (x : Option ℤ) (t : ValTrie), m < 2 ^ d → n < 2 ^ d → m ≠ n →
      (t.setAux d n x).getAux d m = t.getAux d m := by
  intro d
  induction d with
  | zero => intro m n x t hm hn hne; omega
  | succ d ih =>
    intro m n x t hm hn hne
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hmq : m / 2 < 2 ^ d := by omega
    have hnq : n / 2 < 2 ^ d := by omega
    cases t with
    | empty =>
      simp only [ValTrie.setAux]
      split_ifs with hne2
      · simp only [ValTrie.getAux]
        split_ifs with hme2
        · have hqm : m / 2 ≠ n / 2 := by
            simp only [beq_iff_eq] at hne2 hme2; omega
          rw [ih (m / 2) (n / 2) x .empty hmq hnq hqm, valTrie_getAux_empty]
        · rfl
      · simp only [ValTrie.getAux]
        split_ifs with hme2
        · rfl
        · have hqm : m / 2 ≠ n / 2 := by
            simp only [beq_iff_eq] at hne2 hme2; omega
          rw [ih (m / 2) (n / 2) x .empty hmq hnq hqm, valTrie_getAux_empty]
    | node v l r =>
      simp only [ValTrie.setAux]
      split_ifs with hne2
      · simp only [ValTrie.getAux]
        split_ifs with hme2
        · have hqm : m / 2 ≠ n / 2 := by
            simp only [beq_iff_eq] at hne2 hme2; omega
          exact ih (m / 2) (n / 2) x l hmq hnq hqm
        · rfl
      · simp only [ValTrie.getAux]
        split_ifs with hme2
        · rfl
        · have hqm : m / 2 ≠ n / 2 := by
            simp only [beq_iff_eq] at hne2 hme2; omega
          exact ih (m / 2) (n / 2) x r hmq hnq hqm

private theorem forcedTrie_mem (d : Nat) :
    ∀ (us : List (Nat × ℤ)) (tr : ValTrie) (P : Nat → ℤ → Prop),
      (∀ i z, i < 2 ^ d → tr.getAux d i = some z → P i z) →
      (∀ p ∈ us, p.1 < 2 ^ d ∧ P p.1 p.2) →
      ∀ i z, i < 2 ^ d → (us.foldl (fun a p => a.setAux d p.1 (some p.2)) tr).getAux d i = some z → P i z := by
  intro us
  induction us with
  | nil => intro tr P hT _ i z hi hget; exact hT i z hi hget
  | cons p rest ih =>
    intro tr P hT hUs i z hi hget
    simp only [List.foldl_cons] at hget
    apply ih (tr.setAux d p.1 (some p.2)) P ?_ (fun w hw => hUs w (List.mem_cons_of_mem _ hw)) i z hi hget
    intro j z' hj hjget
    have hp0 := hUs p (List.mem_cons_self ..)
    by_cases hjp : j = p.1
    · subst hjp
      rw [valTrie_getAux_setAux_eq d p.1 (some p.2) tr hp0.1, Option.some.injEq] at hjget
      subst hjget; exact hp0.2
    · rw [valTrie_getAux_setAux_ne d j p.1 (some p.2) tr hj hp0.1 hjp] at hjget
      exact hT j z' hj hjget

private theorem evalDagOpTrie_sound {dag : Array BoxDagOp} {d : Nat}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : List (Var × ℤ)} {vals : ValTrie} {i : Nat} {op : BoxDagOp}
    (hpt : PtMatches pt env) (hwfI : op.wfAt i = true)
    (hvals : ∀ j, j < i → NodeValOk env M0 (boxDagTerm dag j) (vals.getAux d j)) :
    NodeValOk env M0 (boxDagStep (boxDagTerms dag) op) (evalDagOpTrie d pt vals op) := by
  intro z hz v hv
  cases op with
  | const c =>
    simp only [evalDagOpTrie, Option.some.injEq] at hz; subst hz
    simp only [boxDagStep, SymTerm.evalVal, Option.some.injEq] at hv; exact hv.symm
  | var w =>
    simp only [evalDagOpTrie] at hz
    simp only [boxDagStep, SymTerm.evalVal] at hv
    exact hpt w z hz v hv
  | atom t => simp [evalDagOpTrie] at hz
  | app1 f a =>
    simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hwfI
    have hA := hvals a hwfI
    simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, hfn⟩ := hv
    cases f with
    | pnot =>
      simp only [evalDagOpTrie, Option.map_eq_some_iff] at hz
      obtain ⟨za, hza, rfl⟩ := hz
      have hvaEq := hA za hza va hva; subst hvaEq
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
        Option.map_some, Option.some.injEq] at hfn
      exact hfn.symm
    | cvt ss st sd dt dw =>
      simp only [evalDagOpTrie, Option.bind_eq_some_iff] at hz
      obtain ⟨za, hza, hfe⟩ := hz
      have hvaEq := hA za hza va hva; subst hvaEq
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, hfe,
        Option.map_some, Option.some.injEq] at hfn
      exact hfn.symm
    | assumed _ =>
      simp only [evalDagOpTrie] at hz
      have hvaEq := hA z hz va hva; subst hvaEq
      simp only [Fn1.evalVal, Option.some.injEq] at hfn; exact hfn.symm
    | _ => simp [evalDagOpTrie] at hz
  | app2 f a b =>
    simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hwfI
    have hA := hvals a hwfI.1
    have hB := hvals b hwfI.2
    simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [evalDagOpTrie] at hz
        by_cases h0 : (vals.getAux d a == some 0 || vals.getAux d b == some 0) = true
        · simp only [h0, ↓reduceIte, Option.some.injEq] at hz; subst hz
          simp only [Bool.or_eq_true, beq_iff_eq] at h0
          rcases h0 with ha0 | hb0
          · have hvaEq := hA 0 ha0 va hva; subst hvaEq
            rw [pbin_and_zero_l] at hfn; injection hfn with hEq; exact hEq.symm
          · have hvbEq := hB 0 hb0 vb hvb; subst hvbEq
            rw [pbin_and_zero_r] at hfn; injection hfn with hEq; exact hEq.symm
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hz
          cases hga : vals.getAux d a with
          | none => simp [hga] at hz
          | some za =>
            cases hgb : vals.getAux d b with
            | none => simp [hga, hgb] at hz
            | some zb =>
              simp only [hga, hgb, Option.some.injEq] at hz; subst hz
              have hvaEq := hA za hga va hva; subst hvaEq
              have hvbEq := hB zb hgb vb hvb; subst hvbEq
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Option.map_some, Option.some.injEq] at hfn
              exact hfn.symm
      | or =>
        simp only [evalDagOpTrie] at hz
        by_cases h1 : (vals.getAux d a == some 1 || vals.getAux d b == some 1) = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hz; subst hz
          simp only [Bool.or_eq_true, beq_iff_eq] at h1
          rcases h1 with ha1 | hb1
          · have hvaEq := hA 1 ha1 va hva; subst hvaEq
            rw [pbin_or_one_l] at hfn; injection hfn with hEq; exact hEq.symm
          · have hvbEq := hB 1 hb1 vb hvb; subst hvbEq
            rw [pbin_or_one_r] at hfn; injection hfn with hEq; exact hEq.symm
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hz
          cases hga : vals.getAux d a with
          | none => simp [hga] at hz
          | some za =>
            cases hgb : vals.getAux d b with
            | none => simp [hga, hgb] at hz
            | some zb =>
              simp only [hga, hgb, Option.some.injEq] at hz; subst hz
              have hvaEq := hA za hga va hva; subst hvaEq
              have hvbEq := hB zb hgb vb hvb; subst hvbEq
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Option.map_some, Option.some.injEq] at hfn
              exact hfn.symm
      | xor =>
        simp only [evalDagOpTrie] at hz
        cases hga : vals.getAux d a with
        | none => simp [hga] at hz
        | some za =>
          cases hgb : vals.getAux d b with
          | none => simp [hga, hgb] at hz
          | some zb =>
            simp only [hga, hgb, Option.some.injEq] at hz; subst hz
            have hvaEq := hA za hga va hva; subst hvaEq
            have hvbEq := hB zb hgb vb hvb; subst hvbEq
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
              Option.map_some, Option.some.injEq] at hfn
            exact hfn.symm
    | ibin op ty | shl ty | shr ty | setp cmp ty =>
      simp only [evalDagOpTrie] at hz
      cases hga : vals.getAux d a with
      | none => simp [hga] at hz
      | some za =>
        cases hgb : vals.getAux d b with
        | none => simp [hga, hgb] at hz
        | some zb =>
          simp only [hga, hgb] at hz
          have hvaEq := hA za hga va hva; subst hvaEq
          have hvbEq := hB zb hgb vb hvb; subst hvbEq
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, hz,
            Option.map_some, Option.some.injEq] at hfn
          exact hfn.symm
    | zbin op zty =>
      simp only [evalDagOpTrie] at hz
      cases hga : vals.getAux d a with
      | none => simp [hga] at hz
      | some za =>
        cases hgb : vals.getAux d b with
        | none => simp [hga, hgb] at hz
        | some zb =>
          simp only [hga, hgb] at hz
          have hvaEq := hA za hga va hva; subst hvaEq
          have hvbEq := hB zb hgb vb hvb; subst hvbEq
          simp only [Fn2.evalVal, hz, Option.map_some, Option.some.injEq] at hfn
          exact hfn.symm
    | zcmp cmp =>
      simp only [evalDagOpTrie] at hz
      cases hga : vals.getAux d a with
      | none => simp [hga] at hz
      | some za =>
        cases hgb : vals.getAux d b with
        | none => simp [hga, hgb] at hz
        | some zb =>
          simp only [hga, hgb, Option.some.injEq] at hz; subst hz
          have hvaEq := hA za hga va hva; subst hvaEq
          have hvbEq := hB zb hgb vb hvb; subst hvbEq
          simp only [Fn2.evalVal, Option.some.injEq] at hfn
          exact hfn.symm
    | _ => simp [evalDagOpTrie] at hz
  | app3 f a b c =>
    simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hwfI
    have hA := hvals a hwfI.1
    have hB := hvals b hwfI.2.1
    have hC := hvals c hwfI.2.2
    cases f with
    | selp =>
      simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, hbr⟩ := hv
      simp only [evalDagOpTrie] at hz
      cases hga : vals.getAux d a with
      | none => simp [hga] at hz
      | some za =>
        simp only [hga] at hz
        have hvaEq := hA za hga va hva; subst hvaEq
        by_cases h1 : za = 1
        · subst h1
          simp only [beq_self_eq_true, ↓reduceIte] at hz
          simp only [↓reduceIte] at hbr
          exact hB z hz v hbr
        · have hne : (za == 1) = false := beq_false_of_ne h1
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hz
          have hneV : (Val.int za : Val 𝕜) ≠ .int 1 := fun h => h1 (Val.int.inj h)
          simp only [hneV, ↓reduceIte] at hbr
          exact hC z hz v hbr
    | madLo ty =>
      simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, vb, hvb, vc, hvc, hfn⟩ := hv
      simp only [evalDagOpTrie] at hz
      cases hga : vals.getAux d a with
      | none => simp [hga] at hz
      | some za =>
        cases hgb : vals.getAux d b with
        | none => simp [hga, hgb] at hz
        | some zb =>
          cases hgc : vals.getAux d c with
          | none => simp [hga, hgb, hgc] at hz
          | some zc =>
            simp only [hga, hgb, hgc] at hz
            have hvaEq := hA za hga va hva; subst hvaEq
            have hvbEq := hB zb hgb vb hvb; subst hvbEq
            have hvcEq := hC zc hgc vc hvc; subst hvcEq
            simp only [Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, hz,
              Option.map_some, Option.some.injEq] at hfn
            exact hfn.symm
    | _ => simp [evalDagOpTrie] at hz

private theorem evalDagPointTrieAux_sound {dag : Array BoxDagOp} {d : Nat}
    {forced : ValTrie} {subOv : Option (Nat × ℤ)} {pt : List (Var × ℤ)}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hwf : boxDagWf dag = true) (hcap : dag.size ≤ 2 ^ d) (hpt : PtMatches pt env)
    (hforced : ∀ i z, i < dag.size → forced.getAux d i = some z → (boxDagTerm dag i).evalVal env M0 = some (.int z))
    (hsub : ∀ si sz, subOv = some (si, sz) → NodeValOk env M0 (boxDagTerm dag si) (some sz)) :
    ∀ (ops : List BoxDagOp) (i : Nat) (vals : ValTrie) (hlen : i + ops.length = dag.size),
      (∀ k (hk : k < ops.length), ops[k] = dag[i + k]'(by omega)) →
      (∀ j, j < i → NodeValOk env M0 (boxDagTerm dag j) (vals.getAux d j)) →
      (evalDagPointTrieAux d forced subOv pt i ops vals false).2 = false ∧
      ∀ j, j < dag.size → NodeValOk env M0 (boxDagTerm dag j) ((evalDagPointTrieAux d forced subOv pt i ops vals false).1.getAux d j) := by
  intro ops
  induction ops with
  | nil =>
    intro i vals hlen _ hok
    have hi : i = dag.size := by simp at hlen; exact hlen
    subst hi
    exact ⟨rfl, hok⟩
  | cons op rest ih =>
    intro i vals hlen helem hok
    have hiLt : i < dag.size := by simp at hlen; omega
    have hiCap : i < 2 ^ d := by omega
    have hopEq : op = dag[i]'hiLt := by
      have h0 := helem 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
    have hwfI : op.wfAt i = true := by rw [hopEq]; exact boxDagWf_getElem hwf hiLt
    have hrawOk : ∀ (ov : Option (Nat × ℤ)),
        (∀ si sz, ov = some (si, sz) → NodeValOk env M0 (boxDagTerm dag si) (some sz)) →
        NodeValOk env M0 (boxDagTerm dag i)
          (match ov with | some (si, sz) => if i == si then some sz else evalDagOpTrie d pt vals op | none => evalDagOpTrie d pt vals op) := by
      intro ov hov
      cases ov with
      | none =>
        rw [boxDagTerm_eq_boxDagStep hwf hiLt, ← hopEq]
        exact evalDagOpTrie_sound hpt hwfI hok
      | some p =>
        obtain ⟨si, sz⟩ := p
        by_cases his : i = si
        · subst his; simp only [beq_self_eq_true, ↓reduceIte]; exact hov i sz rfl
        · have hne : (i == si) = false := beq_false_of_ne his
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [boxDagTerm_eq_boxDagStep hwf hiLt, ← hopEq]
          exact evalDagOpTrie_sound hpt hwfI hok
    have hrawOk := hrawOk subOv hsub
    simp only [evalDagPointTrieAux]
    set raw := match subOv with | some (si, sz) => if i == si then some sz else evalDagOpTrie d pt vals op | none => evalDagOpTrie d pt vals op
    have hrestElem : ∀ k (hk : k < rest.length), rest[k] = dag[(i + 1) + k]'(by simp at hlen; omega) := by
      intro k hk
      have h := helem (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h
    cases hf : forced.getAux d i with
    | none =>
      apply ih (i + 1) (vals.setAux d i raw) (by simp at hlen; omega) hrestElem
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [valTrie_getAux_setAux_eq d j raw vals hiCap]; exact hrawOk
      · rw [valTrie_getAux_setAux_ne d j i raw vals (by omega) hiCap hji]; exact hok j (by omega)
    | some fz =>
      have hclashAux : ∀ (r : Option ℤ), NodeValOk env M0 (boxDagTerm dag i) r →
          (match r with | some rz => rz != fz | none => false) = false := by
        intro r hr
        cases r with
        | none => rfl
        | some rz =>
          have hv := hforced i fz hiLt hf
          have hEq := hr rz rfl (.int fz) hv
          injection hEq with hEq
          simp [hEq]
      have hclashFalse := hclashAux raw hrawOk
      simp only [hclashFalse, Bool.false_or]
      apply ih (i + 1) (vals.setAux d i (some fz)) (by simp at hlen; omega) hrestElem
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [valTrie_getAux_setAux_eq d j (some fz) vals hiCap]
        intro z hz v hv; simp only [Option.some.injEq] at hz; subst hz
        rw [hforced j fz hiLt hf, Option.some.injEq] at hv; exact hv.symm
      · rw [valTrie_getAux_setAux_ne d j i (some fz) vals (by omega) hiCap hji]; exact hok j (by omega)

private theorem evalDagPointTrie_sound {dag : Array BoxDagOp} {d : Nat}
    {forced : ValTrie} {subOv : Option (Nat × ℤ)} {pt : List (Var × ℤ)}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hwf : boxDagWf dag = true) (hcap : dag.size ≤ 2 ^ d) (hpt : PtMatches pt env)
    (hforced : ∀ i z, i < dag.size → forced.getAux d i = some z → (boxDagTerm dag i).evalVal env M0 = some (.int z))
    (hsub : ∀ si sz, subOv = some (si, sz) → NodeValOk env M0 (boxDagTerm dag si) (some sz)) :
    (evalDagPointTrie d dag forced subOv pt).2 = false ∧
    ∀ j, j < dag.size → NodeValOk env M0 (boxDagTerm dag j) ((evalDagPointTrie d dag forced subOv pt).1.getAux d j) := by
  unfold evalDagPointTrie
  exact evalDagPointTrieAux_sound hwf hcap hpt hforced hsub dag.toList 0 .empty
    (by simp) (fun k hk => by simp) (fun j hj => by omega)

private theorem checkBoxGoTrie_sound {dag : Array BoxDagOp} {d : Nat}
    {forced : ValTrie} {rootIdx : Nat} {subOv : Option (Nat × ℤ)}
    {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hwf : boxDagWf dag = true) (hroot : rootIdx < dag.size) (hcap : dag.size ≤ 2 ^ d)
    (hm : IntBndsHold m env)
    (hforced : ∀ i z, i < dag.size → forced.getAux d i = some z → (boxDagTerm dag i).evalVal env M0 = some (.int z))
    (hsub : ∀ si sz, subOv = some (si, sz) → NodeValOk env M0 (boxDagTerm dag si) (some sz)) :
    ∀ (box : List (Var × ℤ × ℤ)) (pt : List (Var × ℤ)),
      PtMatches pt env → boxInMap m box = true →
      checkBoxGoTrie d dag forced rootIdx subOv pt box = true →
      ∀ v, (boxDagTerm dag rootIdx).evalVal env M0 = some v → v = .int 0 := by
  intro box
  induction box with
  | nil =>
    intro pt hpt _ hchk v hv
    have ⟨hbad, hok⟩ := evalDagPointTrie_sound hwf hcap hpt hforced hsub
    simp only [checkBoxGoTrie, hbad, Bool.false_or, beq_iff_eq] at hchk
    exact hok rootIdx hroot 0 hchk v hv
  | cons entry rest ih =>
    obtain ⟨w, lo, hi⟩ := entry
    intro pt hpt hbox hchk v hv
    simp only [boxInMap, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbox
    obtain ⟨⟨hle, hfind⟩, hrestBox⟩ := hbox
    have hnotLt : ¬(hi < lo) := by omega
    simp only [checkBoxGoTrie, hnotLt, ↓reduceIte, List.all_eq_true] at hchk
    cases hwv : env w with
    | none =>
      have h0mem : 0 ∈ List.range (hi - lo + 1).toNat := List.mem_range.mpr (by omega)
      have hsubChk := hchk 0 h0mem
      have hpt' : PtMatches ((w, lo + (0 : ℤ)) :: pt) env :=
        ptMatches_cons hpt (fun val hval => by rw [hwv] at hval; cases hval)
      exact ih ((w, lo + (0 : ℤ)) :: pt) hpt' hrestBox hsubChk v hv
    | some val =>
      obtain ⟨z, rfl, h1, h2⟩ := hm w lo hi hfind val hwv
      let k : Nat := (z - lo).toNat
      have hkmem : k ∈ List.range (hi - lo + 1).toNat := List.mem_range.mpr (by omega)
      have hsubChk := hchk k hkmem
      have hzk : lo + (k : ℤ) = z := by dsimp only [k]; omega
      have hpt' : PtMatches ((w, lo + (k : ℤ)) :: pt) env :=
        ptMatches_cons hpt (fun val' hval' => by rw [hwv, Option.some.injEq] at hval'; subst hval'; rw [hzk])
      exact ih ((w, lo + (k : ℤ)) :: pt) hpt' hrestBox hsubChk v hv

private theorem checkSubRangeGo_sound {subDag : Array BoxDagOp} {d subRoot : Nat} {subLo subHi : ℤ}
    {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hwf : boxDagWf subDag = true) (hroot : subRoot < subDag.size) (hcap : subDag.size ≤ 2 ^ d)
    (hm : IntBndsHold m env) :
    ∀ (subBox : List (Var × ℤ × ℤ)) (pt : List (Var × ℤ)),
      PtMatches pt env → boxInMap m subBox = true →
      checkSubRangeGo d subDag subRoot subLo subHi pt subBox = true →
      ∃ z : ℤ, subLo ≤ z ∧ z ≤ subHi ∧ NodeValOk env M0 (boxDagTerm subDag subRoot) (some z) := by
  intro subBox
  induction subBox with
  | nil =>
    intro pt hpt _ hchk
    have ⟨_, hok⟩ := evalDagPointTrie_sound (dag := subDag) (d := d) (M0 := M0) (forced := ValTrie.empty) (subOv := none) hwf hcap hpt
      (fun i z _ hf => by rw [valTrie_getAux_empty] at hf; cases hf) (fun _ _ h => by cases h)
    simp only [checkSubRangeGo] at hchk
    cases hget : (evalDagPointTrie d subDag .empty none pt).1.getAux d subRoot with
    | none => rw [hget] at hchk; cases hchk
    | some z =>
      rw [hget, decide_eq_true_eq] at hchk
      exact ⟨z, hchk.1, hchk.2, hget ▸ hok subRoot hroot⟩
  | cons entry rest ih =>
    obtain ⟨w, lo, hi⟩ := entry
    intro pt hpt hbox hchk
    simp only [boxInMap, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbox
    obtain ⟨⟨hle, hfind⟩, hrestBox⟩ := hbox
    have hnotLt : ¬(hi < lo) := by omega
    simp only [checkSubRangeGo, hnotLt, ↓reduceIte, List.all_eq_true] at hchk
    cases hwv : env w with
    | none =>
      have h0mem : 0 ∈ List.range (hi - lo + 1).toNat := List.mem_range.mpr (by omega)
      have hsubChk := hchk 0 h0mem
      have hpt' : PtMatches ((w, lo + (0 : ℤ)) :: pt) env :=
        ptMatches_cons hpt (fun val hval => by rw [hwv] at hval; cases hval)
      exact ih ((w, lo + (0 : ℤ)) :: pt) hpt' hrestBox hsubChk
    | some val =>
      obtain ⟨z, rfl, h1, h2⟩ := hm w lo hi hfind val hwv
      let k : Nat := (z - lo).toNat
      have hkmem : k ∈ List.range (hi - lo + 1).toNat := List.mem_range.mpr (by omega)
      have hsubChk := hchk k hkmem
      have hzk : lo + (k : ℤ) = z := by dsimp only [k]; omega
      have hpt' : PtMatches ((w, lo + (k : ℤ)) :: pt) env :=
        ptMatches_cons hpt (fun val' hval' => by rw [hwv, Option.some.injEq] at hval'; subst hval'; rw [hzk])
      exact ih ((w, lo + (k : ℤ)) :: pt) hpt' hrestBox hsubChk

/-- **Main Soundness Theorem**: if `checkBoxCondFalse dag rootIdx fuel box = true`, then
`boxDagTerm dag rootIdx` NEVER evaluates to `some (.int 1)` under any `M0`, params, or sregs. -/
theorem boxCondFalse_sound {dag : Array BoxDagOp} {rootIdx fuel : Nat}
    {m : IntBndMap} {box : List (Var × ℤ × ℤ)} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hm : IntBndsHold m env) (hbox : boxInMap m box = true)
    (hchk : checkBoxCondFalse dag rootIdx fuel box = true) :
    (boxDagTerm dag rootIdx).evalVal env M0 ≠ some (.int 1) := by
  intro h1
  unfold checkBoxCondFalse at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hwf, hroot⟩, hcap⟩, hboxChk⟩ := hchk
  have hmust := mustValsGo_sound hwf fuel rootIdx true hroot h1
  set d := trieDepth dag.size
  set forcedList := mustValsGo dag fuel rootIdx true
  set forced : ValTrie := forcedList.foldl (fun tr p => tr.setAux d p.1 (some p.2)) ValTrie.empty
  have hforced : ∀ i z, i < dag.size → forced.getAux d i = some z → (boxDagTerm dag i).evalVal env M0 = some (.int z) := by
    intro i z hi hget
    apply forcedTrie_mem d forcedList ValTrie.empty (fun j w => (boxDagTerm dag j).evalVal env M0 = some (.int w))
      (fun j w _ hE => by rw [valTrie_getAux_empty] at hE; cases hE)
      (fun p hp => ⟨by have := (hmust p hp).1; omega, (hmust p hp).2⟩)
      i z (by omega) hget
  have h0 := checkBoxGoTrie_sound (subOv := none) hwf hroot hcap hm hforced
    (fun _ _ h => by cases h) box [] (fun _ _ h => by simp at h) hbox hboxChk (.int 1) h1
  cases h0

/-- **Sub-Expression Abstraction Soundness**: if `subDag[subRoot]` evaluates to an integer in
`[subLo, subHi]` on `subBox`, equals `dag[subIdx]`, and `checkBoxCondFalseSub` refutes `rootIdx = 1`
across `box × [subLo, subHi]`, then `boxDagTerm dag rootIdx` NEVER evaluates to `some (.int 1)`. -/
theorem boxCondFalseSub_sound {dag subDag : Array BoxDagOp} {rootIdx fuel subRoot subIdx : Nat}
    {subLo subHi : ℤ} {m : IntBndMap} {box subBox : List (Var × ℤ × ℤ)}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hSubEq : boxDagTerm subDag subRoot = boxDagTerm dag subIdx)
    (hm : IntBndsHold m env) (hsubBox : boxInMap m subBox = true)
    (hsubChk : checkBoxSubRange subDag subRoot subBox subLo subHi = true)
    (hbox : boxInMap m box = true)
    (hchk : checkBoxCondFalseSub dag rootIdx fuel box subIdx subLo subHi = true) :
    (boxDagTerm dag rootIdx).evalVal env M0 ≠ some (.int 1) := by
  intro h1
  unfold checkBoxSubRange at hsubChk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsubChk
  obtain ⟨⟨⟨⟨hsubWf, hsubRoot⟩, hsubCap⟩, hsubLe⟩, hsubGo⟩ := hsubChk
  obtain ⟨zSub, hzLo, hzHi, hzOk⟩ := checkSubRangeGo_sound hsubWf hsubRoot hsubCap hm subBox []
    (fun _ _ h => by simp at h) hsubBox hsubGo
  rw [hSubEq] at hzOk
  unfold checkBoxCondFalseSub at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hwf, hroot⟩, _⟩, hcap⟩, _⟩, hAll⟩ := hchk
  have hmust := mustValsGo_sound hwf fuel rootIdx true hroot h1
  set d := trieDepth dag.size
  set forcedList := mustValsGo dag fuel rootIdx true
  set forced : ValTrie := forcedList.foldl (fun tr p => tr.setAux d p.1 (some p.2)) ValTrie.empty
  have hforced : ∀ i z, i < dag.size → forced.getAux d i = some z → (boxDagTerm dag i).evalVal env M0 = some (.int z) := by
    intro i z hi hget
    apply forcedTrie_mem d forcedList ValTrie.empty (fun j w => (boxDagTerm dag j).evalVal env M0 = some (.int w))
      (fun j w _ hE => by rw [valTrie_getAux_empty] at hE; cases hE)
      (fun p hp => ⟨by have := (hmust p hp).1; omega, (hmust p hp).2⟩)
      i z (by omega) hget
  let k : Nat := (zSub - subLo).toNat
  have hkMem : k ∈ List.range (subHi - subLo + 1).toNat := List.mem_range.mpr (by omega)
  have hboxChk := List.all_eq_true.mp hAll k hkMem
  have hzk : subLo + (k : ℤ) = zSub := by dsimp only [k]; omega
  rw [hzk] at hboxChk
  have h0 := checkBoxGoTrie_sound (subOv := some (subIdx, zSub)) hwf hroot hcap hm hforced
    (fun si sz h => by injection h with hp; injection hp with h1' h2'; subst h1'; subst h2'; exact hzOk)
    box [] (fun _ _ h => by simp at h) hbox hboxChk (.int 1) h1
  cases h0

/-- General `selp` dead-`then` elimination from any proof `c.evalVal env M0 ≠ some (.int 1)`. -/
theorem evalVal_pbin_and_one_left {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm}
    (h : (SymTerm.app2 (.pbin .and) a b).evalVal env M0 = some (.int 1)) :
    a.evalVal env M0 = some (.int 1) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨va, hva, vb, _, hfn⟩ := h
  obtain ⟨rfl, _⟩ := pbin_and_eq_one hfn
  exact hva

theorem evalVal_pbin_and_one_right {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm}
    (h : (SymTerm.app2 (.pbin .and) a b).evalVal env M0 = some (.int 1)) :
    b.evalVal env M0 = some (.int 1) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨va, _, vb, hvb, hfn⟩ := h
  obtain ⟨_, rfl⟩ := pbin_and_eq_one hfn
  exact hvb

theorem evalVal_pbin_or_one {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm}
    (h : (SymTerm.app2 (.pbin .or) a b).evalVal env M0 = some (.int 1)) :
    a.evalVal env M0 = some (.int 1) ∨ b.evalVal env M0 = some (.int 1) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨va, hva, vb, hvb, hfn⟩ := h
  rcases pbin_or_eq_one hfn with rfl | rfl
  · exact Or.inl hva
  · exact Or.inr hvb

theorem evalVal_mk_pbin_and_one {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm}
    (ha : a.evalVal env M0 = some (.int 1)) (hb : b.evalVal env M0 = some (.int 1)) :
    (SymTerm.app2 (.pbin .and) a b).evalVal env M0 = some (.int 1) := by
  simp [SymTerm.evalVal, ha, hb, Fn2.evalVal, Fn2.isData, Fn2.eval]

private theorem selp_condFalse_eq {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hfalse : c.evalVal env M0 ≠ some (.int 1)) {vExact : Val 𝕜}
    (hv : exactVal env M0 (.app3 .selp c a b) = some vExact) :
    exactVal env M0 b = some vExact ∧
    (SymTerm.app3 .selp c a b).hwVal unspecified env M0 = b.hwVal unspecified env M0 := by
  obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hv
  have hcvEv : c.evalVal env M0 = some cv := by rwa [exactVal_of_noRounding hcNoR] at hcv
  have hne1 : cv ≠ .int 1 := fun heq => hfalse (heq ▸ hcvEv)
  simp only [hne1, ↓reduceIte] at hbr
  refine ⟨hbr, ?_⟩
  have hcvHw : c.hwVal unspecified env M0 = some cv := by
    rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hcvEv]
  simp [SymTerm.hwVal, hcvHw, hne1]

theorem rule_selp_condFalse_dy {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {c a b : SymTerm} {eb : DyEst}
    (hcNoR : c.noRounding = true) (hfalse : c.evalVal env M0 ≠ some (.int 1))
    (hb : eb.Holds unspecified env M0 F b) :
    eb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, hb.2.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_condFalse_eq (unspecified := unspecified) hcNoR hfalse hv
  obtain ⟨ex, hw, vHw, hhw, hofE, hofH, h1, h2, h3⟩ := hb.2.2 vExact hbEx
  exact ⟨ex, hw, vHw, hHwEq.trans hhw, hofE, hofH, h1, h2, h3⟩

theorem rule_selp_condFalse_inf {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {c a b : SymTerm} {eb : InfDyEst}
    (hcNoR : c.noRounding = true) (hfalse : c.evalVal env M0 ≠ some (.int 1))
    (hb : eb.Holds unspecified env M0 F b) :
    eb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_condFalse_eq (unspecified := unspecified) hcNoR hfalse hv
  obtain ⟨vHw, hhw, hrest⟩ := hb.2 vExact hbEx
  exact ⟨vHw, hHwEq.trans hhw, hrest⟩

theorem rule_selp_condFalse_mag {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {c a b : SymTerm} {mb : MagDyEst}
    (hcNoR : c.noRounding = true) (hfalse : c.evalVal env M0 ≠ some (.int 1))
    (hb : mb.Holds unspecified env M0 F b) :
    mb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, hb.2.1, hb.2.2.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_condFalse_eq (unspecified := unspecified) hcNoR hfalse hv
  obtain ⟨ex, hw, M, vHw, hhw, hofE, hofH, h1, h2, h3⟩ := hb.2.2.2 vExact hbEx
  exact ⟨ex, hw, M, vHw, hHwEq.trans hhw, hofE, hofH, h1, h2, h3⟩

/-! ## 4. Dead-Branch Elimination Rules (`DyEst`, `InfDyEst`, `MagDyEst`) -/

private theorem selp_deadBox_eq {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {dag : Array BoxDagOp} {rootIdx fuel : Nat} {box : List (Var × ℤ × ℤ)}
    {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hdag : boxDagTerm dag rootIdx = c)
    (hm : IntBndsHold m env) (hbox : boxInMap m box = true)
    (hchk : checkBoxCondFalse dag rootIdx fuel box = true) {vExact : Val 𝕜}
    (hv : exactVal env M0 (.app3 .selp c a b) = some vExact) :
    exactVal env M0 b = some vExact ∧
    (SymTerm.app3 .selp c a b).hwVal unspecified env M0 = b.hwVal unspecified env M0 := by
  obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hv
  have hcvEv : c.evalVal env M0 = some cv := by rwa [exactVal_of_noRounding hcNoR] at hcv
  have hne1 : cv ≠ .int 1 := by
    intro heq; subst heq
    exact boxCondFalse_sound hm hbox hchk (hdag.symm ▸ hcvEv)
  simp only [hne1, ↓reduceIte] at hbr
  refine ⟨hbr, ?_⟩
  have hcvHw : c.hwVal unspecified env M0 = some cv := by
    rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hcvEv]
  simp [SymTerm.hwVal, hcvHw, hne1]

/-- Dead `then` branch elimination via finite-box Kleene-3 DAG check (`DyEst`). -/
theorem rule_selp_deadBox_dy {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {F : FloatFormat} {dag : Array BoxDagOp} {rootIdx fuel : Nat}
    {box : List (Var × ℤ × ℤ)} {c a b : SymTerm} {eb : DyEst}
    (hcNoR : c.noRounding = true) (hdag : boxDagTerm dag rootIdx = c)
    (hm : IntBndsHold m env) (hbox : boxInMap m box = true)
    (hchk : checkBoxCondFalse dag rootIdx fuel box = true)
    (hb : eb.Holds unspecified env M0 F b) :
    eb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, hb.2.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_deadBox_eq (unspecified := unspecified) hcNoR hdag hm hbox hchk hv
  obtain ⟨ex, hw, vHw, hhw, hofE, hofH, h1, h2, h3⟩ := hb.2.2 vExact hbEx
  exact ⟨ex, hw, vHw, hHwEq.trans hhw, hofE, hofH, h1, h2, h3⟩

/-- Dead `then` branch elimination via finite-box Kleene-3 DAG check (`InfDyEst`). -/
theorem rule_selp_deadBox_inf {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {F : FloatFormat} {dag : Array BoxDagOp} {rootIdx fuel : Nat}
    {box : List (Var × ℤ × ℤ)} {c a b : SymTerm} {eb : InfDyEst}
    (hcNoR : c.noRounding = true) (hdag : boxDagTerm dag rootIdx = c)
    (hm : IntBndsHold m env) (hbox : boxInMap m box = true)
    (hchk : checkBoxCondFalse dag rootIdx fuel box = true)
    (hb : eb.Holds unspecified env M0 F b) :
    eb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_deadBox_eq (unspecified := unspecified) hcNoR hdag hm hbox hchk hv
  obtain ⟨vHw, hhw, hrest⟩ := hb.2 vExact hbEx
  exact ⟨vHw, hHwEq.trans hhw, hrest⟩

/-- Dead `then` branch elimination via finite-box Kleene-3 DAG check (`MagDyEst`). -/
theorem rule_selp_deadBox_mag {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {F : FloatFormat} {dag : Array BoxDagOp} {rootIdx fuel : Nat}
    {box : List (Var × ℤ × ℤ)} {c a b : SymTerm} {mb : MagDyEst}
    (hcNoR : c.noRounding = true) (hdag : boxDagTerm dag rootIdx = c)
    (hm : IntBndsHold m env) (hbox : boxInMap m box = true)
    (hchk : checkBoxCondFalse dag rootIdx fuel box = true)
    (hb : mb.Holds unspecified env M0 F b) :
    mb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, hb.2.1, hb.2.2.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_deadBox_eq (unspecified := unspecified) hcNoR hdag hm hbox hchk hv
  obtain ⟨ex, hw, M, vHw, hhw, hofE, hofH, h1, h2, h3⟩ := hb.2.2.2 vExact hbEx
  exact ⟨ex, hw, M, vHw, hHwEq.trans hhw, hofE, hofH, h1, h2, h3⟩

/-! ## 5. Linear-Time DAG Step Lemmas (`boxDagTerm` equality & `SymTerm.noRounding`) -/

theorem boxDagTerm_const {dag : Array BoxDagOp} {i : Nat} {z : ℤ}
    (hwf : boxDagWf dag = true) (hi : i < dag.size) (hop : dag[i] = .const z) :
    boxDagTerm dag i = .const z := by
  rw [boxDagTerm_eq_boxDagStep hwf hi, hop]; rfl

theorem boxDagTerm_var {dag : Array BoxDagOp} {i : Nat} {v : Var}
    (hwf : boxDagWf dag = true) (hi : i < dag.size) (hop : dag[i] = .var v) :
    boxDagTerm dag i = .var v := by
  rw [boxDagTerm_eq_boxDagStep hwf hi, hop]; rfl

theorem boxDagTerm_atom {dag : Array BoxDagOp} {i : Nat} {t : SymTerm}
    (hwf : boxDagWf dag = true) (hi : i < dag.size) (hop : dag[i] = .atom t) :
    boxDagTerm dag i = t := by
  rw [boxDagTerm_eq_boxDagStep hwf hi, hop]; rfl

theorem boxDagTerm_app1 {dag : Array BoxDagOp} {i a : Nat} {f : Fn1} {ta : SymTerm}
    (hwf : boxDagWf dag = true) (hi : i < dag.size) (hop : dag[i] = .app1 f a)
    (ha : boxDagTerm dag a = ta) :
    boxDagTerm dag i = .app1 f ta := by
  rw [boxDagTerm_eq_boxDagStep hwf hi, hop]; unfold boxDagStep; change SymTerm.app1 f (boxDagTerm dag a) = _; rw [ha]

theorem boxDagTerm_app2 {dag : Array BoxDagOp} {i a b : Nat} {f : Fn2} {ta tb : SymTerm}
    (hwf : boxDagWf dag = true) (hi : i < dag.size) (hop : dag[i] = .app2 f a b)
    (ha : boxDagTerm dag a = ta) (hb : boxDagTerm dag b = tb) :
    boxDagTerm dag i = .app2 f ta tb := by
  rw [boxDagTerm_eq_boxDagStep hwf hi, hop]; unfold boxDagStep
  change SymTerm.app2 f (boxDagTerm dag a) (boxDagTerm dag b) = _; rw [ha, hb]

theorem boxDagTerm_app3 {dag : Array BoxDagOp} {i a b c : Nat} {f : Fn3} {ta tb tc : SymTerm}
    (hwf : boxDagWf dag = true) (hi : i < dag.size) (hop : dag[i] = .app3 f a b c)
    (ha : boxDagTerm dag a = ta) (hb : boxDagTerm dag b = tb) (hc : boxDagTerm dag c = tc) :
    boxDagTerm dag i = .app3 f ta tb tc := by
  rw [boxDagTerm_eq_boxDagStep hwf hi, hop]; unfold boxDagStep
  change SymTerm.app3 f (boxDagTerm dag a) (boxDagTerm dag b) (boxDagTerm dag c) = _; rw [ha, hb, hc]

theorem noRounding_const (z : ℤ) : (SymTerm.const z).noRounding = true := rfl
theorem noRounding_var (v : Var) : (SymTerm.var v).noRounding = true := rfl
theorem noRounding_unknown : SymTerm.unknown.noRounding = true := rfl

theorem noRounding_app1 {f : Fn1} {a : SymTerm}
    (hf : (!f.rounds) = true) (ha : a.noRounding = true) :
    (SymTerm.app1 f a).noRounding = true := by
  simp [SymTerm.noRounding, hf, ha]

theorem noRounding_app2 {f : Fn2} {a b : SymTerm}
    (hf : (!f.rounds) = true) (ha : a.noRounding = true) (hb : b.noRounding = true) :
    (SymTerm.app2 f a b).noRounding = true := by
  simp [SymTerm.noRounding, hf, ha, hb]

theorem noRounding_app3 {f : Fn3} {a b c : SymTerm}
    (hf : (!f.rounds) = true) (ha : a.noRounding = true) (hb : b.noRounding = true) (hc : c.noRounding = true) :
    (SymTerm.app3 f a b c).noRounding = true := by
  simp [SymTerm.noRounding, hf, ha, hb, hc]

end Soundness

/-! ## 6. Forced-Node Finite-Box Checker with Two-Pass Equality Propagation

Generalises `checkBoxCondFalse` to dead shared-memory overwrite guards whose read address depends on
symbolic loop-carried quantities (e.g. a remainder loop reading `sLSE` after an unrolled main loop):
whenever `mustValsGo` already forces a 32-bit writer inverse index `u` to satisfy `setp.lt.u64 u N = 1`
(with `1 ≤ N ≤ 512`) and forces address equalities `setp.eq.s64 lhs rhs = 1`, we enumerate ONLY
`u ∈ [0, N - 1]` and propagate forced equalities in a second bottom-up Kleene-3 pass. -/

/-- Check that every cut site in `cutSites` is declared in `S.cutValueSets`. -/
def cutSitesInSummary (S : KernelNumericsSummary) (cutSites : List Nat) : Bool :=
  cutSites.all fun s => S.cutValueSets.any fun p => p.1 == s

/-- Single-node check for whether `op` is guaranteed to evaluate to `Val.int _` given `pureArr` for
its children, `m` for variables, and `cutSites` for `.cutValue` sites. -/
def dagPureIntOp (m : IntBndMap) (cutSites : List Nat) (pureArr : Array Bool) : BoxDagOp → Bool
  | .const _ => true
  | .var v => (m.find v).isSome
  | .app1 (.cvt _ _ _ _ _) a | .app1 (.assumed _) a | .app1 .pnot a => pureArr.getD a false
  | .app2 (.ibin _ _) a b | .app2 (.shl _) a b | .app2 (.shr _) a b
  | .app2 (.setp _ _) a b | .app2 (.pbin _) a b | .app2 (.zbin _ _) a b | .app2 (.zcmp _) a b =>
    pureArr.getD a false && pureArr.getD b false
  | .app2 (.cutValue s _) a b => cutSites.contains s && pureArr.getD a false && pureArr.getD b false
  | .app3 (.madLo _) a b c | .app3 .selp a b c =>
    pureArr.getD a false && pureArr.getD b false && pureArr.getD c false
  | _ => false

/-- Linear bottom-up pure-integer table for every node of `dag`. -/
def dagPureInt (dag : Array BoxDagOp) (m : IntBndMap) (cutSites : List Nat) : Array Bool :=
  (List.range dag.size).foldl (init := Array.mkEmpty dag.size) fun arr i =>
    match dag[i]? with
    | some op => arr.push (dagPureIntOp m cutSites arr op)
    | none => arr.push false

/-- Whether node `i` is a pure-integer 32-bit PTX op (`ibin`/`shl`/`shr` with `width = .w32`),
hence guaranteed to evaluate to `.int z` with `0 ≤ z < 2^32`. -/
def isU32Op (dag : Array BoxDagOp) (pureArr : Array Bool) (i : Nat) : Bool :=
  match dag[i]? with
  | some (.app2 (.ibin _ ty) a b) | some (.app2 (.shl ty) a b) | some (.app2 (.shr ty) a b) =>
    ty.width == .w32 && pureArr.getD a false && pureArr.getD b false
  | _ => false

/-- Two-pass O(N log N) Kleene-3 DAG evaluation using `ValTrie`: pass 1 evaluates from `forced`,
propagates any forced equality pairs `(a, b)` where one side became known, and pass 2 re-evaluates
with the enriched seed trie. -/
def evalDagPoint2Pass (d : Nat) (dag : Array BoxDagOp) (forced : ValTrie)
    (eqPairs : List (Nat × Nat)) (pt : List (Var × ℤ)) : ValTrie × Bool :=
  let (vals1, bad1) := evalDagPointTrie d dag forced none pt
  if bad1 then (vals1, true)
  else
    let forced2 := eqPairs.foldl (fun f p =>
      match vals1.getAux d p.1, vals1.getAux d p.2 with
      | some va, none => f.setAux d p.2 (some va)
      | none, some vb => f.setAux d p.1 (some vb)
      | _, _ => f) forced
    evalDagPointTrie d dag forced2 none pt

/-- Kernel-reducible dead-branch checker enumerating a forced 32-bit node `uNode` bounded by
`setp.lt.u64 uNode N = 1` (`1 ≤ N ≤ 512`) and propagating forced 32-bit equalities `eqIdxs`. -/
def checkForcedNodeBoxFalse (dag : Array BoxDagOp) (m : IntBndMap) (cutSites : List Nat)
    (rootIdx fuel ltIdx : Nat) (eqIdxs : List Nat) : Bool :=
  let d := trieDepth dag.size
  boxDagWf dag && decide (rootIdx < dag.size) && decide (dag.size ≤ 2 ^ d) &&
  let pureArr := dagPureInt dag m cutSites
  let forcedList := mustValsGo dag fuel rootIdx true
  let forced : ValTrie := forcedList.foldl (fun tr p => tr.setAux d p.1 (some p.2)) ValTrie.empty
  if forced.getAux d ltIdx != some 1 then false
  else
    match dag[ltIdx]? with
    | some (.app2 (.setp .lt { basic := .u, width := .w64 }) uNode cN) =>
      match dag[cN]? with
      | some (.const n) =>
        if !(1 ≤ n && n ≤ 512 && isU32Op dag pureArr uNode) then false
        else
          let eqPairs? : Option (List (Nat × Nat)) := eqIdxs.mapM fun ei =>
            if forced.getAux d ei != some 1 then none
            else match dag[ei]? with
              | some (.app2 (.setp .eq { basic := .s, width := .w64 }) a b) =>
                if isU32Op dag pureArr a && isU32Op dag pureArr b then some (a, b) else none
              | _ => none
          match eqPairs? with
          | none => false
          | some eqPairs =>
            (List.range n.toNat).all fun uVal =>
              let (vals, bad) := evalDagPoint2Pass d dag (forced.setAux d uNode (some (uVal : ℤ))) eqPairs []
              bad || (vals.getAux d rootIdx == some 0)
      | _ => false
    | _ => false

section ForcedNodeSoundness

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem dagPureIntOp_sound {S : KernelNumericsSummary} {dag : Array BoxDagOp}
    {m : IntBndMap} {cutSites : List Nat} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pureArr : Array Bool} {i : Nat} {op : BoxDagOp} {v : Val 𝕜}
    (hp : S.ParamsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    (hm : IntBndsHold m env) (hcuts : cutSitesInSummary S cutSites = true)
    (hwf : op.wfAt i = true)
    (hprev : ∀ j, j < i → pureArr.getD j false = true →
      ∀ val, (boxDagTerm dag j).evalVal env M0 = some val → ∃ z : ℤ, val = .int z)
    (hpure : dagPureIntOp m cutSites pureArr op = true)
    (hv : (boxDagStep (boxDagTerms dag) op).evalVal env M0 = some v) :
    ∃ z : ℤ, v = .int z := by
  cases op with
  | const z =>
    simp only [boxDagStep, SymTerm.evalVal, Option.some.injEq] at hv; exact ⟨z, hv.symm⟩
  | var w =>
    simp only [dagPureIntOp, Option.isSome_iff_exists] at hpure
    obtain ⟨⟨lo, hi⟩, hfind⟩ := hpure
    simp only [boxDagStep, SymTerm.evalVal] at hv
    obtain ⟨z, rfl, _, _⟩ := hm w lo hi hfind v hv
    exact ⟨z, rfl⟩
  | atom _ => simp [dagPureIntOp] at hpure
  | app1 f a =>
    simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hwf
    simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, hfn⟩ := hv
    cases f with
    | cvt _ _ _ _ _ =>
      obtain ⟨za, rfl⟩ := hprev a hwf hpure va hva
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
      obtain ⟨z, _, rfl⟩ := hfn; exact ⟨z, rfl⟩
    | assumed _ =>
      obtain ⟨za, rfl⟩ := hprev a hwf hpure va hva
      simp only [Fn1.evalVal, Option.some.injEq] at hfn; exact ⟨za, hfn.symm⟩
    | pnot =>
      obtain ⟨za, rfl⟩ := hprev a hwf hpure va hva
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
        Option.map_some, Option.some.injEq] at hfn
      exact ⟨1 - za, hfn.symm⟩
    | _ => simp [dagPureIntOp] at hpure
  | app2 f a b =>
    simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hwf
    simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
    cases f with
    | ibin _ _ | shl _ | shr _ | setp _ _ | pbin _ =>
      simp only [dagPureIntOp, Bool.and_eq_true] at hpure
      obtain ⟨za, rfl⟩ := hprev a hwf.1 hpure.1 va hva
      obtain ⟨zb, rfl⟩ := hprev b hwf.2 hpure.2 vb hvb
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
      obtain ⟨z, _, rfl⟩ := hfn; exact ⟨z, rfl⟩
    | zbin _ _ =>
      simp only [dagPureIntOp, Bool.and_eq_true] at hpure
      obtain ⟨za, rfl⟩ := hprev a hwf.1 hpure.1 va hva
      obtain ⟨zb, rfl⟩ := hprev b hwf.2 hpure.2 vb hvb
      simp only [Fn2.evalVal, Option.map_eq_some_iff] at hfn
      obtain ⟨z, _, rfl⟩ := hfn; exact ⟨z, rfl⟩
    | zcmp _ =>
      simp only [dagPureIntOp, Bool.and_eq_true] at hpure
      obtain ⟨za, rfl⟩ := hprev a hwf.1 hpure.1 va hva
      obtain ⟨zb, rfl⟩ := hprev b hwf.2 hpure.2 vb hvb
      simp only [Fn2.evalVal, Option.some.injEq] at hfn
      exact ⟨_, hfn.symm⟩
    | cutValue s wd =>
      simp only [dagPureIntOp, Bool.and_eq_true] at hpure
      obtain ⟨xa, rfl⟩ := hprev a hwf.1 hpure.1.2 va hva
      obtain ⟨xb, rfl⟩ := hprev b hwf.2 hpure.2 vb hvb
      have hsMem : s ∈ cutSites := List.contains_iff_mem.mp hpure.1.1
      have hany : S.cutValueSets.any (fun p => p.1 == s) = true := List.all_eq_true.mp hcuts s hsMem
      obtain ⟨⟨s', vs⟩, hvsMem, hsEq⟩ := List.any_eq_true.mp hany
      have hsEq' : s' = s := beq_iff_eq.mp hsEq; subst hsEq'
      simp only [Fn2.evalVal] at hfn
      rw [hagree (.cutAt s' xa xb) rfl] at hfn
      obtain ⟨z, rfl, _⟩ := hp.2.2.2.2 s' vs hvsMem xa xb v hfn
      exact ⟨z, rfl⟩
    | _ => simp [dagPureIntOp] at hpure
  | app3 f a b c =>
    simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hwf
    cases f with
    | selp =>
      simp only [dagPureIntOp, Bool.and_eq_true] at hpure
      simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, _, hbr⟩ := hv
      split_ifs at hbr
      · exact hprev b hwf.2.1 hpure.1.2 v hbr
      · exact hprev c hwf.2.2 hpure.2 v hbr
    | madLo _ =>
      simp only [dagPureIntOp, Bool.and_eq_true] at hpure
      simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, vb, hvb, vc, hvc, hfn⟩ := hv
      obtain ⟨za, rfl⟩ := hprev a hwf.1 hpure.1.1 va hva
      obtain ⟨zb, rfl⟩ := hprev b hwf.2.1 hpure.1.2 vb hvb
      obtain ⟨zc, rfl⟩ := hprev c hwf.2.2 hpure.2 vc hvc
      simp only [Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
      obtain ⟨z, _, rfl⟩ := hfn; exact ⟨z, rfl⟩
    | _ => simp [dagPureIntOp] at hpure

private theorem dagPureInt_sound {S : KernelNumericsSummary} {dag : Array BoxDagOp}
    {m : IntBndMap} {cutSites : List Nat} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hp : S.ParamsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    (hm : IntBndsHold m env) (hcuts : cutSitesInSummary S cutSites = true)
    (hwf : boxDagWf dag = true) :
    ∀ j, j < dag.size → (dagPureInt dag m cutSites).getD j false = true →
      ∀ v, (boxDagTerm dag j).evalVal env M0 = some v → ∃ z : ℤ, v = .int z := by
  let stepFn : Array Bool → Nat → Array Bool := fun arr i =>
    match dag[i]? with
    | some op => arr.push (dagPureIntOp m cutSites arr op)
    | none => arr.push false
  have hinv : ∀ k, k ≤ dag.size →
      let arr := (List.range k).foldl stepFn (Array.mkEmpty dag.size)
      arr.size = k ∧
      ∀ j, j < k → arr.getD j false = true →
        ∀ v, (boxDagTerm dag j).evalVal env M0 = some v → ∃ z : ℤ, v = .int z := by
    intro k
    induction k with
    | zero =>
      intro _; refine ⟨rfl, fun j hj => by omega⟩
    | succ k ih =>
      intro hk
      have ⟨hsz, hprev⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set arr := (List.range k).foldl stepFn (Array.mkEmpty dag.size)
      have hkLt : k < dag.size := by omega
      have hopWf : dag[k].wfAt k = true := boxDagWf_getElem hwf hkLt
      have hstep : stepFn arr k = arr.push (dagPureIntOp m cutSites arr dag[k]) := by
        simp only [stepFn, Array.getElem?_eq_getElem hkLt]
      rw [hstep]
      refine ⟨by rw [Array.size_push, hsz], fun j hj hget v hv => ?_⟩
      by_cases hjk : j < k
      · have hlt1 : j < (arr.push (dagPureIntOp m cutSites arr dag[k])).size := by rw [Array.size_push, hsz]; omega
        rw [array_getD_lt _ _ _ hlt1, Array.getElem_push_lt (by omega)] at hget
        have hget' : arr.getD j false = true := by rw [array_getD_lt _ _ _ (by omega)]; exact hget
        exact hprev j hjk hget' v hv
      · have hjeq : j = k := by omega
        subst j
        have hlt1 : k < (arr.push (dagPureIntOp m cutSites arr dag[k])).size := by rw [Array.size_push, hsz]; omega
        rw [array_getD_lt _ _ _ hlt1] at hget
        have hpushEq : (arr.push (dagPureIntOp m cutSites arr dag[k]))[k] = dagPureIntOp m cutSites arr dag[k] := by
          have := Array.getElem_push_eq (xs := arr) (x := dagPureIntOp m cutSites arr dag[k])
          simpa only [hsz] using this
        rw [hpushEq] at hget
        rw [boxDagTerm_eq_boxDagStep hwf hkLt] at hv
        exact dagPureIntOp_sound hp hagree hm hcuts hopWf hprev hget hv
  have ⟨_, hAll⟩ := hinv dag.size (Nat.le_refl _)
  exact hAll

private theorem isU32Op_sound {S : KernelNumericsSummary} {dag : Array BoxDagOp}
    {m : IntBndMap} {cutSites : List Nat} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {i : Nat} {v : Val 𝕜}
    (hp : S.ParamsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    (hm : IntBndsHold m env) (hcuts : cutSitesInSummary S cutSites = true)
    (hwf : boxDagWf dag = true) (hi : i < dag.size)
    (hu32 : isU32Op dag (dagPureInt dag m cutSites) i = true)
    (hv : (boxDagTerm dag i).evalVal env M0 = some v) :
    ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ 32 := by
  have hpure := dagPureInt_sound hp hagree hm hcuts hwf
  have hopWf : dag[i].wfAt i = true := boxDagWf_getElem hwf hi
  unfold isU32Op at hu32
  rw [Array.getElem?_eq_getElem hi] at hu32
  rw [boxDagTerm_eq_boxDagStep hwf hi] at hv
  cases hop : dag[i] with
  | app2 f a b =>
    rw [hop] at hu32 hv hopWf
    simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hopWf
    simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
    cases f with
    | ibin op ty =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hu32
      obtain ⟨⟨hw32, hpa⟩, hpb⟩ := hu32
      obtain ⟨za, rfl⟩ := hpure a (by omega) hpa va hva
      obtain ⟨zb, rfl⟩ := hpure b (by omega) hpb vb hvb
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_map, Option.map_eq_some_iff] at hfn
      obtain ⟨r, _, rfl⟩ := hfn
      have hbits : ty.width.bits = 32 := by rw [hw32]; rfl
      rw [hbits]
      exact ⟨r % 2 ^ 32, rfl, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
    | shl ty =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hu32
      obtain ⟨⟨hw32, hpa⟩, hpb⟩ := hu32
      obtain ⟨za, rfl⟩ := hpure a (by omega) hpa va hva
      obtain ⟨zb, rfl⟩ := hpure b (by omega) hpb vb hvb
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq] at hfn
      have hbits : ty.width.bits = 32 := by rw [hw32]; rfl
      rw [hbits] at hfn
      exact ⟨_, hfn.symm, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
    | shr ty =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hu32
      obtain ⟨⟨hw32, hpa⟩, hpb⟩ := hu32
      obtain ⟨za, rfl⟩ := hpure a (by omega) hpa va hva
      obtain ⟨zb, rfl⟩ := hpure b (by omega) hpb vb hvb
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq] at hfn
      have hbits : ty.width.bits = 32 := by rw [hw32]; rfl
      rw [hbits] at hfn
      exact ⟨_, hfn.symm, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
    | _ => simp at hu32
  | _ => rw [hop] at hu32; simp at hu32

private theorem toSigned_w64_of_u32 {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ 32) :
    toSigned .w64 z = z := by
  simp only [toSigned, Width.bits]
  split_ifs <;> omega

private theorem evalDagPoint2Pass_sound {d : Nat} {dag : Array BoxDagOp} {forced : ValTrie}
    {eqPairs : List (Nat × Nat)} {pt : List (Var × ℤ)}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hwf : boxDagWf dag = true) (hcap : dag.size ≤ 2 ^ d) (hpt : PtMatches pt env)
    (hforced : ∀ i z, i < dag.size → forced.getAux d i = some z → (boxDagTerm dag i).evalVal env M0 = some (.int z))
    (heqs : ∀ p ∈ eqPairs, p.1 < dag.size ∧ p.2 < dag.size ∧
      ∃ z : ℤ, (boxDagTerm dag p.1).evalVal env M0 = some (.int z) ∧
               (boxDagTerm dag p.2).evalVal env M0 = some (.int z)) :
    (evalDagPoint2Pass d dag forced eqPairs pt).2 = false ∧
    ∀ j, j < dag.size → NodeValOk env M0 (boxDagTerm dag j) ((evalDagPoint2Pass d dag forced eqPairs pt).1.getAux d j) := by
  have ⟨hbad1, hok1⟩ := evalDagPointTrie_sound (subOv := none) hwf hcap hpt hforced (fun _ _ h => by cases h)
  unfold evalDagPoint2Pass
  simp only [hbad1, Bool.false_eq_true, ↓reduceIte]
  have hforced2 : ∀ (ps : List (Nat × Nat)) (f : ValTrie),
      (∀ i z, i < dag.size → f.getAux d i = some z → (boxDagTerm dag i).evalVal env M0 = some (.int z)) →
      (∀ p ∈ ps, p.1 < dag.size ∧ p.2 < dag.size ∧
        ∃ z : ℤ, (boxDagTerm dag p.1).evalVal env M0 = some (.int z) ∧
                 (boxDagTerm dag p.2).evalVal env M0 = some (.int z)) →
      ∀ i z, i < dag.size → (ps.foldl (fun f p =>
        match (evalDagPointTrie d dag forced none pt).1.getAux d p.1, (evalDagPointTrie d dag forced none pt).1.getAux d p.2 with
        | some va, none => f.setAux d p.2 (some va)
        | none, some vb => f.setAux d p.1 (some vb)
        | _, _ => f) f).getAux d i = some z → (boxDagTerm dag i).evalVal env M0 = some (.int z) := by
    intro ps
    induction ps with
    | nil => intro f hf _ i z hi hget; exact hf i z hi hget
    | cons p rest ih =>
      intro f hf hps i z hi hget
      simp only [List.foldl_cons] at hget
      have hrest : ∀ q ∈ rest, _ := fun q hq => hps q (List.mem_cons_of_mem _ hq)
      have ⟨hp1, hp2, zEq, hz1, hz2⟩ := hps p (List.mem_cons_self ..)
      apply ih _ ?_ hrest i z hi hget
      intro j z' hj hjget
      cases hv1 : (evalDagPointTrie d dag forced none pt).1.getAux d p.1 with
      | none =>
        cases hv2 : (evalDagPointTrie d dag forced none pt).1.getAux d p.2 with
        | none => rw [hv1, hv2] at hjget; exact hf j z' hj hjget
        | some vb =>
          rw [hv1, hv2] at hjget
          have hvbEq : Val.int zEq = Val.int vb := hok1 p.2 hp2 vb hv2 (.int zEq) hz2
          injection hvbEq with hze
          by_cases hjp : j = p.1
          · subst hjp
            rw [valTrie_getAux_setAux_eq d p.1 (some vb) f (by omega), Option.some.injEq] at hjget
            subst hjget; rw [← hze]; exact hz1
          · rw [valTrie_getAux_setAux_ne d j p.1 (some vb) f (by omega) (by omega) hjp] at hjget
            exact hf j z' hj hjget
      | some va =>
        cases hv2 : (evalDagPointTrie d dag forced none pt).1.getAux d p.2 with
        | some _ => rw [hv1, hv2] at hjget; exact hf j z' hj hjget
        | none =>
          rw [hv1, hv2] at hjget
          have hvaEq : Val.int zEq = Val.int va := hok1 p.1 hp1 va hv1 (.int zEq) hz1
          injection hvaEq with hze
          by_cases hjp : j = p.2
          · subst hjp
            rw [valTrie_getAux_setAux_eq d p.2 (some va) f (by omega), Option.some.injEq] at hjget
            subst hjget; rw [← hze]; exact hz2
          · rw [valTrie_getAux_setAux_ne d j p.2 (some va) f (by omega) (by omega) hjp] at hjget
            exact hf j z' hj hjget
  exact evalDagPointTrie_sound (subOv := none) hwf hcap hpt (hforced2 eqPairs forced hforced heqs) (fun _ _ h => by cases h)

/-- Soundness of `checkForcedNodeBoxFalse`: if the forced-node 2-pass checker returns `true`, then
`boxDagTerm dag rootIdx` NEVER evaluates to `some (.int 1)`. -/
theorem forcedNodeBoxFalse_sound {S : KernelNumericsSummary} {dag : Array BoxDagOp}
    {m : IntBndMap} {cutSites : List Nat} {rootIdx fuel ltIdx : Nat} {eqIdxs : List Nat}
    {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hp : S.ParamsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    (hm : IntBndsHold m env) (hcuts : cutSitesInSummary S cutSites = true)
    (hchk : checkForcedNodeBoxFalse dag m cutSites rootIdx fuel ltIdx eqIdxs = true) :
    (boxDagTerm dag rootIdx).evalVal env M0 ≠ some (.int 1) := by
  intro h1
  unfold checkForcedNodeBoxFalse at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hwf, hroot⟩, hcap⟩, hrest⟩ := hchk
  set d := trieDepth dag.size
  set pureArr := dagPureInt dag m cutSites
  set forcedList := mustValsGo dag fuel rootIdx true
  set forced : ValTrie := forcedList.foldl (fun tr p => tr.setAux d p.1 (some p.2)) ValTrie.empty
  have hmust := mustValsGo_sound hwf fuel rootIdx true hroot h1
  have hforced : ∀ i z, i < dag.size → forced.getAux d i = some z → (boxDagTerm dag i).evalVal env M0 = some (.int z) := by
    intro i z hi hget
    apply forcedTrie_mem d forcedList ValTrie.empty (fun j w => (boxDagTerm dag j).evalVal env M0 = some (.int w))
      (fun j w _ hE => by rw [valTrie_getAux_empty] at hE; cases hE)
      (fun p hp' => ⟨by have := (hmust p hp').1; omega, (hmust p hp').2⟩)
      i z (by omega) hget
  have hlt1 : forced.getAux d ltIdx = some 1 := by
    by_contra hne
    have hbn : (forced.getAux d ltIdx != some 1) = true := by
      cases h : forced.getAux d ltIdx <;> simp [h] at hne ⊢; exact hne
    simp only [hbn, ↓reduceIte] at hrest
    exact Bool.false_ne_true hrest
  have hbnF : (forced.getAux d ltIdx != some 1) = false := by simp [hlt1]
  simp only [hbnF, Bool.false_eq_true, ↓reduceIte] at hrest
  cases hltOp : dag[ltIdx]? with
  | none => rw [hltOp] at hrest; cases hrest
  | some opLt =>
    rw [hltOp] at hrest
    cases opLt with
    | app2 fLt uNode cN =>
      cases fLt with
      | setp cmpLt tyLt =>
        cases cmpLt with
        | lt =>
          cases tyLt with
          | mk bLt wLt =>
            cases bLt with
            | u =>
              cases wLt with
              | w64 =>
                dsimp only at hrest
                cases hcOp : dag[cN]? with
                | none => rw [hcOp] at hrest; cases hrest
                | some opC =>
                  rw [hcOp] at hrest
                  cases opC with
                  | const n =>
                    dsimp only at hrest
                    split at hrest
                    · cases hrest
                    · rename_i hcond
                      have hcond' : (decide (1 ≤ n) && decide (n ≤ 512) && isU32Op dag pureArr uNode) = true := by
                        cases h : (decide (1 ≤ n) && decide (n ≤ 512) && isU32Op dag pureArr uNode)
                        · simp [h] at hcond
                        · rfl
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
                      obtain ⟨⟨hn1, hn512⟩, huU32⟩ := hcond'
                      -- Prove `ltIdx < dag.size`, `uNode < ltIdx`, `cN < ltIdx`
                      have hltSz : ltIdx < dag.size := by
                        by_contra hge
                        rw [Array.getElem?_eq_none (by omega)] at hltOp; cases hltOp
                      have hltWf : dag[ltIdx].wfAt ltIdx = true := boxDagWf_getElem hwf hltSz
                      have hltOpEq : dag[ltIdx] = .app2 (.setp .lt { basic := .u, width := .w64 }) uNode cN := by
                        rw [Array.getElem?_eq_getElem hltSz] at hltOp; injection hltOp
                      rw [hltOpEq] at hltWf
                      simp only [BoxDagOp.wfAt, decide_eq_true_eq] at hltWf
                      have huLt : uNode < dag.size := by omega
                      have hcLt : cN < dag.size := by omega
                      have hcOpEq : dag[cN] = .const n := by
                        rw [Array.getElem?_eq_getElem hcLt] at hcOp; injection hcOp
                      -- Extract `uNode` value `zu` with `0 ≤ zu < n`
                      have hltEval : (boxDagTerm dag ltIdx).evalVal env M0 = some (.int 1) := hforced ltIdx 1 hltSz hlt1
                      rw [boxDagTerm_eq_boxDagStep hwf hltSz, hltOpEq] at hltEval
                      simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hltEval
                      obtain ⟨vu, hvu, vc, hvc, hfnLt⟩ := hltEval
                      have hvcEq : vc = .int n := by
                        change (boxDagTerm dag cN).evalVal env M0 = some vc at hvc
                        rw [boxDagTerm_eq_boxDagStep hwf hcLt, hcOpEq] at hvc
                        simp only [boxDagStep, SymTerm.evalVal, Option.some.injEq] at hvc; exact hvc.symm
                      subst hvcEq
                      obtain ⟨zu, rfl, hzu0, hzu32⟩ := isU32Op_sound hp hagree hm hcuts hwf huLt huU32 hvu
                      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                        reduceCtorEq, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at hfnLt
                      have hzuLt : zu < n := by
                        split_ifs at hfnLt with hltz
                        · exact of_decide_eq_true hltz
                        · omega
                      -- Unpack `eqPairs?`
                      cases heqP : eqIdxs.mapM (fun ei =>
                          if forced.getAux d ei != some 1 then none
                          else match dag[ei]? with
                            | some (.app2 (.setp .eq { basic := .s, width := .w64 }) a b) =>
                              if isU32Op dag pureArr a = true ∧ isU32Op dag pureArr b = true then some (a, b) else none
                            | _ => none) with
                      | none => rw [heqP] at hrest; cases hrest
                      | some eqPairs =>
                        rw [heqP] at hrest
                        dsimp only at hrest
                        have hall := List.all_eq_true.mp hrest
                        -- Prove every pair in `eqPairs` has matching equal `.int` values
                        have heqSound : ∀ p ∈ eqPairs, p.1 < dag.size ∧ p.2 < dag.size ∧
                            ∃ z : ℤ, (boxDagTerm dag p.1).evalVal env M0 = some (.int z) ∧
                                     (boxDagTerm dag p.2).evalVal env M0 = some (.int z) := by
                          intro p hpMem
                          have hmemFn : ∀ (l : List Nat) (ps : List (Nat × Nat)),
                              l.mapM (fun ei =>
                                if forced.getAux d ei != some 1 then none
                                else match dag[ei]? with
                                  | some (.app2 (.setp .eq { basic := .s, width := .w64 }) a b) =>
                                    if isU32Op dag pureArr a = true ∧ isU32Op dag pureArr b = true then some (a, b) else none
                                  | _ => none) = some ps →
                              ∀ q ∈ ps, ∃ ei ∈ l,
                                forced.getAux d ei = some 1 ∧
                                dag[ei]? = some (.app2 (.setp .eq { basic := .s, width := .w64 }) q.1 q.2) ∧
                                isU32Op dag pureArr q.1 = true ∧ isU32Op dag pureArr q.2 = true := by
                            intro l
                            induction l with
                            | nil => intro ps hps q hq; simp at hps; subst hps; cases hq
                            | cons e es ihes =>
                              intro ps hps q hq
                              simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at hps
                              obtain ⟨p0, hp0, ps', hps', hPure⟩ := hps
                              simp only [pure, Option.some.injEq] at hPure
                              subst hPure
                              rcases List.mem_cons.mp hq with rfl | hq'
                              · refine ⟨e, List.mem_cons_self .., ?_⟩
                                split at hp0
                                · cases hp0
                                · rename_i hne1
                                  have hf1 : forced.getAux d e = some 1 := by
                                    cases hfe : forced.getAux d e <;> simp [hfe] at hne1 ⊢; exact hne1
                                  cases hde : dag[e]? with
                                  | none => rw [hde] at hp0; cases hp0
                                  | some opE =>
                                    rw [hde] at hp0
                                    cases opE with
                                    | app2 fE aE bE =>
                                      cases fE with
                                      | setp cE tE =>
                                        cases cE with
                                        | eq =>
                                          cases tE with
                                          | mk bE' wE =>
                                            cases bE' with
                                            | s =>
                                              cases wE with
                                              | w64 =>
                                                dsimp only at hp0
                                                split at hp0
                                                · rename_i hab
                                                  simp only [Option.some.injEq] at hp0; subst hp0
                                                  exact ⟨hf1, rfl, hab.1, hab.2⟩
                                                · cases hp0
                                              | _ => cases hp0
                                            | _ => cases hp0
                                        | _ => cases hp0
                                      | _ => cases hp0
                                    | _ => cases hp0
                              · obtain ⟨ei, hei, hrest'⟩ := ihes ps' hps' q hq'
                                exact ⟨ei, List.mem_cons_of_mem _ hei, hrest'⟩
                          obtain ⟨ei, _, hfei1, hdei, haU32, hbU32⟩ := hmemFn eqIdxs eqPairs heqP p hpMem
                          have heiSz : ei < dag.size := by
                            by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hdei; cases hdei
                          have heiOp : dag[ei] = .app2 (.setp .eq { basic := .s, width := .w64 }) p.1 p.2 := by
                            rw [Array.getElem?_eq_getElem heiSz] at hdei; injection hdei
                          have heiWf : dag[ei].wfAt ei = true := boxDagWf_getElem hwf heiSz
                          rw [heiOp] at heiWf
                          simp only [BoxDagOp.wfAt, decide_eq_true_eq] at heiWf
                          have hp1Lt : p.1 < dag.size := by omega
                          have hp2Lt : p.2 < dag.size := by omega
                          have heiEval := hforced ei 1 heiSz hfei1
                          rw [boxDagTerm_eq_boxDagStep hwf heiSz, heiOp] at heiEval
                          simp only [boxDagStep, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at heiEval
                          obtain ⟨va, hva, vb, hvb, hfnEq⟩ := heiEval
                          obtain ⟨za, rfl, hza0, hza32⟩ := isU32Op_sound hp hagree hm hcuts hwf hp1Lt haU32 hva
                          obtain ⟨zb, rfl, hzb0, hzb32⟩ := isU32Op_sound hp hagree hm hcuts hwf hp2Lt hbU32 hvb
                          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                            ↓reduceIte, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at hfnEq
                          rw [toSigned_w64_of_u32 hza0 hza32, toSigned_w64_of_u32 hzb0 hzb32] at hfnEq
                          have hzab : za = zb := by split_ifs at hfnEq with h; exact of_decide_eq_true h; omega
                          subst hzab
                          exact ⟨hp1Lt, hp2Lt, za, hva, hvb⟩
                        -- Specialize `hall` at `uVal = zu.toNat`
                        have hmemU : zu.toNat ∈ List.range n.toNat := List.mem_range.mpr (by omega)
                        have hsub := hall zu.toNat hmemU
                        have hzuCast : (zu.toNat : ℤ) = zu := Int.toNat_of_nonneg hzu0
                        rw [hzuCast] at hsub
                        have hforcedU : ∀ i z, i < dag.size → (forced.setAux d uNode (some zu)).getAux d i = some z →
                            (boxDagTerm dag i).evalVal env M0 = some (.int z) := by
                          intro i z hi hget
                          by_cases hiu : i = uNode
                          · subst i
                            rw [valTrie_getAux_setAux_eq d uNode (some zu) forced (by omega), Option.some.injEq] at hget
                            subst hget; exact hvu
                          · rw [valTrie_getAux_setAux_ne d i uNode (some zu) forced (by omega) (by omega) hiu] at hget
                            exact hforced i z hi hget
                        have ⟨hbad2, hok2⟩ := evalDagPoint2Pass_sound (pt := []) hwf hcap (fun _ _ h => by simp at h) hforcedU heqSound
                        simp only [hbad2, Bool.false_or, beq_iff_eq] at hsub
                        have h0 := hok2 rootIdx hroot 0 hsub (.int 1) h1
                        cases h0
                  | _ => cases hrest
              | _ => cases hrest
            | _ => cases hrest
        | _ => cases hrest
      | _ => cases hrest
    | _ => cases hrest

private theorem selp_deadForcedBox_eq {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {cutSites : List Nat} {dag : Array BoxDagOp} {rootIdx fuel ltIdx : Nat}
    {eqIdxs : List Nat} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hdag : boxDagTerm dag rootIdx = c)
    (hp : S.ParamsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    (hm : IntBndsHold m env) (hcuts : cutSitesInSummary S cutSites = true)
    (hchk : checkForcedNodeBoxFalse dag m cutSites rootIdx fuel ltIdx eqIdxs = true) {vExact : Val 𝕜}
    (hv : exactVal env M0 (.app3 .selp c a b) = some vExact) :
    exactVal env M0 b = some vExact ∧
    (SymTerm.app3 .selp c a b).hwVal unspecified env M0 = b.hwVal unspecified env M0 := by
  obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hv
  have hcvEv : c.evalVal env M0 = some cv := by rwa [exactVal_of_noRounding hcNoR] at hcv
  have hne1 : cv ≠ .int 1 := by
    intro heq; subst heq
    exact forcedNodeBoxFalse_sound hp hagree hm hcuts hchk (hdag.symm ▸ hcvEv)
  simp only [hne1, ↓reduceIte] at hbr
  refine ⟨hbr, ?_⟩
  have hcvHw : c.hwVal unspecified env M0 = some cv := by
    rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hcvEv]
  simp [SymTerm.hwVal, hcvHw, hne1]

/-- Dead `then` branch elimination via forced-node 2-pass Kleene-3 DAG check (`DyEst`). -/
theorem rule_selp_deadForcedBox_dy {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {cutSites : List Nat} {F : FloatFormat} {dag : Array BoxDagOp}
    {rootIdx fuel ltIdx : Nat} {eqIdxs : List Nat} {c a b : SymTerm} {eb : DyEst}
    (hcNoR : c.noRounding = true) (hdag : boxDagTerm dag rootIdx = c)
    (hp : S.ParamsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    (hm : IntBndsHold m env) (hcuts : cutSitesInSummary S cutSites = true)
    (hchk : checkForcedNodeBoxFalse dag m cutSites rootIdx fuel ltIdx eqIdxs = true)
    (hb : eb.Holds unspecified env M0 F b) :
    eb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, hb.2.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_deadForcedBox_eq (unspecified := unspecified) hcNoR hdag hp hagree hm hcuts hchk hv
  obtain ⟨ex, hw, vHw, hhw, hofE, hofH, h1, h2, h3⟩ := hb.2.2 vExact hbEx
  exact ⟨ex, hw, vHw, hHwEq.trans hhw, hofE, hofH, h1, h2, h3⟩

/-- Dead `then` branch elimination via forced-node 2-pass Kleene-3 DAG check (`InfDyEst`). -/
theorem rule_selp_deadForcedBox_inf {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {cutSites : List Nat} {F : FloatFormat} {dag : Array BoxDagOp}
    {rootIdx fuel ltIdx : Nat} {eqIdxs : List Nat} {c a b : SymTerm} {eb : InfDyEst}
    (hcNoR : c.noRounding = true) (hdag : boxDagTerm dag rootIdx = c)
    (hp : S.ParamsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    (hm : IntBndsHold m env) (hcuts : cutSitesInSummary S cutSites = true)
    (hchk : checkForcedNodeBoxFalse dag m cutSites rootIdx fuel ltIdx eqIdxs = true)
    (hb : eb.Holds unspecified env M0 F b) :
    eb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_deadForcedBox_eq (unspecified := unspecified) hcNoR hdag hp hagree hm hcuts hchk hv
  obtain ⟨vHw, hhw, hrest⟩ := hb.2 vExact hbEx
  exact ⟨vHw, hHwEq.trans hhw, hrest⟩

/-- Dead `then` branch elimination via forced-node 2-pass Kleene-3 DAG check (`MagDyEst`). -/
theorem rule_selp_deadForcedBox_mag {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {cutSites : List Nat} {F : FloatFormat} {dag : Array BoxDagOp}
    {rootIdx fuel ltIdx : Nat} {eqIdxs : List Nat} {c a b : SymTerm} {mb : MagDyEst}
    (hcNoR : c.noRounding = true) (hdag : boxDagTerm dag rootIdx = c)
    (hp : S.ParamsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    (hm : IntBndsHold m env) (hcuts : cutSitesInSummary S cutSites = true)
    (hchk : checkForcedNodeBoxFalse dag m cutSites rootIdx fuel ltIdx eqIdxs = true)
    (hb : mb.Holds unspecified env M0 F b) :
    mb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, hb.2.1, hb.2.2.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_deadForcedBox_eq (unspecified := unspecified) hcNoR hdag hp hagree hm hcuts hchk hv
  obtain ⟨ex, hw, M, vHw, hhw, hofE, hofH, h1, h2, h3⟩ := hb.2.2.2 vExact hbEx
  exact ⟨ex, hw, M, vHw, hHwEq.trans hhw, hofE, hofH, h1, h2, h3⟩

end ForcedNodeSoundness

/-! ## 7. Direct Compiled `Nat` Evaluator (`WeakNatOk`)

For finite-box and forced-node dead-branch checks whose active sub-DAG evaluates purely on `Nat`
values (32-bit/64-bit unsigned bit-vectors and 0/1 predicates), compiling the active sub-DAG to a
direct `let`-bound Lean `Nat` function runs ~200× faster in Lean 4's kernel `by decide` than
interpreting `Array BoxDagOp` with `ValTrie` and `Fn2.eval`. -/

@[inline] def nAdd32 (a b : Nat) : Nat := (a + b) % 4294967296
@[inline] def nSub32 (a b : Nat) : Nat := (a % 4294967296 + 4294967296 - b % 4294967296) % 4294967296
@[inline] def nMul32 (a b : Nat) : Nat := (a * b) % 4294967296
@[inline] def nAnd32 (a b : Nat) : Nat := (a % 4294967296) &&& (b % 4294967296)
@[inline] def nOr32  (a b : Nat) : Nat := (a % 4294967296) ||| (b % 4294967296)
@[inline] def nXor32 (a b : Nat) : Nat := (a % 4294967296) ^^^ (b % 4294967296)
@[inline] def nShl32 (a k : Nat) : Nat := (a * 2 ^ (min k 32)) % 4294967296
@[inline] def nShrU32 (a k : Nat) : Nat := (a % 4294967296) / 2 ^ (min k 32)
@[inline] def nShrU32Wide (a k : Nat) : Nat := (a / 2 ^ (min k 32)) % 4294967296
@[inline] def nShrS32 (a k : Nat) : Nat :=
  let u := a % 4294967296
  let d := 2 ^ (min k 32)
  if u < 2147483648 then u / d
  else (4294967296 - (4294967296 - u + d - 1) / d) % 4294967296

@[inline] def nAdd64 (a b : Nat) : Nat := (a + b) % 18446744073709551616
@[inline] def nSub64 (a b : Nat) : Nat := (a % 18446744073709551616 + 18446744073709551616 - b % 18446744073709551616) % 18446744073709551616
@[inline] def nMul64 (a b : Nat) : Nat := (a * b) % 18446744073709551616
@[inline] def nAnd64 (a b : Nat) : Nat := (a % 18446744073709551616) &&& (b % 18446744073709551616)
@[inline] def nOr64  (a b : Nat) : Nat := (a % 18446744073709551616) ||| (b % 18446744073709551616)
@[inline] def nXor64 (a b : Nat) : Nat := (a % 18446744073709551616) ^^^ (b % 18446744073709551616)
@[inline] def nShl64 (a k : Nat) : Nat := (a * 2 ^ (min k 64)) % 18446744073709551616
@[inline] def nShrU64 (a k : Nat) : Nat := (a % 18446744073709551616) / 2 ^ (min k 64)

@[inline] def nEqS64 (a b : Nat) : Nat := if a % 18446744073709551616 == b % 18446744073709551616 then 1 else 0
@[inline] def nEqS32 (a b : Nat) : Nat := if a % 4294967296 == b % 4294967296 then 1 else 0
@[inline] def nEqU   (a b : Nat) : Nat := if a == b then 1 else 0
@[inline] def nNeU   (a b : Nat) : Nat := if a != b then 1 else 0
@[inline] def nLtU   (a b : Nat) : Nat := if a < b then 1 else 0
@[inline] def nLeU   (a b : Nat) : Nat := if a ≤ b then 1 else 0
@[inline] def nGtU   (a b : Nat) : Nat := if b < a then 1 else 0
@[inline] def nGeU   (a b : Nat) : Nat := if b ≤ a then 1 else 0
@[inline] def nPNot  (a : Nat) : Nat := 1 - a
@[inline] def nPAnd  (a b : Nat) : Nat := if a == 1 && b == 1 then 1 else 0
@[inline] def nPOr   (a b : Nat) : Nat := if a == 1 || b == 1 then 1 else 0
@[inline] def nPXor  (a b : Nat) : Nat := if (a == 1) != (b == 1) then 1 else 0
@[inline] def nSelp  (c a b : Nat) : Nat := if c == 1 then a else b

section DirectNatSoundness

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- `WeakNatOk env M0 t n`: whenever `t` evaluates to `some v`, `v = .int (n : ℤ)`. -/
def WeakNatOk (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (t : SymTerm) (n : Nat) : Prop :=
  ∀ v, t.evalVal env M0 = some v → v = .int (n : ℤ)

/-- `PureIntVal env M0 t`: whenever `t` evaluates to `some v`, `v` is an integer `.int z`. -/
def PureIntVal (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (t : SymTerm) : Prop :=
  ∀ v, t.evalVal env M0 = some v → ∃ z : ℤ, v = .int z

private theorem ity_read_mod_w32 (bs : Basic) (a : Nat) :
    ITy.read { basic := bs, width := .w32 } (a : ℤ) % (2 ^ 32 : ℤ) = ((a % 4294967296 : Nat) : ℤ) := by
  simp only [ITy.read, toSigned, Width.bits]
  split_ifs <;> omega

private theorem ity_read_mod_w64 (bs : Basic) (a : Nat) :
    ITy.read { basic := bs, width := .w64 } (a : ℤ) % (2 ^ 64 : ℤ) = ((a % 18446744073709551616 : Nat) : ℤ) := by
  simp only [ITy.read, toSigned, Width.bits]
  split_ifs <;> omega

private theorem bitsOf_ity_read_w32 (bs : Basic) (a : Nat) :
    bitsOf .w32 (ITy.read { basic := bs, width := .w32 } (a : ℤ)) = a % 4294967296 := by
  unfold bitsOf
  have h := ity_read_mod_w32 bs a
  simp only [Width.bits] at h ⊢
  rw [h]; exact Int.toNat_natCast _

private theorem bitsOf_ity_read_w64 (bs : Basic) (a : Nat) :
    bitsOf .w64 (ITy.read { basic := bs, width := .w64 } (a : ℤ)) = a % 18446744073709551616 := by
  unfold bitsOf
  have h := ity_read_mod_w64 bs a
  simp only [Width.bits] at h ⊢
  rw [h]; exact Int.toNat_natCast _

theorem weakNatOk_const {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} (n : Nat) :
    WeakNatOk env M0 (.const (n : ℤ)) n := by
  intro v hv; simp only [SymTerm.evalVal, Option.some.injEq] at hv; exact hv.symm

theorem weakNatOk_of_eq {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm} {n : Nat}
    (h : t.evalVal env M0 = some (.int (n : ℤ))) : WeakNatOk env M0 t n := by
  intro v hv; rw [h] at hv; injection hv with hv'; exact hv'.symm

theorem weakNatOk_of_var_bnd {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {m : IntBndMap}
    {v : Var} {lo hi : Nat}
    (hm : IntBndsHold m env) (hfind : m.find v = some ((lo : ℤ), (hi : ℤ))) (hle : lo ≤ hi) :
    ∃ k : Nat, k < hi - lo + 1 ∧ WeakNatOk env M0 (.var v) (lo + k) := by
  cases h : env v with
  | none =>
    refine ⟨0, by omega, fun val hval => by simp [SymTerm.evalVal, h] at hval⟩
  | some val0 =>
    obtain ⟨z, rfl, hlo, hhi⟩ := hm v (lo : ℤ) (hi : ℤ) hfind val0 h
    refine ⟨(z - (lo : ℤ)).toNat, by omega, ?_⟩
    intro val hval
    simp only [SymTerm.evalVal, h, Option.some.injEq] at hval
    subst hval; congr 1; omega

theorem evalVal_ne_one_of_weakNatOk_zero {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm}
    (h : WeakNatOk env M0 t 0) : t.evalVal env M0 ≠ some (.int 1) := by
  intro h1; have h0 := h (.int 1) h1; cases h0

theorem weakNatOk_add32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .add { basic := bs, width := .w32 }) a b) (nAdd32 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  have ha' := ity_read_mod_w32 bs va
  have hb' := ity_read_mod_w32 bs vb
  unfold nAdd32
  rw [Int.add_emod, ha', hb']
  omega

theorem weakNatOk_sub32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .sub { basic := bs, width := .w32 }) a b) (nSub32 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  have ha' := ity_read_mod_w32 bs va
  have hb' := ity_read_mod_w32 bs vb
  unfold nSub32
  rw [Int.sub_emod, ha', hb']
  omega

theorem weakNatOk_mul32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .mulLo { basic := bs, width := .w32 }) a b) (nMul32 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  have ha' := ity_read_mod_w32 bs va
  have hb' := ity_read_mod_w32 bs vb
  unfold nMul32
  rw [Int.mul_emod, ha', hb']
  have h1 : (((va % 4294967296 : Nat) : ℤ) * ((vb % 4294967296 : Nat) : ℤ)) % (2 ^ 32 : ℤ) =
      ((((va % 4294967296) * (vb % 4294967296) % 4294967296 : Nat)) : ℤ) := by
    norm_cast
  rw [h1]; exact_mod_cast (Nat.mul_mod va vb 4294967296).symm

theorem weakNatOk_and32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .and { basic := bs, width := .w32 }) a b) (nAnd32 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  rw [bitsOf_ity_read_w32, bitsOf_ity_read_w32]
  unfold nAnd32
  have hlt : (va % 4294967296) &&& (vb % 4294967296) < 4294967296 :=
    Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
  norm_cast; exact Nat.mod_eq_of_lt hlt

theorem weakNatOk_or32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .or { basic := bs, width := .w32 }) a b) (nOr32 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  rw [bitsOf_ity_read_w32, bitsOf_ity_read_w32]
  unfold nOr32
  have hlt : (va % 4294967296) ||| (vb % 4294967296) < 2 ^ 32 :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  norm_cast; exact Nat.mod_eq_of_lt hlt

theorem weakNatOk_xor32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .xor { basic := bs, width := .w32 }) a b) (nXor32 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  rw [bitsOf_ity_read_w32, bitsOf_ity_read_w32]
  unfold nXor32
  have hlt : (va % 4294967296) ^^^ (vb % 4294967296) < 2 ^ 32 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  norm_cast; exact Nat.mod_eq_of_lt hlt

theorem weakNatOk_shl32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.shl { basic := bs, width := .w32 }) a b) (nShl32 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    Width.bits, Int.toNat_natCast, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; unfold nShl32; norm_cast

theorem weakNatOk_shrU32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (hbs : bs ≠ .s) (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) (hva : va < 4294967296) :
    WeakNatOk env M0 (.app2 (.shr { basic := bs, width := .w32 }) a b) (nShrU32 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
    hbs, ↓reduceIte, Width.bits, Int.toNat_natCast, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1; unfold nShrU32
  have hmod : va % 4294967296 = va := Nat.mod_eq_of_lt hva
  rw [hmod]
  have hlt : va / 2 ^ min vb 32 < 4294967296 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva
  norm_cast; exact Nat.mod_eq_of_lt hlt

theorem weakNatOk_shrU32Wide {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (hbs : bs ≠ .s) (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.shr { basic := bs, width := .w32 }) a b) (nShrU32Wide va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
    hbs, ↓reduceIte, Width.bits, Int.toNat_natCast, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; unfold nShrU32Wide; norm_cast

theorem weakNatOk_shrS32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) (hva : va < 4294967296) :
    WeakNatOk env M0 (.app2 (.shr { basic := .s, width := .w32 }) a b) (nShrS32 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
    ↓reduceIte, toSigned, Width.bits, Int.toNat_natCast, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1; unfold nShrS32
  have hmod : va % 4294967296 = va := Nat.mod_eq_of_lt hva
  rw [hmod]
  set d := 2 ^ min vb 32
  have hdPos : 0 < d := Nat.two_pow_pos _
  have hdLe : d ≤ 4294967296 := by
    change 2 ^ min vb 32 ≤ 2 ^ 32; exact Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  by_cases hlt : va < 2147483648
  · have hge : ¬((2 ^ (32 - 1) : ℤ) ≤ (va : ℤ)) := by omega
    simp only [hge, ↓reduceIte, hlt]
    have hdivLt : va / d < 4294967296 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva
    norm_cast; exact Nat.mod_eq_of_lt hdivLt
  · have hge : (2 ^ (32 - 1) : ℤ) ≤ (va : ℤ) := by omega
    simp only [hge, ↓reduceIte, hlt]
    set k := 4294967296 - va
    have hkPos : 0 < k := by omega
    have hkLe : k ≤ 2147483648 := by omega
    set q := (k + d - 1) / d
    have hqPos : 1 ≤ q := by
      have : d ≤ k + d - 1 := by omega
      exact Nat.div_pos this hdPos
    have hqLe : q ≤ 2147483648 := by
      have hk1 : k + d - 1 ≤ 2147483648 * d + (d - 1) := by
        have h1 : k ≤ 2147483648 * d := Nat.le_trans hkLe (Nat.le_mul_of_pos_right _ hdPos)
        omega
      have h1 : (k + d - 1) / d ≤ (2147483648 * d + (d - 1)) / d := Nat.div_le_div_right hk1
      have h2 : (2147483648 * d + (d - 1)) / d = 2147483648 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hdPos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      omega
    have hdivEq : ((va : ℤ) - (2 ^ 32 : ℤ)) / (d : ℤ) = -(q : ℤ) := by
      have hsub : (va : ℤ) - (2 ^ 32 : ℤ) = -(k : ℤ) := by omega
      rw [hsub]
      have hdm := Nat.div_add_mod (k + d - 1) d
      have hrem := Nat.mod_lt (k + d - 1) hdPos
      have hqd : d * q + (k + d - 1) % d = k + d - 1 := hdm
      have hceil : k ≤ d * q := by omega
      have hfloor : d * q - k < d := by omega
      set rem : Nat := d * q - k
      have hremLt : (rem : ℤ) < (d : ℤ) := by omega
      have hEq : -(k : ℤ) = (rem : ℤ) + (d : ℤ) * (-(q : ℤ)) := by
        have h1 : (rem : ℤ) = (d : ℤ) * (q : ℤ) - (k : ℤ) := by
          have : k ≤ d * q := hceil
          omega
        linarith
      rw [hEq, Int.add_mul_ediv_left _ _ (by omega : (d : ℤ) ≠ 0),
        Int.ediv_eq_zero_of_lt (by omega) hremLt, Int.zero_add]
    have hdCast : (2 ^ min vb 32 : ℤ) = (d : ℤ) := by norm_cast
    rw [hdCast, hdivEq]
    have hqCast : (((4294967296 - q) % 4294967296 : Nat) : ℤ) = (4294967296 : ℤ) - (q : ℤ) := by
      have : 4294967296 - q < 4294967296 := by omega
      rw [Nat.mod_eq_of_lt this]; omega
    rw [hqCast]
    omega

theorem weakNatOk_add64 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .add { basic := bs, width := .w64 }) a b) (nAdd64 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  have ha' := ity_read_mod_w64 bs va
  have hb' := ity_read_mod_w64 bs vb
  unfold nAdd64
  rw [Int.add_emod, ha', hb']
  omega

theorem weakNatOk_sub64 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .sub { basic := bs, width := .w64 }) a b) (nSub64 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  have ha' := ity_read_mod_w64 bs va
  have hb' := ity_read_mod_w64 bs vb
  unfold nSub64
  rw [Int.sub_emod, ha', hb']
  omega

theorem weakNatOk_mul64 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .mulLo { basic := bs, width := .w64 }) a b) (nMul64 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  have ha' := ity_read_mod_w64 bs va
  have hb' := ity_read_mod_w64 bs vb
  unfold nMul64
  rw [Int.mul_emod, ha', hb']
  have h1 : (((va % 18446744073709551616 : Nat) : ℤ) * ((vb % 18446744073709551616 : Nat) : ℤ)) % (2 ^ 64 : ℤ) =
      ((((va % 18446744073709551616) * (vb % 18446744073709551616) % 18446744073709551616 : Nat)) : ℤ) := by
    norm_cast
  rw [h1]; exact_mod_cast (Nat.mul_mod va vb 18446744073709551616).symm

theorem weakNatOk_and64 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .and { basic := bs, width := .w64 }) a b) (nAnd64 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  rw [bitsOf_ity_read_w64, bitsOf_ity_read_w64]
  unfold nAnd64
  have hlt : (va % 18446744073709551616) &&& (vb % 18446744073709551616) < 18446744073709551616 :=
    Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
  norm_cast; exact Nat.mod_eq_of_lt hlt

theorem weakNatOk_or64 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .or { basic := bs, width := .w64 }) a b) (nOr64 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  rw [bitsOf_ity_read_w64, bitsOf_ity_read_w64]
  unfold nOr64
  have hlt : (va % 18446744073709551616) ||| (vb % 18446744073709551616) < 2 ^ 64 :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  norm_cast; exact Nat.mod_eq_of_lt hlt

theorem weakNatOk_xor64 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.ibin .xor { basic := bs, width := .w64 }) a b) (nXor64 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  rw [bitsOf_ity_read_w64, bitsOf_ity_read_w64]
  unfold nXor64
  have hlt : (va % 18446744073709551616) ^^^ (vb % 18446744073709551616) < 2 ^ 64 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  norm_cast; exact Nat.mod_eq_of_lt hlt

theorem weakNatOk_shl64 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.shl { basic := bs, width := .w64 }) a b) (nShl64 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    Width.bits, Int.toNat_natCast, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; unfold nShl64; norm_cast

theorem weakNatOk_shrU64 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {bs : Basic} {a b : SymTerm} {va vb : Nat}
    (hbs : bs ≠ .s) (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) (hva : va < 18446744073709551616) :
    WeakNatOk env M0 (.app2 (.shr { basic := bs, width := .w64 }) a b) (nShrU64 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
    hbs, ↓reduceIte, Width.bits, Int.toNat_natCast, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1; unfold nShrU64
  have hmod : va % 18446744073709551616 = va := Nat.mod_eq_of_lt hva
  rw [hmod]
  have hlt : va / 2 ^ min vb 64 < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva
  norm_cast; exact Nat.mod_eq_of_lt hlt

theorem weakNatOk_eqS64 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb)
    (hva : va < 18446744073709551616) (hvb : vb < 18446744073709551616) :
    WeakNatOk env M0 (.app2 (.setp .eq { basic := .s, width := .w64 }) a b) (nEqS64 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ↓reduceIte,
    Cmp.eval, toSigned, Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1; unfold nEqS64
  rw [Nat.mod_eq_of_lt hva, Nat.mod_eq_of_lt hvb]
  by_cases h : va = vb <;> split_ifs <;> simp_all <;> omega

theorem weakNatOk_eqS32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb)
    (hva : va < 4294967296) (hvb : vb < 4294967296) :
    WeakNatOk env M0 (.app2 (.setp .eq { basic := .s, width := .w32 }) a b) (nEqS32 va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ↓reduceIte,
    Cmp.eval, toSigned, Width.bits, Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1; unfold nEqS32
  rw [Nat.mod_eq_of_lt hva, Nat.mod_eq_of_lt hvb]
  by_cases h : va = vb <;> split_ifs <;> simp_all <;> omega

theorem weakNatOk_setpU {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {c : Cmp} {bs : Basic} {w : Width}
    {a b : SymTerm} {va vb : Nat}
    (hbs : bs ≠ .s) (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.setp c { basic := bs, width := w }) a b)
      (match c with | .eq => nEqU va vb | .ne => nNeU va vb | .lt => nLtU va vb | .le => nLeU va vb | .gt => nGtU va vb | .ge => nGeU va vb | .num => 1 | .nan => 0) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w', hw', hfn⟩ := hv
  rw [ha u hu, hb w' hw'] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hbs, ↓reduceIte,
    Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  cases c <;> simp [Cmp.eval, nEqU, nNeU, nLtU, nLeU, nGtU, nGeU] <;> split_ifs <;> omega

theorem weakNatOk_pnot {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a : SymTerm} {va : Nat}
    (ha : WeakNatOk env M0 a va) (hle : va ≤ 1) :
    WeakNatOk env M0 (.app1 .pnot a) (nPNot va) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, hfn⟩ := hv
  rw [ha u hu] at hfn
  simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1; unfold nPNot; omega

theorem weakNatOk_pand {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.pbin .and) a b) (nPAnd va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1; unfold nPAnd
  by_cases h1 : va = 1 <;> by_cases h2 : vb = 1 <;> simp [h1, h2]

theorem weakNatOk_por {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.pbin .or) a b) (nPOr va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1; unfold nPOr
  by_cases h1 : va = 1 <;> by_cases h2 : vb = 1 <;> simp [h1, h2]

theorem weakNatOk_pxor {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.pbin .xor) a b) (nPXor va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    Option.map_some, Option.some.injEq] at hfn
  rw [← hfn]; congr 1; unfold nPXor
  by_cases h1 : va = 1 <;> by_cases h2 : vb = 1 <;> simp [h1, h2]

theorem weakNatOk_pand_zero_l {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm}
    (ha : WeakNatOk env M0 a 0) :
    WeakNatOk env M0 (.app2 (.pbin .and) a b) 0 := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, _, hfn⟩ := hv
  rw [ha u hu, Nat.cast_zero, pbin_and_zero_l] at hfn
  injection hfn with hfn'; exact hfn'.symm

theorem weakNatOk_pand_zero_r {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm}
    (hb : WeakNatOk env M0 b 0) :
    WeakNatOk env M0 (.app2 (.pbin .and) a b) 0 := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, _, w, hw, hfn⟩ := hv
  rw [hb w hw, Nat.cast_zero, pbin_and_zero_r] at hfn
  injection hfn with hfn'; exact hfn'.symm

theorem weakNatOk_por_one_l {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm}
    (ha : WeakNatOk env M0 a 1) :
    WeakNatOk env M0 (.app2 (.pbin .or) a b) 1 := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, _, hfn⟩ := hv
  rw [ha u hu, Nat.cast_one, pbin_or_one_l] at hfn
  injection hfn with hfn'; exact hfn'.symm

theorem weakNatOk_por_one_r {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm}
    (hb : WeakNatOk env M0 b 1) :
    WeakNatOk env M0 (.app2 (.pbin .or) a b) 1 := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, _, w, hw, hfn⟩ := hv
  rw [hb w hw, Nat.cast_one, pbin_or_one_r] at hfn
  injection hfn with hfn'; exact hfn'.symm

theorem weakNatOk_selp {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {c a b : SymTerm} {vc va vb : Nat}
    (hc : WeakNatOk env M0 c vc) (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app3 .selp c a b) (nSelp vc va vb) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨uc, huc, hbr⟩ := hv
  rw [hc uc huc] at hbr
  unfold nSelp
  by_cases h1 : vc = 1
  · subst h1; simp only [Nat.cast_one, ↓reduceIte, beq_self_eq_true] at hbr ⊢
    exact ha v hbr
  · have hne : (Val.int (vc : ℤ) : Val 𝕜) ≠ Val.int 1 := by intro heq; injection heq with h; exact h1 (by omega)
    have hbf : (vc == 1) = false := beq_false_of_ne h1
    simp only [hne, ↓reduceIte, hbf, Bool.false_eq_true] at hbr ⊢
    exact hb v hbr

theorem weakNatOk_zcmp {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {c : Cmp} {a b : SymTerm} {va vb : Nat}
    (ha : WeakNatOk env M0 a va) (hb : WeakNatOk env M0 b vb) :
    WeakNatOk env M0 (.app2 (.zcmp c) a b)
      (match c with | .eq => nEqU va vb | .ne => nNeU va vb | .lt => nLtU va vb | .le => nLeU va vb | .gt => nGtU va vb | .ge => nGeU va vb | .num => 1 | .nan => 0) := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨u, hu, w, hw, hfn⟩ := hv
  rw [ha u hu, hb w hw] at hfn
  simp only [Fn2.evalVal, Option.some.injEq] at hfn
  rw [← hfn]; congr 1
  cases c <;> simp [Cmp.eval, nEqU, nNeU, nLtU, nLeU, nGtU, nGeU]

theorem pureIntVal_const {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} (z : ℤ) :
    PureIntVal env M0 (.const z) := by
  intro v hv; simp only [SymTerm.evalVal, Option.some.injEq] at hv; exact ⟨z, hv.symm⟩

theorem pureIntVal_var {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {m : IntBndMap} {v : Var} {lo hi : ℤ}
    (hm : IntBndsHold m env) (hfind : m.find v = some (lo, hi)) :
    PureIntVal env M0 (.var v) := by
  intro val hval; simp only [SymTerm.evalVal] at hval
  obtain ⟨z, hz, _, _⟩ := hm v lo hi hfind val hval
  exact ⟨z, hz⟩

theorem pureIntVal_cutValue {S : KernelNumericsSummary} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {s : Nat} {w : Width} {a b : SymTerm}
    (hp : S.ParamsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    (hs : S.cutValueSets.any (fun p => p.1 == s) = true)
    (ha : PureIntVal env M0 a) (hb : PureIntVal env M0 b) :
    PureIntVal env M0 (.app2 (.cutValue s w) a b) := by
  intro val hval
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
  obtain ⟨va, hva, vb, hvb, hfn⟩ := hval
  obtain ⟨za, rfl⟩ := ha va hva
  obtain ⟨zb, rfl⟩ := hb vb hvb
  simp only [Fn2.evalVal] at hfn
  have h0 : env0 (.cutAt s za zb) = some val := by
    rw [← hagree (.cutAt s za zb) rfl]; exact hfn
  obtain ⟨p, hpMem, hps⟩ := List.any_eq_true.mp hs
  have hps' : p.1 = s := beq_iff_eq.mp hps
  obtain ⟨z, hz, _⟩ := hp.2.2.2.2 s p.2 (hps' ▸ hpMem) za zb val h0
  exact ⟨z, hz⟩

theorem pureIntVal_app1 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {f : Fn1} {a : SymTerm}
    (hf : (match f with | .cvt _ _ _ _ _ | .assumed _ | .pnot => true | _ => false) = true)
    (ha : PureIntVal env M0 a) : PureIntVal env M0 (.app1 f a) := by
  intro val hval
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
  obtain ⟨va, hva, hfn⟩ := hval
  obtain ⟨za, rfl⟩ := ha va hva
  cases f <;> simp at hf
  case assumed =>
    simp only [Fn1.evalVal, Option.some.injEq] at hfn; exact ⟨za, hfn.symm⟩
  all_goals
    simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
    obtain ⟨r, _, rfl⟩ := hfn; exact ⟨r, rfl⟩

theorem pureIntVal_app2 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {f : Fn2} {a b : SymTerm}
    (hf : (match f with | .ibin _ _ | .shl _ | .shr _ | .setp _ _ | .pbin _ | .zbin _ _ | .zcmp _ => true | _ => false) = true)
    (ha : PureIntVal env M0 a) (hb : PureIntVal env M0 b) : PureIntVal env M0 (.app2 f a b) := by
  intro val hval
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
  obtain ⟨va, hva, vb, hvb, hfn⟩ := hval
  obtain ⟨za, rfl⟩ := ha va hva
  obtain ⟨zb, rfl⟩ := hb vb hvb
  cases f <;> simp at hf
  case zbin =>
    simp only [Fn2.evalVal, Option.map_eq_some_iff] at hfn
    obtain ⟨r, _, rfl⟩ := hfn; exact ⟨r, rfl⟩
  case zcmp =>
    simp only [Fn2.evalVal, Option.some.injEq] at hfn; exact ⟨_, hfn.symm⟩
  all_goals
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
    obtain ⟨r, _, rfl⟩ := hfn; exact ⟨r, rfl⟩

theorem pureIntVal_app3 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {f : Fn3} {a b c : SymTerm}
    (hf : (match f with | .madLo _ | .selp => true | _ => false) = true)
    (ha : PureIntVal env M0 a) (hb : PureIntVal env M0 b) (hc : PureIntVal env M0 c) :
    PureIntVal env M0 (.app3 f a b c) := by
  intro val hval
  cases f <;> simp at hf
  case selp =>
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
    obtain ⟨va, _, hbr⟩ := hval
    split_ifs at hbr
    · exact hb val hbr
    · exact hc val hbr
  case madLo =>
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
    obtain ⟨va, hva, vb, hvb, vc, hvc, hfn⟩ := hval
    obtain ⟨za, rfl⟩ := ha va hva
    obtain ⟨zb, rfl⟩ := hb vb hvb
    obtain ⟨zc, rfl⟩ := hc vc hvc
    simp only [Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
    obtain ⟨r, _, rfl⟩ := hfn; exact ⟨r, rfl⟩

theorem u32Val_of_app2 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {f : Fn2} {a b : SymTerm}
    (hf : (match f with | .ibin _ ty | .shl ty | .shr ty => ty.width == .w32 | _ => false) = true)
    (ha : PureIntVal env M0 a) (hb : PureIntVal env M0 b) :
    ∀ v, (SymTerm.app2 f a b).evalVal env M0 = some v → ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ 32 := by
  intro v hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
  obtain ⟨za, rfl⟩ := ha va hva
  obtain ⟨zb, rfl⟩ := hb vb hvb
  cases f with
  | ibin op ty =>
    have hw : ty.width = .w32 := beq_iff_eq.mp hf
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
      Option.map_map, Option.map_eq_some_iff] at hfn
    obtain ⟨r, _, rfl⟩ := hfn
    have hbits : ty.width.bits = 32 := by rw [hw]; rfl
    rw [hbits]
    exact ⟨r % 2 ^ 32, rfl, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  | shl ty =>
    have hw : ty.width = .w32 := beq_iff_eq.mp hf
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
      Option.map_some, Option.some.injEq] at hfn
    have hbits : ty.width.bits = 32 := by rw [hw]; rfl
    rw [hbits] at hfn
    exact ⟨_, hfn.symm, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  | shr ty =>
    have hw : ty.width = .w32 := beq_iff_eq.mp hf
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
      Option.map_some, Option.some.injEq] at hfn
    have hbits : ty.width.bits = 32 := by rw [hw]; rfl
    rw [hbits] at hfn
    exact ⟨_, hfn.symm, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  | _ => simp at hf

theorem extract_lt_u64_u32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {u : SymTerm} {N : Nat}
    (hlt : (SymTerm.app2 (.setp .lt { basic := .u, width := .w64 }) u (.const (N : ℤ))).evalVal env M0 = some (.int 1))
    (hu32 : ∀ v, u.evalVal env M0 = some v → ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ 32) :
    ∃ n : Nat, n < N ∧ WeakNatOk env M0 u n := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hlt
  obtain ⟨vu, hvu, vc, hvc, hfn⟩ := hlt
  simp only [Option.some.injEq] at hvc; subst hvc
  obtain ⟨zu, rfl, hzu0, hzu32⟩ := hu32 vu hvu
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    reduceCtorEq, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
  have hltz : zu < (N : ℤ) := by
    split_ifs at hfn with h
    · exact of_decide_eq_true h
    · omega
  refine ⟨zu.toNat, by omega, ?_⟩
  have hcast : ((zu.toNat : Nat) : ℤ) = zu := Int.toNat_of_nonneg hzu0
  rw [← hcast] at hvu
  exact weakNatOk_of_eq hvu

theorem weakNatOk_of_eq_s64 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm} {va : Nat}
    (heq : (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) a b).evalVal env M0 = some (.int 1))
    (hb32 : ∀ v, b.evalVal env M0 = some v → ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ 32)
    (ha : WeakNatOk env M0 a va) (hva : va < 4294967296) :
    WeakNatOk env M0 b va := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at heq
  obtain ⟨ua, hua, ub, hub, hfn⟩ := heq
  rw [ha ua hua] at hfn
  obtain ⟨zb, rfl, hzb0, hzb32⟩ := hb32 ub hub
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ↓reduceIte,
    Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
  rw [toSigned_w64_of_u32 (by omega) (by omega), toSigned_w64_of_u32 hzb0 hzb32] at hfn
  have hzab : (va : ℤ) = zb := by
    split_ifs at hfn with h
    · exact of_decide_eq_true h
    · omega
  rw [← hzab] at hub
  exact weakNatOk_of_eq hub

theorem weakNatOk_of_eq_s64_symm {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm} {vb : Nat}
    (heq : (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) a b).evalVal env M0 = some (.int 1))
    (ha32 : ∀ v, a.evalVal env M0 = some v → ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ 32)
    (hb : WeakNatOk env M0 b vb) (hvb : vb < 4294967296) :
    WeakNatOk env M0 a vb := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at heq
  obtain ⟨ua, hua, ub, hub, hfn⟩ := heq
  rw [hb ub hub] at hfn
  obtain ⟨za, rfl, hza0, hza32⟩ := ha32 ua hua
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ↓reduceIte,
    Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
  rw [toSigned_w64_of_u32 hza0 hza32, toSigned_w64_of_u32 (by omega) (by omega)] at hfn
  have hzab : za = (vb : ℤ) := by
    split_ifs at hfn with h
    · exact of_decide_eq_true h
    · omega
  rw [hzab] at hua
  exact weakNatOk_of_eq hua

@[inline] def letN (v : Nat) (f : Nat → Nat) : Nat := f v

theorem weakNatOk_letN {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm}
    {v : Nat} {f : Nat → Nat} (h : ∀ x, x = v → WeakNatOk env M0 t (f x)) :
    WeakNatOk env M0 t (letN v f) := h v rfl

theorem weakNatOk_let {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm}
    (v : Nat) {f : Nat → Nat} (h : ∀ x, x = v → WeakNatOk env M0 t (f x)) :
    WeakNatOk env M0 t (let x := v; f x) := h v rfl

theorem nAdd32_lt (a b : Nat) : nAdd32 a b < 4294967296 := Nat.mod_lt _ (by decide)
theorem nSub32_lt (a b : Nat) : nSub32 a b < 4294967296 := Nat.mod_lt _ (by decide)
theorem nMul32_lt (a b : Nat) : nMul32 a b < 4294967296 := Nat.mod_lt _ (by decide)
theorem nAnd32_lt (a b : Nat) : nAnd32 a b < 4294967296 :=
  Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
theorem nOr32_lt (a b : Nat) : nOr32 a b < 4294967296 :=
  Nat.or_lt_two_pow (n := 32) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
theorem nXor32_lt (a b : Nat) : nXor32 a b < 4294967296 :=
  Nat.xor_lt_two_pow (n := 32) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
theorem nShl32_lt (a k : Nat) : nShl32 a k < 4294967296 := Nat.mod_lt _ (by decide)
theorem nShrU32_lt (a k : Nat) : nShrU32 a k < 4294967296 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
theorem nShrU32Wide_lt (a k : Nat) : nShrU32Wide a k < 4294967296 := Nat.mod_lt _ (by decide)
theorem nShrS32_lt (a k : Nat) : nShrS32 a k < 4294967296 := by
  unfold nShrS32; dsimp only; split_ifs
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  · exact Nat.mod_lt _ (by decide)

theorem nAdd64_lt (a b : Nat) : nAdd64 a b < 18446744073709551616 := Nat.mod_lt _ (by decide)
theorem nSub64_lt (a b : Nat) : nSub64 a b < 18446744073709551616 := Nat.mod_lt _ (by decide)
theorem nMul64_lt (a b : Nat) : nMul64 a b < 18446744073709551616 := Nat.mod_lt _ (by decide)
theorem nAnd64_lt (a b : Nat) : nAnd64 a b < 18446744073709551616 :=
  Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
theorem nOr64_lt (a b : Nat) : nOr64 a b < 18446744073709551616 :=
  Nat.or_lt_two_pow (n := 64) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
theorem nXor64_lt (a b : Nat) : nXor64 a b < 18446744073709551616 :=
  Nat.xor_lt_two_pow (n := 64) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
theorem nShl64_lt (a k : Nat) : nShl64 a k < 18446744073709551616 := Nat.mod_lt _ (by decide)
theorem nShrU64_lt (a k : Nat) : nShrU64 a k < 18446744073709551616 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))

theorem nLt64_of_lt32 {a : Nat} (h : a < 4294967296) : a < 18446744073709551616 := by omega
theorem nLt32_of_le1 {a : Nat} (h : a ≤ 1) : a < 4294967296 := by omega
theorem nEqS64_le1 (a b : Nat) : nEqS64 a b ≤ 1 := by unfold nEqS64; split_ifs <;> omega
theorem nEqS32_le1 (a b : Nat) : nEqS32 a b ≤ 1 := by unfold nEqS32; split_ifs <;> omega
theorem nEqU_le1 (a b : Nat) : nEqU a b ≤ 1 := by unfold nEqU; split_ifs <;> omega
theorem nNeU_le1 (a b : Nat) : nNeU a b ≤ 1 := by unfold nNeU; split_ifs <;> omega
theorem nLtU_le1 (a b : Nat) : nLtU a b ≤ 1 := by unfold nLtU; split_ifs <;> omega
theorem nLeU_le1 (a b : Nat) : nLeU a b ≤ 1 := by unfold nLeU; split_ifs <;> omega
theorem nGtU_le1 (a b : Nat) : nGtU a b ≤ 1 := by unfold nGtU; split_ifs <;> omega
theorem nGeU_le1 (a b : Nat) : nGeU a b ≤ 1 := by unfold nGeU; split_ifs <;> omega
theorem nPNot_le1 (a : Nat) : nPNot a ≤ 1 := by unfold nPNot; omega
theorem nPAnd_le1 (a b : Nat) : nPAnd a b ≤ 1 := by unfold nPAnd; split_ifs <;> omega
theorem nPOr_le1 (a b : Nat) : nPOr a b ≤ 1 := by unfold nPOr; split_ifs <;> omega
theorem nPXor_le1 (a b : Nat) : nPXor a b ≤ 1 := by unfold nPXor; split_ifs <;> omega

end DirectNatSoundness

end PtxSem.Symbolic.Reconstruct.Numerics
