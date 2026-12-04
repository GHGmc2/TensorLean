import Reconstruct.DlfDrf.Summary

/-! Fast linear-pass global write uniformity checker and `GlobalOneWriterUnder` bridge
for `ProofCore` DRF certificates (used by SM90 persistent GEMM 2D-pipelined DRF proofs). -/

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

/-- Fast `O(N)` linear-pass checker implying `DrfSummary.checkGlobalWritesUniformSpanBytes`
(avoids `O(N³)` linked-list indexing on kernels with hundreds of global writes). -/
def checkGlobalWritesUniformSpanBytesFast (E : StructuralSummary) : Bool :=
  let rec go (seen : List (Nat × Nat × Nat)) : List WriteEventSummary → Bool
    | [] => true
    | w :: rest =>
      decide (0 < w.span) &&
      match seen.lookup w.elem.view with
      | some (sp, bs) => (w.span == sp) && (w.bytes == bs) && go seen rest
      | none => go ((w.elem.view, w.span, w.bytes) :: seen) rest
  go [] E.writes

private theorem checkGlobalWritesUniformSpanBytesFast_go_sound :
    ∀ (ws : List WriteEventSummary) (seen : List (Nat × Nat × Nat)),
      checkGlobalWritesUniformSpanBytesFast.go seen ws = true →
      (∀ w ∈ ws, 0 < w.span) ∧
      (∀ w ∈ ws, ∀ sp bs, seen.lookup w.elem.view = some (sp, bs) → w.span = sp ∧ w.bytes = bs) ∧
      (∀ w₁ ∈ ws, ∀ w₂ ∈ ws, w₁.elem.view = w₂.elem.view → w₁.span = w₂.span ∧ w₁.bytes = w₂.bytes)
  | [], _, _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | w :: rest, seen, h => by
    unfold checkGlobalWritesUniformSpanBytesFast.go at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hpos, hrest⟩ := h
    cases hlk : seen.lookup w.elem.view with
    | some p =>
      rcases p with ⟨sp, bs⟩
      rw [hlk] at hrest
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨hsp, hbs⟩, hrec⟩ := hrest
      obtain ⟨ihPos, ihSeen, ihPair⟩ := checkGlobalWritesUniformSpanBytesFast_go_sound rest seen hrec
      refine ⟨fun x hx => ?_, fun x hx sp' bs' hlk' => ?_, fun x hx y hy hveq => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hm; exact hpos; exact ihPos x hm
      · rcases List.mem_cons.mp hx with rfl | hm
        · rw [hlk] at hlk'; injection hlk' with hpeq; injection hpeq with h1 h2; omega
        · exact ihSeen x hm sp' bs' hlk'
      · rcases List.mem_cons.mp hx with rfl | hxm <;> rcases List.mem_cons.mp hy with rfl | hym
        · exact ⟨rfl, rfl⟩
        · have := ihSeen y hym sp bs (by rw [← hveq]; exact hlk); omega
        · have := ihSeen x hxm sp bs (by rw [hveq]; exact hlk); omega
        · exact ihPair x hxm y hym hveq
    | none =>
      rw [hlk] at hrest
      obtain ⟨ihPos, ihSeen, ihPair⟩ := checkGlobalWritesUniformSpanBytesFast_go_sound rest ((w.elem.view, w.span, w.bytes) :: seen) hrest
      have hSeenRest : ∀ x ∈ rest, ∀ sp' bs', seen.lookup x.elem.view = some (sp', bs') → x.span = sp' ∧ x.bytes = bs' := by
        intro x hx sp' bs' hlk'
        by_cases hveq : x.elem.view = w.elem.view
        · rw [hveq, hlk] at hlk'; cases hlk'
        · have hne : (x.elem.view == w.elem.view) = false := beq_eq_false_iff_ne.mpr hveq
          exact ihSeen x hx sp' bs' (by simp [List.lookup, hne, hlk'])
      refine ⟨fun x hx => ?_, fun x hx sp' bs' hlk' => ?_, fun x hx y hy hveq => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hm; exact hpos; exact ihPos x hm
      · rcases List.mem_cons.mp hx with rfl | hm
        · rw [hlk] at hlk'; cases hlk'
        · exact hSeenRest x hm sp' bs' hlk'
      · rcases List.mem_cons.mp hx with rfl | hxm <;> rcases List.mem_cons.mp hy with rfl | hym
        · exact ⟨rfl, rfl⟩
        · have hlkW : ((x.elem.view, x.span, x.bytes) :: seen).lookup y.elem.view = some (x.span, x.bytes) := by
            simp [List.lookup, ← hveq]
          have := ihSeen y hym x.span x.bytes hlkW; omega
        · have hlkW : ((y.elem.view, y.span, y.bytes) :: seen).lookup x.elem.view = some (y.span, y.bytes) := by
            simp [List.lookup, hveq]
          have := ihSeen x hxm y.span y.bytes hlkW; omega
        · exact ihPair x hxm y hym hveq

theorem checkGlobalWritesUniformSpanBytes_of_fast {E : StructuralSummary}
    (h : checkGlobalWritesUniformSpanBytesFast E = true) :
    DrfSummary.checkGlobalWritesUniformSpanBytes E = true := by
  obtain ⟨hpos, _, hpair⟩ := checkGlobalWritesUniformSpanBytesFast_go_sound E.writes [] h
  unfold DrfSummary.checkGlobalWritesUniformSpanBytes
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨hpos, fun n₁ hn₁ n₂ hn₂ => ?_⟩
  have h1 : n₁ < E.writes.length := List.mem_range.mp hn₁
  have h2 : n₂ < E.writes.length := List.mem_range.mp hn₂
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  dsimp only
  split_ifs with hveq
  · have hv := beq_iff_eq.mp hveq
    obtain ⟨hsp, hbs⟩ := hpair _ (List.getElem_mem h1) _ (List.getElem_mem h2) hv
    simp [hsp, hbs]
  · rfl

/-- `GlobalOneWriterUnder` from `checkGlobalWritesUniformSpanBytes` + `outputsBuffersDisjointWithInputs`
without requiring `Layout = some _` for sizes rejected by `LoweredSpec.of.pre` (which is `False`
whenever `Layout = none`). -/
theorem globalOneWriter_of_uniformSpanBytes_writtenBuffers_pre {𝕜 : Type}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : DrfSummary} {ms : MemSpec 𝕜} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    (hbuf : ∀ sz layout, (ms.spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjointWithInputs ms.stateViews.outputs
        (S.globalWrites.map (·.elem.view)).eraseDups layout.inputs layout.outputs = true)
    (hchk : DrfSummary.checkGlobalWritesUniformSpanBytes S.structuralView = true) :
    S.GlobalOneWriterUnder ms Safe := by
  intro L M₀ sz s i cuts _ hL hM hSpec hpre hcuts hplaced
  cases hl : (ms.spec sz).Layout with
  | none =>
    simp [LoweredSpec.of, hl] at hpre
  | some layout =>
    let ms1 : MemSpec 𝕜 :=
      { ms with
        Sizes := Unit
        State := fun _ => ms.State sz
        In    := fun _ => ms.In sz
        Out   := fun _ => ms.Out sz
        spec  := fun _ => ms.spec sz }
    exact S.globalOneWriter_of_uniformSpanBytes_writtenBuffers (ms := ms1) (Safe := fun _ _ _ => True)
      (fun _ => ⟨layout, hl⟩)
      (fun _ l hl' => hbuf sz l hl')
      hchk L M₀ () s i cuts trivial hL hM hSpec hpre hcuts hplaced

end PtxSem.Symbolic.Reconstruct.DlfDrf
