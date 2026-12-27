import OClearing.Steps
import OClearing.Initial

/-!
# Completeness: from schedule segments to a clearing play
-/

namespace OClearing

theorem LPlays.toPlays {L L' : LBoard} {n : ℕ} (h : LPlays L n L') : Plays L.toBoard n L'.toBoard := by
  induction h with
  | nil L => exact .nil _
  | cons p hlock _ ih => exact .cons p hlock (by rwa [LBoard.toBoard_place] at ih)

namespace MCNF

open Abs

variable (φ : MCNF)

/-- Abstract boards of the reduction. -/
abbrev B (ext : ℕ → Finset ℕ) : LBoard := Abs.board φ.width φ.height φ.ini ext

abbrev St (ext : ℕ → Finset ℕ) (n : ℕ) (ext' : ℕ → Finset ℕ) : Prop :=
  Abs.Steps φ.width φ.height φ.ini ext n ext'

theorem board_empty (hm : 0 < φ.m) : φ.B (fun _ => ∅) = φ.lboard := by
  have hall : ∀ r ∈ List.range φ.height, Abs.alive φ.width φ.ini (fun _ => ∅) r = true := by
    intro r hr
    simp only [alive, content, Finset.union_empty, decide_eq_true_eq]
    have := (φ.lboard_g0 hm).notfull (some r, φ.ini r) (φ.mem_lboard.mpr ⟨r, by simpa using hr, rfl⟩)
    exact this
  simp only [B, Abs.board, live, lboard, List.filter_eq_self.mpr hall, content, Finset.union_empty]

/-- The final state: every opening filled. -/
def filledAll : ℕ → Finset ℕ := φ.openRow

theorem board_full_empty : (φ.B φ.filledAll).toBoard.IsEmpty := by
  intro s hs
  have : live φ.width φ.height φ.ini φ.filledAll = [] := by
    rw [live, List.filter_eq_nil_iff]
    intro r _ hal
    have hf : OClearing.full φ.width (content φ.ini φ.filledAll r) := by
      intro c hc
      unfold content filledAll ini
      by_cases h : c ∈ φ.openRow r
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (by simp [Finset.mem_range.mp hc, h])
    simp [alive, hf] at hal
  simp [LBoard.toBoard, Abs.board, this] at hs

/-- **Completeness from a schedule.** If all openings can be filled by legal steps, the board
can be emptied by exactly `count` pieces. -/
theorem clearable_of_steps (hm : 0 < φ.m) {n : ℕ} (h : φ.St (fun _ => ∅) n φ.filledAll) :
    Clearable φ.board φ.count := by
  obtain ⟨⟨ps, hl, hleg, he⟩, ht⟩ := h
  have hcount : φ.count = n := by
    unfold count
    have : total φ.height φ.filledAll = ((List.range φ.height).map fun r => (φ.openRow r).card).sum := rfl
    rw [← this, ht]
    simp [total]
  rw [hcount]
  have hp := (LBoard.ofList hleg).toPlays
  rw [he, hl, show Abs.board φ.width φ.height φ.ini (fun _ => ∅) = φ.lboard from φ.board_empty hm,
    φ.toBoard_lboard] at hp
  exact ⟨_, hp, φ.board_full_empty⟩

end MCNF
end OClearing
