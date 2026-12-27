import OClearing.BoardFacts
import OClearing.PlayInv

/-!
# The initial labelled board of the reduction
-/

namespace OClearing.MCNF

variable (φ : MCNF)

/-- Initial filled cells of row `r`. -/
def ini (r : ℕ) : Finset ℕ := Finset.range φ.width \ φ.openRow r

/-- The board with row `r` labelled `r`. -/
def lboard : LBoard where
  W := φ.width
  H := φ.height
  rows := (List.range φ.height).map fun r => (some r, φ.ini r)

theorem toBoard_lboard : φ.lboard.toBoard = φ.board := by
  simp [lboard, LBoard.toBoard, board, ini, List.map_map, Function.comp_def]

theorem odd_width : Odd φ.width := ⟨4 * φ.m + 1, by unfold width; ring⟩

theorem mem_lboard {e : Option ℕ × Finset ℕ} :
    e ∈ φ.lboard.rows ↔ ∃ r < φ.height, e = (some r, φ.ini r) := by
  simp [lboard, eq_comm]

theorem lboard_inv : φ.lboard.Inv := by
  constructor
  · intro e he; obtain ⟨r, -, rfl⟩ := φ.mem_lboard.mp he; exact Finset.sdiff_subset
  · intro e he hn; obtain ⟨r, -, rfl⟩ := φ.mem_lboard.mp he; simp at hn

/-- Every row has an opening (here we need at least one clause). -/
theorem exists_open (hm : 0 < φ.m) {r : ℕ} (_hr : r < φ.height) : ∃ c < φ.width, c ∈ φ.openRow r := by
  have hk : 0 < φ.clauses.length := hm
  by_cases h0 : r = 0
  · refine ⟨φ.colZ, by unfold colZ width; omega, (φ.mem_openRow _ _).mpr (Or.inr ⟨Or.inl rfl, Or.inl h0⟩)⟩
  by_cases h12 : r = 1 ∨ r = 2
  · refine ⟨colX φ.clauses[0] 0, by unfold colX width m at *; split_ifs <;> omega, ?_⟩
    refine (φ.mem_openRow _ _).mpr (Or.inl ⟨0, hk, ?_⟩)
    unfold compOpen slot; simp [h0, h12]
  · refine ⟨colA 0, by unfold colA width m at *; omega, ?_⟩
    refine (φ.mem_openRow _ _).mpr (Or.inl ⟨0, hk, ?_⟩)
    unfold compOpen slot; split_ifs <;> simp

theorem lboard_g0 (hm : 0 < φ.m) : φ.lboard.G0 := by
  constructor
  · intro e he _
    obtain ⟨r, -, rfl⟩ := φ.mem_lboard.mp he
    refine ⟨8 * φ.m + 2, ?_⟩
    simp only [ini, Finset.mem_sdiff, Finset.mem_range]
    exact ⟨by unfold width; omega, fun h => by have := φ.openRow_lt h; omega⟩
  · intro e he hf
    obtain ⟨r, hr, rfl⟩ := φ.mem_lboard.mp he
    obtain ⟨c, hc, hco⟩ := φ.exists_open hm hr
    have := hf (Finset.mem_range.mpr hc)
    simp [ini, hco] at this

theorem lboard_paired : φ.lboard.Paired := by
  intro e he _ x hx hxW
  obtain ⟨r, -, rfl⟩ := φ.mem_lboard.mp he
  have hS := φ.openRow_slotSet r
  have hxW' : x + 1 < φ.width := hxW
  simp only [ini, Finset.mem_sdiff, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩; refine ⟨hxW', fun h' => h ?_⟩
    have := (hS (x + 1) h').2 (by rintro ⟨j, hj⟩; obtain ⟨i, hi⟩ := hx; omega)
    simpa using this
  · rintro ⟨-, h⟩; exact ⟨by omega, fun h' => h ((hS x h').1 hx)⟩

theorem lboard_ordered : φ.lboard.Ordered := by
  unfold LBoard.Ordered lboard
  simp only [List.map_map, Function.comp_def]
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab y hy
  exact ⟨a, rfl, by simp at hy; omega⟩

theorem lboard_grows : φ.lboard.Grows φ.ini φ.height := by
  intro e he r hr
  obtain ⟨r', hr', rfl⟩ := φ.mem_lboard.mp he
  simp at hr; subst hr; exact ⟨hr', le_rfl⟩

end OClearing.MCNF
