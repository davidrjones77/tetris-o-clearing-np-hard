import OClearing.Readers

/-!
# Soundness: a clearing play gives a satisfying assignment
-/

namespace OClearing.MCNF

open LBoard

variable (φ : MCNF)

theorem state_W (ps : List (ℕ × ℕ)) (i : ℕ) : (φ.lboard.state ps i).W = φ.width :=
  placeAll_W _ _
theorem state_H (ps : List (ℕ × ℕ)) (i : ℕ) : (φ.lboard.state ps i).H = φ.height :=
  placeAll_H _ _

theorem placeAll_eq_state (ps : List (ℕ × ℕ)) :
    φ.lboard.placeAll ps = φ.lboard.state ps ps.length := by simp [state]

theorem rel_target {x a b : ℕ} (hz : x ≠ φ.colZ) (h8 : x % 8 ≠ 0) (hR : φ.Rel x a b)
    (h1 : 1 = a ∨ 1 = b) (hab : a < b) : a = 1 ∧ b = 2 := by
  unfold Rel at hR; simp only [hz, ite_false, h8] at hR; omega

theorem rel_Z {a b : ℕ} (hR : φ.Rel φ.colZ a b) (_h0 : 0 = a ∨ 0 = b) (hab : a < b) :
    a = 0 ∧ b = 4 + 8 * φ.n := by
  unfold Rel at hR; simp only [ite_true] at hR; omega

/-- The upper cap survives as long as the lower target row (label 1) does. -/
theorem cap_alive (hm : 0 < φ.m) {ps : List (ℕ × ℕ)} (hleg : φ.lboard.Legal ps)
    (hE : (φ.lboard.placeAll ps).toBoard.IsEmpty) {i : ℕ} (_hi : i ≤ ps.length)
    (h1 : (φ.lboard.state ps i).Alive 1) : (φ.lboard.state ps i).Alive (4 + 8 * φ.n) := by
  have hI0 := φ.lboard_playInv hm
  have hzW : φ.colZ < φ.lboard.W := by show φ.colZ < φ.width; rw [width_eq]; unfold colZ; omega
  have hZ0 : φ.lboard.OpenAt φ.colZ 0 :=
    φ.lboard_openAt hzW (by rw [height_eq]; omega) ((φ.mem_openRow_colZ 0).mpr (Or.inl rfl))
  obtain ⟨i0, hi0, -, hxz, hy, a, b, ha, hb, hM, h0⟩ :=
    filled_at hleg hE hI0 ⟨4 * φ.m, by unfold colZ; ring⟩ hZ0
  obtain ⟨hI, -, -⟩ := (good_at hleg hE hI0).2 i0 hi0
  have hab := hI.ordered.lt_of_adj hy ha hb
  obtain ⟨rfl, rfl⟩ := φ.rel_Z hM.2.2.2.2.2.2 h0 hab
  rcases Nat.lt_or_ge i0 i with hlt | hle
  · exfalso
    obtain ⟨e, he, hl⟩ := alive_mono hlt.le h1
    rcases hI.ordered.no_between hy ha hb he hl with h | h <;> omega
  · exact alive_mono hle ⟨_, List.getElem_mem hy, hb⟩

/-- **Soundness.** If the board can be emptied by any number of pieces, the formula is
satisfiable. -/
theorem sound_of_clearable {N : ℕ} (h : Clearable φ.board N) : φ.Sat := by
  classical
  by_cases hnil : φ.clauses = []
  · exact ⟨fun _ => true, by simp [hnil]⟩
  have hm : 0 < φ.m := List.length_pos_of_ne_nil hnil
  obtain ⟨B', hplay, hE⟩ := h
  obtain ⟨L', hL', hLB⟩ := LPlays.lift hplay φ.lboard φ.toBoard_lboard
  obtain ⟨ps, -, hleg, hpa⟩ := hL'.toList
  have hE' : (φ.lboard.placeAll ps).toBoard.IsEmpty := by rw [hpa, hLB]; exact hE
  have hI0 := φ.lboard_playInv hm
  let a : ℕ → Bool := fun v => decide (∃ i ≤ ps.length,
    ¬ (φ.lboard.state ps i).Alive (3 + 8 * v + 2) ∧ (φ.lboard.state ps i).Alive (3 + 8 * v + 5))
  refine ⟨a, fun C hC => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hC
  have hkm : k < φ.m := hk
  -- the clause's target cell is filled at some step
  have hxe : Even (colX φ.clauses[k] k) := even_colX _ _
  have hxW : colX φ.clauses[k] k < φ.width := by
    rw [width_eq]; unfold colX; split_ifs <;> omega
  have hx1 : colX φ.clauses[k] k ∈ φ.openRow 1 :=
    (φ.mem_openRow 1 _).mpr (Or.inl ⟨k, hk, by unfold compOpen slot; simp; left; rfl⟩)
  obtain ⟨i, hi, -, hxeq, hy, a', b', ha, hb, hM, h1⟩ :=
    filled_at hleg hE' hI0 hxe (φ.lboard_openAt hxW (by rw [height_eq]; omega) hx1)
  obtain ⟨hI, -, hlock⟩ := (good_at hleg hE' hI0).2 i hi
  have hab := hI.ordered.lt_of_adj hy ha hb
  have hz : colX φ.clauses[k] k ≠ φ.colZ := by unfold colX colZ; split_ifs <;> omega
  have h8 : colX φ.clauses[k] k % 8 ≠ 0 := by unfold colX; split_ifs <;> omega
  obtain ⟨rfl, rfl⟩ := φ.rel_target hz h8 hM.2.2.2.2.2.2 h1 hab
  have hcap := φ.cap_alive hm hleg hE' hi.le ⟨_, List.getElem_mem (by omega), ha⟩
  cases hpos : (φ.clauses[k]).pos
  · obtain ⟨v, hv, h2, h5⟩ := φ.reader_neg hI (φ.state_W ps i) (φ.state_H ps i) hlock hy ha hb hk
      hpos (by rw [← hxeq]; unfold colX; simp [hpos]) hcap
    refine ⟨v, hv, ?_⟩
    simp only [a, decide_eq_false_iff_not, not_exists, not_and]
    intro j hj hd2 ha5
    rcases Nat.le_total j i with hji | hij
    · exact hd2 (alive_mono hji h2)
    · exact h5 (alive_mono hij ha5)
  · obtain ⟨v, hv, h2, h5⟩ := φ.reader_pos hI (φ.state_W ps i) (φ.state_H ps i) hlock hy ha hb hk
      hpos (by rw [← hxeq]; unfold colX; simp [hpos]) hcap
    exact ⟨v, hv, decide_eq_true ⟨i, hi.le, h2, h5⟩⟩

end OClearing.MCNF
