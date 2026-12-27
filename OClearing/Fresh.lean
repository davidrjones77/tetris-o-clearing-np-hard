import OClearing.Labelled
import OClearing.Funnel

/-!
# Rows above the original stack

On odd width a row added by padding never fills: each piece adds two of its cells. So once a
piece touches such a row the board can never become empty.
-/

namespace OClearing.LBoard

variable (L : LBoard)

/-- The padded rows used when placing a piece at height `y`. -/
def padded (y : ℕ) : List (Option ℕ × Finset ℕ) :=
  L.rows ++ List.replicate (y + 2 - L.rows.length) (none, ∅)

/-- The row update made by a piece at `p`. -/
def upd (p : ℕ × ℕ) (r : ℕ) (s : Option ℕ × Finset ℕ) : Option ℕ × Finset ℕ :=
  if r = p.2 ∨ r = p.2 + 1 then (s.1, s.2 ∪ {p.1, p.1 + 1}) else s

theorem place_rows (p : ℕ × ℕ) :
    (L.place p).rows = ((L.padded p.2).mapIdx (upd p)).filter fun s => ¬ full L.W s.2 := rfl

/-- Invariant: rows lie inside the walls, and padded rows have an even number of filled cells. -/
structure Inv : Prop where
  bounded : ∀ e ∈ L.rows, e.2 ⊆ Finset.range L.W
  even : ∀ e ∈ L.rows, e.1 = none → Even e.2.card

theorem not_full_of_even {W : ℕ} (hW : Odd W) {s : Finset ℕ} (hb : s ⊆ Finset.range W)
    (he : Even s.card) : ¬ full W s := by
  intro hf
  have : s = Finset.range W := Finset.Subset.antisymm hb hf
  rw [this, Finset.card_range] at he
  exact (Nat.not_even_iff_odd.mpr hW) he

theorem padded_lt {y i : ℕ} (hi : i < L.rows.length) (h : i < (L.padded y).length) :
    (L.padded y)[i] = L.rows[i] := List.getElem_append_left hi

theorem padded_ge {y i : ℕ} (hi : L.rows.length ≤ i) (h : i < (L.padded y).length) :
    (L.padded y)[i] = (none, ∅) := by
  simp only [padded] at h ⊢
  rw [List.getElem_append_right hi]; simp

theorem length_padded (y : ℕ) : y + 2 ≤ (L.padded y).length := by
  simp [padded]; omega

theorem filled_iff (c r : ℕ) :
    L.toBoard.filled c r ↔ ∃ h : r < L.rows.length, c ∈ (L.rows[r]).2 := by
  unfold Board.filled toBoard
  by_cases h : r < L.rows.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp [h]
  · rw [List.getD_eq_default _ _ (by simpa using h)]; simp [h]

/-- The cells covered by a free piece are empty in the padded rows. -/
theorem notin_of_free {p : ℕ × ℕ} (hf : L.toBoard.Free p) {r : ℕ} (hr : r = p.2 ∨ r = p.2 + 1)
    (h : r < (L.padded p.2).length) {i : ℕ} (hi : i < 2) : p.1 + i ∉ ((L.padded p.2)[r]).2 := by
  by_cases hl : r < L.rows.length
  · rw [L.padded_lt hl]
    intro hm
    have hj : ∃ j < 2, r = p.2 + j := by rcases hr with hr | hr <;> [exact ⟨0, by omega, hr⟩; exact ⟨1, by omega, hr⟩]
    obtain ⟨j, hj, rfl⟩ := hj
    exact hf.2.2 i hi j hj ((L.filled_iff _ _).mpr ⟨hl, hm⟩)
  · rw [L.padded_ge (by omega)]; simp

theorem upd_bounded {L : LBoard} (hI : L.Inv) {p : ℕ × ℕ} (hf : L.toBoard.Free p)
    {i : ℕ} (hi : i < (L.padded p.2).length) :
    (upd p i (L.padded p.2)[i]).2 ⊆ Finset.range L.W := by
  have hx : p.1 + 1 < L.W := hf.1
  have hbase : ((L.padded p.2)[i]).2 ⊆ Finset.range L.W := by
    by_cases hl : i < L.rows.length
    · rw [L.padded_lt hl]; exact hI.bounded _ (List.getElem_mem hl)
    · rw [L.padded_ge (by omega)]; simp
  unfold upd; split_ifs
  · intro c hc
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hc | hc | hc
    · exact hbase hc
    · simp; omega
    · simp; omega
  · exact hbase

theorem upd_even {L : LBoard} (hI : L.Inv) {p : ℕ × ℕ} (hf : L.toBoard.Free p)
    {i : ℕ} (hi : i < (L.padded p.2).length) :
    (upd p i (L.padded p.2)[i]).1 = none → Even (upd p i (L.padded p.2)[i]).2.card := by
  have hbase : ((L.padded p.2)[i]).1 = none → Even ((L.padded p.2)[i]).2.card := by
    by_cases hl : i < L.rows.length
    · rw [L.padded_lt hl]; exact hI.even _ (List.getElem_mem hl)
    · rw [L.padded_ge (by omega)]; simp
  unfold upd; split_ifs with hr
  · intro hn
    have h0 := L.notin_of_free hf hr hi (i := 0) (by norm_num)
    have h1 := L.notin_of_free hf hr hi (i := 1) (by norm_num)
    simp only [Nat.add_zero] at h0
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_pair (by omega)]
      exact (hbase hn).add even_two
    · rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      exact ⟨h0, h1⟩
  · exact hbase

theorem Inv.place {L : LBoard} (hI : L.Inv) {p : ℕ × ℕ} (hf : L.toBoard.Free p) :
    (L.place p).Inv := by
  constructor
  · intro e he
    rw [place_rows, List.mem_filter, List.mem_mapIdx] at he
    obtain ⟨⟨i, hi, rfl⟩, -⟩ := he
    exact upd_bounded hI hf hi
  · intro e he
    rw [place_rows, List.mem_filter, List.mem_mapIdx] at he
    obtain ⟨⟨i, hi, rfl⟩, -⟩ := he
    exact upd_even hI hf hi

/-- Some padded row has a filled cell. -/
def Stuck : Prop := ∃ e ∈ L.rows, e.1 = none ∧ e.2.Nonempty

/-- A padded row that has been touched stays forever (on odd width). -/
theorem upd_mem_place {L : LBoard} (hI : L.Inv) (hW : Odd L.W) {p : ℕ × ℕ}
    (hf : L.toBoard.Free p) {i : ℕ} (hi : i < (L.padded p.2).length)
    (hn : (upd p i (L.padded p.2)[i]).1 = none) :
    upd p i (L.padded p.2)[i] ∈ (L.place p).rows := by
  rw [place_rows, List.mem_filter, List.mem_mapIdx]
  exact ⟨⟨i, hi, rfl⟩, by
    simpa using not_full_of_even hW (upd_bounded hI hf hi) (upd_even hI hf hi hn)⟩

theorem Stuck.place {L : LBoard} (hI : L.Inv) (hW : Odd L.W) (hS : L.Stuck) {p : ℕ × ℕ}
    (hf : L.toBoard.Free p) : (L.place p).Stuck := by
  obtain ⟨e, he, hn, hne⟩ := hS
  obtain ⟨i, hl, rfl⟩ := List.getElem_of_mem he
  have hi : i < (L.padded p.2).length := by simp [padded]; omega
  have hpi := L.padded_lt (y := p.2) hl hi
  have hn' : (upd p i (L.padded p.2)[i]).1 = none := by
    rw [hpi]; unfold upd; split_ifs <;> simpa using hn
  refine ⟨_, upd_mem_place hI hW hf hi hn', hn', ?_⟩
  rw [hpi]; unfold upd; split_ifs
  · exact hne.mono Finset.subset_union_left
  · exact hne

theorem not_stuck_of_empty {L : LBoard} (h : L.toBoard.IsEmpty) : ¬ L.Stuck := by
  rintro ⟨e, he, -, hne⟩
  have := h e.2 (List.mem_map_of_mem he)
  rw [this] at hne; simp at hne

/-- Along a play, `Stuck` persists; so a stuck board never becomes empty. -/
theorem _root_.OClearing.LPlays.not_stuck {L L' : LBoard} {n : ℕ} (h : LPlays L n L') (hI : L.Inv) (hW : Odd L.W)
    (hE : L'.toBoard.IsEmpty) : ¬ L.Stuck := by
  induction h with
  | nil L => exact not_stuck_of_empty hE
  | cons p hlock _ ih =>
    intro hS
    exact ih (hI.place hlock.1.free) hW hE (hS.place hI hW hlock.1.free)

/-- **No padding is touched.** In a play that empties the board (odd width), the first lock
lies in two existing rows, both of them labelled. -/
theorem _root_.OClearing.LPlays.first_lock_labelled {L L' : LBoard} {n : ℕ} {p : ℕ × ℕ}
    (hlock : L.toBoard.Lock p) (h : LPlays (L.place p) n L') (hI : L.Inv) (hW : Odd L.W)
    (hE : L'.toBoard.IsEmpty) {r : ℕ} (hr : r = p.2 ∨ r = p.2 + 1) :
    ∃ hl : r < L.rows.length, (L.rows[r]).1 ≠ none := by
  have hf := hlock.1.free
  have hi : r < (L.padded p.2).length := by have := L.length_padded p.2; omega
  by_contra hc
  have hn : ((L.padded p.2)[r]).1 = none := by
    by_cases hl : r < L.rows.length
    · rw [L.padded_lt hl]; by_contra h'; exact hc ⟨hl, h'⟩
    · rw [L.padded_ge (by omega)]
  have hn' : (upd p r (L.padded p.2)[r]).1 = none := by unfold upd; simp [hr, hn]
  refine h.not_stuck (hI.place hf) hW hE ⟨_, upd_mem_place hI hW hf hi hn', hn', ?_⟩
  unfold upd; simp [hr]

end OClearing.LBoard
