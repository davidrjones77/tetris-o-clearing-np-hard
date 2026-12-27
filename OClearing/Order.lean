import OClearing.SlotLemma

/-!
# Row order and growth

Surviving original rows keep their original order, with padding rows above them, and a row's
filled cells only grow.
-/

namespace OClearing.LBoard

/-- `e` lies below `f` in the label order (vacuous if `f` is padding). -/
def Below (a b : Option ℕ) : Prop := ∀ y, b = some y → ∃ x, a = some x ∧ x < y

/-- Labels are strictly increasing up the stack, padding on top. -/
def Ordered (L : LBoard) : Prop := (L.rows.map Prod.fst).Pairwise Below

theorem fst_mapIdx_upd (l : List (Option ℕ × Finset ℕ)) (p : ℕ × ℕ) :
    (l.mapIdx (upd p)).map Prod.fst = l.map Prod.fst := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx]
    unfold upd; split_ifs <;> rfl

theorem Ordered.place {L : LBoard} (h : L.Ordered) (p : ℕ × ℕ) : (L.place p).Ordered := by
  unfold Ordered at *
  rw [place_rows]
  refine List.Pairwise.sublist (List.filter_sublist.map _) ?_
  rw [fst_mapIdx_upd, padded, List.map_append, List.pairwise_append]
  refine ⟨h, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]; intro i j _ _ _; simp [Below]
  · intro a _ b hb; simp at hb; obtain ⟨-, rfl⟩ := hb; simp [Below]

/-- Labels are original rows `< Hr`, and their filled cells contain the initial ones. -/
def Grows (ini : ℕ → Finset ℕ) (Hr : ℕ) (L : LBoard) : Prop :=
  ∀ e ∈ L.rows, ∀ r, e.1 = some r → r < Hr ∧ ini r ⊆ e.2

theorem Grows.place {ini Hr} {L : LBoard} (h : L.Grows ini Hr) (p : ℕ × ℕ) :
    (L.place p).Grows ini Hr := by
  intro e he r hr
  rw [place_rows, List.mem_filter, List.mem_mapIdx] at he
  obtain ⟨⟨i, hi, rfl⟩, -⟩ := he
  by_cases hli : i < L.rows.length
  · have hpi := L.padded_lt (y := p.2) hli hi
    by_cases hc : i = p.2 ∨ i = p.2 + 1
    · rw [upd_of_eq hc, hpi] at hr ⊢
      exact ⟨(h _ (List.getElem_mem hli) r hr).1,
        (h _ (List.getElem_mem hli) r hr).2.trans Finset.subset_union_left⟩
    · rw [upd_of_ne hc, hpi] at hr ⊢
      exact h _ (List.getElem_mem hli) r hr
  · have hpi := L.padded_ge (y := p.2) (by omega) hi
    by_cases hc : i = p.2 ∨ i = p.2 + 1
    · rw [upd_of_eq hc, hpi] at hr; simp at hr
    · rw [upd_of_ne hc, hpi] at hr; simp at hr

/-- In an ordered board, the label of a surviving row lies outside the open interval between
the labels of two adjacent rows. -/
theorem Ordered.no_between {L : LBoard} (hO : L.Ordered) {i : ℕ} (hi : i + 1 < L.rows.length)
    {a b : ℕ} (ha : (L.rows[i]).1 = some a) (hb : (L.rows[i + 1]).1 = some b)
    {e} (he : e ∈ L.rows) {c : ℕ} (hc : e.1 = some c) : c ≤ a ∨ b ≤ c := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  unfold Ordered at hO
  rw [List.pairwise_iff_getElem] at hO
  rcases lt_trichotomy j i with h | h | h
  · have := hO j i (by simpa using hj) (by simpa using (by omega : i < L.rows.length)) h
    simp only [List.getElem_map] at this
    obtain ⟨x, hx, hlt⟩ := this a ha
    rw [hc] at hx; cases hx; omega
  · subst h; rw [hc] at ha; cases ha; omega
  · rcases Nat.lt_or_ge (i + 1) j with h' | h'
    · have := hO (i + 1) j (by simpa using hi) (by simpa using hj) h'
      simp only [List.getElem_map] at this
      obtain ⟨x, hx, hlt⟩ := this c hc
      rw [hb] at hx; cases hx; omega
    · have : j = i + 1 := by omega
      subst this; rw [hc] at hb; cases hb; omega

theorem Ordered.lt_of_adj {L : LBoard} (hO : L.Ordered) {i : ℕ} (hi : i + 1 < L.rows.length)
    {a b : ℕ} (ha : (L.rows[i]).1 = some a) (hb : (L.rows[i + 1]).1 = some b) : a < b := by
  unfold Ordered at hO
  rw [List.pairwise_iff_getElem] at hO
  have := hO i (i + 1) (by simpa using (by omega : i < L.rows.length)) (by simpa using hi) (by omega)
  simp only [List.getElem_map] at this
  obtain ⟨x, hx, hlt⟩ := this b hb
  rw [ha] at hx; cases hx; exact hlt

end OClearing.LBoard
