import OClearing.Fresh
import OClearing.Slots

/-!
# The slot lemma

In a play that empties an odd-width board whose original rows have aligned openings,
every lock is at an even column. Working backwards from the empty board, the open cells of
each original row are split exactly by the pairs `{x, x+1}` that later pieces add to it.
-/

namespace OClearing.LBoard

/-- The open cells of a row. -/
def opn (W : ℕ) (s : Finset ℕ) : Set ℕ := {c | c < W ∧ c ∉ s}

/-- `S` splits `O` into disjoint adjacent pairs `{t, t+1}`. -/
def Splits (O S : Set ℕ) : Prop :=
  (∀ t ∈ S, t ∈ O ∧ t + 1 ∈ O) ∧ (∀ c ∈ O, ∃ t ∈ S, t = c ∨ t + 1 = c) ∧
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → s + 1 < t ∨ t + 1 < s)

/-- Openings are aligned: every odd open cell has its even partner open. -/
def Aligned (O : Set ℕ) : Prop := ∀ c ∈ O, ¬ Even c → c - 1 ∈ O

/-- Invariants for the slot argument. -/
structure Good (L : LBoard) : Prop where
  inv : L.Inv
  nonempty : ∀ e ∈ L.rows, e.1 ≠ none → e.2.Nonempty
  notfull : ∀ e ∈ L.rows, ¬ full L.W e.2
  aligned : ∀ e ∈ L.rows, e.1 ≠ none → Aligned (opn L.W e.2)

/-- Every labelled row's openings are split by some set of pairs. -/
def Split (L : LBoard) : Prop := ∀ e ∈ L.rows, e.1 ≠ none → ∃ S, Splits (opn L.W e.2) S

theorem upd_of_ne {p : ℕ × ℕ} {i : ℕ} (h : ¬ (i = p.2 ∨ i = p.2 + 1)) (s) : upd p i s = s := by
  simp [upd, h]

theorem upd_of_eq {p : ℕ × ℕ} {i : ℕ} (h : i = p.2 ∨ i = p.2 + 1) (s) :
    upd p i s = (s.1, s.2 ∪ {p.1, p.1 + 1}) := by
  simp [upd, h]

theorem mem_place_of_not_full {L : LBoard} {p : ℕ × ℕ} {i : ℕ} (hi : i < (L.padded p.2).length)
    (h : ¬ full L.W (upd p i (L.padded p.2)[i]).2) : upd p i (L.padded p.2)[i] ∈ (L.place p).rows := by
  rw [place_rows, List.mem_filter, List.mem_mapIdx]
  exact ⟨⟨i, hi, rfl⟩, by simpa using h⟩

/-- Removing a slot `{x, x+1}` of open cells: a split of the rest extends by `x`. -/
theorem splits_insert {O S : Set ℕ} {x : ℕ} (hx : x ∈ O) (hx1 : x + 1 ∈ O)
    (h : Splits (O \ {x, x + 1}) S) : Splits O (insert x S) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases ht with rfl | ht
    · exact ⟨hx, hx1⟩
    · exact ⟨(h1 t ht).1.1, (h1 t ht).2.1⟩
  · intro c hc
    by_cases hcx : c = x ∨ c = x + 1
    · exact ⟨x, Set.mem_insert _ _, by omega⟩
    · obtain ⟨t, ht, htc⟩ := h2 c ⟨hc, by simpa using hcx⟩
      exact ⟨t, Set.mem_insert_of_mem _ ht, htc⟩
  · have hfar : ∀ t ∈ S, x + 1 < t ∨ t + 1 < x := by
      intro t ht
      have a := (h1 t ht).1.2; have b := (h1 t ht).2.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at a b
      omega
    intro s hs t ht hst
    rcases hs with rfl | hs <;> rcases ht with rfl | ht
    · exact absurd rfl hst
    · exact hfar t ht
    · rcases hfar s hs with h | h <;> omega
    · exact h3 s hs t ht hst

/-- The weak invariant needed for the backwards induction. -/
structure G0 (L : LBoard) : Prop where
  nonempty : ∀ e ∈ L.rows, e.1 ≠ none → e.2.Nonempty
  notfull : ∀ e ∈ L.rows, ¬ full L.W e.2

theorem G0.place {L : LBoard} (hG : L.G0) (p : ℕ × ℕ) : (L.place p).G0 := by
  constructor
  · intro e he hl
    rw [place_rows, List.mem_filter, List.mem_mapIdx] at he
    obtain ⟨⟨i, hi, rfl⟩, -⟩ := he
    by_cases hli : i < L.rows.length
    · have hpi := L.padded_lt (y := p.2) hli hi
      by_cases hr : i = p.2 ∨ i = p.2 + 1
      · rw [upd_of_eq hr] at hl ⊢; rw [hpi] at hl ⊢
        exact (hG.nonempty _ (List.getElem_mem hli) hl).mono Finset.subset_union_left
      · rw [upd_of_ne hr] at hl ⊢; rw [hpi] at hl ⊢
        exact hG.nonempty _ (List.getElem_mem hli) hl
    · have hpi := L.padded_ge (y := p.2) (by omega) hi
      exfalso; apply hl
      by_cases hr : i = p.2 ∨ i = p.2 + 1
      · rw [upd_of_eq hr, hpi]
      · rw [upd_of_ne hr, hpi]
  · intro e he
    rw [place_rows, List.mem_filter] at he
    show ¬ full L.W e.2
    simpa using he.2

theorem opn_union (W : ℕ) (s : Finset ℕ) (x : ℕ) :
    opn W (s ∪ {x, x + 1}) = opn W s \ {x, x + 1} := by
  ext c; simp [opn]; tauto

/-- A touched labelled row: its openings are split by pairs including the new piece. -/
theorem split_touched {L : LBoard} (_hG : L.G0) {p : ℕ × ℕ} (hf : L.toBoard.Free p)
    {i : ℕ} (hli : i < L.rows.length) (hr : i = p.2 ∨ i = p.2 + 1) (hl : (L.rows[i]).1 ≠ none)
    (hS : (L.place p).Split) : ∃ S, p.1 ∈ S ∧ Splits (opn L.W (L.rows[i]).2) S := by
  have hi : i < (L.padded p.2).length := by have := L.length_padded p.2; omega
  have hpi := L.padded_lt (y := p.2) hli hi
  have h0 := L.notin_of_free hf hr hi (i := 0) (by norm_num)
  have h1 := L.notin_of_free hf hr hi (i := 1) (by norm_num)
  rw [hpi] at h0 h1; simp only [Nat.add_zero] at h0
  have hW : p.1 + 1 < L.W := hf.1
  have hx : p.1 ∈ opn L.W (L.rows[i]).2 := ⟨by omega, h0⟩
  have hx1 : p.1 + 1 ∈ opn L.W (L.rows[i]).2 := ⟨hW, h1⟩
  by_cases hfull : full L.W ((L.rows[i]).2 ∪ {p.1, p.1 + 1})
  · refine ⟨{p.1}, rfl, ?_, ?_, ?_⟩
    · intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact ⟨hx, hx1⟩
    · intro c hc
      have := hfull (Finset.mem_range.mpr hc.1)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact absurd h hc.2
      · exact ⟨p.1, rfl, Or.inl h.symm⟩
      · exact ⟨p.1, rfl, Or.inr h.symm⟩
    · intro s hs t ht hst
      rw [Set.mem_singleton_iff.mp hs, Set.mem_singleton_iff.mp ht] at hst; exact absurd rfl hst
  · have hmem := mem_place_of_not_full (L := L) hi (by rw [upd_of_eq hr, hpi]; exact hfull)
    rw [upd_of_eq hr, hpi] at hmem
    obtain ⟨S, hS'⟩ := hS _ hmem hl
    have : opn (L.place p).W ((L.rows[i]).2 ∪ {p.1, p.1 + 1}) = opn L.W (L.rows[i]).2 \ {p.1, p.1 + 1} :=
      opn_union _ _ _
    rw [this] at hS'
    exact ⟨insert p.1 S, Set.mem_insert _ _, splits_insert hx hx1 hS'⟩

theorem split_of_place {L : LBoard} (hG : L.G0) {p : ℕ × ℕ} (hf : L.toBoard.Free p)
    (hS : (L.place p).Split) : L.Split := by
  intro e he hl
  obtain ⟨i, hli, rfl⟩ := List.getElem_of_mem he
  by_cases hr : i = p.2 ∨ i = p.2 + 1
  · obtain ⟨S, -, h⟩ := split_touched hG hf hli hr hl hS
    exact ⟨S, h⟩
  · have hi : i < (L.padded p.2).length := by simp [padded]; omega
    have hpi := L.padded_lt (y := p.2) hli hi
    have hmem := mem_place_of_not_full (L := L) hi (by
      rw [upd_of_ne hr, hpi]; exact hG.notfull _ he)
    rw [upd_of_ne hr, hpi] at hmem
    exact hS _ hmem hl

/-- Backwards from the empty board: every labelled row is split by its future pairs. -/
theorem _root_.OClearing.LPlays.split {L L' : LBoard} {n : ℕ} (h : LPlays L n L') (hG : L.G0)
    (hE : L'.toBoard.IsEmpty) : L.Split := by
  induction h with
  | nil L =>
    intro e he hl
    have h1 := hG.nonempty e he hl
    have h2 := hE e.2 (List.mem_map_of_mem he)
    rw [h2] at h1; simp at h1
  | cons p hlock _ ih =>
    exact split_of_place hG hlock.1.free (ih (hG.place p) hE)

/-- **Slot lemma.** In a play that empties an odd-width board whose labelled rows have aligned
openings, the first lock is at an even column. -/
theorem _root_.OClearing.LPlays.first_lock_even {L L' : LBoard} {n : ℕ} {p : ℕ × ℕ}
    (hlock : L.toBoard.Lock p) (h : LPlays (L.place p) n L') (hI : L.Inv) (hG : L.G0)
    (hA : ∀ e ∈ L.rows, e.1 ≠ none → Aligned (opn L.W e.2)) (hW : Odd L.W)
    (hE : L'.toBoard.IsEmpty) : Even p.1 := by
  obtain ⟨hli, hl⟩ := LPlays.first_lock_labelled hlock h hI hW hE (r := p.2) (Or.inl rfl)
  obtain ⟨S, hxS, hsp⟩ := split_touched hG hlock.1.free hli (Or.inl rfl) hl
    (h.split (hG.place p) hE)
  exact pairs_even _ S (hA _ (List.getElem_mem hli) hl) (fun t ht => (hsp.1 t ht).1) hsp.2.1
    hsp.2.2 p.1 hxS

theorem aligned_diff {O : Set ℕ} (hA : Aligned O) {x : ℕ} (hx : Even x) :
    Aligned (O \ {x, x + 1}) := by
  intro c hc hodd
  refine ⟨hA c hc.1 hodd, ?_⟩
  have hc2 := hc.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc2 ⊢
  obtain ⟨k, rfl⟩ := hx
  rcases Nat.even_or_odd c with he | ⟨j, rfl⟩
  · exact absurd he hodd
  · omega

/-- Aligned openings stay aligned after a lock at an even column. -/
theorem aligned_place {L : LBoard} (hA : ∀ e ∈ L.rows, e.1 ≠ none → Aligned (opn L.W e.2))
    {p : ℕ × ℕ} (hx : Even p.1) :
    ∀ e ∈ (L.place p).rows, e.1 ≠ none → Aligned (opn (L.place p).W e.2) := by
  intro e he hl
  rw [place_rows, List.mem_filter, List.mem_mapIdx] at he
  obtain ⟨⟨i, hi, rfl⟩, -⟩ := he
  by_cases hli : i < L.rows.length
  · have hpi := L.padded_lt (y := p.2) hli hi
    by_cases hr : i = p.2 ∨ i = p.2 + 1
    · rw [upd_of_eq hr, hpi] at hl ⊢
      show Aligned (opn L.W _)
      rw [opn_union]; exact aligned_diff (hA _ (List.getElem_mem hli) hl) hx
    · rw [upd_of_ne hr, hpi] at hl ⊢
      exact hA _ (List.getElem_mem hli) hl
  · have hpi := L.padded_ge (y := p.2) (by omega) hi
    exfalso; apply hl
    by_cases hr : i = p.2 ∨ i = p.2 + 1
    · rw [upd_of_eq hr, hpi]
    · rw [upd_of_ne hr, hpi]

end OClearing.LBoard
