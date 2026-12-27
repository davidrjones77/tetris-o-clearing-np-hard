import OClearing.Order

/-!
# Forced pairs

Suppose the openings of every slot are divided into designated pairs, each pair either two
consecutive rows or the only two openings of that slot. Then in a play that keeps slot cells
paired, every lock fills a designated pair: at the first lock breaking this, the mate of the
lower row is either strictly between the two rows, or directly below and open, so the piece
is unsupported.
-/

namespace OClearing.LBoard

variable {L : LBoard}

/-- The two cells of each slot are filled together in labelled rows. -/
def Paired (L : LBoard) : Prop :=
  ∀ e ∈ L.rows, e.1 ≠ none → ∀ x, Even x → x + 1 < L.W → (x ∈ e.2 ↔ x + 1 ∈ e.2)

theorem Paired.place (h : L.Paired) {p : ℕ × ℕ} (hx : Even p.1) : (L.place p).Paired := by
  intro e he hl x hxe hxW
  rw [place_rows, List.mem_filter, List.mem_mapIdx] at he
  obtain ⟨⟨i, hi, rfl⟩, -⟩ := he
  by_cases hli : i < L.rows.length
  · have hpi := L.padded_lt (y := p.2) hli hi
    by_cases hc : i = p.2 ∨ i = p.2 + 1
    · rw [upd_of_eq hc, hpi] at hl ⊢
      have := h _ (List.getElem_mem hli) hl x hxe hxW
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      obtain ⟨k, hk⟩ := hx; obtain ⟨j, hj⟩ := hxe
      constructor <;> rintro (h1 | h1 | h1) <;> first | (left; tauto) | (right; omega)
    · rw [upd_of_ne hc, hpi] at hl ⊢
      exact h _ (List.getElem_mem hli) hl x hxe hxW
  · have hpi := L.padded_ge (y := p.2) (by omega) hi
    exfalso; apply hl
    by_cases hc : i = p.2 ∨ i = p.2 + 1
    · rw [upd_of_eq hc, hpi]
    · rw [upd_of_ne hc, hpi]

/-- Row `r` survives with cell `x` open. -/
def OpenAt (L : LBoard) (x r : ℕ) : Prop := x < L.W ∧ ∃ e ∈ L.rows, e.1 = some r ∧ x ∉ e.2

/-- The designated pairs `M x a b` of slot `x`. -/
structure PairStructure (ini : ℕ → Finset ℕ) (Hr W : ℕ) (M : ℕ → ℕ → ℕ → Prop) : Prop where
  even : ∀ x a b, M x a b → Even x
  exists_mate : ∀ x a, Even x → x + 1 < W → a < Hr → x ∉ ini a → ∃ b, M x a b
  symm : ∀ x a b, M x a b → M x b a
  unique : ∀ x a b c, M x a b → M x a c → b = c
  ne : ∀ x a b, M x a b → a ≠ b
  shape : ∀ x a b, M x a b →
    (b = a + 1 ∨ a = b + 1) ∨ (∀ c < Hr, x ∉ ini c → c = a ∨ c = b)

/-- Mates agree on being open. -/
def PI (M : ℕ → ℕ → ℕ → Prop) (L : LBoard) : Prop :=
  ∀ x a b, M x a b → (L.OpenAt x a ↔ L.OpenAt x b)

theorem Ordered.label_inj (hO : L.Ordered) {i j : ℕ} (hi : i < L.rows.length)
    (hj : j < L.rows.length) {a : ℕ} (ha : (L.rows[i]).1 = some a) (hb : (L.rows[j]).1 = some a) :
    i = j := by
  unfold Ordered at hO
  rw [List.pairwise_iff_getElem] at hO
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hO i j (by simpa using hi) (by simpa using hj) h
    simp only [List.getElem_map] at this
    obtain ⟨x, hx, hlt⟩ := this a hb; rw [ha] at hx; cases hx; omega
  · have := hO j i (by simpa using hj) (by simpa using hi) h
    simp only [List.getElem_map] at this
    obtain ⟨x, hx, hlt⟩ := this a ha; rw [hb] at hx; cases hx; omega

/-- In an ordered board, a surviving row labelled `a - 1` sits directly below the row
labelled `a`. -/
theorem Ordered.pred_below (hO : L.Ordered) {y : ℕ} (hy : y < L.rows.length) {a : ℕ}
    (ha : (L.rows[y]).1 = some (a + 1)) {e} (he : e ∈ L.rows) (hl : e.1 = some a) :
    ∃ h : 1 ≤ y, L.rows[y - 1] = e := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  unfold Ordered at hO
  have hO' := hO
  rw [List.pairwise_iff_getElem] at hO
  have hjy : j < y := by
    by_contra h
    rcases Nat.lt_or_ge y j with h' | h'
    · have := hO y j (by simpa using hy) (by simpa using hj) h'
      simp only [List.getElem_map] at this
      obtain ⟨x, hx, hlt⟩ := this a hl; rw [ha] at hx; cases hx; omega
    · have : j = y := by omega
      subst this; rw [ha] at hl; cases hl
  refine ⟨by omega, ?_⟩
  by_contra hne
  have hj1 : j < y - 1 := by
    rcases Nat.lt_or_ge j (y - 1) with h | h
    · exact h
    · exact absurd (by congr 1; omega) hne
  have h1 := hO (y - 1) y (by simpa using (by omega : y - 1 < L.rows.length)) (by simpa using hy)
    (by omega)
  simp only [List.getElem_map] at h1
  obtain ⟨c, hc, hca⟩ := h1 (a + 1) ha
  have h2 := hO j (y - 1) (by simpa using hj) (by simpa using (by omega : y - 1 < L.rows.length)) hj1
  simp only [List.getElem_map] at h2
  obtain ⟨d, hd, hdc⟩ := h2 c hc
  rw [hl] at hd; cases hd; omega

theorem notin_row_of_free {p : ℕ × ℕ} (hf : L.toBoard.Free p) {j : ℕ} (hj : j < 2)
    (h : p.2 + j < L.rows.length) {i : ℕ} (hi : i < 2) : p.1 + i ∉ (L.rows[p.2 + j]).2 := by
  intro hm
  exact hf.2.2 i hi j hj ((L.filled_iff _ _).mpr ⟨h, hm⟩)

/-- **Forced pairs.** A lock at an even column on two labelled rows fills a designated pair. -/
theorem twin {ini : ℕ → Finset ℕ} {Hr : ℕ} {M : ℕ → ℕ → ℕ → Prop}
    (hM : PairStructure ini Hr L.W M) (hO : L.Ordered) (hG : L.Grows ini Hr) (hP : L.Paired)
    (hPI : PI M L) {p : ℕ × ℕ} (hlock : L.toBoard.Lock p) (hx : Even p.1)
    (hy : p.2 + 1 < L.rows.length) {a b : ℕ} (ha : (L.rows[p.2]).1 = some a)
    (hb : (L.rows[p.2 + 1]).1 = some b) : M p.1 a b := by
  have hf := hlock.1.free
  have hW : p.1 + 1 < L.W := hf.1
  have hxa : p.1 ∉ (L.rows[p.2]).2 := by
    simpa using notin_row_of_free hf (j := 0) (by norm_num) (by simpa using (by omega : p.2 < L.rows.length)) (i := 0) (by norm_num)
  have hxb : p.1 ∉ (L.rows[p.2 + 1]).2 := by
    simpa using notin_row_of_free hf (j := 1) (by norm_num) hy (i := 0) (by norm_num)
  have hGa := hG _ (List.getElem_mem (by omega)) a ha
  have hGb := hG _ (List.getElem_mem hy) b hb
  have hab : a < b := hO.lt_of_adj hy ha hb
  obtain ⟨a', ha'⟩ := hM.exists_mate p.1 a hx hW hGa.1 (fun h => hxa (hGa.2 h))
  by_cases hab' : a' = b
  · exact hab' ▸ ha'
  exfalso
  have hopen : L.OpenAt p.1 a := ⟨by omega, _, List.getElem_mem (by omega), ha, hxa⟩
  obtain ⟨-, e', he', hl', hx'⟩ := (hPI _ _ _ ha').mp hopen
  rcases hM.shape _ _ _ ha' with (h | h) | h
  · -- the mate is directly above, hence strictly between the two rows
    subst h
    rcases hO.no_between hy ha hb he' hl' with h1 | h1 <;> omega
  · -- the mate is directly below and open: no support
    subst h
    obtain ⟨hy1, hrow⟩ := hO.pred_below (by omega) ha he' hl'
    have hx1 : p.1 + 1 ∉ e'.2 := by
      intro hm
      have := (hP e' he' (by rw [hl']; simp) p.1 hx hW).mpr hm
      exact hx' this
    refine Board.not_lock_of_empty_below hy1 hf ?_ ?_ hlock
    · rw [L.filled_iff]; rintro ⟨hl, hm⟩
      exact hx' (by rw [← hrow]; exact hm)
    · rw [L.filled_iff]; rintro ⟨hl, hm⟩
      exact hx1 (by rw [← hrow]; exact hm)
  · -- the pair is the only two openings of the slot
    rcases h b hGb.1 (fun hm => hxb (hGb.2 hm)) with h1 | h1 <;> omega

/-- Open cells after a lock on the rows labelled `a` (row `y`) and `b` (row `y + 1`). -/
theorem openAt_place (hO : L.Ordered) {p : ℕ × ℕ} (hy : p.2 + 1 < L.rows.length) {a b : ℕ}
    (ha : (L.rows[p.2]).1 = some a) (hb : (L.rows[p.2 + 1]).1 = some b) (x c : ℕ) :
    (L.place p).OpenAt x c ↔
      L.OpenAt x c ∧ ¬ ((x = p.1 ∨ x = p.1 + 1) ∧ (c = a ∨ c = b)) := by
  constructor
  · rintro ⟨hxW, e, he, hl, hx⟩
    rw [place_rows, List.mem_filter, List.mem_mapIdx] at he
    obtain ⟨⟨i, hi, rfl⟩, -⟩ := he
    have hli : i < L.rows.length := by
      by_contra h
      have hpi := L.padded_ge (y := p.2) (by omega) hi
      by_cases hc : i = p.2 ∨ i = p.2 + 1
      · rw [upd_of_eq hc, hpi] at hl; simp at hl
      · rw [upd_of_ne hc, hpi] at hl; simp at hl
    have hpi := L.padded_lt (y := p.2) hli hi
    by_cases hc : i = p.2 ∨ i = p.2 + 1
    · rw [upd_of_eq hc, hpi] at hl hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact ⟨⟨hxW, _, List.getElem_mem hli, hl, hx.1⟩, by omega⟩
    · rw [upd_of_ne hc, hpi] at hl hx
      refine ⟨⟨hxW, _, List.getElem_mem hli, hl, hx⟩, ?_⟩
      rintro ⟨-, rfl | rfl⟩
      · exact hc (Or.inl (hO.label_inj hli (by omega) hl ha))
      · exact hc (Or.inr (hO.label_inj hli hy hl hb))
  · rintro ⟨⟨hxW, e, he, hl, hx⟩, hn⟩
    obtain ⟨i, hli, rfl⟩ := List.getElem_of_mem he
    have hi : i < (L.padded p.2).length := by simp [padded]; omega
    have hpi := L.padded_lt (y := p.2) hli hi
    have hnew : x ∉ (upd p i (L.padded p.2)[i]).2 := by
      by_cases hc : i = p.2 ∨ i = p.2 + 1
      · rw [upd_of_eq hc, hpi]
        have hcab : c = a ∨ c = b := by
          rcases hc with rfl | rfl
          · left; rw [ha] at hl; cases hl; rfl
          · right; rw [hb] at hl; cases hl; rfl
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hx, fun h => hn ⟨Or.inl h, hcab⟩, fun h => hn ⟨Or.inr h, hcab⟩⟩
      · rw [upd_of_ne hc, hpi]; exact hx
    refine ⟨hxW, _, mem_place_of_not_full hi (fun hf => hnew (hf (Finset.mem_range.mpr hxW))), ?_, hnew⟩
    by_cases hc : i = p.2 ∨ i = p.2 + 1
    · rw [upd_of_eq hc, hpi]; exact hl
    · rw [upd_of_ne hc, hpi]; exact hl

/-- The mate invariant survives a lock that fills a designated pair. -/
theorem PI.place {ini : ℕ → Finset ℕ} {Hr : ℕ} {M : ℕ → ℕ → ℕ → Prop}
    (hM : PairStructure ini Hr L.W M) (hO : L.Ordered) (hPI : PI M L) {p : ℕ × ℕ}
    (hy : p.2 + 1 < L.rows.length) {a b : ℕ} (ha : (L.rows[p.2]).1 = some a)
    (hb : (L.rows[p.2 + 1]).1 = some b) (hab : M p.1 a b) : PI M (L.place p) := by
  intro x c d hcd
  rw [openAt_place hO hy ha hb, openAt_place hO hy ha hb, hPI x c d hcd]
  have hxe := hM.even _ _ _ hcd
  have hpe := hM.even _ _ _ hab
  by_cases hxp : x = p.1
  · subst hxp
    have key : (c = a ∨ c = b) ↔ (d = a ∨ d = b) := by
      constructor
      · rintro (rfl | rfl)
        · right; exact hM.unique _ _ _ _ hcd hab
        · left; exact hM.unique _ _ _ _ hcd (hM.symm _ _ _ hab)
      · rintro (rfl | rfl)
        · right; exact hM.unique _ _ _ _ (hM.symm _ _ _ hcd) hab
        · left; exact hM.unique _ _ _ _ (hM.symm _ _ _ hcd) (hM.symm _ _ _ hab)
    simp only [true_or, true_and, key]
  · have hx1 : x ≠ p.1 + 1 := by
      obtain ⟨k, hk⟩ := hxe; obtain ⟨j, hj⟩ := hpe; omega
    simp [hxp, hx1]

end OClearing.LBoard
