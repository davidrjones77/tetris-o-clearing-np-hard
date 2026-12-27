import OClearing.Abstract

/-!
# Routes on abstract boards

A piece drops down a column, slides along the level of a surviving row, descends a column,
and locks on support. Each step is reduced to which cells of which surviving rows are open.
-/

namespace OClearing.Abs

variable {W H : ℕ} {ini : ℕ → Finset ℕ} {ext : ℕ → Finset ℕ}

/-- `a` and `b` are adjacent surviving rows. -/
def Adj (W H : ℕ) (ini ext : ℕ → Finset ℕ) (a b : ℕ) : Prop :=
  a < b ∧ b < H ∧ alive W ini ext a ∧ alive W ini ext b ∧
    ∀ c, a < c → c < b → alive W ini ext c = false

/-- Cells `x, x+1` are open in row `r`. -/
def Opn (ini ext : ℕ → Finset ℕ) (x r : ℕ) : Prop :=
  x ∉ content ini ext r ∧ x + 1 ∉ content ini ext r

theorem idx_succ (h : Adj W H ini ext a b) : idx W ini ext b = idx W ini ext a + 1 := by
  obtain ⟨hab, hb, ha, hbl, hbet⟩ := h
  unfold idx
  have : (List.range' (a + 1) (b - a - 1)).filter (alive W ini ext) = [] := by
    rw [List.filter_eq_nil_iff]; intro c hc; rw [List.mem_range'_1] at hc
    simp [hbet c (by omega) (by omega)]
  have hr : List.range b = List.range a ++ a :: List.range' (a + 1) (b - a - 1) := by
    rw [List.range_eq_range', List.range_eq_range']
    conv_lhs => rw [show b = a + (1 + (b - a - 1)) by omega, range'_split, Nat.zero_add,
      range'_split, List.range'_one]
    rfl
  rw [hr, List.filter_append, List.filter_cons_of_pos ha, this]; simp

theorem live_get_self {a : ℕ} (ha : a < H) (hal : alive W ini ext a) :
    ∃ h : idx W ini ext a < (live W H ini ext).length, (live W H ini ext)[idx W ini ext a] = a := by
  have hs := live_split1 (W := W) (ini := ini) ext (a := a) ha.le
  have hr : List.range' a (H - a) = a :: List.range' (a + 1) (H - a - 1) := by
    rw [show H - a = (H - a - 1) + 1 by omega, List.range'_succ]; simp
  rw [hr, List.filter_cons_of_pos hal] at hs
  refine ⟨by rw [hs]; simp [idx], ?_⟩
  simp only [hs, idx]; simp

theorem live_get_le {s : ℕ} (hs : s < H) (hsl : alive W ini ext s) {j : ℕ}
    (hj : j < (live W H ini ext).length) (hjs : j ≤ idx W ini ext s) : (live W H ini ext)[j] ≤ s := by
  rcases Nat.lt_or_eq_of_le hjs with h | rfl
  · exact (live_get_lt hs.le hj h).le
  · obtain ⟨_, h⟩ := live_get_self hs hsl; rw [h]

/-- **Slide** along the level of surviving row `s` (with next survivor `t`). -/
theorem reach_slide {x s t d : ℕ} (hr : (board W H ini ext).toBoard.Reach (x, idx W ini ext s))
    (hst : Adj W H ini ext s t) (hW : x + d + 1 < W)
    (ho : ∀ i ≤ d, Opn ini ext (x + i) s ∧ Opn ini ext (x + i) t) :
    (board W H ini ext).toBoard.Reach (x + d, idx W ini ext s) := by
  obtain ⟨hl, hs, ht⟩ := live_get_idx hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2
  apply Board.reach_right hr d
  intro i hi
  have hidx := idx_le (W := W) (ini := ini) ext s
  have h1 := hst.1; have h2 := hst.2.1
  refine free_of (by omega) (by show idx W ini ext s + 1 < H + 2; omega) ?_
  intro jj hjj hj
  interval_cases jj
  · simp only [Nat.add_zero, hs]; exact (ho i hi).1
  · simp only [ht]; exact (ho i hi).2

/-- **Descend** in column `x` from the level of row `s` to the level of row `a`. -/
theorem reach_down {x a s : ℕ} (hr : (board W H ini ext).toBoard.Reach (x, idx W ini ext s))
    (has : a ≤ s) (hs : s < H) (hsl : alive W ini ext s) (hx : x + 1 < W)
    (ho : ∀ r, a ≤ r → r ≤ s → alive W ini ext r → Opn ini ext x r) :
    (board W H ini ext).toBoard.Reach (x, idx W ini ext a) := by
  have hidx : idx W ini ext a ≤ idx W ini ext s := by
    unfold idx; exact List.Sublist.length_le ((List.range_sublist.mpr has).filter _)
  apply Board.reach_descend hr hidx
  intro y' hy1 hy2
  have hsi := idx_le (W := W) (ini := ini) ext s
  refine free_of hx (by omega) ?_
  intro jj hjj hj
  have hge := live_get_ge (by omega : a ≤ H) hj (by omega)
  have hle := live_get_le hs hsl hj (by omega)
  have hmem := (mem_live (W := W) (H := H) (ini := ini) (ext := ext)).mp (List.getElem_mem hj)
  exact ho _ hge hle hmem.2

/-- **Lock** on support: the surviving row `d` directly below `a` is filled under the piece. -/
theorem lock_on {x a : ℕ} (hr : (board W H ini ext).toBoard.Reach (x, idx W ini ext a))
    (hH : idx W ini ext a + 1 < H)
    (hsupp : idx W ini ext a = 0 ∨
      ∃ d, Adj W H ini ext d a ∧ (x ∈ content ini ext d ∨ x + 1 ∈ content ini ext d)) :
    (board W H ini ext).toBoard.Lock (x, idx W ini ext a) := by
  refine ⟨hr, ?_, hH⟩
  rcases hsupp with h | ⟨d, hda, hd⟩
  · left; exact h
  · right
    intro hf
    rw [idx_succ hda] at hf
    obtain ⟨hl, hdd, -⟩ := live_get_idx hda.1 hda.2.1 hda.2.2.1 hda.2.2.2.1 hda.2.2.2.2
    simp only [Nat.add_sub_cancel] at hf
    rcases hd with hd | hd
    · exact notin_of_free hf (jj := 0) (by norm_num) (by simpa using (by omega : idx W ini ext d < _))
        (i := 0) (by norm_num) (by simpa [hdd] using hd)
    · exact notin_of_free hf (jj := 0) (by norm_num) (by simpa using (by omega : idx W ini ext d < _))
        (i := 1) (by norm_num) (by simpa [hdd] using hd)

end OClearing.Abs
