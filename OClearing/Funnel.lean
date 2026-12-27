import OClearing.Model

/-!
# The funnel lemma

Positions are only ever left by moving left, right or down. So a piece that reaches a level
`y ≤ L` inside a walled region of columns must have moved down from level `L + 1` to level `L`
somewhere inside that region.
-/

namespace OClearing.Board

variable {B : Board}

theorem Reach.free {p : ℕ × ℕ} (h : B.Reach p) : B.Free p := by
  induction h with
  | spawn _ hf => exact hf
  | left _ hf _ => exact hf
  | right _ hf _ => exact hf
  | down _ hf _ => exact hf

/-- **Funnel.** Let the positions `a ≤ x ≤ c` form a region whose two neighbouring positions
`a - 1` (if `a ≥ 1`) and `c + 1` are blocked at every level `≤ L`, with `L` below the spawn
level. If the piece reaches a position of the region at a level `≤ L`, then at some `x` of the
region both `(x, L)` and `(x, L + 1)` are free. -/
theorem funnel {a c L : ℕ} (hL : L < B.H)
    (hleft : ∀ y ≤ L, 1 ≤ a → ¬ B.Free (a - 1, y))
    (hright : ∀ y ≤ L, ¬ B.Free (c + 1, y))
    {p : ℕ × ℕ} (hp : B.Reach p) (hy : p.2 ≤ L) (hx : a ≤ p.1 ∧ p.1 ≤ c) :
    ∃ x, a ≤ x ∧ x ≤ c ∧ B.Free (x, L) ∧ B.Free (x, L + 1) := by
  induction hp with
  | spawn _ _ => simp at hy; omega
  | @left x y hr _ ih =>
    by_cases h : x + 1 ≤ c
    · exact ih hy ⟨by simp at hx ⊢; omega, h⟩
    · have : x + 1 = c + 1 := by simp at hx; omega
      exact absurd (this ▸ hr.free) (hright y hy)
  | @right x y hr _ ih =>
    by_cases h : a ≤ x
    · exact ih hy ⟨h, by simp at hx ⊢; omega⟩
    · have ha : x = a - 1 := by simp at hx; omega
      exact absurd (ha ▸ hr.free) (hleft y hy (by simp at hx; omega))
  | @down x y hr hf ih =>
    by_cases h : y + 1 ≤ L
    · exact ih h hx
    · have : y = L := by simp at hy; omega
      subst this
      exact ⟨x, hx.1, hx.2, hf, hr.free⟩

end OClearing.Board

namespace OClearing.Board

variable {B : Board}

/-- **Support.** A piece cannot lock above two empty cells: if `(x, y)` is free and the cells
`x, x+1` of row `y - 1` are empty, the down move is possible. -/
theorem not_lock_of_empty_below {x y : ℕ} (hy : 1 ≤ y) (hf : B.Free (x, y))
    (h0 : ¬ B.filled x (y - 1)) (h1 : ¬ B.filled (x + 1) (y - 1)) : ¬ B.Lock (x, y) := by
  rintro ⟨-, hblk, -⟩
  rcases hblk with h | h
  · simp at h; omega
  · apply h
    refine ⟨hf.1, by simp; have := hf.2.1; simp at this; omega, ?_⟩
    intro i hi j hj
    interval_cases j
    · interval_cases i <;> simpa using (by assumption)
    · have := hf.2.2 i hi 0 (by norm_num)
      simp only [Nat.add_zero] at this ⊢
      rwa [show y - 1 + 1 = y by omega]

end OClearing.Board
