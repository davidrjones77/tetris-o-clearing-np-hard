import OClearing.Variants

/-!
# Size of the reduction and an explicit certificate checker

* `MCNF.size_bounds`: the board has width `8m+3`, height `8n+5`, every row inside the width, and the
  number of pieces is bounded by `width * height`. The dimensions are linear in
  `MCNF.size`, so the area and piece count are at most quadratic.
* `Board.reachSet`: the reachable positions, computed by iterating one round of moves
  `W * (H+2)` times over the `W * (H+2)` positions of the grid. `Board.mem_reachSet` proves it equals
  `Reach`, so locks are decidable by computation.
* `checkPlay`: a computable verifier. `clearable_iff_check`: `Clearable B N` holds iff some list of
  `N` lock positions, each inside the grid, passes `checkPlay`. The certificate has `N` positions of
  size `O(log (W H + 2))`. This file makes no statement about running time. The verified
  polynomial-time verifier in `OClearingNP/Verifier.lean` uses larger certificates, which also
  contain the boards and the rounds of `Board.iter`.
-/

namespace OClearing

namespace Board

variable (B : Board)

instance (p : ℕ × ℕ) : Decidable (B.Free p) := by unfold Free; infer_instance

/-- All positions of the grid (playfield plus spawn rows). -/
def univ : Finset (ℕ × ℕ) := Finset.range B.W ×ˢ Finset.range (B.H + 2)

/-- One round of moves: spawn, left, right, down, into free positions. -/
def next (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S ∪ B.univ.filter fun p => B.Free p ∧
    (p.2 = B.H ∨ (p.1 + 1, p.2) ∈ S ∨ (0 < p.1 ∧ (p.1 - 1, p.2) ∈ S) ∨ (p.1, p.2 + 1) ∈ S)

/-- `k` rounds of moves. -/
def iter : ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | k + 1 => B.next (iter k)

/-- The reachable positions. -/
def reachSet : Finset (ℕ × ℕ) := B.iter B.univ.card

variable {B}

theorem iter_sub_univ (k : ℕ) : B.iter k ⊆ B.univ := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    intro p hp
    simp only [iter, next, Finset.mem_union, Finset.mem_filter] at hp
    rcases hp with h | h
    · exact ih h
    · exact h.1

theorem iter_mono_succ (k : ℕ) : B.iter k ⊆ B.iter (k + 1) := fun _ h =>
  Finset.mem_union_left _ h

theorem iter_mono {j k : ℕ} (h : j ≤ k) : B.iter j ⊆ B.iter k := by
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            exact le_rfl
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · exact (ih (by omega)).trans (iter_mono_succ k)
    · obtain rfl : j = k + 1 := by omega
      exact le_rfl

theorem iter_sound (k : ℕ) : ∀ p ∈ B.iter k, B.Reach p := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    intro p hp
    simp only [iter, next, Finset.mem_union, Finset.mem_filter] at hp
    rcases hp with h | ⟨-, hf, h⟩
    · exact ih p h
    · obtain ⟨x, y⟩ := p
      rcases h with h | h | ⟨hx, h⟩ | h
      · simp only at h; subst h; exact .spawn x hf
      · exact .left (ih _ h) hf
      · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
        exact .right (ih _ (by simpa using h)) hf
      · exact .down (ih _ h) hf

theorem free_univ {p : ℕ × ℕ} (hf : B.Free p) : p ∈ B.univ := by
  simp only [univ, Finset.mem_product, Finset.mem_range]; exact ⟨by have := hf.1; omega, by have := hf.2.1; omega⟩

theorem iter_complete {p : ℕ × ℕ} (h : B.Reach p) : ∃ k, p ∈ B.iter k := by
  induction h with
  | spawn x hf =>
    exact ⟨1, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨free_univ hf, hf, Or.inl rfl⟩)⟩
  | left _ hf ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨free_univ hf, hf, Or.inr (Or.inl hk)⟩)⟩
  | right _ hf ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨free_univ hf, hf, Or.inr (Or.inr (Or.inl ⟨by omega, by simpa using hk⟩))⟩)⟩
  | down _ hf ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨free_univ hf, hf, Or.inr (Or.inr (Or.inr hk))⟩)⟩

/-- Once a round adds nothing, nothing is ever added. -/
theorem iter_stable {k : ℕ} (h : B.iter (k + 1) = B.iter k) : ∀ j, k ≤ j → B.iter j = B.iter k := by
  intro j hj
  induction j with
  | zero => obtain rfl : k = 0 := by omega
            rfl
  | succ j ih =>
    rcases Nat.lt_or_ge k (j + 1) with hk | hk
    · have := ih (by omega)
      rw [show B.iter (j + 1) = B.next (B.iter j) from rfl, this]; exact h
    · obtain rfl : k = j + 1 := by omega
      rfl

/-- The iteration has stabilised after `card univ` rounds. -/
theorem iter_card_stable : ∀ j, B.univ.card ≤ j → B.iter j = B.iter B.univ.card := by
  have key : ∃ k ≤ B.univ.card, B.iter (k + 1) = B.iter k := by
    by_contra hc
    push Not at hc
    have hgrow : ∀ k ≤ B.univ.card + 1, k ≤ (B.iter k).card := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (by omega)
        have hss : B.iter k ⊂ B.iter (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨iter_mono_succ k, (hc k (by omega)).symm⟩
        have := Finset.card_lt_card hss
        omega
    have h1 := hgrow (B.univ.card + 1) le_rfl
    have h2 := Finset.card_le_card (iter_sub_univ (B := B) (B.univ.card + 1))
    omega
  obtain ⟨k, hk, hs⟩ := key
  intro j hj
  rw [iter_stable hs j (by omega), iter_stable hs _ hk]

/-- **The computed reachable set is exactly `Reach`.** -/
theorem mem_reachSet {p : ℕ × ℕ} : p ∈ B.reachSet ↔ B.Reach p := by
  constructor
  · exact iter_sound _ p
  · intro h
    obtain ⟨k, hk⟩ := iter_complete h
    unfold reachSet
    rw [← iter_card_stable (B := B) (max k B.univ.card) (le_max_right _ _)]
    exact iter_mono (le_max_left _ _) hk

theorem lock_iff {p : ℕ × ℕ} :
    B.Lock p ↔ p ∈ B.reachSet ∧ (p.2 = 0 ∨ ¬ B.Free (p.1, p.2 - 1)) ∧ p.2 + 1 < B.H := by
  rw [mem_reachSet]; rfl

instance (p : ℕ × ℕ) : Decidable (B.Lock p) := decidable_of_iff _ lock_iff.symm

instance : Decidable B.IsEmpty := by unfold IsEmpty; infer_instance

theorem place_W (p : ℕ × ℕ) : (B.place p).W = B.W := rfl
theorem place_H (p : ℕ × ℕ) : (B.place p).H = B.H := rfl

end Board

/-- **The verifier**: every position is a legal lock in turn, and the board ends empty. -/
def checkPlay : Board → List (ℕ × ℕ) → Bool
  | B, [] => decide B.IsEmpty
  | B, p :: ps => decide (B.Lock p) && checkPlay (B.place p) ps

/-- **O-clearing has short, checkable certificates**: the board can be emptied by exactly `N`
pieces iff some list of `N` positions inside the grid passes `checkPlay`. -/
theorem clearable_iff_check (B : Board) (N : ℕ) :
    Clearable B N ↔ ∃ ps : List (ℕ × ℕ), ps.length = N ∧
      (∀ p ∈ ps, p.1 < B.W ∧ p.2 < B.H) ∧ checkPlay B ps = true := by
  constructor
  · rintro ⟨B', h, hE⟩
    induction h with
    | nil B => exact ⟨[], rfl, by simp, by simpa [checkPlay] using hE⟩
    | cons p hlock _ ih =>
      obtain ⟨ps, hl, hb, hc⟩ := ih hE
      refine ⟨p :: ps, by simp [hl], ?_, by simp [checkPlay, hlock, hc]⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨by have := hlock.1.free.1; omega, by have := hlock.2.2; omega⟩
      · exact hb q hq
  · rintro ⟨ps, hl, -, hc⟩
    induction ps generalizing B N with
    | nil =>
      subst hl
      exact ⟨B, .nil B, by simpa [checkPlay] using hc⟩
    | cons p ps ih =>
      subst hl
      simp only [checkPlay, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨B', h, hE⟩ := ih (B.place p) ps.length rfl hc.2
      exact ⟨B', .cons p hc.1 h, hE⟩

namespace MCNF

variable (φ : MCNF)

/-- Size of the formula: number of variables, of clauses, and of literal occurrences (unary). -/
def size : ℕ := φ.n + φ.clauses.length + (φ.clauses.map fun C => C.vars.length).sum

/-- **Linear bounds on each dimension and an area bound on the piece count.** -/
theorem size_bounds :
    φ.board.W = 8 * φ.clauses.length + 3 ∧ φ.board.H = 8 * φ.n + 5 ∧
    φ.board.rows.length = φ.board.H ∧ (∀ s ∈ φ.board.rows, s ⊆ Finset.range φ.board.W) ∧
    φ.count ≤ φ.board.W * φ.board.H ∧
    φ.board.W ≤ 8 * φ.size + 3 ∧ φ.board.H ≤ 8 * φ.size + 5 := by
  have hsz1 : φ.clauses.length ≤ φ.size := by unfold size; omega
  have hsz2 : φ.n ≤ φ.size := by unfold size; omega
  refine ⟨rfl, rfl, by simp [board], ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [board, List.mem_map, List.mem_range] at hs
    obtain ⟨r, -, rfl⟩ := hs
    exact Finset.sdiff_subset
  · have hcard : ∀ r, (φ.openRow r).card ≤ φ.width := by
      intro r
      have hsub : φ.openRow r ⊆ Finset.range φ.width := by
        intro c hc
        rw [Finset.mem_range]
        have := φ.openRow_lt hc
        show c < 8 * φ.m + 3
        omega
      simpa using Finset.card_le_card hsub
    have hsum : ((List.range φ.height).map fun r => (φ.openRow r).card).sum ≤ φ.height * φ.width := by
      have := List.sum_le_length_nsmul ((List.range φ.height).map fun r => (φ.openRow r).card) φ.width
        (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨r, -, rfl⟩ := hx; exact hcard r)
      simpa [mul_comm] using this
    show φ.count ≤ φ.width * φ.height
    unfold count
    exact (Nat.div_le_self _ _).trans (by rw [mul_comm]; exact hsum)
  · show φ.width ≤ 8 * φ.size + 3; unfold width m; omega
  · show φ.height ≤ 8 * φ.size + 5; unfold height; omega

end MCNF

end OClearing
