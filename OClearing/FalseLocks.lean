import OClearing.Locks

/-!
# The two routed locks of a false block (`X` and `B` in local rows 1, 2)
-/

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

/-- `X` of a negative occurrence in a false block: down `A` to row 6, onto `B`, down to row 1,
onto `X`, lock. -/
theorem lockX12F {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hneg : (φ.clauses[k]).pos = false) (hvar : v ∈ (φ.clauses[k]).vars) (hT : T k = true)
    (hσk : σ k = 4) (hσ : ∀ k', 4 ≤ σ k' ∧ σ k' ≤ 8) :
    φ.St (φ.S v false T σ) 1 (φ.S v false T (upd σ k 5)) := by
  have hH : φ.height = 8 * φ.n + 5 := rfl
  have hW := φ.width_gt hk (e := 4) (by norm_num)
  have hev0 : Even (8 * k) := even8 k 0 ⟨0, rfl⟩
  have hnp : ¬ (φ.clauses[k]).pos = true := by simp [hneg]
  have o0 : ∀ r, 3 ≤ r → 8 * k ∈ φ.openRow r := fun r hr => by simpa using φ.colA_open hk hr
  have o2 : ∀ j, j < 8 → (j = 1 ∨ j = 2 ∨ j = 6 ∨ j = 7) → 8 * k + 2 ∈ φ.openRow (3 + 8 * v + j) :=
    fun j hj h => (open2_blk hk hv hj).mpr ⟨hvar, by rw [ite_eq_right hnp]; exact h⟩
  have o4 : ∀ j, j < 8 → (j = 1 ∨ j = 2) → 8 * k + 2 + 2 ∈ φ.openRow (3 + 8 * v + j) :=
    fun j hj h => (open4_blk hk hv hj).mpr ⟨hneg, hvar, h⟩
  have f0 : ∀ j, j < 8 → stF v T (G false σ) (3 + 8 * v + j) (8 * k) = fill false 0 j 4 := fun j hj => by
    have := f_blk (v := v) (bv := false) (T := T) (σ := σ) (k := k) (o := 0) hj (by norm_num)
    rw [add_zero] at this; rw [this, hσk]
  have f2 : ∀ j, j < 8 → stF v T (G false σ) (3 + 8 * v + j) (8 * k + 2) = fill false 2 j 4 :=
    fun j hj => by rw [f_blk hj (by norm_num), hσk]
  have f4 : ∀ j, j < 8 → stF v T (G false σ) (3 + 8 * v + j) (8 * k + 2 + 2) = fill false 4 j 4 :=
    fun j hj => by rw [show 8 * k + 2 + 2 = 8 * k + 4 by ring, f_blk hj (by norm_num), hσk]
  have hal0 : ∀ j, j = 6 ∨ j = 7 → alive φ.width φ.ini (φ.ext (stF v T (G false σ))) (3 + 8 * v + j) = true :=
    fun j hj => alive_blk_at (o := 0) hk (by omega) (by norm_num) ⟨0, rfl⟩ (by simpa using o0 _ (by omega))
      (by rw [hσk]; rcases hj with rfl | rfl <;> decide)
  have hal2 : ∀ j, j = 1 ∨ j = 2 → alive φ.width φ.ini (φ.ext (stF v T (G false σ))) (3 + 8 * v + j) = true :=
    fun j hj => alive_blk_at (o := 2) hk (by omega) (by norm_num) ⟨1, rfl⟩ (o2 j (by omega) (by omega))
      (by rw [hσk]; rcases hj with rfl | rfl <;> decide)
  have hdead : ∀ j, j < 8 → (j = 0 ∨ j = 3 ∨ j = 4 ∨ j = 5) →
      alive φ.width φ.ini (φ.ext (stF v T (G false σ))) (3 + 8 * v + j) = false := fun j hj h => by
    have := dead_blk_range (φ := φ) (bv := false) (T := T) (σ := σ) (j := j) (lo := 4) hv hj hσ (by
      rcases h with rfl | rfl | rfl | rfl <;> decide)
    unfold S at this; exact this
  have h := ext_route2 (φ := φ) (f := stF v T (G false σ)) (x0 := 8 * k) (e1 := 2) (e2 := 2)
    (a := 3 + 8 * v + 1) (b := 3 + 8 * v + 2) (s1 := 3 + 8 * v + 6) (t1 := 3 + 8 * v + 7)
    (s2 := 3 + 8 * v + 1) (t2 := 3 + 8 * v + 2) hev0 ⟨1, rfl⟩ ⟨1, rfl⟩ hW
    (fun r h1 h2 _ => by
      refine ⟨o0 r (by omega), ?_⟩
      by_cases hr : r < 3 + 8 * v + 8
      · obtain ⟨j, rfl⟩ : ∃ j, r = 3 + 8 * v + j := ⟨r - 3 - 8 * v, by omega⟩
        rw [f0 j (by omega)]
        have : j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl <;> decide
      · exact stF_later (by omega))
    ⟨by omega, by omega, hal0 6 (Or.inl rfl), hal0 7 (Or.inr rfl), fun c h1 h2 => by omega⟩
    (fun i hi hie => by
      have : i = 0 ∨ i = 2 := by obtain ⟨q, hq⟩ := hie; omega
      rcases this with rfl | rfl
      · simp only [add_zero]
        exact ⟨⟨o0 _ (by omega), by rw [f0 6 (by norm_num)]; decide⟩,
          ⟨o0 _ (by omega), by rw [f0 7 (by norm_num)]; decide⟩⟩
      · exact ⟨⟨o2 6 (by norm_num) (by omega), by rw [f2 6 (by norm_num)]; decide⟩,
          ⟨o2 7 (by norm_num) (by omega), by rw [f2 7 (by norm_num)]; decide⟩⟩)
    (fun r h1 h2 hal' => by
      obtain ⟨j, rfl⟩ : ∃ j, r = 3 + 8 * v + j := ⟨r - 3 - 8 * v, by omega⟩
      by_cases hj : j = 1 ∨ j = 2 ∨ j = 6
      · refine ⟨o2 j (by omega) (by omega), by rw [f2 j (by omega)]; rcases hj with rfl | rfl | rfl <;> decide⟩
      · rw [hdead j (by omega) (by omega)] at hal'; exact absurd hal' (by decide))
    (by omega) ⟨by omega, by omega, hal2 1 (Or.inl rfl), hal2 2 (Or.inr rfl), fun c h1 h2 => by omega⟩
    (fun i hi hie => by
      have : i = 0 ∨ i = 2 := by obtain ⟨q, hq⟩ := hie; omega
      rcases this with rfl | rfl
      · simp only [add_zero]
        exact ⟨⟨o2 1 (by norm_num) (by omega), by rw [f2 1 (by norm_num)]; decide⟩,
          ⟨o2 2 (by norm_num) (by omega), by rw [f2 2 (by norm_num)]; decide⟩⟩
      · exact ⟨⟨o4 1 (by norm_num) (by omega), by rw [f4 1 (by norm_num)]; decide⟩,
          ⟨o4 2 (by norm_num) (by omega), by rw [f4 2 (by norm_num)]; decide⟩⟩)
    (fun r h1 h2 _ => by
      have : r = 3 + 8 * v + 1 := by omega
      subst this; exact ⟨o4 1 (by norm_num) (Or.inl rfl), by rw [f4 1 (by norm_num)]; decide⟩)
    le_rfl ⟨by omega, by omega, hal2 1 (Or.inl rfl), hal2 2 (Or.inr rfl), fun c h1 h2 => by omega⟩
    ⟨o4 2 (by norm_num) (Or.inr rfl), by rw [f4 2 (by norm_num)]; decide⟩
    alive_anchor (by
      rw [show 8 * k + 2 + 2 = 8 * k + 4 by ring]
      have := supp_strong (φ := φ) (v := v) (bv := false) (T := T) (σ := σ) (k := k) (o := 4)
        (a := 3 + 8 * v + 1) hk (by norm_num) ⟨2, rfl⟩ (by omega) (fun r hr => Or.inr hT)
        (fun j hj => by
          have : j = 0 := by omega
          subst this; left; rw [open4_blk hk hv (by norm_num)]; omega)
      unfold S at this; exact this)
  unfold S
  rw [show 8 * k + 2 + 2 = 8 * k + 4 by ring] at h
  rw [← mark_G (o := 4) (ja := 1) (by norm_num) (by norm_num) hσk (by decide)]
  exact h

/-- `B` of a negative occurrence in local rows 1, 2 of a false block: down `A` to row 6, onto
`B`, down to row 1, lock. -/
theorem lockB12F {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hneg : (φ.clauses[k]).pos = false) (hvar : v ∈ (φ.clauses[k]).vars)
    (hσk : σ k = 5) (hσ : ∀ k', 4 ≤ σ k' ∧ σ k' ≤ 8) :
    φ.St (φ.S v false T σ) 1 (φ.S v false T (upd σ k 6)) := by
  have hH : φ.height = 8 * φ.n + 5 := rfl
  have hW := φ.width_gt hk (e := 2) (by norm_num)
  have hev0 : Even (8 * k) := even8 k 0 ⟨0, rfl⟩
  have hnp : ¬ (φ.clauses[k]).pos = true := by simp [hneg]
  have o0 : ∀ r, 3 ≤ r → 8 * k ∈ φ.openRow r := fun r hr => by simpa using φ.colA_open hk hr
  have o2 : ∀ j, j < 8 → (j = 1 ∨ j = 2 ∨ j = 6 ∨ j = 7) → 8 * k + 2 ∈ φ.openRow (3 + 8 * v + j) :=
    fun j hj h => (open2_blk hk hv hj).mpr ⟨hvar, by rw [ite_eq_right hnp]; exact h⟩
  have f0 : ∀ j, j < 8 → stF v T (G false σ) (3 + 8 * v + j) (8 * k) = fill false 0 j 5 := fun j hj => by
    have := f_blk (v := v) (bv := false) (T := T) (σ := σ) (k := k) (o := 0) hj (by norm_num)
    rw [add_zero] at this; rw [this, hσk]
  have f2 : ∀ j, j < 8 → stF v T (G false σ) (3 + 8 * v + j) (8 * k + 2) = fill false 2 j 5 :=
    fun j hj => by rw [f_blk hj (by norm_num), hσk]
  have hal0 : ∀ j, j = 6 ∨ j = 7 → alive φ.width φ.ini (φ.ext (stF v T (G false σ))) (3 + 8 * v + j) = true :=
    fun j hj => alive_blk_at (o := 0) hk (by omega) (by norm_num) ⟨0, rfl⟩ (by simpa using o0 _ (by omega))
      (by rw [hσk]; rcases hj with rfl | rfl <;> decide)
  have hal2 : ∀ j, j = 1 ∨ j = 2 → alive φ.width φ.ini (φ.ext (stF v T (G false σ))) (3 + 8 * v + j) = true :=
    fun j hj => alive_blk_at (o := 2) hk (by omega) (by norm_num) ⟨1, rfl⟩ (o2 j (by omega) (by omega))
      (by rw [hσk]; rcases hj with rfl | rfl <;> decide)
  have hdead : ∀ j, j < 8 → (j = 3 ∨ j = 4 ∨ j = 5) →
      alive φ.width φ.ini (φ.ext (stF v T (G false σ))) (3 + 8 * v + j) = false := fun j hj h => by
    have := dead_blk_range (φ := φ) (bv := false) (T := T) (σ := σ) (j := j) (lo := 4) hv hj hσ (by
      rcases h with rfl | rfl | rfl <;> decide)
    unfold S at this; exact this
  have h := ext_route (φ := φ) (f := stF v T (G false σ)) (x0 := 8 * k) (e := 2)
    (a := 3 + 8 * v + 1) (b := 3 + 8 * v + 2) (s := 3 + 8 * v + 6) (t := 3 + 8 * v + 7)
    hev0 ⟨1, rfl⟩ hW
    (fun r h1 h2 _ => by
      refine ⟨o0 r (by omega), ?_⟩
      by_cases hr : r < 3 + 8 * v + 8
      · obtain ⟨j, rfl⟩ : ∃ j, r = 3 + 8 * v + j := ⟨r - 3 - 8 * v, by omega⟩
        rw [f0 j (by omega)]
        have : j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl <;> decide
      · exact stF_later (by omega))
    ⟨by omega, by omega, hal0 6 (Or.inl rfl), hal0 7 (Or.inr rfl), fun c h1 h2 => by omega⟩
    (fun i hi hie => by
      have : i = 0 ∨ i = 2 := by obtain ⟨q, hq⟩ := hie; omega
      rcases this with rfl | rfl
      · simp only [add_zero]
        exact ⟨⟨o0 _ (by omega), by rw [f0 6 (by norm_num)]; decide⟩,
          ⟨o0 _ (by omega), by rw [f0 7 (by norm_num)]; decide⟩⟩
      · exact ⟨⟨o2 6 (by norm_num) (by omega), by rw [f2 6 (by norm_num)]; decide⟩,
          ⟨o2 7 (by norm_num) (by omega), by rw [f2 7 (by norm_num)]; decide⟩⟩)
    (fun r h1 h2 hal' => by
      obtain ⟨j, rfl⟩ : ∃ j, r = 3 + 8 * v + j := ⟨r - 3 - 8 * v, by omega⟩
      by_cases hj : j = 1 ∨ j = 2 ∨ j = 6
      · refine ⟨o2 j (by omega) (by omega), by rw [f2 j (by omega)]; rcases hj with rfl | rfl | rfl <;> decide⟩
      · rw [hdead j (by omega) (by omega)] at hal'; exact absurd hal' (by decide))
    (by omega) ⟨by omega, by omega, hal2 1 (Or.inl rfl), hal2 2 (Or.inr rfl), fun c h1 h2 => by omega⟩
    ⟨o2 2 (by norm_num) (by omega), by rw [f2 2 (by norm_num)]; decide⟩
    alive_anchor (by
      have := supp_strong (φ := φ) (v := v) (bv := false) (T := T) (σ := σ) (k := k) (o := 2)
        (a := 3 + 8 * v + 1) hk (by norm_num) ⟨1, rfl⟩ (by omega)
        (fun r hr => Or.inl (by rw [open2_tgt hk hr]; simp [hneg]))
        (fun j hj => by
          have : j = 0 := by omega
          subst this; left; rw [open2_blk hk hv (by norm_num)]; simp)
      unfold S at this; exact this)
  unfold S
  rw [← mark_G (o := 2) (ja := 1) (by norm_num) (by norm_num) hσk (by decide)]
  exact h

end OClearing.MCNF
