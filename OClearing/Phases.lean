import OClearing.FalseLocks

/-!
# Per-compartment phases of a block
-/

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

theorem upd_upd (σ : ℕ → ℕ) (k p q : ℕ) : upd (upd σ k p) k q = upd σ k q := Function.update_idem _ _ _
theorem upd_self (σ : ℕ → ℕ) (k p : ℕ) : upd σ k p k = p := Function.update_self _ _ _

theorem St.chain {e0 e1 e2 : ℕ → Finset ℕ} {c1 c2 : ℕ} (h1 : φ.St e0 c1 e1) (h2 : φ.St e1 c2 e2) :
    φ.St e0 (c1 + c2) e2 := Steps.trans h1 h2

theorem St.skip {e e' : ℕ → Finset ℕ} (h : e = e') : φ.St e 0 e' := h ▸ Steps.refl e

/-- Phase T1 (true block): `X` and `B` of a negative occurrence, stage `0 → 3`. -/
theorem phaseT1 {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hσk : σ k = 0) : ∃ c, φ.St (φ.S v true T σ) c (φ.S v true T (upd σ k 3)) := by
  cases hp : (φ.clauses[k]).pos <;> cases hi : decide (v ∈ (φ.clauses[k]).vars)
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩
  · have s1 := lockP_prev (T := T) (bv := true) (o := 4) (ja := 1) (p := 0) (p' := 1) hv hk hp hi
      (by decide) le_rfl (by norm_num) hσk (by decide) (by decide) (by decide) (by decide)
    have s2 := lockP (T := T) (σ := upd σ k 1) (bv := true) (o := 2) (ja := 1) (p := 1) (p' := 2) hv hk hp hi
      (by decide) (by norm_num) (upd_self _ _ _) (by decide) (by decide) (by decide) (Or.inl (by decide))
      (by decide)
    have s3 := lockP (T := T) (σ := upd σ k 2) (bv := true) (o := 2) (ja := 6) (p := 2) (p' := 3) hv hk hp hi
      (by decide) (by norm_num) (upd_self _ _ _) (by decide) (by decide) (by decide) (Or.inl (by decide))
      (by decide)
    rw [upd_upd] at s2 s3
    exact ⟨_, (s1.chain s2).chain s3⟩
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩

/-- Two `A` locks in local rows `(ja, ja+1)` then `(ja+2, ja+3)`. -/
theorem phaseAA {v k ja p : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {pos inv : Bool}
    (hv : v < φ.n) (hk : k < φ.clauses.length) (hpos : (φ.clauses[k]).pos = pos)
    (hinv : decide (v ∈ (φ.clauses[k]).vars) = inv) (hja : ja + 3 < 8) (hσk : σ k = p)
    (htab1 : ∀ o' < 8, ∀ j < 8, fill bv o' j (p + 1) = (fill bv o' j p || decide (o' = 0 ∧ (j = ja ∨ j = ja + 1))))
    (htab2 : ∀ o' < 8, ∀ j < 8, fill bv o' j (p + 2) =
      (fill bv o' j (p + 1) || decide (o' = 0 ∧ (j = ja + 2 ∨ j = ja + 2 + 1))))
    (hA1 : ∀ j, ja ≤ j → j < 8 → fill bv 0 j p = false)
    (hA2 : ∀ j, ja + 2 ≤ j → j < 8 → fill bv 0 j (p + 1) = false)
    (hc1 : openP pos inv ja 0 = true ∧ openP pos inv (ja + 1) 0 = true)
    (hc2 : openP pos inv (ja + 2) 0 = true ∧ openP pos inv (ja + 2 + 1) 0 = true)
    (hb1 : ∀ j < ja, openP pos inv j 0 = false ∨ fill bv 0 j p = true)
    (hb2 : ∀ j < ja + 2, openP pos inv j 0 = false ∨ fill bv 0 j (p + 1) = true) :
    ∃ c, φ.St (φ.S v bv T σ) c (φ.S v bv T (upd σ k (p + 2))) := by
  have s1 := lockP (T := T) (bv := bv) (o := 0) (ja := ja) (p := p) (p' := p + 1) hv hk hpos hinv
    (Or.inl rfl) (by omega) hσk htab1 hA1
    (fun i hi _ => by
      obtain rfl : i = 0 := by omega
      exact ⟨hc1.1, hc1.2, hA1 ja le_rfl (by omega), hA1 (ja + 1) (by omega) (by omega)⟩)
    (Or.inl (by simp [tgtP])) hb1
  have s2 := lockP (T := T) (σ := upd σ k (p + 1)) (bv := bv) (o := 0) (ja := ja + 2) (p := p + 1)
    (p' := p + 2) hv hk hpos hinv (Or.inl rfl) (by omega) (upd_self _ _ _) htab2 hA2
    (fun i hi _ => by
      obtain rfl : i = 0 := by omega
      exact ⟨hc2.1, hc2.2, hA2 (ja + 2) le_rfl (by omega), hA2 (ja + 2 + 1) (by omega) (by omega)⟩)
    (Or.inl (by simp [tgtP])) hb2
  rw [upd_upd] at s2
  exact ⟨_, s1.chain s2⟩

/-- Phase T2: `A` in local rows 0–3, stage `3 → 5`. -/
theorem phaseT2 {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hσk : σ k = 3) : ∃ c, φ.St (φ.S v true T σ) c (φ.S v true T (upd σ k 5)) := by
  cases hp : (φ.clauses[k]).pos <;> cases hi : decide (v ∈ (φ.clauses[k]).vars) <;>
  exact phaseAA (ja := 0) (p := 3) hv hk hp hi (by norm_num) hσk (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Phase T4: `A` in local rows 4–7, stage `6 → 8`. -/
theorem phaseT4 {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hσk : σ k = 6) : ∃ c, φ.St (φ.S v true T σ) c (φ.S v true T (upd σ k 8)) := by
  cases hp : (φ.clauses[k]).pos <;> cases hi : decide (v ∈ (φ.clauses[k]).vars) <;>
  exact phaseAA (ja := 4) (p := 6) hv hk hp hi (by norm_num) hσk (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Record target `k` as hit when `b`. -/
def Tup (T : ℕ → Bool) (k : ℕ) (b : Bool) : ℕ → Bool := fun k' => T k' || (decide (k' = k) && b)

theorem Tup_false (T : ℕ → Bool) (k : ℕ) : Tup T k false = T := by funext k'; simp [Tup]
theorem Tup_true_of (T : ℕ → Bool) (k : ℕ) (h : T k = true) : Tup T k true = T := by
  funext k'; by_cases hk : k' = k <;> simp [Tup, hk, h]
theorem Tup_true (T : ℕ → Bool) (k : ℕ) : Tup T k true = fun k' => T k' || decide (k' = k) := by
  funext k'; simp [Tup]

theorem range_upd {σ : ℕ → ℕ} {lo hi k p : ℕ} (h : ∀ k', lo ≤ σ k' ∧ σ k' ≤ hi) (hp : lo ≤ p ∧ p ≤ hi) :
    ∀ k', lo ≤ upd σ k p k' ∧ upd σ k p k' ≤ hi := by
  intro k'; unfold upd; by_cases hk : k' = k
  · subst hk; rw [Function.update_self]; exact hp
  · rw [Function.update_of_ne hk]; exact h k'

/-- Phase T3 (true block): hit the target of a positive occurrence (if not yet hit), then `X`
in local rows 4, 5; stage `5 → 6`. -/
theorem phaseT3 {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hσk : σ k = 5) (hσ : ∀ k', 5 ≤ σ k' ∧ σ k' ≤ 8) :
    ∃ c, φ.St (φ.S v true T σ) c (φ.S v true
      (Tup T k ((φ.clauses[k]).pos && decide (v ∈ (φ.clauses[k]).vars))) (upd σ k 6)) := by
  cases hp : (φ.clauses[k]).pos <;> cases hi : decide (v ∈ (φ.clauses[k]).vars) <;>
    simp only [Bool.and_false, Bool.and_true, Tup_false]
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩
  · have hvar : v ∈ (φ.clauses[k]).vars := of_decide_eq_true hi
    by_cases hT : T k = true
    · rw [Tup_true_of T k hT]
      exact ⟨_, lockP (T := T) (bv := true) (o := 2) (ja := 4) (p := 5) (p' := 6) hv hk hp hi
        (by decide) (by norm_num) hσk (by decide) (by decide) (by decide) (Or.inr hT) (by decide)⟩
    · have s1 := hit_true (T := T) hv hk hp hvar (by simpa using hT) hσk hσ
      have s2 := lockP (T := fun k' => T k' || decide (k' = k)) (σ := σ) (bv := true) (o := 2) (ja := 4)
        (p := 5) (p' := 6) hv hk hp hi (by decide) (by norm_num) hσk (by decide) (by decide) (by decide)
        (Or.inr (by simp)) (by decide)
      rw [Tup_true]
      exact ⟨_, s1.chain s2⟩

/-- Phase F1 (false block): `X` of a positive occurrence in local rows 4, 5; stage `0 → 1`. -/
theorem phaseF1 {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hσk : σ k = 0) : ∃ c, φ.St (φ.S v false T σ) c (φ.S v false T (upd σ k 1)) := by
  cases hp : (φ.clauses[k]).pos <;> cases hi : decide (v ∈ (φ.clauses[k]).vars)
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩
  · exact ⟨_, lockP_prev (T := T) (bv := false) (o := 2) (ja := 4) (p := 0) (p' := 1) hv hk hp hi
      (by decide) (by norm_num) (by norm_num) hσk (by decide) (by decide) (by decide) (by decide)⟩

/-- Phase F2: `A` in local rows 0–5, stage `1 → 4`. -/
theorem phaseF2 {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hσk : σ k = 1) : ∃ c, φ.St (φ.S v false T σ) c (φ.S v false T (upd σ k 4)) := by
  cases hp : (φ.clauses[k]).pos <;> cases hi : decide (v ∈ (φ.clauses[k]).vars) <;>
  · obtain ⟨c1, s1⟩ := phaseAA (T := T) (bv := false) (ja := 0) (p := 1) hv hk hp hi (by norm_num) hσk
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s2 := lockP (T := T) (σ := upd σ k 3) (bv := false) (o := 0) (ja := 4) (p := 3) (p' := 4) hv hk hp hi
      (by decide) (by norm_num) (upd_self _ _ _) (by decide) (by decide) (by decide) (Or.inl (by decide))
      (by decide)
    rw [upd_upd] at s2
    exact ⟨_, s1.chain s2⟩

/-- Phase F3 (false block): hit the target of a negative occurrence (if not yet hit), then `X`,
`B` in local rows 1, 2 and `B` in rows 6, 7; stage `4 → 7`. -/
theorem phaseF3 {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hσk : σ k = 4) (hσ : ∀ k', 4 ≤ σ k' ∧ σ k' ≤ 8) :
    ∃ c, φ.St (φ.S v false T σ) c (φ.S v false
      (Tup T k (!(φ.clauses[k]).pos && decide (v ∈ (φ.clauses[k]).vars))) (upd σ k 7)) := by
  cases hp : (φ.clauses[k]).pos <;> cases hi : decide (v ∈ (φ.clauses[k]).vars) <;>
    simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, Tup_false]
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩
  · have hvar : v ∈ (φ.clauses[k]).vars := of_decide_eq_true hi
    have rest : ∀ T' : ℕ → Bool, T' k = true →
        ∃ c, φ.St (φ.S v false T' σ) c (φ.S v false T' (upd σ k 7)) := by
      intro T' hT'
      have s1 := lockX12F (T := T') hv hk hp hvar hT' hσk hσ
      have s2 := lockB12F (T := T') (σ := upd σ k 5) hv hk hp hvar (upd_self _ _ _)
        (range_upd hσ (by norm_num))
      have s3 := lockP (T := T') (σ := upd (upd σ k 5) k 6) (bv := false) (o := 2) (ja := 6) (p := 6)
        (p' := 7) hv hk hp hi (by decide) (by norm_num) (upd_self _ _ _) (by decide) (by decide)
        (by decide) (Or.inl (by decide)) (by decide)
      rw [upd_upd] at s2 s3; rw [upd_upd] at s3
      exact ⟨_, (s1.chain s2).chain s3⟩
    by_cases hT : T k = true
    · rw [Tup_true_of T k hT]; exact rest T hT
    · have s0 := hit_false (T := T) hv hk hp hvar (by simpa using hT) hσk hσ
      obtain ⟨c, s⟩ := rest (fun k' => T k' || decide (k' = k)) (by simp)
      rw [Tup_true]
      exact ⟨_, s0.chain s⟩
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩
  · exact ⟨0, St.skip (skipP hv hk hp hi hσk (by decide))⟩

/-- Phase F4: `A` in local rows 6, 7, stage `7 → 8`. -/
theorem phaseF4 {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hσk : σ k = 7) : ∃ c, φ.St (φ.S v false T σ) c (φ.S v false T (upd σ k 8)) := by
  cases hp : (φ.clauses[k]).pos <;> cases hi : decide (v ∈ (φ.clauses[k]).vars) <;>
  exact ⟨_, lockP (T := T) (bv := false) (o := 0) (ja := 6) (p := 7) (p' := 8) hv hk hp hi
      (by decide) (by norm_num) hσk (by decide) (by decide) (by decide) (Or.inl (by decide)) (by decide)⟩

end OClearing.MCNF
