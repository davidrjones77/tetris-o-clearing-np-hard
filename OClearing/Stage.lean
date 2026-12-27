import OClearing.BlockSteps

/-!
# Stage tables for the schedule

Inside block `v` each compartment `k` has a stage `σ k`; the filled slots of local row `j` at
offset `o` are given by a fixed table, one for a true variable and one for a false one.
-/

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

/-- The stage table. True blocks: 1 X₁₂, 2 B₁₂, 3 B₆₇, 4 A₀₁, 5 A₂₃, 6 X₄₅, 7 A₄₅, 8 A₆₇.
False blocks: 1 X₄₅, 2 A₀₁, 3 A₂₃, 4 A₄₅, 5 X₁₂, 6 B₁₂, 7 B₆₇, 8 A₆₇. -/
def fill : Bool → ℕ → ℕ → ℕ → Bool
  | true, o, j, σ => decide (
      (o = 0 ∧ ((j ≤ 1 ∧ 4 ≤ σ) ∨ (j ≤ 3 ∧ 5 ≤ σ) ∨ (j ≤ 5 ∧ 7 ≤ σ) ∨ 8 ≤ σ)) ∨
      (o = 2 ∧ (((j = 1 ∨ j = 2) ∧ 2 ≤ σ) ∨ ((j = 6 ∨ j = 7) ∧ 3 ≤ σ) ∨ ((j = 4 ∨ j = 5) ∧ 6 ≤ σ))) ∨
      (o = 4 ∧ (j = 1 ∨ j = 2) ∧ 1 ≤ σ))
  | false, o, j, σ => decide (
      (o = 0 ∧ ((j ≤ 1 ∧ 2 ≤ σ) ∨ (j ≤ 3 ∧ 3 ≤ σ) ∨ (j ≤ 5 ∧ 4 ≤ σ) ∨ 8 ≤ σ)) ∨
      (o = 2 ∧ (((j = 4 ∨ j = 5) ∧ 1 ≤ σ) ∨ ((j = 1 ∨ j = 2) ∧ 6 ≤ σ) ∨ ((j = 6 ∨ j = 7) ∧ 7 ≤ σ))) ∨
      (o = 4 ∧ (j = 1 ∨ j = 2) ∧ 5 ≤ σ))

/-- Local filling of a block from compartment stages. -/
def G (bv : Bool) (σ : ℕ → ℕ) (j x : ℕ) : Bool := decide (j < 8) && fill bv (x % 8) j (σ (x / 8))

/-- The schedule state. -/
def S (v : ℕ) (bv : Bool) (T : ℕ → Bool) (σ : ℕ → ℕ) : ℕ → Finset ℕ :=
  φ.ext (stF v T (G bv σ))

def upd (σ : ℕ → ℕ) (k p : ℕ) : ℕ → ℕ := Function.update σ k p

theorem fill_zero (bv : Bool) (o j : ℕ) : fill bv o j 0 = false := by
  cases bv <;> simp [fill]

/-- A lock in local rows `ja, ja+1` at offset `o` of compartment `k` moves `k` from stage `p`
to stage `p'`, provided the tables differ exactly there. -/
theorem mark_G {v : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {k o ja p p' : ℕ} (ho : o < 8)
    (hja : ja + 1 < 8) (hσ : σ k = p)
    (htab : ∀ o' < 8, ∀ j < 8, fill bv o' j p' = (fill bv o' j p || decide (o' = o ∧ (j = ja ∨ j = ja + 1)))) :
    mark (stF v T (G bv σ)) (3 + 8 * v + ja) (3 + 8 * v + (ja + 1)) (8 * k + o) =
      stF v T (G bv (upd σ k p')) := by
  rw [mark_stF_blk (by omega) hja]
  congr 1
  funext j x
  unfold gmark G upd
  by_cases hx : x / 8 = k
  · rw [hx, Function.update_self, hσ]
    by_cases hj : j < 8
    · rw [htab (x % 8) (Nat.mod_lt _ (by norm_num)) j hj]
      simp only [hj, decide_true, Bool.true_and]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
    · have : ¬ ((j = ja ∨ j = ja + 1) ∧ x = 8 * k + o) := by omega
      simp [hj, this]
  · rw [Function.update_of_ne hx]
    have : ¬ ((j = ja ∨ j = ja + 1) ∧ x = 8 * k + o) := by omega
    simp [this]

end OClearing.MCNF

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

theorem G_at {bv : Bool} {σ : ℕ → ℕ} {j k o : ℕ} (hj : j < 8) (ho : o < 8) :
    G bv σ j (8 * k + o) = fill bv o j (σ k) := by
  unfold G
  rw [show (8 * k + o) % 8 = o by omega, show (8 * k + o) / 8 = k by omega]; simp [hj]

theorem f_blk {v : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {j k o : ℕ} (hj : j < 8) (ho : o < 8) :
    stF v T (G bv σ) (3 + 8 * v + j) (8 * k + o) = fill bv o j (σ k) := by
  rw [stF_cur hj, G_at hj ho]

theorem f_tgt {v : ℕ} {T : ℕ → Bool} {g : ℕ → ℕ → Bool} {r k o : ℕ} (hr : r = 1 ∨ r = 2) (ho : o < 8) :
    stF v T g r (8 * k + o) = T k := by
  rw [stF_target hr, show (8 * k + o) / 8 = k by omega]

theorem sub_mod_even {c : ℕ} (hc : Even c) : c - c % 2 = c := by obtain ⟨j, rfl⟩ := hc; omega

/-- The core of a lock in block rows `ja, ja+1` at column `8k+o`, reached by dropping down `A`
and sliding right. -/
theorem lockB_core {v : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {k o ja p p' : ℕ}
    (hk : k < φ.clauses.length) (ho : o ≤ 4) (hoe : Even o) (hja : ja + 1 < 8)
    (hb : 3 + 8 * v + (ja + 1) < φ.height) (hσ : σ k = p)
    (htab : ∀ o' < 8, ∀ j < 8, fill bv o' j p' = (fill bv o' j p || decide (o' = o ∧ (j = ja ∨ j = ja + 1))))
    (hA : ∀ j, ja ≤ j → j < 8 → fill bv 0 j p = false)
    (hcells : ∀ i ≤ o, Even i → 8 * k + i ∈ φ.openRow (3 + 8 * v + ja) ∧
      8 * k + i ∈ φ.openRow (3 + 8 * v + (ja + 1)) ∧ fill bv i ja p = false ∧ fill bv i (ja + 1) p = false)
    (hsupp : ∀ d < 3 + 8 * v + ja, alive φ.width φ.ini (φ.S v bv T σ) d = true →
      (∀ c, d < c → c < 3 + 8 * v + ja → alive φ.width φ.ini (φ.S v bv T σ) c = false) →
      8 * k + o ∈ content φ.ini (φ.S v bv T σ) d) :
    φ.St (φ.S v bv T σ) 1 (φ.S v bv T (upd σ k p')) := by
  have hW := φ.width_gt hk (e := o) (by omega)
  have hW0 := φ.width_gt hk (e := 0) (by omega)
  have hev0 : Even (8 * k) := even8 k 0 ⟨0, rfl⟩
  have hfill : ∀ i ≤ o, Even i → ∀ jj, jj = ja ∨ jj = ja + 1 →
      8 * k + i ∈ φ.openRow (3 + 8 * v + jj) ∧ stF v T (G bv σ) (3 + 8 * v + jj) (8 * k + i) = false := by
    intro i hi hie jj hjj
    rcases hjj with rfl | rfl
    · exact ⟨(hcells i hi hie).1, by rw [f_blk (by omega) (by omega), hσ]; exact (hcells i hi hie).2.2.1⟩
    · exact ⟨(hcells i hi hie).2.1, by rw [f_blk hja (by omega), hσ]; exact (hcells i hi hie).2.2.2⟩
  have hal : ∀ jj, jj = ja ∨ jj = ja + 1 →
      alive φ.width φ.ini (φ.ext (stF v T (G bv σ))) (3 + 8 * v + jj) = true := fun jj hjj =>
    alive_of_open hev0 (by simpa using hW0) (by simpa using (hfill 0 (by omega) ⟨0, rfl⟩ jj hjj).1)
      (by simpa using (hfill 0 (by omega) ⟨0, rfl⟩ jj hjj).2)
  have hadj : Adj φ.width φ.height φ.ini (φ.ext (stF v T (G bv σ))) (3 + 8 * v + ja) (3 + 8 * v + (ja + 1)) :=
    ⟨by omega, hb, hal ja (Or.inl rfl), hal (ja + 1) (Or.inr rfl), fun c h1 h2 => by omega⟩
  have h := ext_route (φ := φ) (f := stF v T (G bv σ)) (x0 := 8 * k) (e := o)
    (a := 3 + 8 * v + ja) (b := 3 + 8 * v + (ja + 1)) (s := 3 + 8 * v + ja) (t := 3 + 8 * v + (ja + 1))
    hev0 hoe hW
    (fun r h1 h2 _ => by
      refine ⟨by simpa using φ.colA_open hk (r := r) (by omega), ?_⟩
      by_cases hr : r < 3 + 8 * v + 8
      · obtain ⟨j, rfl⟩ : ∃ j, r = 3 + 8 * v + j := ⟨r - 3 - 8 * v, by omega⟩
        have := f_blk (v := v) (bv := bv) (T := T) (σ := σ) (j := j) (k := k) (o := 0) (by omega) (by omega)
        rw [add_zero] at this; rw [this, hσ]; exact hA j (by omega) (by omega)
      · exact stF_later (by omega))
    hadj
    (fun i hi hie => ⟨hfill i hi hie ja (Or.inl rfl), hfill i hi hie (ja + 1) (Or.inr rfl)⟩)
    (fun r h1 h2 _ => by
      have : r = 3 + 8 * v + ja := by omega
      subst this; exact hfill o le_rfl hoe ja (Or.inl rfl))
    le_rfl hadj (hfill o le_rfl hoe (ja + 1) (Or.inr rfl)) alive_anchor hsupp
  unfold S
  rw [← mark_G (by omega) hja hσ htab]
  exact h

/-- Strong support: every surviving row below holds the column. -/
theorem supp_strong {v : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {k o a : ℕ}
    (hk : k < φ.clauses.length) (ho : o ≤ 4) (hoe : Even o) (ha : a ≤ 3 + 8 * v + 8)
    (htgt : ∀ r, (r = 1 ∨ r = 2) → 8 * k + o ∉ φ.openRow r ∨ T k = true)
    (hblk : ∀ j, 3 + 8 * v + j < a → 8 * k + o ∉ φ.openRow (3 + 8 * v + j) ∨ fill bv o j (σ k) = true) :
    ∀ d < a, alive φ.width φ.ini (φ.S v bv T σ) d = true →
      (∀ c, d < c → c < a → alive φ.width φ.ini (φ.S v bv T σ) c = false) →
      8 * k + o ∈ content φ.ini (φ.S v bv T σ) d := by
  intro d hd _ _
  have hW := φ.width_gt hk (e := o) (by omega)
  unfold S
  rw [mem_content_iff (by omega), sub_mod_even (even8 k o hoe)]
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · interval_cases d
    · left; exact open_anchor hk (by omega)
    · rcases htgt 1 (Or.inl rfl) with h | h
      · left; exact h
      · right; rw [f_tgt (Or.inl rfl) (by omega)]; exact h
    · rcases htgt 2 (Or.inr rfl) with h | h
      · left; exact h
      · right; rw [f_tgt (Or.inr rfl) (by omega)]; exact h
  · rcases Nat.lt_or_ge d (3 + 8 * v) with h4 | h4
    · right; exact stF_done h3 h4
    · obtain ⟨j, rfl⟩ : ∃ j, d = 3 + 8 * v + j := ⟨d - 3 - 8 * v, by omega⟩
      rcases hblk j hd with h | h
      · left; exact h
      · right; rw [f_blk (by omega) (by omega)]; exact h

/-- Support from the row directly below, when it survives. -/
theorem supp_prev {f : ℕ → ℕ → Bool} {a y : ℕ} (hy : y < φ.width) (hal : alive φ.width φ.ini (φ.ext f) (a - 1) = true)
    (ha : 0 < a) (hc : y ∉ φ.openRow (a - 1) ∨ f (a - 1) (y - y % 2) = true) :
    ∀ d < a, alive φ.width φ.ini (φ.ext f) d = true →
      (∀ c, d < c → c < a → alive φ.width φ.ini (φ.ext f) c = false) →
      y ∈ content φ.ini (φ.ext f) d := by
  intro d hd _ hmax
  have : d = a - 1 := by
    by_contra hne
    have := hmax (a - 1) (by omega) (by omega)
    rw [hal] at this; exact absurd this (by decide)
  subst this
  exact (mem_content_iff hy).mpr hc

end OClearing.MCNF
