import OClearing.Hit

/-!
# Decidable lock conditions inside a block
-/

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

/-- Which offsets are open in local row `j`, by sign and membership. -/
def openP (pos inv : Bool) (j o : ℕ) : Bool :=
  decide (o = 0) || (decide (o = 2) && inv &&
    (if pos then decide (j = 4 ∨ j = 5) else decide (j = 1 ∨ j = 2 ∨ j = 6 ∨ j = 7))) ||
  (decide (o = 4) && !pos && inv && decide (j = 1 ∨ j = 2))

/-- Which offsets are open in the target rows. -/
def tgtP (pos : Bool) (o : ℕ) : Bool := (decide (o = 2) && pos) || (decide (o = 4) && !pos)

theorem open_iff_P {v j k o : ℕ} (hv : v < φ.n) (hj : j < 8) (hk : k < φ.clauses.length)
    (ho : o = 0 ∨ o = 2 ∨ o = 4) :
    8 * k + o ∈ φ.openRow (3 + 8 * v + j) ↔
      openP (φ.clauses[k]).pos (decide (v ∈ (φ.clauses[k]).vars)) j o = true := by
  rcases ho with rfl | rfl | rfl
  · simp only [openP]; simpa using φ.colA_open hk (r := 3 + 8 * v + j) (by omega)
  · rw [open2_blk hk hv hj]
    cases hp : (φ.clauses[k]).pos <;> by_cases hi : v ∈ (φ.clauses[k]).vars <;> simp [openP, hi]
  · rw [open4_blk hk hv hj]
    cases hp : (φ.clauses[k]).pos <;> by_cases hi : v ∈ (φ.clauses[k]).vars <;> simp [openP, hi]

theorem tgt_iff_P {r k o : ℕ} (hr : r = 1 ∨ r = 2) (hk : k < φ.clauses.length)
    (ho : o = 0 ∨ o = 2 ∨ o = 4) :
    8 * k + o ∈ φ.openRow r ↔ tgtP (φ.clauses[k]).pos o = true := by
  rcases ho with rfl | rfl | rfl
  · simp only [tgtP]; simpa using openA_tgt hk (r := r) (by omega)
  · rw [open2_tgt hk hr]; cases (φ.clauses[k]).pos <;> simp [tgtP]
  · rw [open4_tgt hk hr]; cases (φ.clauses[k]).pos <;> simp [tgtP]

/-- **A lock inside a block, decidable form.** -/
theorem lockP {v : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {k o ja p p' : ℕ} {pos inv : Bool}
    (hv : v < φ.n) (hk : k < φ.clauses.length) (hpos : (φ.clauses[k]).pos = pos)
    (hinv : decide (v ∈ (φ.clauses[k]).vars) = inv) (ho : o = 0 ∨ o = 2 ∨ o = 4) (hja : ja + 1 < 8)
    (hσ : σ k = p)
    (htab : ∀ o' < 8, ∀ j < 8, fill bv o' j p' = (fill bv o' j p || decide (o' = o ∧ (j = ja ∨ j = ja + 1))))
    (hA : ∀ j, ja ≤ j → j < 8 → fill bv 0 j p = false)
    (hcells : ∀ i ≤ o, i % 2 = 0 → openP pos inv ja i = true ∧ openP pos inv (ja + 1) i = true ∧
      fill bv i ja p = false ∧ fill bv i (ja + 1) p = false)
    (htgt : tgtP pos o = false ∨ T k = true)
    (hblk : ∀ j < ja, openP pos inv j o = false ∨ fill bv o j p = true) :
    φ.St (φ.S v bv T σ) 1 (φ.S v bv T (upd σ k p')) := by
  subst hpos hinv
  have hoe : Even o := by rcases ho with rfl | rfl | rfl <;> decide
  have hev : ∀ i, Even i → i ≤ 4 → i = 0 ∨ i = 2 ∨ i = 4 := fun i hi h4 => by
    obtain ⟨q, hq⟩ := hi; omega
  have hH : φ.height = 8 * φ.n + 5 := rfl
  apply lockB_core hk (by omega) hoe hja (by omega) hσ htab hA
  · intro i hi hie
    have hc := hcells i hi (Nat.even_iff.mp hie)
    have hi' := hev i hie (by omega)
    exact ⟨(open_iff_P hv (by omega) hk hi').mpr hc.1, (open_iff_P hv hja hk hi').mpr hc.2.1,
      hc.2.2.1, hc.2.2.2⟩
  · refine supp_strong hk (by omega) hoe (by omega) (fun r hr => ?_) (fun j hj => ?_)
    · rcases htgt with h | h
      · left; rw [tgt_iff_P hr hk ho, h]; decide
      · right; exact h
    · rw [hσ]
      rcases hblk j (by omega) with h | h
      · left; rw [open_iff_P hv (by omega) hk ho, h]; decide
      · right; exact h

/-- **A lock inside a block, supported by the surviving row directly below.** -/
theorem lockP_prev {v : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {k o ja p p' : ℕ} {pos inv : Bool}
    (hv : v < φ.n) (hk : k < φ.clauses.length) (hpos : (φ.clauses[k]).pos = pos)
    (hinv : decide (v ∈ (φ.clauses[k]).vars) = inv) (ho : o = 0 ∨ o = 2 ∨ o = 4) (hja1 : 1 ≤ ja)
    (hja : ja + 1 < 8) (hσ : σ k = p)
    (htab : ∀ o' < 8, ∀ j < 8, fill bv o' j p' = (fill bv o' j p || decide (o' = o ∧ (j = ja ∨ j = ja + 1))))
    (hA : ∀ j, ja - 1 ≤ j → j < 8 → fill bv 0 j p = false)
    (hcells : ∀ i ≤ o, i % 2 = 0 → openP pos inv ja i = true ∧ openP pos inv (ja + 1) i = true ∧
      fill bv i ja p = false ∧ fill bv i (ja + 1) p = false)
    (hbelow : openP pos inv (ja - 1) o = false ∨ fill bv o (ja - 1) p = true) :
    φ.St (φ.S v bv T σ) 1 (φ.S v bv T (upd σ k p')) := by
  subst hpos hinv
  have hoe : Even o := by rcases ho with rfl | rfl | rfl <;> decide
  have hev : ∀ i, Even i → i ≤ 4 → i = 0 ∨ i = 2 ∨ i = 4 := fun i hi h4 => by
    obtain ⟨q, hq⟩ := hi; omega
  have hH : φ.height = 8 * φ.n + 5 := rfl
  apply lockB_core hk (by omega) hoe hja (by omega) hσ htab (fun j h1 h2 => hA j (by omega) h2)
  · intro i hi hie
    have hc := hcells i hi (Nat.even_iff.mp hie)
    have hi' := hev i hie (by omega)
    exact ⟨(open_iff_P hv (by omega) hk hi').mpr hc.1, (open_iff_P hv hja hk hi').mpr hc.2.1,
      hc.2.2.1, hc.2.2.2⟩
  · have hal := alive_blk_at (v := v) (bv := bv) (T := T) (σ := σ) (j := ja - 1) (o := 0) hk (by omega)
      (by norm_num) ⟨0, rfl⟩ (by simpa using φ.colA_open hk (r := 3 + 8 * v + (ja - 1)) (by omega))
      (by rw [hσ]; exact hA (ja - 1) le_rfl (by omega))
    unfold S at hal ⊢
    have e : 3 + 8 * v + ja - 1 = 3 + 8 * v + (ja - 1) := by omega
    refine supp_prev (φ.width_gt hk (e := o) (by omega) |> fun h => by omega) (by rw [e]; exact hal) (by omega) ?_
    rw [e, sub_mod_even (even8 k o hoe)]
    rcases hbelow with h | h
    · left; rw [open_iff_P hv (by omega) hk ho, h]; decide
    · right; rw [f_blk (by omega) (by omega), hσ]; exact h

/-- **Moving a compartment's stage without locks**, when the tables agree on its open slots. -/
theorem skipP {v : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {k p p' : ℕ} {pos inv : Bool}
    (hv : v < φ.n) (hk : k < φ.clauses.length) (hpos : (φ.clauses[k]).pos = pos)
    (hinv : decide (v ∈ (φ.clauses[k]).vars) = inv) (hσ : σ k = p)
    (htab : ∀ j < 8, ∀ o < 8, openP pos inv j o = true → fill bv o j p = fill bv o j p') :
    φ.S v bv T σ = φ.S v bv T (upd σ k p') := by
  subst hpos hinv
  funext r
  unfold S
  apply ext_congr
  intro r' c hc
  unfold stF
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rcases slot_dec hc with ⟨k', hk', o', ho', he, hop⟩ | ⟨-, hr⟩
    · rw [he]
      obtain ⟨j, rfl⟩ : ∃ j, r' = 3 + 8 * v + j := ⟨r' - 3 - 8 * v, by omega⟩
      have hj : j < 8 := by omega
      rw [show 3 + 8 * v + j - 3 - 8 * v = j by omega, G_at hj (by omega), G_at hj (by omega)]
      unfold upd
      by_cases hkk : k' = k
      · subst hkk
        rw [Function.update_self, hσ]
        exact htab j hj o' (by omega) ((open_iff_P hv hj hk ho').mp hop)
      · rw [Function.update_of_ne hkk]
    · exfalso; have : φ.height = 8 * φ.n + 5 := rfl; omega
  · rfl

end OClearing.MCNF
