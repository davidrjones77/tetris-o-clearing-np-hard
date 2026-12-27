import OClearing.Stage

/-!
# Dead rows and target hits
-/

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

/-- Every opening lies in an even slot of a compartment at offset `0, 2, 4`, or is `Z`. -/
theorem slot_dec {r c : ℕ} (hc : c ∈ φ.openRow r) :
    (∃ k < φ.clauses.length, ∃ o, (o = 0 ∨ o = 2 ∨ o = 4) ∧ c - c % 2 = 8 * k + o ∧
      8 * k + o ∈ φ.openRow r) ∨ (c - c % 2 = φ.colZ ∧ (r = 0 ∨ r = 4 + 8 * φ.n)) := by
  have hy : c - c % 2 ∈ φ.openRow r := by
    rcases Nat.even_or_odd c with he | ho
    · rw [sub_mod_even he]; exact hc
    · have := ((φ.openRow_slotSet r) c hc).2 (Nat.not_even_iff_odd.mpr ho)
      obtain ⟨j, rfl⟩ := ho; rw [show (2 * j + 1) % 2 = 1 by omega]; exact this
  rcases (φ.mem_openRow r c).mp hc with ⟨k, hk, hc'⟩ | ⟨hz, hr⟩
  · left
    have := φ.compOpen_range hc'
    refine ⟨k, hk, c - c % 2 - 8 * k, ?_, by omega, ?_⟩
    · have : c % 2 = 0 ∨ c % 2 = 1 := by omega
      omega
    · rw [show 8 * k + (c - c % 2 - 8 * k) = c - c % 2 by omega]; exact hy
  · right; refine ⟨?_, hr⟩; unfold colZ at hz ⊢; omega

/-- Offsets that can be open in local row `j` of a block. -/
abbrev openOK (j o : ℕ) : Prop :=
  o = 0 ∨ (o = 2 ∧ (j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7)) ∨ (o = 4 ∧ (j = 1 ∨ j = 2))

theorem open_ok {v j k o : ℕ} (hv : v < φ.n) (hj : j < 8) (hk : k < φ.clauses.length)
    (ho : o = 0 ∨ o = 2 ∨ o = 4) (h : 8 * k + o ∈ φ.openRow (3 + 8 * v + j)) : openOK j o := by
  rcases ho with rfl | rfl | rfl
  · left; rfl
  · obtain ⟨-, h2⟩ := (open2_blk hk hv hj).mp h
    right; left; refine ⟨rfl, ?_⟩; split_ifs at h2 <;> omega
  · obtain ⟨-, -, h2⟩ := (open4_blk hk hv hj).mp h
    right; right; exact ⟨rfl, h2⟩

/-- A block row is gone once every possibly open slot is filled. -/
theorem dead_blk {v : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {j : ℕ} (hv : v < φ.n) (hj : j < 8)
    (h : ∀ k < φ.clauses.length, ∀ o, (o = 0 ∨ o = 2 ∨ o = 4) → openOK j o → fill bv o j (σ k) = true) :
    alive φ.width φ.ini (φ.S v bv T σ) (3 + 8 * v + j) = false := by
  unfold S
  apply dead_of
  intro c _ hc
  rcases slot_dec hc with ⟨k, hk, o, ho, he, hop⟩ | ⟨-, hr⟩
  · rw [he, f_blk hj (by omega)]; exact h k hk o ho (open_ok hv hj hk ho hop)
  · omega

/-- Dead block rows from a uniform stage range. -/
theorem dead_blk_range {v : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {j lo : ℕ} (hv : v < φ.n)
    (hj : j < 8) (hσ : ∀ k, lo ≤ σ k ∧ σ k ≤ 8)
    (htab : ∀ q, lo ≤ q → q ≤ 8 → fill bv 0 j q = true ∧ (openOK j 2 → fill bv 2 j q = true) ∧
      (openOK j 4 → fill bv 4 j q = true)) :
    alive φ.width φ.ini (φ.S v bv T σ) (3 + 8 * v + j) = false := by
  apply dead_blk hv hj
  intro k _ o ho hok
  have := htab (σ k) (hσ k).1 (hσ k).2
  rcases ho with rfl | rfl | rfl
  · exact this.1
  · exact this.2.1 hok
  · exact this.2.2 hok

theorem stF_T {v r y : ℕ} {T T' : ℕ → Bool} {g : ℕ → ℕ → Bool} (hr : ¬ (r = 1 ∨ r = 2)) :
    stF v T g r y = stF v T' g r y := by
  unfold stF; simp only [hr, ite_false]

/-- Hitting target `k`: marks the target slot and records `k` as hit. -/
theorem tgt_hit {v k o : ℕ} {T : ℕ → Bool} {g : ℕ → ℕ → Bool} (hk : k < φ.clauses.length)
    (ho : o = if (φ.clauses[k]).pos then 2 else 4) (r : ℕ) :
    φ.ext (mark (stF v T g) 1 2 (8 * k + o)) r = φ.ext (stF v (fun k' => T k' || decide (k' = k)) g) r := by
  have hoo : o ≤ 4 := by rw [ho]; split <;> omega
  apply ext_congr
  intro r' c hc
  rcases slot_dec hc with ⟨k', hk', o', ho', he, hop⟩ | ⟨he, hr⟩
  · rw [he]
    unfold mark
    by_cases hr' : r' = 1 ∨ r' = 2
    · rw [f_tgt hr' (by omega), f_tgt hr' (by omega)]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨-, h⟩; rcases ho' with rfl | rfl | rfl <;> omega
      · intro h; subst h
        refine ⟨hr', ?_⟩
        congr 1
        rcases ho' with rfl | rfl | rfl
        · exact absurd hop (openA_tgt hk' (by omega))
        · have := (open2_tgt hk' hr').mp hop; rw [ho, ite_eq_left this]
        · have := (open4_tgt hk' hr').mp hop; rw [ho, ite_eq_right (by simp [this])]
    · have : ¬ ((r' = 1 ∨ r' = 2) ∧ 8 * k' + o' = 8 * k + o) := fun h => hr' h.1
      simp only [this, decide_false, Bool.or_false]
      exact stF_T hr'
  · rw [he]; unfold mark
    have hr' : ¬ (r' = 1 ∨ r' = 2) := by omega
    have : ¬ ((r' = 1 ∨ r' = 2) ∧ φ.colZ = 8 * k + o) := fun h => hr' h.1
    simp only [this, decide_false, Bool.or_false]
    exact stF_T hr'

end OClearing.MCNF

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

theorem alive_blk_at {v : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {j k o : ℕ}
    (hk : k < φ.clauses.length) (hj : j < 8) (ho : o ≤ 4) (hoe : Even o)
    (hop : 8 * k + o ∈ φ.openRow (3 + 8 * v + j)) (hf : fill bv o j (σ k) = false) :
    alive φ.width φ.ini (φ.S v bv T σ) (3 + 8 * v + j) = true :=
  alive_of_open (even8 k o hoe) (φ.width_gt hk (by omega)) hop (by rw [f_blk hj (by omega)]; exact hf)

theorem alive_tgt_at {v : ℕ} {bv : Bool} {T : ℕ → Bool} {σ : ℕ → ℕ} {r k o : ℕ}
    (hk : k < φ.clauses.length) (hr : r = 1 ∨ r = 2) (ho : o ≤ 4) (hoe : Even o)
    (hop : 8 * k + o ∈ φ.openRow r) (hT : T k = false) :
    alive φ.width φ.ini (φ.S v bv T σ) r = true :=
  alive_of_open (even8 k o hoe) (φ.width_gt hk (by omega)) hop (by rw [f_tgt hr (by omega)]; exact hT)

theorem supp_anchor {f : ℕ → ℕ → Bool} {k o : ℕ} (hk : k < φ.clauses.length) (ho : o < 8) :
    ∀ d < 1, alive φ.width φ.ini (φ.ext f) d = true →
      (∀ c, d < c → c < 1 → alive φ.width φ.ini (φ.ext f) c = false) →
      8 * k + o ∈ content φ.ini (φ.ext f) d := by
  intro d hd _ _
  obtain rfl : d = 0 := by omega
  have hW : 8 * k + o < φ.width := by unfold width m; omega
  exact (mem_content_iff hW).mpr (Or.inl (open_anchor hk ho))

/-- **Target hit, true variable**: from local row 4, slide onto `X`, descend to the target. -/
theorem hit_true {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hpos : (φ.clauses[k]).pos = true) (hvar : v ∈ (φ.clauses[k]).vars) (hT : T k = false)
    (hσk : σ k = 5) (hσ : ∀ k', 5 ≤ σ k' ∧ σ k' ≤ 8) :
    φ.St (φ.S v true T σ) 1 (φ.S v true (fun k' => T k' || decide (k' = k)) σ) := by
  have hH : φ.height = 8 * φ.n + 5 := rfl
  have hW := φ.width_gt hk (e := 2) (by norm_num)
  have hev0 : Even (8 * k) := even8 k 0 ⟨0, rfl⟩
  have o0 : ∀ r, 3 ≤ r → 8 * k ∈ φ.openRow r := fun r hr => by simpa using φ.colA_open hk hr
  have o2 : ∀ j, j < 8 → (j = 4 ∨ j = 5) → 8 * k + 2 ∈ φ.openRow (3 + 8 * v + j) := fun j hj h =>
    (open2_blk hk hv hj).mpr ⟨hvar, by rw [ite_eq_left hpos]; exact h⟩
  have f0 : ∀ j, j < 8 → stF v T (G true σ) (3 + 8 * v + j) (8 * k) = fill true 0 j 5 := fun j hj => by
    have := f_blk (v := v) (bv := true) (T := T) (σ := σ) (k := k) (o := 0) hj (by norm_num)
    rw [add_zero] at this; rw [this, hσk]
  have f2 : ∀ j, j < 8 → stF v T (G true σ) (3 + 8 * v + j) (8 * k + 2) = fill true 2 j 5 := fun j hj => by
    rw [f_blk hj (by norm_num), hσk]
  have hal : ∀ j, j = 4 ∨ j = 5 → alive φ.width φ.ini (φ.S v true T σ) (3 + 8 * v + j) = true :=
    fun j hj => alive_blk_at (o := 0) hk (by omega) (by norm_num) ⟨0, rfl⟩ (by simpa using o0 _ (by omega))
      (by rw [hσk]; rcases hj with rfl | rfl <;> decide)
  have hat : ∀ r, r = 1 ∨ r = 2 → alive φ.width φ.ini (φ.S v true T σ) r = true :=
    fun r hr => alive_tgt_at hk hr (by norm_num) ⟨1, rfl⟩ ((open2_tgt hk hr).mpr hpos) hT
  have h := ext_route (φ := φ) (f := stF v T (G true σ)) (x0 := 8 * k) (e := 2) (a := 1) (b := 2)
    (s := 3 + 8 * v + 4) (t := 3 + 8 * v + 5) hev0 ⟨1, rfl⟩ hW
    (fun r h1 h2 _ => by
      refine ⟨o0 r (by omega), ?_⟩
      by_cases hr : r < 3 + 8 * v + 8
      · obtain ⟨j, rfl⟩ : ∃ j, r = 3 + 8 * v + j := ⟨r - 3 - 8 * v, by omega⟩
        rw [f0 j (by omega)]
        have : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      · exact stF_later (by omega))
    ⟨by omega, by omega, hal 4 (Or.inl rfl), hal 5 (Or.inr rfl), fun c h1 h2 => by omega⟩
    (fun i hi hie => by
      have : i = 0 ∨ i = 2 := by obtain ⟨q, hq⟩ := hie; omega
      rcases this with rfl | rfl
      · simp only [add_zero]
        exact ⟨⟨o0 _ (by omega), by rw [f0 4 (by norm_num)]; decide⟩,
          ⟨o0 _ (by omega), by rw [f0 5 (by norm_num)]; decide⟩⟩
      · exact ⟨⟨o2 4 (by norm_num) (Or.inl rfl), by rw [f2 4 (by norm_num)]; decide⟩,
          ⟨o2 5 (by norm_num) (Or.inr rfl), by rw [f2 5 (by norm_num)]; decide⟩⟩)
    (fun r h1 h2 hal' => by
      rcases Nat.lt_or_ge r 3 with h3 | h3
      · have hr : r = 1 ∨ r = 2 := by omega
        exact ⟨(open2_tgt hk hr).mpr hpos, by rw [f_tgt hr (by norm_num)]; exact hT⟩
      · rcases Nat.lt_or_ge r (3 + 8 * v) with h4 | h4
        · have := dead_done (φ := φ) (T := T) (g := G true σ) h3 h4
          rw [this] at hal'; exact absurd hal' (by decide)
        · obtain ⟨j, rfl⟩ : ∃ j, r = 3 + 8 * v + j := ⟨r - 3 - 8 * v, by omega⟩
          by_cases hj4 : j = 4
          · subst hj4; exact ⟨o2 4 (by norm_num) (Or.inl rfl), by rw [f2 4 (by norm_num)]; decide⟩
          · have hdead := dead_blk_range (φ := φ) (bv := true) (T := T) (σ := σ) (j := j) (lo := 5) hv
              (by omega) hσ (by
                have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
                rcases this with rfl | rfl | rfl | rfl <;> decide)
            unfold S at hdead; rw [hdead] at hal'; exact absurd hal' (by decide))
    (by omega) ⟨by norm_num, by omega, hat 1 (Or.inl rfl), hat 2 (Or.inr rfl), fun c h1 h2 => by omega⟩
    ⟨(open2_tgt hk (Or.inr rfl)).mpr hpos, by rw [f_tgt (Or.inr rfl) (by norm_num)]; exact hT⟩
    alive_anchor (supp_anchor hk (by norm_num))
  unfold S
  refine h.congr fun r => ?_
  exact tgt_hit hk (by rw [ite_eq_left hpos]) r

end OClearing.MCNF

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

/-- **Target hit, false variable**: down `A` to local row 6, slide onto `B`, descend to local
row 1, slide onto `X`, descend to the target. -/
theorem hit_false {v k : ℕ} {T : ℕ → Bool} {σ : ℕ → ℕ} (hv : v < φ.n) (hk : k < φ.clauses.length)
    (hneg : (φ.clauses[k]).pos = false) (hvar : v ∈ (φ.clauses[k]).vars) (hT : T k = false)
    (hσk : σ k = 4) (hσ : ∀ k', 4 ≤ σ k' ∧ σ k' ≤ 8) :
    φ.St (φ.S v false T σ) 1 (φ.S v false (fun k' => T k' || decide (k' = k)) σ) := by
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
  have hat : ∀ r, r = 1 ∨ r = 2 → alive φ.width φ.ini (φ.ext (stF v T (G false σ))) r = true :=
    fun r hr => alive_tgt_at (o := 4) hk hr (by norm_num) ⟨2, rfl⟩ ((open4_tgt hk hr).mpr hneg) hT
  have hdead : ∀ j, j < 8 → (j = 0 ∨ j = 3 ∨ j = 4 ∨ j = 5) →
      alive φ.width φ.ini (φ.ext (stF v T (G false σ))) (3 + 8 * v + j) = false := fun j hj h => by
    have := dead_blk_range (φ := φ) (bv := false) (T := T) (σ := σ) (j := j) (lo := 4) hv hj hσ (by
      rcases h with rfl | rfl | rfl | rfl <;> decide)
    unfold S at this; exact this
  have h := ext_route2 (φ := φ) (f := stF v T (G false σ)) (x0 := 8 * k) (e1 := 2) (e2 := 2)
    (a := 1) (b := 2) (s1 := 3 + 8 * v + 6) (t1 := 3 + 8 * v + 7) (s2 := 3 + 8 * v + 1)
    (t2 := 3 + 8 * v + 2) hev0 ⟨1, rfl⟩ ⟨1, rfl⟩ hW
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
    (fun r h1 h2 hal' => by
      rcases Nat.lt_or_ge r 3 with h3 | h3
      · have hr : r = 1 ∨ r = 2 := by omega
        refine ⟨(open4_tgt hk hr).mpr hneg, ?_⟩
        rw [show 8 * k + 2 + 2 = 8 * k + 4 by ring, f_tgt hr (by norm_num)]; exact hT
      · rcases Nat.lt_or_ge r (3 + 8 * v) with h4 | h4
        · rw [dead_done (φ := φ) (T := T) (g := G false σ) h3 h4] at hal'; exact absurd hal' (by decide)
        · obtain ⟨j, rfl⟩ : ∃ j, r = 3 + 8 * v + j := ⟨r - 3 - 8 * v, by omega⟩
          by_cases hj1 : j = 1
          · subst hj1; exact ⟨o4 1 (by norm_num) (Or.inl rfl), by rw [f4 1 (by norm_num)]; decide⟩
          · rw [hdead j (by omega) (by omega)] at hal'; exact absurd hal' (by decide))
    (by omega) ⟨by norm_num, by omega, hat 1 (Or.inl rfl), hat 2 (Or.inr rfl), fun c h1 h2 => by omega⟩
    ⟨(open4_tgt hk (Or.inr rfl)).mpr hneg, by
      rw [show 8 * k + 2 + 2 = 8 * k + 4 by ring, f_tgt (Or.inr rfl) (by norm_num)]; exact hT⟩
    alive_anchor (by rw [show 8 * k + 2 + 2 = 8 * k + 4 by ring]; exact supp_anchor hk (by norm_num))
  unfold S
  refine h.congr fun r => ?_
  rw [show 8 * k + 2 + 2 = 8 * k + 4 by ring]
  exact tgt_hit hk (by rw [ite_eq_right hnp]) r

end OClearing.MCNF
