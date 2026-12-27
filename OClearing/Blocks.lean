import OClearing.Phases

/-!
# Whole blocks
-/

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

theorem Steps.loop_ex {W H : ℕ} {ini : ℕ → Finset ℕ} (E : ℕ → ℕ → Finset ℕ) (t : ℕ)
    (h : ∀ i < t, ∃ c, Steps W H ini (E i) c (E (i + 1))) : ∃ c, Steps W H ini (E 0) c (E t) := by
  induction t with
  | zero => exact ⟨0, Steps.refl _⟩
  | succ t ih =>
    obtain ⟨c1, h1⟩ := ih fun i hi => h i (by omega)
    obtain ⟨c2, h2⟩ := h t (by omega)
    exact ⟨_, h1.trans h2⟩

/-- Compartments below `i` at stage `p'`, the rest at `p`. -/
def sig (p p' i : ℕ) : ℕ → ℕ := fun k => if k < i then p' else p

/-- Targets hit after the first `i` compartments. -/
def Tseq (T b : ℕ → Bool) (i : ℕ) : ℕ → Bool := fun k => T k || (decide (k < i) && b k)

theorem sig_upd (p p' i : ℕ) : upd (sig p p' i) i p' = sig p p' (i + 1) := by
  funext k; unfold upd sig; by_cases h : k = i
  · subst h; simp
  · rw [Function.update_of_ne h]; by_cases h' : k < i
    · simp [h', show k < i + 1 by omega]
    · simp [h', show ¬ k < i + 1 by omega]

theorem Tseq_succ (T b : ℕ → Bool) (i : ℕ) : Tup (Tseq T b i) i (b i) = Tseq T b (i + 1) := by
  funext k; unfold Tup Tseq; by_cases h : k = i
  · subst h; simp
  · by_cases h' : k < i
    · simp [h, h', show k < i + 1 by omega]
    · simp [h, h', show ¬ k < i + 1 by omega]

theorem Tseq_zero (T b : ℕ → Bool) : Tseq T b 0 = T := by funext k; simp [Tseq]

theorem sig_zero (p p' : ℕ) : sig p p' 0 = fun _ => p := by funext k; simp [sig]

theorem sig_range {p p' i : ℕ} (h : p ≤ p') : ∀ k, p ≤ sig p p' i k ∧ sig p p' i k ≤ p' := by
  intro k; unfold sig; split <;> omega

/-- A loop of a phase over all compartments. -/
theorem loopP {v : ℕ} {bv : Bool} {p p' : ℕ} (b : ℕ → Bool) (T : ℕ → Bool) (hpp : p ≤ p')
    (hstep : ∀ i < φ.clauses.length, ∀ (T' : ℕ → Bool) (σ : ℕ → ℕ), σ i = p →
      (∀ k', p ≤ σ k' ∧ σ k' ≤ p') →
      ∃ c, φ.St (φ.S v bv T' σ) c (φ.S v bv (Tup T' i (b i)) (upd σ i p'))) :
    ∃ c, φ.St (φ.S v bv T (fun _ => p)) c (φ.S v bv (Tseq T b φ.clauses.length) (sig p p' φ.clauses.length)) := by
  have := Steps.loop_ex (fun i => φ.S v bv (Tseq T b i) (sig p p' i)) φ.clauses.length fun i hi => by
    obtain ⟨c, h⟩ := hstep i hi (Tseq T b i) (sig p p' i) (by simp [sig]) (sig_range hpp)
    rw [Tseq_succ, sig_upd] at h
    exact ⟨c, h⟩
  simpa [Tseq_zero, sig_zero] using this

/-- Only compartments of real clauses matter. -/
theorem S_congr {v : ℕ} {bv : Bool} {T T' : ℕ → Bool} {σ σ' : ℕ → ℕ} (hv : v < φ.n)
    (hT : ∀ k < φ.clauses.length, T k = T' k) (hσ : ∀ k < φ.clauses.length, σ k = σ' k) :
    φ.S v bv T σ = φ.S v bv T' σ' := by
  funext r
  unfold S
  apply ext_congr
  intro r' c hc
  rcases slot_dec hc with ⟨k, hk, o, ho, he, hop⟩ | ⟨he, hr⟩
  · rw [he]; unfold stF
    split_ifs with h1 h2 h3
    · rw [show (8 * k + o) / 8 = k by omega]; exact hT k hk
    · rfl
    · unfold G; rw [show (8 * k + o) / 8 = k by omega, hσ k hk]
    · rfl
  · rw [he]; unfold stF
    have : φ.height = 8 * φ.n + 5 := rfl
    split_ifs with h1 h2 h3
    · omega
    · rfl
    · omega
    · rfl

/-- Which clauses block `v` satisfies when the variable takes value `bv`. -/
def bB (φ : MCNF) (bv : Bool) (v k : ℕ) : Bool :=
  if h : k < φ.clauses.length then decide ((φ.clauses[k]).pos = bv) && decide (v ∈ (φ.clauses[k]).vars)
  else false

theorem Tseq_ff (T : ℕ → Bool) (i : ℕ) : Tseq T (fun _ => false) i = T := by funext k; simp [Tseq]

theorem S_const {v : ℕ} {bv : Bool} {T : ℕ → Bool} {p p' : ℕ} (hv : v < φ.n) :
    φ.S v bv T (sig p p' φ.clauses.length) = φ.S v bv T (fun _ => p') :=
  S_congr hv (fun _ _ => rfl) (fun k hk => by simp [sig, hk])

theorem loopP0 {v : ℕ} {bv : Bool} {p p' : ℕ} (T : ℕ → Bool) (hv : v < φ.n) (hpp : p ≤ p')
    (hstep : ∀ i < φ.clauses.length, ∀ (T' : ℕ → Bool) (σ : ℕ → ℕ), σ i = p →
      ∃ c, φ.St (φ.S v bv T' σ) c (φ.S v bv T' (upd σ i p'))) :
    ∃ c, φ.St (φ.S v bv T (fun _ => p)) c (φ.S v bv T (fun _ => p')) := by
  obtain ⟨c, h⟩ := loopP (v := v) (bv := bv) (fun _ => false) T hpp fun i hi T' σ hσ _ => by
    rw [Tup_false]; exact hstep i hi T' σ hσ
  rw [Tseq_ff, S_const hv] at h
  exact ⟨c, h⟩

/-- **A true block.** -/
theorem blockT {v : ℕ} (T : ℕ → Bool) (hv : v < φ.n) :
    ∃ c, φ.St (φ.S v true T (fun _ => 0)) c (φ.S v true (Tseq T (φ.bB true v) φ.clauses.length) (fun _ => 8)) := by
  obtain ⟨c1, h1⟩ := loopP0 (bv := true) (p := 0) (p' := 3) T hv (by norm_num)
    fun i hi T' σ hσ => phaseT1 hv hi hσ
  obtain ⟨c2, h2⟩ := loopP0 (bv := true) (p := 3) (p' := 5) T hv (by norm_num)
    fun i hi T' σ hσ => phaseT2 hv hi hσ
  obtain ⟨c3, h3⟩ := loopP (v := v) (bv := true) (p := 5) (p' := 6) (φ.bB true v) T (by norm_num)
    fun i hi T' σ hσ hr => by
      have := phaseT3 (T := T') hv hi hσ (fun k' => ⟨(hr k').1, by have := (hr k').2; omega⟩)
      have hb : φ.bB true v i = ((φ.clauses[i]).pos && decide (v ∈ (φ.clauses[i]).vars)) := by
        unfold bB; rw [dite_eq_left hi]; cases (φ.clauses[i]).pos <;> rfl
      rw [hb]; exact this
  rw [S_const hv] at h3
  obtain ⟨c4, h4⟩ := loopP0 (bv := true) (p := 6) (p' := 8) (Tseq T (φ.bB true v) φ.clauses.length) hv
    (by norm_num) fun i hi T' σ hσ => phaseT4 hv hi hσ
  exact ⟨_, ((h1.chain h2).chain h3).chain h4⟩

/-- **A false block.** -/
theorem blockF {v : ℕ} (T : ℕ → Bool) (hv : v < φ.n) :
    ∃ c, φ.St (φ.S v false T (fun _ => 0)) c (φ.S v false (Tseq T (φ.bB false v) φ.clauses.length) (fun _ => 8)) := by
  obtain ⟨c1, h1⟩ := loopP0 (bv := false) (p := 0) (p' := 1) T hv (by norm_num)
    fun i hi T' σ hσ => phaseF1 hv hi hσ
  obtain ⟨c2, h2⟩ := loopP0 (bv := false) (p := 1) (p' := 4) T hv (by norm_num)
    fun i hi T' σ hσ => phaseF2 hv hi hσ
  obtain ⟨c3, h3⟩ := loopP (v := v) (bv := false) (p := 4) (p' := 7) (φ.bB false v) T (by norm_num)
    fun i hi T' σ hσ hr => by
      have := phaseF3 (T := T') hv hi hσ (fun k' => ⟨(hr k').1, by have := (hr k').2; omega⟩)
      have hb : φ.bB false v i = (!(φ.clauses[i]).pos && decide (v ∈ (φ.clauses[i]).vars)) := by
        unfold bB; rw [dite_eq_left hi]; cases (φ.clauses[i]).pos <;> rfl
      rw [hb]; exact this
  rw [S_const hv] at h3
  obtain ⟨c4, h4⟩ := loopP0 (bv := false) (p := 7) (p' := 8) (Tseq T (φ.bB false v) φ.clauses.length) hv
    (by norm_num) fun i hi T' σ hσ => phaseF4 hv hi hσ
  exact ⟨_, ((h1.chain h2).chain h3).chain h4⟩

theorem block {v : ℕ} (bv : Bool) (T : ℕ → Bool) (hv : v < φ.n) :
    ∃ c, φ.St (φ.S v bv T (fun _ => 0)) c (φ.S v bv (Tseq T (φ.bB bv v) φ.clauses.length) (fun _ => 8)) := by
  cases bv
  · exact blockF T hv
  · exact blockT T hv

end OClearing.MCNF
