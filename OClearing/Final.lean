import OClearing.Blocks

/-!
# Start, block transitions, caps and the final `Z`
-/

namespace OClearing.Abs

variable {W H : ℕ} {ini : ℕ → Finset ℕ}

theorem board_congrH {e e' : ℕ → Finset ℕ} (h : ∀ r < H, e r = e' r) : board W H ini e = board W H ini e' := by
  unfold board live
  have hf : (List.range H).filter (alive W ini e) = (List.range H).filter (alive W ini e') := by
    apply List.filter_congr; intro r hr
    rw [List.mem_range] at hr; unfold alive content; rw [h r hr]
  rw [hf]; congr 1
  apply List.map_congr_left; intro r hr
  rw [List.mem_filter, List.mem_range] at hr; unfold content; rw [h r hr.1]

theorem total_congrH {e e' : ℕ → Finset ℕ} (h : ∀ r < H, e r = e' r) : OClearing.Abs.total H e = OClearing.Abs.total H e' := by
  unfold OClearing.Abs.total; congr 1
  apply List.map_congr_left; intro r hr; rw [List.mem_range] at hr; rw [h r hr]

theorem Steps.congrH {e1 e2 e2' : ℕ → Finset ℕ} {n : ℕ} (h : Steps W H ini e1 n e2)
    (he : ∀ r < H, e2 r = e2' r) : Steps W H ini e1 n e2' := by
  obtain ⟨⟨ps, hl, hleg, hpl⟩, ht⟩ := h
  exact ⟨⟨ps, hl, hleg, hpl.trans (board_congrH he)⟩, (total_congrH he).symm.trans ht⟩

end OClearing.Abs

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

theorem G_zero (bv : Bool) (j x : ℕ) : G bv (fun _ => 0) j x = false := by simp [G, fill_zero]

/-- The empty start is the start of block 0. -/
theorem init_S (bv : Bool) : (fun _ => (∅ : Finset ℕ)) = φ.S 0 bv (fun _ => false) (fun _ => 0) := by
  funext r
  unfold S ext
  symm
  apply Finset.filter_false_of_mem
  intro c _
  unfold stF; split_ifs
  all_goals simp [G_zero]
  omega

theorem S_bv0 {v : ℕ} {T : ℕ → Bool} (bv bv' : Bool) :
    φ.S v bv T (fun _ => 0) = φ.S v bv' T (fun _ => 0) := by
  unfold S; congr 2; funext j x; simp [G_zero]

set_option synthInstance.maxSize 4096 in
theorem fill8 (bv : Bool) : ∀ j < 8, ∀ o < 8, (o = 0 ∨ (o = 2 ∧ (j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7)) ∨
    (o = 4 ∧ (j = 1 ∨ j = 2))) → fill bv o j 8 = true := by
  cases bv <;> decide

/-- A finished block is the start of the next one. -/
theorem next_block {v : ℕ} {T : ℕ → Bool} (hv : v < φ.n) (bv bv' : Bool) :
    φ.S v bv T (fun _ => 8) = φ.S (v + 1) bv' T (fun _ => 0) := by
  funext r
  unfold S
  apply ext_congr
  intro r' c hc
  have hH : φ.height = 8 * φ.n + 5 := rfl
  rcases slot_dec hc with ⟨k, hk, o, ho, he, hop⟩ | ⟨he, hr⟩
  · rw [he]
    rcases Nat.lt_or_ge r' 3 with h3 | h3
    · rcases Nat.lt_or_ge r' 1 with h1 | h1
      · obtain rfl : r' = 0 := by omega
        rw [stF_anchor, stF_anchor]
      · rw [stF_target (by omega), stF_target (by omega)]
    · rcases Nat.lt_or_ge r' (3 + 8 * v) with h4 | h4
      · rw [stF_done (v := v) h3 h4, stF_done (v := v + 1) h3 (by omega)]
      · rcases Nat.lt_or_ge r' (3 + 8 * v + 8) with h5 | h5
        · obtain ⟨j, rfl⟩ : ∃ j, r' = 3 + 8 * v + j := ⟨r' - 3 - 8 * v, by omega⟩
          rw [stF_done (v := v + 1) h3 (by omega), stF_cur (v := v) (by omega), G_at (by omega) (by omega)]
          have hok := open_ok hv (by omega) hk ho hop
          exact fill8 bv j (by omega) o (by omega) hok
        · rw [stF_later h5]
          rcases Nat.lt_or_ge r' (3 + 8 * (v + 1) + 8) with h6 | h6
          · obtain ⟨j, rfl⟩ : ∃ j, r' = 3 + 8 * (v + 1) + j := ⟨r' - 3 - 8 * (v + 1), by omega⟩
            rw [stF_cur (v := v + 1) (by omega), G_zero]
          · rw [stF_later h6]
  · rw [he]
    rcases hr with rfl | rfl
    · rw [stF_anchor, stF_anchor]
    · rw [stF_later (by omega)]
      rcases Nat.lt_or_ge (4 + 8 * φ.n) (3 + 8 * (v + 1) + 8) with h6 | h6
      · obtain ⟨j, hj⟩ : ∃ j, 4 + 8 * φ.n = 3 + 8 * (v + 1) + j := ⟨4 + 8 * φ.n - 3 - 8 * (v + 1), by omega⟩
        rw [hj, stF_cur (v := v + 1) (by omega), G_zero]
      · rw [stF_later h6]

/-- Targets hit after the first `v` blocks under the assignment `a`. -/
def Tall (φ : MCNF) (a : ℕ → Bool) : ℕ → ℕ → Bool
  | 0 => fun _ => false
  | v + 1 => Tseq (Tall φ a v) (φ.bB (a v) v) φ.clauses.length

theorem Tall_mono (a : ℕ → Bool) {u w k : ℕ} (huw : u ≤ w) (h : Tall φ a u k = true) : Tall φ a w k = true := by
  induction w with
  | zero => obtain rfl : u = 0 := by omega
            exact h
  | succ w ih =>
    rcases Nat.lt_or_ge u (w + 1) with hu | hu
    · simp [Tall, Tseq, ih (by omega)]
    · obtain rfl : u = w + 1 := by omega
      exact h

theorem Tall_all (a : ℕ → Bool) (hWF : φ.WF) (hsat : ∀ C ∈ φ.clauses, ∃ v ∈ C.vars, a v = C.pos)
    {k : ℕ} (hk : k < φ.clauses.length) : Tall φ a φ.n k = true := by
  obtain ⟨v, hv, hav⟩ := hsat _ (List.getElem_mem hk)
  have hvn : v < φ.n := (hWF.2 _ (List.getElem_mem hk)).2 v hv
  apply Tall_mono a (u := v + 1) (by omega)
  simp [Tall, Tseq, bB, hk, hv, hav]

/-- **All blocks.** -/
theorem all_blocks (a : ℕ → Bool) : ∀ v ≤ φ.n,
    ∃ c, φ.St (fun _ => ∅) c (φ.S v true (Tall φ a v) (fun _ => 0)) := by
  intro v hv
  induction v with
  | zero => exact ⟨0, by rw [show Tall φ a 0 = fun _ => false from rfl, ← init_S true]; exact Steps.refl _⟩
  | succ v ih =>
    obtain ⟨c1, h1⟩ := ih (by omega)
    rw [S_bv0 true (a v)] at h1
    obtain ⟨c2, h2⟩ := block (a v) (Tall φ a v) (show v < φ.n by omega)
    rw [next_block (show v < φ.n by omega) (a v) true] at h2
    exact ⟨_, h1.chain h2⟩

theorem cap_closed {k o r : ℕ} (hk : k < φ.clauses.length) (ho : o = 2 ∨ o = 4) (hr : 3 + 8 * φ.n ≤ r) :
    8 * k + o ∉ φ.openRow r := by
  rw [φ.col_open_iff hk (by omega)]
  rcases ho with rfl | rfl
  · rw [compOpen_2]; omega
  · rw [compOpen_4]; omega

theorem colZ_eq : φ.colZ = 8 * φ.clauses.length + 0 := rfl

/-- Caps: moving a compartment from stage 0 to 3 changes nothing there. -/
theorem skipCap {T : ℕ → Bool} {σ : ℕ → ℕ} {k : ℕ} (hk : k < φ.clauses.length) (hσk : σ k = 0) :
    φ.S φ.n true T σ = φ.S φ.n true T (upd σ k 3) := by
  funext r
  unfold S
  apply ext_congr
  intro r' c hc
  unfold stF
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rcases slot_dec hc with ⟨k', hk', o', ho', he, hop⟩ | ⟨he, -⟩
    · rw [he]
      have hj : r' - 3 - 8 * φ.n < 8 := by omega
      rw [G_at hj (by omega), G_at hj (by omega)]
      unfold upd
      by_cases hkk : k' = k
      · subst hkk
        rw [Function.update_self, hσk]
        rcases ho' with rfl | rfl | rfl
        · have : ∀ j < 8, fill true 0 j 0 = fill true 0 j 3 := by decide
          exact this _ hj
        · exact absurd hop (cap_closed hk' (Or.inl rfl) (by omega))
        · exact absurd hop (cap_closed hk' (Or.inr rfl) (by omega))
      · rw [Function.update_of_ne hkk]
    · rw [he, colZ_eq]
      have hj : r' - 3 - 8 * φ.n < 8 := by omega
      rw [G_at hj (by norm_num), G_at hj (by norm_num)]
      unfold upd; rw [Function.update_of_ne (by omega)]
  · rfl

/-- Caps: the `A` lock of compartment `k` on the two cap rows. -/
theorem lockCap {T : ℕ → Bool} {σ : ℕ → ℕ} {k : ℕ} (hk : k < φ.clauses.length) (hσk : σ k = 3) :
    φ.St (φ.S φ.n true T σ) 1 (φ.S φ.n true T (upd σ k 4)) := by
  have hH : φ.height = 8 * φ.n + 5 := rfl
  apply lockB_core (o := 0) (ja := 0) (p := 3) hk (by norm_num) ⟨0, rfl⟩ (by norm_num) (by omega) hσk
    (by decide) (by decide)
  · intro i hi _
    obtain rfl : i = 0 := by omega
    simp only [add_zero]
    exact ⟨by simpa using φ.colA_open hk (r := 3 + 8 * φ.n + 0) (by omega),
      by simpa using φ.colA_open hk (r := 3 + 8 * φ.n + (0 + 1)) (by omega), by decide, by decide⟩
  · exact supp_strong hk (by norm_num) ⟨0, rfl⟩ (by omega)
      (fun r hr => Or.inl (by simpa using openA_tgt hk (r := r) (by omega))) (fun j hj => by omega)

/-- **Caps.** -/
theorem caps (T : ℕ → Bool) :
    ∃ c, φ.St (φ.S φ.n true T (fun _ => 0)) c (φ.S φ.n true T (sig 0 4 φ.clauses.length)) := by
  obtain ⟨c, h⟩ := loopP (v := φ.n) (bv := true) (p := 0) (p' := 4) (fun _ => false) T (by norm_num)
    fun i hi T' σ hσ _ => by
      rw [Tup_false, skipCap hi hσ]
      exact ⟨1, by
        have := lockCap (T := T') (σ := upd σ i 3) hi (upd_self _ _ _)
        rwa [upd_upd] at this⟩
  rw [Tseq_ff] at h
  exact ⟨c, h⟩

/-- **The final `Z`**, from the anchor to the upper cap. -/
theorem final_Z {T : ℕ → Bool} (hT : ∀ k < φ.clauses.length, T k = true) :
    φ.St (φ.S φ.n true T (sig 0 4 φ.clauses.length)) 1 φ.filledAll := by
  have hH : φ.height = 8 * φ.n + 5 := rfl
  set σ := sig 0 4 φ.clauses.length with hσ
  set f := stF φ.n T (G true σ) with hf
  have hσk : ∀ k < φ.clauses.length, σ k = 4 := fun k hk => by simp [hσ, sig, hk]
  have hσm : σ φ.clauses.length = 0 := by simp [hσ, sig]
  have hWZ : φ.colZ + 0 + 1 < φ.width := by unfold colZ width; omega
  have hZev : Even φ.colZ := ⟨4 * φ.m, by unfold colZ; ring⟩
  have oZ0 : φ.colZ ∈ φ.openRow 0 := (φ.mem_openRow_colZ 0).mpr (Or.inl rfl)
  have oZ1 : φ.colZ ∈ φ.openRow (4 + 8 * φ.n) := (φ.mem_openRow_colZ _).mpr (Or.inr rfl)
  have fZ0 : f 0 φ.colZ = false := stF_anchor
  have fZ1 : f (4 + 8 * φ.n) φ.colZ = false := by
    rw [hf, show 4 + 8 * φ.n = 3 + 8 * φ.n + 1 by ring, stF_cur (by norm_num), colZ_eq, G_at (by norm_num) (by norm_num), hσm]
    decide
  have hal0 : alive φ.width φ.ini (φ.ext f) 0 = true := alive_of_open hZev (by simpa using hWZ) oZ0 fZ0
  have hal1 : alive φ.width φ.ini (φ.ext f) (4 + 8 * φ.n) = true :=
    alive_of_open hZev (by simpa using hWZ) oZ1 fZ1
  have hdead : ∀ r, 0 < r → r < 4 + 8 * φ.n → alive φ.width φ.ini (φ.ext f) r = false := by
    intro r h1 h2
    rcases Nat.lt_or_ge r 3 with h3 | h3
    · apply dead_of; intro c _ hc
      rcases slot_dec hc with ⟨k, hk, o, ho, he, hop⟩ | ⟨-, hr⟩
      · rw [he, hf, f_tgt (by omega) (by omega)]; exact hT k hk
      · omega
    · rcases Nat.lt_or_ge r (3 + 8 * φ.n) with h4 | h4
      · exact dead_done h3 h4
      · obtain rfl : r = 3 + 8 * φ.n + 0 := by omega
        apply dead_of; intro c _ hc
        rcases slot_dec hc with ⟨k, hk, o, ho, he, hop⟩ | ⟨-, hr⟩
        · rw [he, hf, f_blk (by norm_num) (by omega)]
          rcases ho with rfl | rfl | rfl
          · rw [hσk k hk]; decide
          · exact absurd hop (cap_closed hk (Or.inl rfl) (by omega))
          · exact absurd hop (cap_closed hk (Or.inr rfl) (by omega))
        · omega
  have hadj : Adj φ.width φ.height φ.ini (φ.ext f) 0 (4 + 8 * φ.n) :=
    ⟨by omega, by omega, hal0, hal1, fun c h1 h2 => hdead c h1 h2⟩
  have h := ext_route (φ := φ) (f := f) (x0 := φ.colZ) (e := 0) (a := 0) (b := 4 + 8 * φ.n) (s := 0)
    (t := 4 + 8 * φ.n) hZev ⟨0, rfl⟩ hWZ
    (fun r _ h2 hal => by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact ⟨oZ0, fZ0⟩
      · rcases Nat.lt_or_ge r (4 + 8 * φ.n) with h3 | h3
        · rw [hdead r hr h3] at hal; exact absurd hal (by decide)
        · obtain rfl : r = 4 + 8 * φ.n := by omega
          exact ⟨oZ1, fZ1⟩)
    hadj
    (fun i hi _ => by obtain rfl : i = 0 := by omega
                      exact ⟨⟨oZ0, fZ0⟩, ⟨oZ1, fZ1⟩⟩)
    (fun r h1 h2 _ => by obtain rfl : r = 0 := by omega
                         exact ⟨oZ0, fZ0⟩)
    le_rfl hadj ⟨oZ1, fZ1⟩ hal0 (fun d hd => by omega)
  rw [add_zero] at h
  unfold S
  refine Steps.congrH h fun r hr => ?_
  unfold filledAll ext
  apply Finset.filter_true_of_mem
  intro c hc
  unfold mark
  rw [Bool.or_eq_true]
  rcases slot_dec hc with ⟨k, hk, o, ho, he, hop⟩ | ⟨he, hrZ⟩
  · left; rw [he, hf]
    rcases Nat.lt_or_ge r 3 with h3 | h3
    · rcases Nat.eq_zero_or_pos r with rfl | h0
      · exact absurd hop (open_anchor hk (by omega))
      · rw [f_tgt (by omega) (by omega)]; exact hT k hk
    · rcases Nat.lt_or_ge r (3 + 8 * φ.n) with h4 | h4
      · exact stF_done h3 h4
      · obtain ⟨j, rfl⟩ : ∃ j, r = 3 + 8 * φ.n + j := ⟨r - 3 - 8 * φ.n, by omega⟩
        rw [f_blk (by omega) (by omega)]
        rcases ho with rfl | rfl | rfl
        · rw [hσk k hk]; have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl <;> decide
        · exact absurd hop (cap_closed hk (Or.inl rfl) (by omega))
        · exact absurd hop (cap_closed hk (Or.inr rfl) (by omega))
  · right; rw [he]; simp only [decide_eq_true_eq]; exact ⟨hrZ, trivial⟩

end OClearing.MCNF
