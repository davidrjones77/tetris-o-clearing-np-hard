import OClearing.Complexity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Clearing plays as tableaux

A clearing play is certified by the sequence of all boards, given as `0`/`1` matrices, together
with, for every piece, the sets of positions reached after `0, 1, 2, …` rounds of moves. `Tab`
lists the local conditions such data must satisfy; all of them are bounded first-order statements
with counting. `clearable_iff_tab` proves that they characterise `Clearable`, the original game.
The data need not be honest: soundness holds for arbitrary matrices and sets.
-/

namespace OClearing

/-- The piece fits at `(x, y)` on the matrix `M` (first argument: row). -/
def TFree (W H : ℕ) (M : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  x + 1 < W ∧ y + 1 < H + 2 ∧ ¬ M y x ∧ ¬ M y (x + 1) ∧ ¬ M (y + 1) x ∧ ¬ M (y + 1) (x + 1)

/-- The matrix with the piece at `(x, y)` added. -/
def TAdd (M : ℕ → ℕ → Prop) (x y r c : ℕ) : Prop :=
  M r c ∨ ((r = y ∨ r = y + 1) ∧ (c = x ∨ c = x + 1))

/-- Row `r` is full after adding the piece. -/
def TFull (W : ℕ) (M : ℕ → ℕ → Prop) (x y r : ℕ) : Prop := ∀ c < W, TAdd M x y r c

open Classical in
/-- The number of rows below `r` that survive the lock. -/
noncomputable def TRank (W : ℕ) (M : ℕ → ℕ → Prop) (x y r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, if ¬ TFull W M x y i then 1 else 0

/-- `M'` is the matrix after locking a piece at `(x, y)` and clearing full rows: every surviving
row moves down to its rank, and the rows above the last surviving one are empty. -/
def TStep (W H : ℕ) (M M' : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  (∀ r < H, ¬ TFull W M x y r → ∀ c < W, (M' (TRank W M x y r) c ↔ TAdd M x y r c)) ∧
    ∀ r < H, TRank W M x y H ≤ r → ∀ c < W, ¬ M' r c

/-- `R k` holds only positions reachable in `k` rounds of moves. -/
def TReach (W H : ℕ) (M : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → Prop) (K : ℕ) : Prop :=
  (∀ y < H + 2, ∀ x < W, ¬ R 0 y x) ∧
    ∀ k < K, ∀ y < H + 2, ∀ x < W, R (k + 1) y x → R k y x ∨
      (TFree W H M x y ∧ (y = H ∨ (x + 1 < W ∧ R k y (x + 1)) ∨ (0 < x ∧ R k y (x - 1)) ∨
        (y + 1 < H + 2 ∧ R k (y + 1) x)))

/-- A legal lock at `(x, y)`, reachability being certified by `R`. -/
def TLock (W H : ℕ) (M : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → Prop) (K x y : ℕ) : Prop :=
  y + 1 < H ∧ R K y x ∧ (y = 0 ∨ ¬ TFree W H M x (y - 1))

/-- **The tableau conditions**: `S t` is the matrix after `t` pieces, `R t` certifies the
movement of piece `t`. -/
def Tab (W H N : ℕ) (M0 : ℕ → ℕ → Prop) (S : ℕ → ℕ → ℕ → Prop)
    (R : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ r < H, ∀ c < W, (S 0 r c ↔ M0 r c)) ∧ (∀ r < H, ∀ c < W, ¬ S N r c) ∧
    ∀ t < N, TReach W H (S t) (R t) (W * (H + 2)) ∧
      ∃ x < W, ∃ y < H, TLock W H (S t) (R t) (W * (H + 2)) x y ∧
        TStep W H (S t) (S (t + 1)) x y

/-- The matrix has no cell outside the playfield. -/
def Ranged (W H : ℕ) (M : ℕ → ℕ → Prop) : Prop := ∀ r c, M r c → r < H ∧ c < W

/-- The matrix `M` describes the board `B`. -/
structure Rep (B : Board) (W H : ℕ) (M : ℕ → ℕ → Prop) : Prop where
  W_eq : B.W = W
  H_eq : B.H = H
  len : B.rows.length ≤ H
  sub : ∀ s ∈ B.rows, s ⊆ Finset.range W
  cell : ∀ r c, B.filled c r ↔ M r c

namespace Rep

variable {B : Board} {W H : ℕ} {M : ℕ → ℕ → Prop}

theorem ranged (h : Rep B W H M) : Ranged W H M := by
  intro r c hM
  have hf := (h.cell r c).2 hM
  unfold Board.filled at hf
  have hr : r < B.rows.length := by
    by_contra hr
    rw [List.getD_eq_default _ _ (by omega)] at hf
    simp at hf
  rw [List.getD_eq_getElem _ _ hr] at hf
  exact ⟨by have := h.len; omega, by simpa using h.sub _ (List.getElem_mem hr) hf⟩

theorem free_iff (h : Rep B W H M) (x y : ℕ) : B.Free (x, y) ↔ TFree W H M x y := by
  unfold Board.Free TFree
  rw [h.W_eq, h.H_eq]
  simp only [← h.cell]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3 0 (by omega) 0 (by omega), h3 1 (by omega) 0 (by omega),
      h3 0 (by omega) 1 (by omega), h3 1 (by omega) 1 (by omega)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, fun i hi j hj => ?_⟩
    interval_cases i <;> interval_cases j <;> assumption

theorem isEmpty_iff (h : Rep B W H M) : B.IsEmpty ↔ ∀ r < H, ∀ c < W, ¬ M r c := by
  constructor
  · intro he r _ c _ hM
    have hf := (h.cell r c).2 hM
    unfold Board.filled at hf
    by_cases hr : r < B.rows.length
    · rw [List.getD_eq_getElem _ _ hr, he _ (List.getElem_mem hr)] at hf
      simp at hf
    · rw [List.getD_eq_default _ _ (by omega)] at hf
      simp at hf
  · intro he s hs
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hs
    refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
    have hM := (h.cell r c).1 (by unfold Board.filled; rw [List.getD_eq_getElem _ _ hr]; exact hc)
    exact he r (h.ranged r c hM).1 c (h.ranged r c hM).2 hM

/-- The rounds of moves on the matrix are the rounds of `Board.iter`. -/
theorem iter_succ (h : Rep B W H M) (k x y : ℕ) : (x, y) ∈ B.iter (k + 1) ↔
    (x, y) ∈ B.iter k ∨ (TFree W H M x y ∧ (y = H ∨ (x + 1 < W ∧ (x + 1, y) ∈ B.iter k) ∨
      (0 < x ∧ (x - 1, y) ∈ B.iter k) ∨ (y + 1 < H + 2 ∧ (x, y + 1) ∈ B.iter k))) := by
  have hu : ∀ {x y : ℕ}, (x, y) ∈ B.iter k → x < W ∧ y < H + 2 := by
    intro x y hxy
    have := Board.iter_sub_univ k hxy
    simpa [Board.univ, h.W_eq, h.H_eq] using this
  simp only [Board.iter, Board.next, Finset.mem_union, Finset.mem_filter, h.free_iff, h.H_eq]
  constructor
  · rintro (h1 | ⟨-, hf, h1 | h1 | h1 | h1⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨hf, Or.inl h1⟩
    · exact Or.inr ⟨hf, Or.inr (Or.inl ⟨(hu h1).1, h1⟩)⟩
    · exact Or.inr ⟨hf, Or.inr (Or.inr (Or.inl h1))⟩
    · exact Or.inr ⟨hf, Or.inr (Or.inr (Or.inr ⟨(hu h1).2, h1⟩))⟩
  · rintro (h1 | ⟨hf, h1⟩)
    · exact Or.inl h1
    · refine Or.inr ⟨Board.free_univ ((h.free_iff x y).2 hf), hf, ?_⟩
      rcases h1 with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1.2)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1.2))

theorem reach_sound (h : Rep B W H M) {R : ℕ → ℕ → ℕ → Prop} {K : ℕ} (hR : TReach W H M R K) :
    ∀ k ≤ K, ∀ y < H + 2, ∀ x < W, R k y x → (x, y) ∈ B.iter k := by
  intro k
  induction k with
  | zero => intro _ y hy x hx hr; exact absurd hr (hR.1 y hy x hx)
  | succ k ih =>
    intro hk y hy x hx hr
    have ih := ih (by omega)
    rw [h.iter_succ]
    rcases hR.2 k (by omega) y hy x hx hr with h1 | ⟨hf, h1 | h1 | h1 | h1⟩
    · exact Or.inl (ih y hy x hx h1)
    · exact Or.inr ⟨hf, Or.inl h1⟩
    · exact Or.inr ⟨hf, Or.inr (Or.inl ⟨h1.1, ih _ hy _ h1.1 h1.2⟩)⟩
    · exact Or.inr ⟨hf, Or.inr (Or.inr (Or.inl ⟨h1.1, ih _ hy _ (by omega) h1.2⟩))⟩
    · exact Or.inr ⟨hf, Or.inr (Or.inr (Or.inr ⟨h1.1, ih _ h1.1 _ hx h1.2⟩))⟩

theorem reach_complete (h : Rep B W H M) (K : ℕ) :
    TReach W H M (fun k y x => (x, y) ∈ B.iter k) K :=
  ⟨fun _ _ _ _ => by simp [Board.iter], fun k _ y _ x _ hr => (h.iter_succ k x y).1 hr⟩

theorem card_univ (h : Rep B W H M) : B.univ.card = W * (H + 2) := by
  simp [Board.univ, h.W_eq, h.H_eq]

theorem lock_sound (h : Rep B W H M) {R : ℕ → ℕ → ℕ → Prop} {x y : ℕ}
    (hR : TReach W H M R (W * (H + 2))) (hx : x < W)
    (hl : TLock W H M R (W * (H + 2)) x y) : B.Lock (x, y) := by
  obtain ⟨h1, h2, h3⟩ := hl
  refine ⟨Board.mem_reachSet.1 ?_, ?_, by rw [h.H_eq]; exact h1⟩
  · unfold Board.reachSet
    rw [h.card_univ]
    exact h.reach_sound hR _ le_rfl y (by omega) x hx h2
  · rwa [h.free_iff]

theorem lock_complete (h : Rep B W H M) {x y : ℕ} (hl : B.Lock (x, y)) :
    x < W ∧ y < H ∧ TLock W H M (fun k y x => (x, y) ∈ B.iter k) (W * (H + 2)) x y := by
  obtain ⟨h1, h2, h3⟩ := hl
  have hf := (h.free_iff x y).1 h1.free
  rw [h.H_eq] at h3
  simp only at h3
  refine ⟨by have := hf.1; omega, by omega, h3, ?_, by rwa [h.free_iff] at h2⟩
  have := Board.mem_reachSet.2 h1
  unfold Board.reachSet at this
  rwa [h.card_univ] at this

end Rep

/-! ## Locking and row clearing -/

section Filter

variable {α : Type} (P : α → Bool)

/-- The `i`-th element of a list, if it satisfies `P`, sits in the filtered list at the position
counting its predecessors that satisfy `P`. -/
theorem getElem?_filter_countP (l : List α) (i : ℕ) (hi : i < l.length) (hP : P l[i] = true) :
    (l.filter P)[(l.take i).countP P]? = some l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp only [List.getElem_cons_zero] at hP; simp [hP]
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getElem_cons_succ] at hP
      by_cases ha : P a = true
      · simpa [ha] using ih i hi hP
      · simpa [ha] using ih i hi hP

end Filter

open Classical in
theorem TRank_succ (W : ℕ) (M : ℕ → ℕ → Prop) (x y r : ℕ) :
    TRank W M x y (r + 1) = TRank W M x y r + if ¬ TFull W M x y r then 1 else 0 :=
  Finset.sum_range_succ _ _

theorem TRank_le (W : ℕ) (M : ℕ → ℕ → Prop) (x y r : ℕ) : TRank W M x y r ≤ r := by
  induction r with
  | zero => simp [TRank]
  | succ r ih => rw [TRank_succ]; split <;> omega

theorem TRank_mono (W : ℕ) (M : ℕ → ℕ → Prop) (x y : ℕ) {r r' : ℕ} (h : r ≤ r') :
    TRank W M x y r ≤ TRank W M x y r' := by
  induction r' with
  | zero => obtain rfl : r = 0 := by omega
            exact le_rfl
  | succ r' ih =>
    rcases Nat.lt_or_ge r (r' + 1) with h1 | h1
    · have := ih (by omega); rw [TRank_succ]; omega
    · obtain rfl : r = r' + 1 := by omega
      exact le_rfl

/-- Every value below the number of surviving rows is the rank of a surviving row. -/
theorem exists_rank (W : ℕ) (M : ℕ → ℕ → Prop) (x y : ℕ) {H r : ℕ} (h : r < TRank W M x y H) :
    ∃ r0 < H, ¬ TFull W M x y r0 ∧ TRank W M x y r0 = r := by
  induction H with
  | zero => simp [TRank] at h
  | succ H ih =>
    rw [TRank_succ] at h
    by_cases h1 : r < TRank W M x y H
    · obtain ⟨r0, h2, h3⟩ := ih h1
      exact ⟨r0, by omega, h3⟩
    · split at h
      · rename_i hf; exact ⟨H, by omega, hf, by omega⟩
      · omega

/-- The conditions determine the next matrix. -/
theorem TStep.unique {W H x y : ℕ} {M M1 M2 : ℕ → ℕ → Prop} (h1 : TStep W H M M1 x y)
    (h2 : TStep W H M M2 x y) (r1 : Ranged W H M1) (r2 : Ranged W H M2) (r c : ℕ) :
    M1 r c ↔ M2 r c := by
  by_cases hr : r < H ∧ c < W
  · by_cases hk : r < TRank W M x y H
    · obtain ⟨r0, h3, h4, rfl⟩ := exists_rank W M x y hk
      exact (h1.1 r0 h3 h4 c hr.2).trans (h2.1 r0 h3 h4 c hr.2).symm
    · exact iff_of_false (h1.2 r hr.1 (by omega) c hr.2) (h2.2 r hr.1 (by omega) c hr.2)
  · exact iff_of_false (fun h => hr (r1 r c h)) (fun h => hr (r2 r c h))

/-- The rows after adding the piece and before clearing. -/
def Board.added (B : Board) (p : ℕ × ℕ) : List (Finset ℕ) :=
  (B.rows ++ List.replicate (p.2 + 2 - B.rows.length) ∅).mapIdx fun r s =>
    if r = p.2 ∨ r = p.2 + 1 then s ∪ {p.1, p.1 + 1} else s

theorem Board.place_rows (B : Board) (p : ℕ × ℕ) :
    (B.place p).rows = (B.added p).filter fun s => ¬ full B.W s := rfl

theorem Board.added_length (B : Board) (p : ℕ × ℕ) :
    (B.added p).length = max B.rows.length (p.2 + 2) := by
  simp [Board.added]; omega

section Place

variable {B : Board} {W H : ℕ} {M : ℕ → ℕ → Prop} {x y : ℕ}

theorem Rep.added_cell (h : Rep B W H M) (r c : ℕ) (hr : r < (B.added (x, y)).length) :
    c ∈ (B.added (x, y))[r] ↔ TAdd M x y r c := by
  have hcell := h.cell r c
  unfold Board.filled at hcell
  have hpad : c ∈ (B.rows ++ List.replicate (y + 2 - B.rows.length) ∅)[r]'(by
      simpa [Board.added] using hr) ↔ M r c := by
    rw [← hcell, List.getElem_append]
    split
    · rename_i h1; rw [List.getD_eq_getElem _ _ h1]
    · rename_i h1; rw [List.getD_eq_default _ _ (by omega), List.getElem_replicate]
  unfold TAdd
  rw [← hpad]
  simp only [Board.added, List.getElem_mapIdx]
  split
  · rename_i h1; simp [h1]; tauto
  · rename_i h1; simp [h1]

theorem Rep.added_full (h : Rep B W H M) (r : ℕ) (hr : r < (B.added (x, y)).length) :
    full W (B.added (x, y))[r] ↔ TFull W M x y r := by
  unfold full TFull
  constructor
  · intro h1 c hc; exact (h.added_cell r c hr).1 (h1 (Finset.mem_range.2 hc))
  · intro h1 c hc; exact (h.added_cell r c hr).2 (h1 c (Finset.mem_range.1 hc))

/-- Above the added rows nothing is filled. -/
theorem Rep.added_none (h : Rep B W H M) {r : ℕ} (hr : (B.added (x, y)).length ≤ r) (c : ℕ) :
    ¬ TAdd M x y r c := by
  rw [Board.added_length] at hr
  simp only at hr
  rintro (h1 | h1)
  · have := (h.cell r c).2 h1
    unfold Board.filled at this
    rw [List.getD_eq_default _ _ (by omega)] at this
    simp at this
  · omega

theorem Rep.rank_eq (h : Rep B W H M) (r : ℕ) (hr : r ≤ (B.added (x, y)).length) :
    TRank W M x y r = ((B.added (x, y)).take r).countP fun s => ¬ full B.W s := by
  induction r with
  | zero => simp [TRank]
  | succ r ih =>
    have hr' : r < (B.added (x, y)).length := by omega
    rw [TRank_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hr',
      List.countP_append]
    have := h.added_full (x := x) (y := y) r hr'
    by_cases hf : TFull W M x y r
    · simp [hf, this.2 hf, h.W_eq]
    · simp [hf, mt this.1 hf, h.W_eq]

/-- The board after a lock satisfies the conditions. -/
theorem Rep.place_step (h : Rep B W H M) (_hy : y + 1 < H) :
    TStep W H M (fun r c => (B.place (x, y)).filled c r) x y := by
  have hlen : ∀ {r c : ℕ}, ((B.added (x, y)).filter fun s => ¬ full B.W s).length ≤ r →
      ¬ (B.place (x, y)).filled c r := by
    intro r c hr
    unfold Board.filled
    rw [Board.place_rows, List.getD_eq_default _ _ hr]
    simp
  have htot : ((B.added (x, y)).filter fun s => ¬ full B.W s).length =
      TRank W M x y (B.added (x, y)).length := by
    rw [h.rank_eq _ le_rfl, List.take_length, List.countP_eq_length_filter]
  constructor
  · intro r _ hf c _
    by_cases hl : r < (B.added (x, y)).length
    · have hP : (fun s => decide ¬ full B.W s) (B.added (x, y))[r] = true := by
        simp only [decide_eq_true_eq, h.W_eq, h.added_full r hl]; exact hf
      have := getElem?_filter_countP (fun s => decide ¬ full B.W s) _ r hl hP
      simp only [Board.filled]
      rw [Board.place_rows, h.rank_eq r hl.le, List.getD_eq_getElem?_getD, this]
      exact h.added_cell r c hl
    · refine iff_of_false (hlen ?_) (h.added_none (by omega) c)
      rw [htot]; exact TRank_mono _ _ _ _ (by omega)
  · intro r _ hr c _
    refine hlen ?_
    rw [htot]
    refine le_trans (TRank_mono _ _ _ _ ?_) hr
    rw [Board.added_length]
    have := h.len
    simp only; omega

theorem Rep.place_rep (h : Rep B W H M) (hx : x + 1 < W) (hy : y + 1 < H) :
    Rep (B.place (x, y)) W H (fun r c => (B.place (x, y)).filled c r) := by
  refine ⟨h.W_eq, h.H_eq, ?_, ?_, fun _ _ => Iff.rfl⟩
  · rw [Board.place_rows]
    refine (List.length_filter_le _ _).trans ?_
    rw [Board.added_length]
    have := h.len
    simp only; omega
  · intro s hs c hc
    rw [Board.place_rows] at hs
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_filter hs)
    rcases (h.added_cell r c hr).1 hc with h1 | h1
    · exact Finset.mem_range.2 (h.ranged r c h1).2
    · exact Finset.mem_range.2 (by omega)

/-- **Row clearing on matrices is row clearing on boards.** -/
theorem Rep.place_of_step (h : Rep B W H M) {M' : ℕ → ℕ → Prop} (hx : x + 1 < W)
    (hy : y + 1 < H) (hs : TStep W H M M' x y) (hr : Ranged W H M') :
    Rep (B.place (x, y)) W H M' := by
  have h1 := h.place_rep hx hy
  exact ⟨h1.W_eq, h1.H_eq, h1.len, h1.sub, fun r c =>
    (h.place_step hy).unique hs h1.ranged hr r c⟩

end Place

/-! ## Plays -/

theorem Rep.congr {B : Board} {W H : ℕ} {M M' : ℕ → ℕ → Prop} (h : Rep B W H M)
    (hM : ∀ r < H, ∀ c < W, (M' r c ↔ M r c)) (hr : Ranged W H M') : Rep B W H M' := by
  refine ⟨h.W_eq, h.H_eq, h.len, h.sub, fun r c => (h.cell r c).trans ?_⟩
  constructor
  · intro h1; have := h.ranged r c h1; exact (hM r this.1 c this.2).2 h1
  · intro h1; have := hr r c h1; exact (hM r this.1 c this.2).1 h1

theorem tab_sound {W H N : ℕ} {M0 : ℕ → ℕ → Prop} {S : ℕ → ℕ → ℕ → Prop}
    {R : ℕ → ℕ → ℕ → ℕ → Prop} (hS : ∀ t ≤ N, Ranged W H (S t)) (h : Tab W H N M0 S R) :
    ∀ n ≤ N, ∀ B : Board, Rep B W H (S (N - n)) → Clearable B n := by
  intro n
  induction n with
  | zero =>
    intro _ B hB
    exact ⟨B, .nil B, hB.isEmpty_iff.2 h.2.1⟩
  | succ n ih =>
    intro hn B hB
    obtain ⟨hR, x, hx, y, hy, hl, hs⟩ := h.2.2 (N - (n + 1)) (by omega)
    have hlock := hB.lock_sound hR hx hl
    have hf := (hB.free_iff x y).1 hlock.1.free
    rw [show N - (n + 1) + 1 = N - n by omega] at hs
    obtain ⟨B', hp, he⟩ := ih (by omega) _ (hB.place_of_step hf.1 hl.1 hs (hS _ (by omega)))
    exact ⟨B', .cons (x, y) hlock hp, he⟩

/-- The boards of a play. -/
theorem Plays.boards {B B' : Board} {N : ℕ} (h : Plays B N B') : ∃ bs : ℕ → Board,
    bs 0 = B ∧ bs N = B' ∧ ∀ t < N, ∃ p, (bs t).Lock p ∧ bs (t + 1) = (bs t).place p := by
  induction h with
  | nil B => exact ⟨fun _ => B, rfl, rfl, fun t ht => by omega⟩
  | @cons B B' n p hp _ ih =>
    obtain ⟨bs, h0, hn, hs⟩ := ih
    refine ⟨fun t => Nat.casesOn t B bs, rfl, hn, fun t ht => ?_⟩
    cases t with
    | zero => exact ⟨p, hp, h0⟩
    | succ t => exact hs t (by omega)

theorem tab_complete {W H N : ℕ} {M0 : ℕ → ℕ → Prop} {B : Board} (hB : Rep B W H M0)
    (h : Clearable B N) : ∃ S R, (∀ t ≤ N, Ranged W H (S t)) ∧ Tab W H N M0 S R := by
  obtain ⟨B', hp, he⟩ := h
  obtain ⟨bs, h0, hN, hs⟩ := hp.boards
  have hrep : ∀ t ≤ N, Rep (bs t) W H fun r c => (bs t).filled c r := by
    intro t
    induction t with
    | zero => intro _; rw [h0]; exact ⟨hB.W_eq, hB.H_eq, hB.len, hB.sub, fun _ _ => Iff.rfl⟩
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      obtain ⟨⟨x, y⟩, hl, hbs⟩ := hs t (by omega)
      have hf := (ih.free_iff x y).1 hl.1.free
      rw [hbs]
      exact ih.place_rep hf.1 (ih.lock_complete hl).2.2.1
  refine ⟨fun t r c => (bs t).filled c r, fun t k y x => (x, y) ∈ (bs t).iter k,
    fun t ht => (hrep t ht).ranged, ?_, ?_, ?_⟩
  · intro r _ c _; simp only [h0]; exact hB.cell r c
  · have := (hrep N le_rfl).isEmpty_iff.1 (by rw [hN]; exact he)
    exact this
  · intro t ht
    have hr := hrep t (by omega)
    obtain ⟨⟨x, y⟩, hl, hbs⟩ := hs t ht
    obtain ⟨hx, hy, hl'⟩ := hr.lock_complete hl
    refine ⟨hr.reach_complete _, x, hx, y, hy, hl', ?_⟩
    simp only [hbs]
    exact hr.place_step hl'.1

/-- **Clearing plays are exactly tableaux.** -/
theorem clearable_iff_tab {W H N : ℕ} {M0 : ℕ → ℕ → Prop} {B : Board} (hB : Rep B W H M0) :
    Clearable B N ↔ ∃ S R, (∀ t ≤ N, Ranged W H (S t)) ∧ Tab W H N M0 S R := by
  refine ⟨tab_complete hB, fun ⟨S, R, hS, h⟩ => ?_⟩
  refine tab_sound hS h N le_rfl B ?_
  rw [Nat.sub_self]
  exact hB.congr h.1 (hS 0 (Nat.zero_le _))

end OClearing
