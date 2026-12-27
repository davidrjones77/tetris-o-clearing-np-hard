import OClearing.Main

/-!
# Variants of the rules

The theorem holds unchanged for
* a fixed spawn column (or any set of allowed spawn columns),
* any loss rule at least as permissive as ours (for instance MIT's "lock above a certain height",
  a lock-out only when the piece is entirely above the playfield, or no height limit at all),
* clearing after *some* number of pieces instead of exactly `count`.

The reason is that on the reduction's boards (odd width) a cell placed in a row that started
empty can never be cleared, so a clearing play never uses the extra freedom.
-/

namespace OClearing

namespace Board

variable (B : Board)

/-- Reachability when a piece may spawn only at columns satisfying `S`. -/
inductive ReachS (S : ℕ → Prop) : ℕ × ℕ → Prop
  | spawn (x : ℕ) : S x → B.Free (x, B.H) → ReachS S (x, B.H)
  | left {x y : ℕ} : ReachS S (x + 1, y) → B.Free (x, y) → ReachS S (x, y)
  | right {x y : ℕ} : ReachS S (x, y) → B.Free (x + 1, y) → ReachS S (x + 1, y)
  | down {x y : ℕ} : ReachS S (x, y + 1) → B.Free (x, y) → ReachS S (x, y)

/-- A lock under spawn rule `S` and loss rule `ok`. -/
def LockV (S : ℕ → Prop) (ok : Board → ℕ × ℕ → Prop) (p : ℕ × ℕ) : Prop :=
  B.ReachS S p ∧ (p.2 = 0 ∨ ¬ B.Free (p.1, p.2 - 1)) ∧ ok B p

variable {B}

theorem ReachS.free {S : ℕ → Prop} {p : ℕ × ℕ} (h : B.ReachS S p) : B.Free p := by
  cases h <;> assumption

theorem ReachS.reach {S : ℕ → Prop} {p : ℕ × ℕ} (h : B.ReachS S p) : B.Reach p := by
  induction h with
  | spawn x _ hf => exact .spawn x hf
  | left _ hf ih => exact .left ih hf
  | right _ hf ih => exact .right ih hf
  | down _ hf ih => exact .down ih hf

/-- Rows from `H` up are empty. -/
def TopEmpty : Prop := ∀ c r, B.H ≤ r → ¬ B.filled c r

theorem free_top (hT : B.TopEmpty) {x : ℕ} (hx : x + 1 < B.W) : B.Free (x, B.H) :=
  ⟨hx, by omega, fun i _ j _ => hT _ _ (by omega)⟩

theorem ReachS.slide {S : ℕ → Prop} (hT : B.TopEmpty) {a : ℕ} (ha : B.ReachS S (a, B.H)) :
    ∀ b, b + 1 < B.W → B.ReachS S (b, B.H) := by
  have hr : ∀ d, a + d + 1 < B.W → B.ReachS S (a + d, B.H) := by
    intro d; induction d with
    | zero => intro _; simpa using ha
    | succ d ih => intro h; exact .right (ih (by omega)) (free_top hT (by omega))
  have hl : ∀ d, d ≤ a → B.ReachS S (a - d, B.H) := by
    intro d; induction d with
    | zero => intro _; simpa using ha
    | succ d ih =>
      intro h
      have := ih (by omega)
      rw [show a - d = a - (d + 1) + 1 by omega] at this
      exact .left this (free_top hT (by have := this.free.1; omega))
  intro b hb
  rcases Nat.le_total a b with h | h
  · have := hr (b - a) (by omega); rwa [show a + (b - a) = b by omega] at this
  · have := hl (a - b) (by omega); rwa [show a - (a - b) = b by omega] at this

theorem Reach.reachS {S : ℕ → Prop} (hT : B.TopEmpty) {x0 : ℕ} (hS : S x0) (hx0 : x0 + 1 < B.W)
    {p : ℕ × ℕ} (h : B.Reach p) : B.ReachS S p := by
  induction h with
  | spawn x hf => exact (ReachS.spawn x0 hS (free_top hT hx0)).slide hT x hf.1
  | left _ hf ih => exact .left ih hf
  | right _ hf ih => exact .right ih hf
  | down _ hf ih => exact .down ih hf

theorem topEmpty_of_length (h : B.rows.length ≤ B.H) : B.TopEmpty := by
  intro c r hr hf
  unfold filled at hf
  rw [List.getD_eq_default _ _ (by omega)] at hf
  simp at hf

theorem length_place (p : ℕ × ℕ) : (B.place p).rows.length ≤ max B.rows.length (p.2 + 2) := by
  unfold place
  simp only
  refine (List.length_filter_le _ _).trans ?_
  simp; omega

end Board

/-- Plays under spawn rule `S` and loss rule `ok`. -/
inductive PlaysV (S : ℕ → Prop) (ok : Board → ℕ × ℕ → Prop) : Board → ℕ → Board → Prop
  | nil (B : Board) : PlaysV S ok B 0 B
  | cons {B B' : Board} {n : ℕ} (p : ℕ × ℕ) :
      B.LockV S ok p → PlaysV S ok (B.place p) n B' → PlaysV S ok B (n + 1) B'

/-- Clearing under spawn rule `S` and loss rule `ok`. -/
def ClearableV (S : ℕ → Prop) (ok : Board → ℕ × ℕ → Prop) (B : Board) (N : ℕ) : Prop :=
  ∃ B', PlaysV S ok B N B' ∧ B'.IsEmpty

/-- Our plays are plays under any more permissive rules. -/
theorem Plays.toV {S : ℕ → Prop} {ok : Board → ℕ × ℕ → Prop}
    (hok : ∀ (B : Board) (p : ℕ × ℕ), p.2 + 1 < B.H → ok B p) {x0 : ℕ} (hS : S x0)
    {B B' : Board} {n : ℕ} (h : Plays B n B') (hx0 : x0 + 1 < B.W) (hl : B.rows.length ≤ B.H) :
    PlaysV S ok B n B' := by
  induction h with
  | nil B => exact .nil B
  | @cons B _ _ p hlock _ ih =>
    refine .cons p ⟨hlock.1.reachS (Board.topEmpty_of_length hl) hS hx0, hlock.2.1, hok _ _ hlock.2.2⟩
      (ih hx0 ?_)
    have := B.length_place p
    show (B.place p).rows.length ≤ B.H
    have := hlock.2.2; omega

/-! Labelled plays that only require free positions. -/

/-- Labelled plays in which every placement is merely at a free position. -/
inductive LPlaysF : LBoard → ℕ → LBoard → Prop
  | nil (L : LBoard) : LPlaysF L 0 L
  | cons {L L' : LBoard} {n : ℕ} (p : ℕ × ℕ) :
      L.toBoard.Free p → LPlaysF (L.place p) n L' → LPlaysF L (n + 1) L'

theorem PlaysV.liftF {S : ℕ → Prop} {ok : Board → ℕ × ℕ → Prop} {B B' : Board} {n : ℕ}
    (h : PlaysV S ok B n B') (L : LBoard) (hL : L.toBoard = B) :
    ∃ L', LPlaysF L n L' ∧ L'.toBoard = B' := by
  induction h generalizing L with
  | nil B => exact ⟨L, .nil L, hL⟩
  | cons p hlock _ ih =>
    subst hL
    obtain ⟨L', hp, h'⟩ := ih (L.place p) (L.toBoard_place p)
    exact ⟨L', .cons p hlock.1.free hp, h'⟩

namespace LBoard

theorem LPlaysF.not_stuck {L L' : LBoard} {n : ℕ} (h : LPlaysF L n L') (hI : L.Inv) (hW : Odd L.W)
    (hE : L'.toBoard.IsEmpty) : ¬ L.Stuck := by
  induction h with
  | nil L => exact not_stuck_of_empty hE
  | cons p hf _ ih =>
    intro hS
    exact ih (hI.place hf) hW hE (hS.place hI hW hf)

theorem LPlaysF.first_labelled {L L' : LBoard} {n : ℕ} {p : ℕ × ℕ}
    (hf : L.toBoard.Free p) (h : LPlaysF (L.place p) n L') (hI : L.Inv) (hW : Odd L.W)
    (hE : L'.toBoard.IsEmpty) {r : ℕ} (hr : r = p.2 ∨ r = p.2 + 1) :
    ∃ hl : r < L.rows.length, (L.rows[r]).1 ≠ none := by
  have hi : r < (L.padded p.2).length := by have := L.length_padded p.2; omega
  by_contra hc
  have hn : ((L.padded p.2)[r]).1 = none := by
    by_cases hl : r < L.rows.length
    · rw [L.padded_lt hl]; by_contra h'; exact hc ⟨hl, h'⟩
    · rw [L.padded_ge (by omega)]
  have hn' : (upd p r (L.padded p.2)[r]).1 = none := by unfold upd; simp [hr, hn]
  refine LPlaysF.not_stuck h (hI.place hf) hW hE ⟨_, upd_mem_place hI hW hf hi hn', hn', ?_⟩
  unfold upd; simp [hr]

end LBoard

/-- A clearing play under more permissive rules, from a labelled board of odd width whose rows
all lie in the playfield, is a play under our rules. -/
theorem PlaysV.toPlays {S : ℕ → Prop} {ok : Board → ℕ × ℕ → Prop} {B B' : Board} {n : ℕ}
    (h : PlaysV S ok B n B') (hE : B'.IsEmpty) (L : LBoard) (hL : L.toBoard = B) (hI : L.Inv)
    (hW : Odd L.W) (hl : L.rows.length ≤ L.H) : Plays B n B' := by
  induction h generalizing L with
  | nil B => exact .nil B
  | cons p hlock hrest ih =>
    subst hL
    obtain ⟨L', hL', hL'B⟩ := hrest.liftF (L.place p) (L.toBoard_place p)
    have hf := hlock.1.free
    obtain ⟨hy, -⟩ := LBoard.LPlaysF.first_labelled hf hL' hI hW (hL'B ▸ hE) (r := p.2 + 1) (Or.inr rfl)
    have hlock' : L.toBoard.Lock p := ⟨hlock.1.reach, hlock.2.1, by show p.2 + 1 < L.H; omega⟩
    refine .cons p hlock' (ih hE (L.place p) (L.toBoard_place p) (hI.place hf) hW ?_)
    have h1 := L.toBoard.length_place p
    have h2 : (L.place p).rows.length = (L.toBoard.place p).rows.length := by
      rw [← L.toBoard_place p]; simp [LBoard.toBoard]
    have h3 : L.toBoard.rows.length = L.rows.length := by simp [LBoard.toBoard]
    show (L.place p).rows.length ≤ L.H
    rw [h2]; rw [h3] at h1; omega

namespace MCNF

variable (φ : MCNF)

theorem board_length : φ.board.rows.length ≤ φ.board.H := by simp [board]

/-- **Model robustness.** For any set of allowed spawn columns containing a column inside the
board, and any loss rule that allows at least the locks inside the playfield, clearing the
reduction's board with `N` pieces is the same question as under our rules. -/
theorem clearableV_iff {S : ℕ → Prop} {ok : Board → ℕ × ℕ → Prop}
    (hok : ∀ (B : Board) (p : ℕ × ℕ), p.2 + 1 < B.H → ok B p) {x0 : ℕ} (hS : S x0)
    (hx0 : x0 + 1 < φ.width) (N : ℕ) :
    ClearableV S ok φ.board N ↔ Clearable φ.board N := by
  constructor
  · rintro ⟨B', h, hE⟩
    exact ⟨B', h.toPlays hE φ.lboard φ.toBoard_lboard φ.lboard_inv φ.odd_width (by simp [lboard]), hE⟩
  · rintro ⟨B', h, hE⟩
    exact ⟨B', h.toV hok hS hx0 φ.board_length, hE⟩

end MCNF

/-- **Eventual clearing**: some number of pieces empties the board iff `φ` is satisfiable. -/
theorem reduction_eventual (φ : MCNF) (hφ : φ.WF) : φ.Sat ↔ ∃ N, Clearable φ.board N :=
  ⟨fun h => ⟨_, complete φ hφ h⟩, fun ⟨_, h⟩ => φ.sound_of_clearable h⟩

/-- **The reduction under variant rules**: any spawn rule allowing some column of the board,
any loss rule at least as permissive as ours, exactly `count` pieces or any number. -/
theorem reductionV (φ : MCNF) (hφ : φ.WF) {S : ℕ → Prop} {ok : Board → ℕ × ℕ → Prop}
    (hok : ∀ (B : Board) (p : ℕ × ℕ), p.2 + 1 < B.H → ok B p) {x0 : ℕ} (hS : S x0)
    (hx0 : x0 + 1 < φ.width) :
    (φ.Sat ↔ ClearableV S ok φ.board φ.count) ∧ (φ.Sat ↔ ∃ N, ClearableV S ok φ.board N) := by
  refine ⟨by rw [φ.clearableV_iff hok hS hx0]; exact reduction φ hφ, ?_⟩
  simp only [φ.clearableV_iff hok hS hx0]
  exact reduction_eventual φ hφ

/-- Example: one fixed spawn column and no height limit at all on locks (the most permissive
loss rule), with clearing after any number of pieces. -/
example (φ : MCNF) (hφ : φ.WF) :
    φ.Sat ↔ ∃ N, ClearableV (· = 0) (fun _ _ => True) φ.board N :=
  (reductionV φ hφ (S := (· = 0)) (fun _ _ _ => trivial) (x0 := 0) rfl (by unfold MCNF.width; omega)).2

end OClearing
