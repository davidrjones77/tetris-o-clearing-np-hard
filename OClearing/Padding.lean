import OClearing.Variants

/-!
# Extra empty rows at the top

`B.raise k` is the board `B` with a playfield that is `k` rows higher; the new rows are empty and
the spawn rows move up. On the boards of the reduction this changes nothing: a clearing play never
locks in a row that started empty, and every piece passes through the old spawn level.
-/

namespace OClearing

namespace Board

variable (B : Board)

/-- The board with `k` more empty playfield rows at the top. -/
def raise (k : ℕ) : Board := { B with H := B.H + k }

variable {B}

theorem raise_place (k : ℕ) (p : ℕ × ℕ) : (B.raise k).place p = (B.place p).raise k := rfl

theorem Free.raise {p : ℕ × ℕ} (h : B.Free p) (k : ℕ) : (B.raise k).Free p :=
  ⟨h.1, by have := h.2.1; show p.2 + 1 < B.H + k + 2; omega, h.2.2⟩

theorem Free.of_raise {k : ℕ} {p : ℕ × ℕ} (h : (B.raise k).Free p) (hp : p.2 ≤ B.H) : B.Free p :=
  ⟨h.1, by omega, h.2.2⟩

/-- From the new spawn level a piece descends to any level from the old spawn level on. -/
theorem raise_descend (hT : B.TopEmpty) {x : ℕ} (hx : x + 1 < B.W) (k : ℕ) :
    ∀ d ≤ k, (B.raise k).Reach (x, B.H + (k - d)) := by
  have hf : ∀ j ≤ k, (B.raise k).Free (x, B.H + j) := fun j hj =>
    ⟨hx, by show B.H + j + 1 < B.H + k + 2; omega, fun i _ l _ => hT _ _ (by simp only; omega)⟩
  intro d
  induction d with
  | zero => intro _; exact .spawn x (hf k le_rfl)
  | succ d ih =>
    intro hd
    refine .down ?_ (hf _ (by omega))
    rw [show B.H + (k - (d + 1)) + 1 = B.H + (k - d) by omega]
    exact ih (by omega)

theorem Reach.raise (hT : B.TopEmpty) (k : ℕ) {p : ℕ × ℕ} (h : B.Reach p) :
    (B.raise k).Reach p := by
  induction h with
  | spawn x hf => simpa using raise_descend hT hf.1 k k le_rfl
  | left _ hf ih => exact .left ih (hf.raise k)
  | right _ hf ih => exact .right ih (hf.raise k)
  | down _ hf ih => exact .down ih (hf.raise k)

/-- Below the old spawn level nothing new is reachable. -/
theorem Reach.of_raise (hT : B.TopEmpty) {k : ℕ} {p : ℕ × ℕ} (h : (B.raise k).Reach p) :
    p.2 ≤ B.H → B.Reach p := by
  induction h with
  | spawn x hf =>
    intro hp
    obtain rfl : k = 0 := by change B.H + k ≤ B.H at hp; omega
    exact .spawn x hf
  | left _ hf ih => intro hp; exact .left (ih hp) (hf.of_raise hp)
  | right _ hf ih => intro hp; exact .right (ih hp) (hf.of_raise hp)
  | @down x y _ hf ih =>
    intro hp
    simp only at hp
    rcases Nat.lt_or_ge y B.H with h1 | h1
    · exact .down (ih h1) (hf.of_raise hp)
    · obtain rfl : y = B.H := by omega
      exact .spawn x (free_top hT hf.1)

/-- Locks inside the old playfield are the same on both boards. -/
theorem lock_raise_iff (hT : B.TopEmpty) {k : ℕ} {p : ℕ × ℕ} (hp : p.2 + 1 < B.H) :
    (B.raise k).Lock p ↔ B.Lock p := by
  have hf : (B.raise k).Free (p.1, p.2 - 1) ↔ B.Free (p.1, p.2 - 1) :=
    ⟨fun h => h.of_raise (by simp only; omega), fun h => h.raise k⟩
  unfold Lock
  rw [hf]
  exact ⟨fun h => ⟨h.1.of_raise hT (by omega), h.2.1, hp⟩,
    fun h => ⟨h.1.raise hT k, h.2.1, by show p.2 + 1 < B.H + k; omega⟩⟩

theorem length_place_le {p : ℕ × ℕ} (hl : B.rows.length ≤ B.H) (hp : p.2 + 1 < B.H) :
    (B.place p).rows.length ≤ (B.place p).H := by
  have := B.length_place p
  show (B.place p).rows.length ≤ B.H
  omega

end Board

theorem Plays.raise {B B' : Board} {n : ℕ} (h : Plays B n B') (hl : B.rows.length ≤ B.H) (k : ℕ) :
    Plays (B.raise k) n (B'.raise k) := by
  induction h with
  | nil B => exact .nil _
  | cons p hlock _ ih =>
    exact .cons p ((Board.lock_raise_iff (Board.topEmpty_of_length hl) hlock.2.2).2 hlock)
      (ih (Board.length_place_le hl hlock.2.2))

/-- Every play is a play in which the placements are merely free. -/
theorem Plays.liftF {B B' : Board} {n : ℕ} (h : Plays B n B') (L : LBoard) (hL : L.toBoard = B) :
    ∃ L', LPlaysF L n L' ∧ L'.toBoard = B' := by
  induction h generalizing L with
  | nil B => exact ⟨L, .nil L, hL⟩
  | cons p hlock _ ih =>
    subst hL
    obtain ⟨L', hp, h'⟩ := ih (L.place p) (L.toBoard_place p)
    exact ⟨L', .cons p hlock.1.free hp, h'⟩

/-- A clearing play on the higher board is a clearing play on the original one, for a labelled
board of odd width whose rows lie in the original playfield. -/
theorem Plays.of_raise {k n : ℕ} {B1 B' : Board} (h : Plays B1 n B') (hE : B'.IsEmpty)
    (B : Board) (hB : B1 = B.raise k) (hl : B.rows.length ≤ B.H) (L : LBoard)
    (hL : L.toBoard = B1) (hI : L.Inv) (hW : Odd L.W) :
    ∃ B2, Plays B n B2 ∧ B2.IsEmpty := by
  induction h generalizing B L with
  | nil B1 => subst hB; exact ⟨B, .nil B, hE⟩
  | cons p hlock hrest ih =>
    subst hL
    obtain ⟨L', hL', hL'B⟩ := hrest.liftF (L.place p) (L.toBoard_place p)
    have hf := hlock.1.free
    obtain ⟨hy, -⟩ := LBoard.LPlaysF.first_labelled hf hL' hI hW (hL'B ▸ hE) (r := p.2 + 1)
      (Or.inr rfl)
    have hlen : L.rows.length = B.rows.length := by
      have := congrArg (fun B : Board => B.rows.length) hB
      simpa [LBoard.toBoard, Board.raise] using this
    have hp : p.2 + 1 < B.H := by omega
    obtain ⟨B2, h2, hE2⟩ := ih hE (B.place p) (by rw [hB]; rfl) (Board.length_place_le hl hp)
      (L.place p) (L.toBoard_place p) (hI.place hf) hW
    rw [hB, Board.lock_raise_iff (Board.topEmpty_of_length hl) hp] at hlock
    exact ⟨B2, .cons p hlock h2, hE2⟩

/-- **Empty rows at the top do not matter** on the boards of the reduction. -/
theorem MCNF.clearable_raise_iff (φ : MCNF) (k N : ℕ) :
    Clearable (φ.board.raise k) N ↔ Clearable φ.board N := by
  constructor
  · rintro ⟨B', h, hE⟩
    refine h.of_raise hE φ.board rfl φ.board_length { φ.lboard with H := φ.lboard.H + k } ?_
      ⟨φ.lboard_inv.1, φ.lboard_inv.2⟩ φ.odd_width
    rw [← φ.toBoard_lboard]; rfl
  · rintro ⟨B', h, hE⟩
    exact ⟨B'.raise k, h.raise φ.board_length k, hE⟩

end OClearing
