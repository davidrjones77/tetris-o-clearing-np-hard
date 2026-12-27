import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Range
import Mathlib.Data.List.Zip
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Tetris with only O pieces: the model

Uses the movement rules of the MIT Hardness Group ("Tetris is Hard with Just One Piece Type",
arXiv 2603.09958, §1): a piece spawns at the top, the player moves it one unit left, right
or down. A blocked attempt to move down locks the piece. Full rows clear and the
rows above move down. Here a lock with a cell above the playfield loses.

Coordinates: column `c` (left to right, `0 ≤ c < W`), row `r` (bottom to top). The playfield
has `H` rows; the piece spawns in the two rows `H, H+1` above it (our spawn convention).
An O piece at position `(x, y)` occupies the cells `x, x+1` of rows `y, y+1`.
A board is the list of its rows from the bottom, each given by its set of filled columns;
rows past the end of the list are empty.
-/

namespace OClearing

/-- A board of width `W` and playfield height `H`. -/
structure Board where
  W : ℕ
  H : ℕ
  rows : List (Finset ℕ)

/-- A row (set of filled columns) of a board of width `W` is full. -/
def full (W : ℕ) (s : Finset ℕ) : Prop := Finset.range W ⊆ s

instance (W : ℕ) (s : Finset ℕ) : Decidable (full W s) := by unfold full; infer_instance

namespace Board

variable (B : Board)

/-- Cell `(c, r)` is filled. -/
def filled (c r : ℕ) : Prop := c ∈ B.rows.getD r ∅

instance (c r : ℕ) : Decidable (B.filled c r) := by unfold filled; infer_instance

/-- The O piece fits at `(x, y)`: inside the walls, within the playfield plus spawn rows,
and on empty cells. -/
def Free (p : ℕ × ℕ) : Prop :=
  p.1 + 1 < B.W ∧ p.2 + 1 < B.H + 2 ∧
    ∀ i < 2, ∀ j < 2, ¬ B.filled (p.1 + i) (p.2 + j)

/-- Positions the piece can reach by spawning in the top two rows and moving
left, right and down through free positions. (Spawning at any column is equivalent
to spawning at a fixed column, since the spawn rows are empty and the piece can slide
along them.) -/
inductive Reach : ℕ × ℕ → Prop
  | spawn (x : ℕ) : B.Free (x, B.H) → Reach (x, B.H)
  | left {x y : ℕ} : Reach (x + 1, y) → B.Free (x, y) → Reach (x, y)
  | right {x y : ℕ} : Reach (x, y) → B.Free (x + 1, y) → Reach (x + 1, y)
  | down {x y : ℕ} : Reach (x, y + 1) → B.Free (x, y) → Reach (x, y)

/-- A legal lock at `p`: reachable, the down move is blocked, and the piece lies inside
the playfield (otherwise the player loses). -/
def Lock (p : ℕ × ℕ) : Prop :=
  B.Reach p ∧ (p.2 = 0 ∨ ¬ B.Free (p.1, p.2 - 1)) ∧ p.2 + 1 < B.H


/-- Add the piece at `p` to the board (padding with empty rows), then clear full rows. -/
def place (p : ℕ × ℕ) : Board :=
  let padded := B.rows ++ List.replicate (p.2 + 2 - B.rows.length) ∅
  let added := padded.mapIdx fun r s =>
    if r = p.2 ∨ r = p.2 + 1 then s ∪ {p.1, p.1 + 1} else s
  { B with rows := added.filter fun s => ¬ full B.W s }

/-- The board has no filled cell. -/
def IsEmpty : Prop := ∀ s ∈ B.rows, s = ∅

end Board

/-- `Plays B n B'`: from `B`, `n` successive legal locks lead to `B'`. -/
inductive Plays : Board → ℕ → Board → Prop
  | nil (B : Board) : Plays B 0 B
  | cons {B B' : Board} {n : ℕ} (p : ℕ × ℕ) :
      B.Lock p → Plays (B.place p) n B' → Plays B (n + 1) B'

/-- **O-clearing**: placing exactly `N` O pieces can empty the board. -/
def Clearable (B : Board) (N : ℕ) : Prop := ∃ B', Plays B N B' ∧ B'.IsEmpty

end OClearing
