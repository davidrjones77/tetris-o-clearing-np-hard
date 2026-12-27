import OClearing.Model

/-!
# Labelled rows

To follow original rows through a play we attach a label to every row: `some r` for the
original row `r`, `none` for a row added above the stack by padding. Labels are ghost data:
`toBoard` forgets them and commutes with placing a piece.
-/

namespace OClearing

/-- A board whose rows carry labels. -/
structure LBoard where
  W : ℕ
  H : ℕ
  rows : List (Option ℕ × Finset ℕ)

namespace LBoard

variable (L : LBoard)

def toBoard : Board := ⟨L.W, L.H, L.rows.map Prod.snd⟩

/-- Place a piece, keeping labels: the labelled counterpart of `Board.place`. -/
def place (p : ℕ × ℕ) : LBoard :=
  let padded := L.rows ++ List.replicate (p.2 + 2 - L.rows.length) (none, ∅)
  let added := padded.mapIdx fun r (s : Option ℕ × Finset ℕ) =>
    if r = p.2 ∨ r = p.2 + 1 then (s.1, s.2 ∪ {p.1, p.1 + 1}) else s
  { L with rows := added.filter fun s => ¬ full L.W s.2 }

theorem toBoard_place (p : ℕ × ℕ) : (L.place p).toBoard = L.toBoard.place p := by
  simp only [toBoard, place, Board.place, Board.mk.injEq, true_and, List.length_map]
  have hm : (List.map Prod.snd L.rows ++ List.replicate (p.2 + 2 - L.rows.length) ∅).mapIdx
        (fun r (s : Finset ℕ) => if r = p.2 ∨ r = p.2 + 1 then s ∪ {p.1, p.1 + 1} else s)
      = ((L.rows ++ List.replicate (p.2 + 2 - L.rows.length) (none, ∅)).mapIdx
        (fun r (s : Option ℕ × Finset ℕ) =>
          if r = p.2 ∨ r = p.2 + 1 then (s.1, s.2 ∪ {p.1, p.1 + 1}) else s)).map Prod.snd := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_mapIdx]
      have e : (List.map Prod.snd L.rows ++ List.replicate (p.2 + 2 - L.rows.length) ∅)[i]'(by
            simpa using h1)
          = ((L.rows ++ List.replicate (p.2 + 2 - L.rows.length) (none, ∅))[i]'(by
            simpa using h2)).2 := by
        rcases lt_or_ge i L.rows.length with h | h
        · simp [List.getElem_append_left, h]
        · simp [List.getElem_append_right, h]
      split_ifs <;> simp only [e]
  rw [hm, List.filter_map]
  rfl

end LBoard

/-- Plays on labelled boards: the lock condition is that of the underlying board. -/
inductive LPlays : LBoard → ℕ → LBoard → Prop
  | nil (L : LBoard) : LPlays L 0 L
  | cons {L L' : LBoard} {n : ℕ} (p : ℕ × ℕ) :
      L.toBoard.Lock p → LPlays (L.place p) n L' → LPlays L (n + 1) L'

/-- Every play of the underlying board lifts to a labelled play. -/
theorem LPlays.lift {B B' : Board} {n : ℕ} (h : Plays B n B') (L : LBoard) (hL : L.toBoard = B) :
    ∃ L', LPlays L n L' ∧ L'.toBoard = B' := by
  induction h generalizing L with
  | nil B => exact ⟨L, .nil L, hL⟩
  | cons p hlock _ ih =>
    subst hL
    obtain ⟨L', hp, h'⟩ := ih (L.place p) (L.toBoard_place p)
    exact ⟨L', .cons p hlock hp, h'⟩

end OClearing
