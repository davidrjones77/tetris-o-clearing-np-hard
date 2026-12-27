import OClearingNP.Main

/-!
# Small examples

Sanity checks of the definitions behind the final theorems, all decided by the kernel. They are
regression tests, not part of any proof.
-/

namespace OClearing

/-- An empty board of width 2 and height 2, with one piece. -/
def exSquare : Instance := ⟨⟨2, 2, [∅, ∅]⟩, 1, rfl, by decide⟩

example : exSquare.encode =
    [false, false, true, false, false, true, false, false, false, false, false, true] := by decide

example : Clearable exSquare.board 1 :=
  (clearable_iff_check _ _).2 ⟨[(0, 0)], rfl, by decide, by decide⟩

/-- A board of width 4 with a slot of width two in its two rows. -/
def exSlot : Instance := ⟨⟨4, 2, [{0, 1}, {0, 1}]⟩, 1, rfl, by decide⟩

example : exSlot.encode = [false, false, false, false, true, false, false, true,
    true, true, false, false, true, true, false, false, false, true] := by decide

example : Clearable exSlot.board 1 :=
  (clearable_iff_check _ _).2 ⟨[(2, 0)], rfl, by decide, by decide⟩

/-- With no piece a board that is not empty is not cleared. -/
example : ¬ Clearable exSlot.board 0 := by
  rw [clearable_iff_check]
  rintro ⟨ps, h, -, hc⟩
  obtain rfl := List.length_eq_zero_iff.1 h
  exact absurd hc (by decide)

/-- The degenerate board without cells, and no piece. -/
def exVoid : Instance := ⟨⟨0, 0, []⟩, 0, rfl, by decide⟩

example : exVoid.encode = [true, true, true] := by decide

example : Clearable exVoid.board 0 := (clearable_iff_check _ _).2 ⟨[], rfl, by decide, by decide⟩

/-- The empty formula becomes a well-formed formula with two variables and two clauses. -/
example : (translate ⟨0, []⟩).n = 2 ∧ (translate ⟨0, []⟩).clauses =
    [⟨true, [0, 1]⟩, ⟨false, [0, 1]⟩] := by decide

/-- A clause with a repeated literal and both signs of a variable. -/
example : (translate ⟨1, [⟨.pos 0, .neg 0, .pos 0⟩]⟩).clauses.map MClause.vars =
    [[0, 1, 0], [0, 1], [0, 1], [2, 3], [2, 3]] := by decide

/-- A malformed string is not in the language. -/
example : ¬ ClearingLanguage [false, true] := by
  rintro ⟨I, h, -⟩
  have := congrArg List.length h
  rw [I.encode_length] at this
  simp at this
  omega

end OClearing
