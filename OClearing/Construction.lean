import OClearing.Model

/-!
# The reduction from monotone SAT

A monotone clause is all-positive or all-negative. Monotone SAT is NP-complete (any CNF
reduces to it, see `OClearing.Monotone`).

**Columns.** Clause `k` (of `m`) owns the eight columns `8k … 8k+7`. Every slot has width
two. Slot `A` is at `8k`. A positive clause has its target slot `X` at `8k+2`; a negative
clause has `B` at `8k+2` and `X` at `8k+4`. Columns `8k+6, 8k+7` are always filled (a wall).
Slot `Z` is at `8m`, and one more filled column makes the width `W = 8m+3` odd.

**Rows**, from the bottom (`n` variables):
* row 0 (anchor): `Z` only;
* rows 1, 2 (targets): every `X`;
* rows `3 + 8v + j`, `j < 8` (block of variable `v`): every `A`, plus, for each clause `k`
  containing `v`: positive clause — `X` if `j ∈ {4,5}`; negative clause — `B` and `X` if
  `j ∈ {1,2}`, `B` if `j ∈ {6,7}`;
* row `3 + 8n` (lower cap): every `A`;
* row `4 + 8n` (upper cap): every `A`, and `Z`.

All other cells are filled. The playfield height is `H = 8n + 5`; the number of pieces is
the number of empty cells divided by four.
-/

namespace OClearing

/-- A monotone clause: a sign and its variables. -/
structure MClause where
  pos : Bool
  vars : List ℕ
  deriving DecidableEq, Repr

/-- A monotone CNF formula over the variables `0, …, n-1`. -/
structure MCNF where
  n : ℕ
  clauses : List MClause
  deriving Repr

namespace MCNF

variable (φ : MCNF)

/-- Well-formed: there is at least one clause, every clause is nonempty, and only variables
`< n` occur. -/
def WF : Prop := φ.clauses ≠ [] ∧ ∀ C ∈ φ.clauses, C.vars ≠ [] ∧ ∀ v ∈ C.vars, v < φ.n

/-- Satisfiable: some assignment makes a literal of every clause true. -/
def Sat : Prop := ∃ a : ℕ → Bool, ∀ C ∈ φ.clauses, ∃ v ∈ C.vars, a v = C.pos

/-- The two columns of the slot starting at `x`. -/
def slot (x : ℕ) : Finset ℕ := {x, x + 1}

def m : ℕ := φ.clauses.length
def colA (k : ℕ) : ℕ := 8 * k
def colB (k : ℕ) : ℕ := 8 * k + 2
def colX (C : MClause) (k : ℕ) : ℕ := if C.pos then 8 * k + 2 else 8 * k + 4
def colZ : ℕ := 8 * φ.m
def width : ℕ := 8 * φ.m + 3
def height : ℕ := 8 * φ.n + 5

/-- Union over the clauses (with their indices) of `f C k`. -/
def unionC (f : MClause → ℕ → Finset ℕ) : Finset ℕ :=
  φ.clauses.zipIdx.foldr (fun Ck acc => f Ck.1 Ck.2 ∪ acc) ∅

/-- Extra openings in local row `j` of a block, for an occurrence in clause `C` (index `k`). -/
def extra (C : MClause) (k j : ℕ) : Finset ℕ :=
  if C.pos then (if j = 4 ∨ j = 5 then slot (colX C k) else ∅)
  else if j = 1 ∨ j = 2 then slot (colB k) ∪ slot (colX C k)
  else if j = 6 ∨ j = 7 then slot (colB k) else ∅

/-- The open cells of row `r` inside the compartment of clause `C` (index `k`). -/
def compOpen (C : MClause) (k r : ℕ) : Finset ℕ :=
  if r = 0 then ∅
  else if r = 1 ∨ r = 2 then slot (colX C k)
  else if r < 3 + 8 * φ.n then
    slot (colA k) ∪ (if (r - 3) / 8 ∈ C.vars then extra C k ((r - 3) % 8) else ∅)
  else slot (colA k)

/-- The open (empty) cells of row `r`. -/
def openRow (r : ℕ) : Finset ℕ :=
  φ.unionC (fun C k => φ.compOpen C k r) ∪
    (if r = 0 ∨ r = 4 + 8 * φ.n then slot φ.colZ else ∅)

/-- The board of the reduction. -/
def board : Board where
  W := φ.width
  H := φ.height
  rows := (List.range φ.height).map fun r => Finset.range φ.width \ φ.openRow r

/-- The number of pieces: empty cells / 4. -/
def count : ℕ := ((List.range φ.height).map fun r => (φ.openRow r).card).sum / 4

end MCNF

/-- Row masks (filled bits, bottom first) in the input format of the repository's `oslot`. -/
def MCNF.oslotLine (φ : MCNF) : String :=
  let masks := φ.board.rows.map fun s => s.sum fun c => 2 ^ c
  String.intercalate " " ((φ.width :: (φ.height + 2) :: masks).map toString)

end OClearing
