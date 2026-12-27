# Tetris clearing with only O pieces is NP-complete

David R. Jones · December 2026

> **Manuscript in preparation**

[Tetris clearing with only O pieces is NP-complete](paper/tetris-o-clearing.pdf) (PDF, 9 pages; [LaTeX source](paper/tetris-o-clearing.tex)).

## Main result

**Tetris clearing** asks whether a player can place all pieces of a given sequence on a given initial
board and finish with an empty board. The MIT Hardness Group proved it NP-hard when every piece has the same type, for each
tetromino except the O, and named the O case as open (FUN 2026, Section 10).

**Theorem.** For an explicit board and a listed sequence of O pieces (equivalently, a unary count N),
Tetris clearing is NP-complete. The reduction also proves NP-hardness for eventual clearing.

The proof is a polynomial-time reduction from monotone SAT (every clause has only positive or only negative
literals). A formula φ with n variables and m clauses becomes a board of width 8m + 3 and height 8n + 5 and a
number N of O pieces such that

  φ is satisfiable ⟺ placing exactly N O pieces can empty the board.

The Lean 4 formalization uses Mathlib, has no `sorry`, and depends only on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). It proves the following results.

* **The reduction.** `OClearing.reduction`, φ.Sat ↔ Clearable φ.board φ.count, for every well-formed φ.
* **Eventual clearing.** `OClearing.reduction_eventual`, φ.Sat ↔ ∃ N, Clearable φ.board N.
* **Other rule variants.** `OClearing.reductionV` allows any set of spawn columns containing a valid
  starting column, and any lock predicate accepting every in-playfield position. The movement region
  remains the playfield plus two spawn rows.
* **Size.** `OClearing.MCNF.size_bounds` establishes linear bounds on each dimension and N ≤ WH.
  Thus the board area and explicit piece sequence have at most quadratic size.
* **Certificates.** `OClearing.clearable_iff_check`. A board can be emptied by N pieces exactly when some list
  of N lock positions passes `OClearing.checkPlay`. The theorem `OClearing.Board.mem_reachSet`
  shows that the computed reachable set agrees with the movement rules.

The paper gives the polynomial-time arguments for the construction and verifier, cites the
NP-hardness of monotone SAT (Gold 1978, Garey and Johnson 1979, LO2), and derives the empty-top-rows
corollary. These steps are outside the Lean development.

## The model

The board has a playfield of H rows and two empty spawn rows above it. An O piece spawns in the spawn rows and moves
one cell left, right or down through empty cells. It may slide while supported. A blocked attempt to
move down locks the piece. A lock with a cell above the playfield loses. Full rows clear and the rows above move down.
We use the movement rules of the MIT Hardness Group and specify spawn and loss conventions explicitly.

## How the reduction works

Each clause has an eight-column compartment with a target in rows 1 and 2, just above the anchor.
Each variable occupies eight rows.
A square that reaches a positive clause's target must pass through a variable in that clause
whose local row 2 has cleared while row 5 survives. A negative clause requires the opposite
order. These comparisons determine one consistent assignment for the whole board.
The converse uses two explicit schedules, one for each truth value. They clear the variable
blocks from the bottom up. After the caps are filled at every clause, one last square clears
the upper cap and the anchor.

## Building

Lean v4.36.0 with Mathlib v4.36.0 (pinned in `lake-manifest.json`):

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

`CheckAxioms.lean` prints the axioms of the six main theorems; each is `[propext, Classical.choice, Quot.sound]`.
For an optional check by a separate type checker, run these commands in Bash after building.
They use Lean's exporter and [Nanoda](https://github.com/ammkrn/nanoda_lib). The configuration
permits only the three axioms above and prints the six theorem statements.

```bash
set -o pipefail
lake env leanexport OClearing -- $(awk '/^#print axioms /{print $3}' CheckAxioms.lean) |
  lake env nanoda_bin CheckNanoda.json
```

To rebuild the paper, run `latexmk -pdf tetris-o-clearing.tex` in `paper/`.

## Files

| Files | Contents |
|---|---|
| `OClearing/Model.lean` | The game: boards, moves, locks, row clears, plays, `Clearable` |
| `OClearing/Construction.lean` | Monotone formulas, `Sat`, `WF`, and the board `φ.board` and count `φ.count` |
| `OClearing/Main.lean` | `complete`, `sound`, `reduction` |
| `OClearing/Variants.lean` | Fixed spawn column, permissive loss rules, clearing with any number of pieces |
| `OClearing/Complexity.lean` | Size bounds, computed reachability, the verifier `checkPlay` |
| `OClearing/Slots.lean`, `Funnel.lean`, `Labelled.lean`, `Fresh.lean`, `SlotLemma.lean`, `Order.lean`, `Twin.lean`, `PlayInv.lean`, `BoardFacts.lean`, `Initial.lean`, `Pairs.lean`, `Trace.lean`, `Readers.lean`, `Soundness.lean` | Soundness: column pairs, untouched padding rows, forced pairs of rows, the readers that recover an assignment |
| `OClearing/Abstract.lean`, `Moves.lean`, `Route.lean`, `Steps.lean`, `CompleteFrame.lean`, `StateF.lean`, `StateBlock.lean`, `ExtRoute.lean`, `BlockSteps.lean`, `Stage.lean`, `Hit.lean`, `Locks.lean`, `FalseLocks.lean`, `Phases.lean`, `Blocks.lean`, `Final.lean` | Completeness: abstract boards, routed locks, the schedule block by block, the caps and the final piece |
| `CheckAxioms.lean`, `CheckNanoda.json` | Lean axiom report and optional external type check |
| [`paper/tetris-o-clearing.pdf`](paper/tetris-o-clearing.pdf), [`paper/tetris-o-clearing.tex`](paper/tetris-o-clearing.tex) | The paper and its LaTeX source |

## Relation to earlier work

* MIT Hardness Group, J. Brunner, E. D. Demaine, D. Hendrickson, J. Li, *Tetris Is Hard with Just One Piece Type*,
  FUN 2026, LIPIcs 366, 32:1–32:22, doi:10.4230/LIPIcs.FUN.2026.32 (arXiv:2603.09958). NP-hardness of clearing and
  survival for each tetromino type except O; O-clearing and O-survival named as the main open problems for
  tetrominoes, with O-clearing thought plausibly in P.
* T. Ishibashi, R. Yoshinaka, A. Shinohara, *Tetris Survival is Hard with Only O Pieces*, arXiv:2611.40718
  (30 Nov 2026). O-survival is NP-complete; O-clearing left open.
* H. J. Hoogeboom, W. A. Kosters, *Tetris and decidability*, Inf. Process. Lett. 89 (2004) 267–272. From an empty
  board, O pieces that clear it must fill fixed pairs of columns; our column-pair lemma is the analogue for a given
  board.

The paper gives further references, including earlier offline, two-type and small-height results.

## What is not claimed

* Anything about O-survival (that is Ishibashi, Yoshinaka and Shinohara's result).
* Hardness under "hard drops only" or high-gravity variants, in which pieces cannot move sideways once low on the
  board.
* A polynomial-time bound verified inside Lean or a priority guarantee based on a literature search.

## License

The Lean code and the rest of this repository are licensed under the Apache License 2.0 ([LICENSE](LICENSE)), the
license used by Mathlib. The paper in `paper/` is licensed under CC BY 4.0
([paper/LICENSE](paper/LICENSE)). Copyright 2026 David R. Jones.

## Provenance

The result, proof and Lean formalization were developed with substantial assistance from AI systems, mainly Claude
(Anthropic), with the reduction first proposed by Codex (OpenAI, GPT-6.3 Astra). David R. Jones, who has a background in software
engineering, directed and checked the work and is responsible for its content.
