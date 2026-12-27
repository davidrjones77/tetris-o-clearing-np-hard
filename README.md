# Tetris clearing with only O pieces is NP-hard

David R. Jones · December 2026

> **Status:** private, in preparation.

**Paper:** [Tetris clearing with only O pieces is NP-complete](paper/tetris-o-clearing.pdf) (PDF, 9 pages; [LaTeX source](paper/tetris-o-clearing.tex)).

## Main result

**Tetris clearing** asks: given an initial board and a sequence of pieces, can the player place every piece so
that the board ends empty? The MIT Hardness Group proved it NP-hard when every piece has the same type, for each
tetromino except the O, and named the O case as open (FUN 2026, Section 10).

**Theorem.** Tetris clearing is NP-complete when every piece is an O piece.

The proof is a polynomial-time reduction from monotone SAT (every clause has only positive or only negative
literals). A formula φ with n variables and m clauses becomes a board of width 8m + 3 and height 8n + 5 and a
number N of O pieces such that

  φ is satisfiable ⟺ placing exactly N O pieces can empty the board.

In Lean 4 with Mathlib, with no `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **The reduction:** `OClearing.reduction`, φ.Sat ↔ Clearable φ.board φ.count, for every well-formed φ.
* **Any number of pieces:** `OClearing.reduction_eventual`, φ.Sat ↔ ∃ N, Clearable φ.board N.
* **Other rule variants:** `OClearing.reductionV`. The equivalences also hold for a fixed spawn column (or any set
  of spawn columns containing a column of the board) and for any loss rule at least as permissive as ours, such as
  MIT's "locks above a certain height", the guideline lock-out, or no height limit at all.
* **Size:** `OClearing.MCNF.size_bounds`. The board's width and height, and N, are linear in the size of φ.
* **Certificates:** `OClearing.clearable_iff_check`. A board can be emptied by N pieces exactly when some list
  of N lock positions passes an explicit verifier, `OClearing.checkPlay`, whose reachability test
  (`OClearing.Board.mem_reachSet`) is proved equal to the game's.

Not in Lean: that the reduction and the verifier run in polynomial time (by inspection of the definitions), and the
NP-hardness of monotone SAT (E. M. Gold, 1978).

## The model

The board has a playfield of H rows and two empty spawn rows above it. An O piece spawns in the spawn rows and moves
one cell left, right or down through empty cells. It locks when a move down is blocked by a filled cell or the
floor; a lock with a cell above the playfield loses. Full rows then clear and the rows above move down. This is the
model of the MIT Hardness Group (O pieces do not rotate), and `reductionV` covers the variants listed above.

## How the reduction works

Each clause owns an 8-column compartment and each variable an 8-row block. Two target rows at the bottom hold one
target slot per clause; a piece reaches a clause's target only through the block of a variable in that clause, and
only if the block was filled in the way that sets that variable to make the clause true. Odd width forces every
piece to lie in a fixed pair of columns. Locks then keep pairs of rows in step, so every play that empties the board
fills each block in one of two ways, and these choices give a satisfying assignment. Conversely, for a satisfying
assignment an explicit schedule fills the blocks one by one, hits every target, and finishes with one piece that
clears the last two rows.

## Building

Lean v4.37.1 with Mathlib v4.37.1 (pinned in `lake-manifest.json`):

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

`CheckAxioms.lean` prints the axioms of the six main theorems; each is `[propext, Classical.choice, Quot.sound]`.
The build has no warnings.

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
| `CheckAxioms.lean` | Prints the axioms of the main theorems |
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

A literature search, completed on 27 December 2026 (arXiv, OpenAlex citation data, Google Scholar, and full reading
of every paper found that cites the two papers above on Tetris complexity), found no earlier resolution of
O-clearing. A search cannot be exhaustive, and any claim of novelty would need independent checking.

## What is not claimed

* Anything about O-survival (that is Ishibashi, Yoshinaka and Shinohara's result).
* Hardness under "hard drops only" or high-gravity variants, in which pieces cannot move sideways once low on the
  board.
* Novelty or priority beyond the search described above.

## License

The Lean code and the rest of this repository are licensed under the Apache License 2.0 ([LICENSE](LICENSE)), the
license used by Mathlib. The paper in `paper/` is licensed under CC BY 4.0
([paper/LICENSE](paper/LICENSE)). Copyright 2026 David R. Jones.

## Provenance

The result, proof and Lean formalization were developed with substantial assistance from AI systems, mainly Claude
(Anthropic), with the reduction first proposed by Codex (OpenAI, GPT-6.3 Astra). David R. Jones, who has a background in software
engineering, directed and checked the work and is responsible for its content.
