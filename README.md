# Tetris clearing with only O pieces is NP-complete

David R. Jones · December 2026

[Tetris clearing with only O pieces is NP-complete](paper/tetris-o-clearing.pdf) (PDF, 10 pages; [LaTeX source](paper/tetris-o-clearing.tex)).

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

## The formal theorem

The theorem is proved in Lean 4 from the definitions of the game and of Turing machines, with no `sorry` and
only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```lean
theorem OClearing.oClearing_NPComplete :
    NPComplete.CookLevin.NPComplete Instance.encode fun I : Instance => Clearable I.board I.count
```

* **The problem.** An `Instance` is any rectangular board, given by its H rows of W cells, with a piece count N.
  `Clearable` is the game: some sequence of exactly N legal locks leaves the board empty.
* **The encoding.** `Instance.encode` is the bit string 0^W 1 0^H 1 · (the W·H cells, row by row from the bottom,
  1 = filled) · 0^N 1. `Instance.encode_injective` proves that it is faithful.
* **NP-completeness.** The definitions are those of
  [lean-np-complete](https://github.com/starpos/lean-np-complete) by Takashi Hoshino. Computations are deterministic
  one-tape Turing machines with finitely many states (Mathlib's `TM0`) whose number of steps is bounded by a
  polynomial in the length of the input string. NP asks for certificates of polynomial length checked by such a
  machine, and NP-hardness for a many-one reduction computed by such a machine from every language in NP.
* **The source problem.** That library proves the Cook–Levin theorem and the NP-hardness of 3-SAT, so nothing about
  the source problem is assumed.

`OClearing.oClearing_language_NPComplete` states the same for a set of bit strings, `ClearingLanguage`, which
contains the encodings of the clearable instances and rejects every other string.

The proof has these parts.

* **Correctness of the reduction.** `OClearing.reduction`, φ.Sat ↔ Clearable φ.board φ.count, for every well-formed φ.
* **From 3-SAT to monotone SAT.** `OClearing.translate_sat` and `translate_WF`. Each variable becomes a pair of
  opposite variables; one unused extra pair keeps the output well-formed for every formula, including the empty one.
* **The reduction in polynomial time.** `OClearing.threeSAT_to_oClearing`, a `PolyTimeReduction` from 3-SAT to
  O-clearing.
* **Membership in NP.** `OClearing.oClearing_inNP`. The certificate records the initial board, the board after
  each piece, and a set of positions for each round of each piece's movement. These sets may omit reachable
  positions. The verifier checks that every listed position is justified and that the final set for each
  piece contains a legal lock producing the next board.

The development also proves the following.

* **Eventual clearing.** `OClearing.reduction_eventual`, φ.Sat ↔ ∃ N, Clearable φ.board N.
* **Other rule variants.** `OClearing.reductionV` allows any set of spawn columns containing a valid
  starting column, and any lock predicate accepting every in-playfield position. The movement region
  remains the playfield plus two spawn rows.
* **Size.** `OClearing.MCNF.size_bounds` establishes linear bounds on each dimension and N ≤ WH.
  Thus the board area and explicit piece sequence have at most quadratic size.
* **Short certificates.** `OClearing.clearable_iff_check`. A board can be emptied by N pieces exactly when some list
  of N lock positions passes `OClearing.checkPlay`. The theorem `OClearing.Board.mem_reachSet`
  shows that the computed reachable set agrees with the movement rules.

The NP-hardness of these other problems is also proved in Lean, in the same model of computation.

* `OClearing.eventual_NPHard`: given a board alone, deciding whether some number of O pieces can empty it is NP-hard.
* `OClearing.variant_NPHard`, `OClearing.variant_eventual_NPHard`: both questions are NP-hard under every spawn and loss
  rule as in `reductionV`. The spawn columns may depend on the width of the board, and a valid one must exist for every
  width from 19 on.

* `OClearing.topFree_NPComplete`: for every fixed k, the problem with an explicit piece count stays NP-complete on boards
  whose top k playfield rows are empty.

Membership in NP is proved for the stated game with an explicit piece count. It is not claimed for eventual clearing or
the rule variants.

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

## Reproducing the proof

The verified build used Lean 4.36.0, Mathlib 4.36.0 and lean-np-complete 0.9.0.
`lean-toolchain` pins Lean. `lake-manifest.json` pins the dependencies, including
[lean-np-complete at `72a959c`](https://github.com/starpos/lean-np-complete/tree/72a959ca6179763ede06f869588fc400b659fc32).
From the repository root, run the following commands.

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The first build compiles lean-np-complete, about 400 files, which takes some 15 minutes on two cores. To check the
Tetris mathematics alone, which needs only Mathlib, run `lake build OClearing`.

`CheckAxioms.lean` prints the axioms of the main theorems; each is `[propext, Classical.choice, Quot.sound]`.
For an optional check by a separate type checker, run these commands in Bash after building.
They use Lean's exporter and [Nanoda](https://github.com/ammkrn/nanoda_lib), both included
in the Lean v4.36.0 toolchain. The configuration permits only the three axioms above and prints the theorem statements.

```bash
set -o pipefail
lake env leanexport OClearing OClearingNP -- $(awk '/^#print axioms /{print $3}' CheckAxioms.lean) |
  lake env nanoda_bin CheckNanoda.json
```

The clean Lean build completed without warnings. Nanoda 0.4.17 independently checked all **28,862
declarations** in the combined export of the 21 results listed in `CheckAxioms.lean`, including the
Cook–Levin proof, with no errors. Exporting `OClearing.oClearing_NPComplete` alone gives **28,716
declarations** including its dependencies.

To rebuild the paper, run `latexmk -pdf tetris-o-clearing.tex` in `paper/`.

## Files

| Files | Contents |
|---|---|
| `OClearing/Model.lean` | The game: boards, moves, locks, row clears, plays, `Clearable` |
| `OClearing/Construction.lean` | Monotone formulas, `Sat`, `WF`, and the board `φ.board` and count `φ.count` |
| `OClearing/Main.lean` | `complete`, `sound`, `reduction` |
| `OClearing/Variants.lean` | Fixed spawn column, permissive loss rules, clearing with any number of pieces |
| `OClearing/Complexity.lean` | Size bounds, computed reachability, the verifier `checkPlay` |
| `OClearing/Padding.lean` | Empty rows added at the top do not change the answer |
| `OClearing/Slots.lean`, `Funnel.lean`, `Labelled.lean`, `Fresh.lean`, `SlotLemma.lean`, `Order.lean`, `Twin.lean`, `PlayInv.lean`, `BoardFacts.lean`, `Initial.lean`, `Pairs.lean`, `Trace.lean`, `Readers.lean`, `Soundness.lean` | Soundness: column pairs, untouched padding rows, forced pairs of rows, the readers that recover an assignment |
| `OClearing/Abstract.lean`, `Moves.lean`, `Route.lean`, `Steps.lean`, `CompleteFrame.lean`, `StateF.lean`, `StateBlock.lean`, `ExtRoute.lean`, `BlockSteps.lean`, `Stage.lean`, `Hit.lean`, `Locks.lean`, `FalseLocks.lean`, `Phases.lean`, `Blocks.lean`, `Final.lean` | Completeness: abstract boards, routed locks, the schedule block by block, the caps and the final piece |
| `OClearingNP/Main.lean` | `oClearing_NPComplete` and `oClearing_language_NPComplete` |
| `OClearingNP/Variants.lean` | NP-hardness of eventual clearing and of the rule variants |
| `OClearingNP/Padding.lean` | NP-completeness on boards whose top k rows are empty |
| `OClearingNP/Instance.lean` | Instances, their encoding and its inverse |
| `OClearingNP/Source.lean`, `Reduction.lean` | 3-SAT to monotone SAT, the cells of the board by arithmetic tests, the polynomial-time reduction |
| `OClearingNP/Tableau.lean`, `Verifier.lean` | Certificates, row clearing on matrices, the polynomial-time verifier |
| `OClearingNP/Lang.lean`, `Machine.lean`, `Definable.lean` | A small language of bounded computations, its compilation to the library's programs with correctness and polynomial bounds, and closure properties |
| `OClearingNP/Examples.lean` | Small examples of encodings, plays and translations |
| `CheckAxioms.lean`, `CheckNanoda.json` | Lean axiom report and optional external type check |
| [`paper/tetris-o-clearing.pdf`](paper/tetris-o-clearing.pdf), [`paper/tetris-o-clearing.tex`](paper/tetris-o-clearing.tex) | The paper and its LaTeX source |

## Relation to earlier work

* MIT Hardness Group, J. Brunner, E. D. Demaine, D. Hendrickson, J. Li, *Tetris Is Hard with Just One Piece Type*,
  FUN 2026, LIPIcs 366, 32:1–32:22, doi:10.4230/LIPIcs.FUN.2026.32 (arXiv:2603.09958). NP-hardness of clearing and
  survival for each tetromino type except O; O-clearing and O-survival named as the main open problems for
  tetrominoes, with O-clearing thought plausibly in P.
* T. Ishibashi, R. Yoshinaka, A. Shinohara, *Tetris Survival is Hard with Only O Pieces*, arXiv:2611.40718
  (2026). O-survival is NP-complete; O-clearing left open.
* H. J. Hoogeboom, W. A. Kosters, *Tetris and decidability*, Inf. Process. Lett. 89 (2004) 267–272. From an empty
  board, O pieces that clear it must fill fixed pairs of columns; our column-pair lemma is the analogue for a given
  board.

The paper gives further references, including earlier offline, two-type and small-height results.

## What is not claimed

* Anything about O-survival (that is Ishibashi, Yoshinaka and Shinohara's result).
* Hardness under "hard drops only", in which a piece cannot move sideways once it is dropped, or under high-gravity
  (20G) rules.
* A priority guarantee based on a literature search.

## License

The Lean code and the rest of this repository are licensed under the Apache License 2.0 ([LICENSE](LICENSE)), the
license used by Mathlib. The paper in `paper/` is licensed under CC BY 4.0
([paper/LICENSE](paper/LICENSE)). Copyright 2026 David R. Jones.

The dependency lean-np-complete is Copyright 2026 Takashi HOSHINO, Apache License 2.0. It is fetched unmodified at
commit `72a959ca6179763ede06f869588fc400b659fc32`; no part of it is copied here.

## Provenance

The result, proof and Lean formalization were developed with substantial assistance from AI systems, mainly Claude
(Anthropic), with the reduction first proposed by Codex (OpenAI, GPT-6.3 Astra). David R. Jones, who has a background in software
engineering, directed the work, had it checked by independent tools, and is responsible for its content.
