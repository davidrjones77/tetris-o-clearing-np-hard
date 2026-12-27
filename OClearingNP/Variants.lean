import OClearing.Variants
import OClearingNP.Reduction

/-!
# NP-hardness of eventual clearing and of the rule variants

* `eventual_NPHard`: given a board alone, decide whether some number of O pieces can empty it.
* `variant_NPHard`, `variant_eventual_NPHard`: the same two questions under other spawn and loss
  rules. The spawn rule `S W` is the set of columns at which a piece may appear on a board of
  width `W`; it must contain a valid column on every board of width at least 19, the least width
  of a board of the reduction. The loss rule `ok` must allow every lock inside the playfield.

No membership in NP is claimed here.
-/

namespace OClearing

open NPComplete.BitEncoding (Bits)
open NPComplete.SAT (ValidThreeCNF ThreeSAT)
open NPComplete.CookLevin (NPHard)
open Lang

/-- A rectangular board, given explicitly, without a piece count. -/
structure RectBoard where
  board : Board
  rows_length : board.rows.length = board.H
  rows_subset : ∀ s ∈ board.rows, s ⊆ Finset.range board.W

/-- The board as an instance with piece count `0`. -/
def RectBoard.toInstance (B : RectBoard) : Instance := ⟨B.board, 0, B.rows_length, B.rows_subset⟩

/-- The encoding `0^W 1 0^H 1 (cells) 1` of a board. -/
def RectBoard.encode (B : RectBoard) : Bits := B.toInstance.encode

theorem RectBoard.encode_injective : Function.Injective RectBoard.encode := by
  rintro ⟨B, _, _⟩ ⟨B', _, _⟩ h
  obtain rfl : B = B' := congrArg Instance.board (Instance.encode_injective h)
  rfl

/-- The board of the reduction. -/
def reduceBoard (f : ValidThreeCNF) : RectBoard :=
  ⟨(reduce f).board, (reduce f).rows_length, (reduce f).rows_subset⟩

/-- A problem on boards is NP-hard if it is equivalent to satisfiability on the boards of the
reduction. -/
theorem board_NPHard {L : RectBoard → Prop} (h : ∀ f : ValidThreeCNF,
    ThreeSAT f.1 ↔ L (reduceBoard f)) : NPHard RectBoard.encode L :=
  NPHard.of_threeSAT
    { map := reduceBoard
      computable := board_computable (PT.const 0) (fun f => (reduceBoard f).toInstance)
        (fun f => Pads.zero f rfl) (fun _ => rfl) fun _ => rfl
      correct := h }

/-- **Eventual clearing is NP-hard**: given a board, can some number of O pieces empty it? -/
theorem eventual_NPHard : NPHard RectBoard.encode fun B => ∃ N, Clearable B.board N :=
  board_NPHard fun f => (translate_sat f).trans (reduction_eventual _ (translate_WF f))

section Rules

variable {S : ℕ → ℕ → Prop} {ok : Board → ℕ × ℕ → Prop}

theorem variant_reduction (hS : ∀ W, 19 ≤ W → ∃ x, S W x ∧ x + 1 < W)
    (hok : ∀ (B : Board) (p : ℕ × ℕ), p.2 + 1 < B.H → ok B p) (f : ValidThreeCNF) :
    (ThreeSAT f.1 ↔ ClearableV (S (reduce f).board.W) ok (reduce f).board (reduce f).count) ∧
      (ThreeSAT f.1 ↔ ∃ N, ClearableV (S (reduce f).board.W) ok (reduce f).board N) := by
  have hW : 19 ≤ (reduce f).board.W := by
    rw [← oW_encode]; unfold oW; omega
  obtain ⟨x, hx, hxW⟩ := hS _ hW
  have h := reductionV (translate f.1) (translate_WF f) hok hx hxW
  exact ⟨(translate_sat f).trans h.1, (translate_sat f).trans h.2⟩

/-- **Clearing with exactly `N` pieces is NP-hard under every such rule.** -/
theorem variant_NPHard (hS : ∀ W, 19 ≤ W → ∃ x, S W x ∧ x + 1 < W)
    (hok : ∀ (B : Board) (p : ℕ × ℕ), p.2 + 1 < B.H → ok B p) :
    NPHard Instance.encode fun I => ClearableV (S I.board.W) ok I.board I.count :=
  NPHard.of_threeSAT (L := fun I : Instance => ClearableV (S I.board.W) ok I.board I.count)
    { map := reduce
      computable := reduce_computable fun _ => rfl
      correct := fun f => (variant_reduction hS hok f).1 }

/-- **Eventual clearing is NP-hard under every such rule.** -/
theorem variant_eventual_NPHard (hS : ∀ W, 19 ≤ W → ∃ x, S W x ∧ x + 1 < W)
    (hok : ∀ (B : Board) (p : ℕ × ℕ), p.2 + 1 < B.H → ok B p) :
    NPHard RectBoard.encode fun B => ∃ N, ClearableV (S B.board.W) ok B.board N :=
  board_NPHard fun f => (variant_reduction hS hok f).2

end Rules

/-- Example: pieces spawn at column `0` only, and no lock is forbidden. -/
example : NPHard Instance.encode fun I =>
    ClearableV (· = 0) (fun _ _ => True) I.board I.count :=
  variant_NPHard (S := fun _ x => x = 0) (fun _ _ => ⟨0, rfl, by omega⟩) fun _ _ _ => trivial

end OClearing
