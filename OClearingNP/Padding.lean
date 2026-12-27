import OClearing.Padding
import OClearingNP.Reduction

/-!
# Boards whose top rows are empty

For every fixed `k`, O-clearing remains NP-complete when the top `k` rows of the playfield are
empty at the start.
-/

namespace OClearing

open NPComplete.BitEncoding (Bits)
open NPComplete.SAT (ValidThreeCNF ThreeSAT)
open NPComplete.CookLevin (InNP NPHard)
open Lang

/-- The playfield has at least `k` rows, and its top `k` rows are empty. -/
def Instance.TopFree (k : ℕ) (I : Instance) : Prop :=
  k ≤ I.board.H ∧ ∀ r c, I.board.H ≤ r + k → ¬ I.board.filled c r

/-- **Instances whose top `k` rows are empty.** -/
abbrev TopInstance (k : ℕ) := {I : Instance // I.TopFree k}

/-- The instance with `k` empty rows added at the top. -/
def Instance.pad (k : ℕ) (I : Instance) : Instance where
  board := ⟨I.board.W, I.board.H + k, I.board.rows ++ List.replicate k ∅⟩
  count := I.count
  rows_length := by simp [I.rows_length]
  rows_subset := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · exact I.rows_subset s h
    · rw [(List.mem_replicate.1 h).2]; exact Finset.empty_subset _

theorem Instance.pad_filled (k : ℕ) (I : Instance) (r c : ℕ) :
    (I.pad k).board.filled c r ↔ I.board.filled c r := by
  show c ∈ (I.board.rows ++ List.replicate k ∅).getD r ∅ ↔ c ∈ I.board.rows.getD r ∅
  rcases Nat.lt_or_ge r I.board.rows.length with h | h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ h, List.getD_eq_default _ _ h]
    by_cases h' : r - I.board.rows.length < k
    · rw [List.getD_eq_getElem _ _ (by simpa using h')]; simp
    · rw [List.getD_eq_default _ _ (by simpa using h')]

theorem Instance.pad_topFree (k : ℕ) (I : Instance) : (I.pad k).TopFree k := by
  refine ⟨Nat.le_add_left _ _, fun r c hr h => ?_⟩
  rw [I.pad_filled] at h
  have h1 := (I.rep.ranged r c ((I.rep.cell r c).1 h)).1
  change I.board.H + k ≤ r + k at hr
  omega

/-- Listing the new empty rows makes no difference to the game. -/
theorem Instance.pad_clears (k : ℕ) (I : Instance) :
    (I.pad k).Clears ↔ Clearable (I.board.raise k) I.count := by
  have h1 : Rep (I.pad k).board I.board.W (I.board.H + k) fun r c => I.board.filled c r :=
    ⟨rfl, rfl, (I.pad k).rows_length.le, (I.pad k).rows_subset, I.pad_filled k⟩
  have h2 : Rep (I.board.raise k) I.board.W (I.board.H + k) fun r c => I.board.filled c r :=
    ⟨rfl, rfl, by show I.board.rows.length ≤ _; rw [I.rows_length]; omega, I.rows_subset,
      fun _ _ => Iff.rfl⟩
  exact (clearable_iff_tab h1).trans (clearable_iff_tab h2).symm

/-- The reduction with `k` empty rows added. -/
def reduceTop (k : ℕ) (f : ValidThreeCNF) : TopInstance k :=
  ⟨(reduce f).pad k, (reduce f).pad_topFree k⟩

theorem reduceTop_correct (k : ℕ) (f : ValidThreeCNF) :
    ThreeSAT f.1 ↔ (reduceTop k f).1.Clears :=
  (reduce_correct f).trans (((translate f.1).clearable_raise_iff k _).symm.trans
    ((reduce f).pad_clears k).symm)

theorem topFree_inNP (k : ℕ) :
    InNP (fun I : TopInstance k => I.1.encode) fun I => Clearable I.1.board I.1.count := by
  obtain ⟨V, hV⟩ := exists_verifier
  exact inNP_of_term _ _ certPoly
    (fun I w => Accepts (ones I.1.encode) I.1.encode.length (ones w))
    (fun I => clears_iff_accepts I.1) V fun I w => hV I.1.encode w

/-- **O-clearing is NP-complete on boards whose top `k` rows are empty**, for every `k`. -/
theorem topFree_NPComplete (k : ℕ) : NPComplete.CookLevin.NPComplete
    (fun I : TopInstance k => I.1.encode) fun I => Clearable I.1.board I.1.count :=
  NPComplete.CookLevin.NPComplete.of_threeSAT (topFree_inNP k)
    { map := reduceTop k
      computable := board_computable (PT.oN Mor.id) (fun f => (reduceTop k f).1)
        (fun f => ⟨rfl, rfl, (reduce f).pad_filled k⟩) oN_encode fun _ => rfl
      correct := reduceTop_correct k }

end OClearing
