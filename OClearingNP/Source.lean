import OClearing.Main
import OClearing.BoardFacts
import OClearingNP.Instance

/-!
# From 3-SAT to monotone SAT to O-clearing

The source problem is the library's 3-SAT: formulas with a declared number `n` of variables and a
list of clauses of three literals. Variable `i` becomes the two monotone variables `2 i`
(meaning `x_i`) and `2 i + 1` (meaning `¬ x_i`). Every clause becomes a positive clause, and for
every `i ≤ n` the clauses `(2 i) ∨ (2 i + 1)` and `¬(2 i) ∨ ¬(2 i + 1)` force the two variables of
a pair to be opposite. The extra pair `i = n` makes the output well-formed for every input,
including the empty formula.
-/

namespace OClearing

open NPComplete.SAT (Literal ThreeClause ThreeCNF ValidThreeCNF ThreeSAT)

/-- The monotone variable standing for a literal. -/
def litCode : Literal → ℕ
  | .pos i => 2 * i
  | .neg i => 2 * i + 1

/-- The positive clause of a source clause. -/
def trClause (C : ThreeClause) : MClause := ⟨true, [litCode C.l1, litCode C.l2, litCode C.l3]⟩

/-- The consistency clauses: `k = 2 i` gives `(2 i) ∨ (2 i + 1)`, `k = 2 i + 1` gives
`¬(2 i) ∨ ¬(2 i + 1)`. -/
def consist (k : ℕ) : MClause := ⟨decide (k % 2 = 0), [2 * (k / 2), 2 * (k / 2) + 1]⟩

/-- **The translation to monotone SAT.** -/
def translate (f : ThreeCNF) : MCNF :=
  ⟨2 * (f.numVars + 1), f.clauses.map trClause ++ (List.range (2 * (f.numVars + 1))).map consist⟩

theorem translate_WF (f : ValidThreeCNF) : (translate f.1).WF := by
  obtain ⟨f, hf⟩ := f
  refine ⟨by simp [translate], fun C hC => ?_⟩
  simp only [translate, List.mem_append, List.mem_map, List.mem_range] at hC ⊢
  rcases hC with ⟨D, hD, rfl⟩ | ⟨k, hk, rfl⟩
  · refine ⟨by simp [trClause], fun v hv => ?_⟩
    have hb := hf D hD
    have key : ∀ l ∈ D.literals, litCode l < 2 * (f.numVars + 1) := by
      intro l hl
      have := hb l hl
      cases l <;> simp only [Literal.var] at this <;> simp only [litCode] <;> omega
    simp only [trClause, List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [ThreeClause.literals, List.mem_cons, List.not_mem_nil, or_false] at key
    rcases hv with rfl | rfl | rfl <;> exact key _ (by simp)
  · refine ⟨by simp [consist], fun v hv => ?_⟩
    simp only [consist, List.mem_cons, List.not_mem_nil, or_false] at hv
    omega

/-- **The translation preserves satisfiability.** -/
theorem translate_sat (f : ValidThreeCNF) : ThreeSAT f.1 ↔ (translate f.1).Sat := by
  obtain ⟨f, hf⟩ := f
  constructor
  · rintro ⟨a, ha⟩
    let b : ℕ → Bool := fun v => if v % 2 = 0 then a (v / 2) else !a (v / 2)
    have hb0 : ∀ i, b (2 * i) = a i := fun i => by simp [b]
    have hb1 : ∀ i, b (2 * i + 1) = !a i := fun i => by
      simp only [b]
      rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]
    have hlit : ∀ l : Literal, b (litCode l) = l.eval a := by
      intro l; cases l <;> simp [litCode, Literal.eval, hb0, hb1]
    refine ⟨b, fun C hC => ?_⟩
    simp only [translate, List.mem_append, List.mem_map, List.mem_range] at hC
    rcases hC with ⟨D, hD, rfl⟩ | ⟨k, hk, rfl⟩
    · rcases ha D hD with h | h | h
      · exact ⟨litCode D.l1, by simp [trClause], by rw [hlit, h]; rfl⟩
      · exact ⟨litCode D.l2, by simp [trClause], by rw [hlit, h]; rfl⟩
      · exact ⟨litCode D.l3, by simp [trClause], by rw [hlit, h]; rfl⟩
    · by_cases h : a (k / 2) = decide (k % 2 = 0)
      · exact ⟨2 * (k / 2), by simp [consist], by rw [hb0, h]; rfl⟩
      · refine ⟨2 * (k / 2) + 1, by simp [consist], ?_⟩
        rw [hb1]
        simp only [consist]
        cases h1 : a (k / 2) <;> cases h2 : decide (k % 2 = 0) <;> simp_all
  · rintro ⟨b, hb⟩
    have hopp : ∀ i ≤ f.numVars, b (2 * i + 1) = !b (2 * i) := by
      intro i hi
      have h1 := hb (consist (2 * i)) (by
        simp only [translate, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨2 * i, by omega, rfl⟩)
      have h2 := hb (consist (2 * i + 1)) (by
        simp only [translate, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨2 * i + 1, by omega, rfl⟩)
      have e1 : 2 * i / 2 = i := by omega
      have e2 : (2 * i + 1) / 2 = i := by omega
      have e3 : ¬ (2 * i + 1) % 2 = 0 := by omega
      simp only [consist, e1, e2, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      simp only [Nat.mul_mod_right, e3, decide_true, decide_false, exists_eq_or_imp,
        exists_eq_left] at h1 h2
      cases h3 : b (2 * i) <;> cases h4 : b (2 * i + 1) <;> simp_all
    refine ⟨fun i => b (2 * i), fun D hD => ?_⟩
    have hlit : ∀ l ∈ D.literals, l.eval (fun i => b (2 * i)) = b (litCode l) := by
      intro l hl
      have := hf D hD l hl
      cases l with
      | pos i => rfl
      | neg i => simp only [Literal.eval, litCode]; exact (hopp i (by
          simp only [Literal.var] at this; omega)).symm
    simp only [ThreeClause.literals, List.mem_cons, List.not_mem_nil, or_false] at hlit
    obtain ⟨v, hv, hbv⟩ := hb (trClause D) (by
      simp only [translate, List.mem_append, List.mem_map]
      exact Or.inl ⟨D, hD, rfl⟩)
    simp only [trClause, List.mem_cons, List.not_mem_nil, or_false] at hv hbv
    unfold ThreeClause.Satisfied
    rw [hlit D.l1 (by simp), hlit D.l2 (by simp), hlit D.l3 (by simp)]
    rcases hv with rfl | rfl | rfl
    · exact Or.inl hbv
    · exact Or.inr (Or.inl hbv)
    · exact Or.inr (Or.inr hbv)

/-- The O-clearing instance of a monotone formula. -/
def MCNF.toInstance (φ : MCNF) : Instance where
  board := φ.board
  count := φ.count
  rows_length := φ.size_bounds.2.2.1
  rows_subset := φ.size_bounds.2.2.2.1

/-- **The reduction as a function**: from 3-SAT formulas to O-clearing instances. -/
def reduce (f : ValidThreeCNF) : Instance := (translate f.1).toInstance

/-- **The reduction preserves the answer**, by the main theorem `OClearing.reduction`. -/
theorem reduce_correct (f : ValidThreeCNF) : ThreeSAT f.1 ↔ (reduce f).Clears :=
  (translate_sat f).trans (reduction _ (translate_WF f))

/-! ## The cells of the board by arithmetic tests -/

/-- `c` is one of the two columns `x`, `x + 1`. -/
def InSlot (x c : ℕ) : Prop := c = x ∨ c = x + 1

/-- Clause `k` of the translation is positive (`m` source clauses). -/
def IsPos (m k : ℕ) : Prop := k < m ∨ (k - m) % 2 = 0

/-- Variable `v` occurs in clause `k` of the translation; `L q` is the code of literal `q`. -/
def Occurs (L : ℕ → ℕ) (m k v : ℕ) : Prop :=
  (k < m ∧ (v = L (3 * k) ∨ v = L (3 * k + 1) ∨ v = L (3 * k + 2))) ∨
    (m ≤ k ∧ (v = 2 * ((k - m) / 2) ∨ v = 2 * ((k - m) / 2) + 1))

/-- Cell `(c, r)` is open in the compartment of clause `k`. -/
def CellOpen (L : ℕ → ℕ) (n m k r c : ℕ) : Prop :=
  ((r = 1 ∨ r = 2) ∧ ((IsPos m k ∧ InSlot (8 * k + 2) c) ∨ (¬ IsPos m k ∧ InSlot (8 * k + 4) c))) ∨
  (3 ≤ r ∧ (InSlot (8 * k) c ∨
    (r < 3 + 8 * (2 * (n + 1)) ∧ Occurs L m k ((r - 3) / 8) ∧
      ((IsPos m k ∧ ((r - 3) % 8 = 4 ∨ (r - 3) % 8 = 5) ∧ InSlot (8 * k + 2) c) ∨
       (¬ IsPos m k ∧ (((r - 3) % 8 = 1 ∨ (r - 3) % 8 = 2) ∧
          (InSlot (8 * k + 2) c ∨ InSlot (8 * k + 4) c) ∨
        ((r - 3) % 8 = 6 ∨ (r - 3) % 8 = 7) ∧ InSlot (8 * k + 2) c))))))

/-- Cell `(c, r)` of the board is open. -/
def Open (L : ℕ → ℕ) (n m r c : ℕ) : Prop :=
  (∃ k < m + 2 * (n + 1), CellOpen L n m k r c) ∨
    (InSlot (8 * (m + 2 * (n + 1))) c ∧ (r = 0 ∨ r = 4 + 8 * (2 * (n + 1))))

/-- `L` lists the codes of the literals of `f`. -/
def LitsOf (f : ThreeCNF) (L : ℕ → ℕ) : Prop := ∀ k, ∀ h : k < f.clauses.length,
  L (3 * k) = litCode f.clauses[k].l1 ∧ L (3 * k + 1) = litCode f.clauses[k].l2 ∧
    L (3 * k + 2) = litCode f.clauses[k].l3

theorem mem_slot (x c : ℕ) : c ∈ MCNF.slot x ↔ InSlot x c := by
  simp [MCNF.slot, InSlot]

theorem compOpen_iff (f : ThreeCNF) {L : ℕ → ℕ} (hL : LitsOf f L) (r c k : ℕ)
    (hk : k < (translate f).clauses.length) :
    c ∈ (translate f).compOpen (translate f).clauses[k] k r ↔
      CellOpen L f.numVars f.clauses.length k r c := by
  set m := f.clauses.length with hm
  -- sign and variables of clause `k`
  have hpos : (translate f).clauses[k].pos = true ↔ IsPos m k := by
    unfold IsPos
    simp only [translate, List.getElem_append, List.length_map]
    split
    · rename_i h; simp [trClause]; omega
    · rename_i h; simp [consist]; omega
  have hocc : ∀ v, v ∈ (translate f).clauses[k].vars ↔ Occurs L m k v := by
    intro v
    unfold Occurs
    simp only [translate, List.getElem_append, List.length_map]
    split
    · rename_i h
      obtain ⟨h1, h2, h3⟩ := hL k h
      simp only [List.getElem_map, trClause, List.mem_cons, List.not_mem_nil, or_false, h1, h2, h3]
      omega
    · rename_i h
      simp only [List.getElem_map, List.getElem_range, consist, List.mem_cons, List.not_mem_nil,
        or_false]
      omega
  have hn : (translate f).n = 2 * (f.numVars + 1) := rfl
  unfold MCNF.compOpen MCNF.extra MCNF.colX MCNF.colA MCNF.colB CellOpen
  rw [hn]
  classical
  simp only [hpos, hocc]
  by_cases h0 : r = 0
  · subst h0; simp
  by_cases h12 : r = 1 ∨ r = 2
  · have : ¬ 3 ≤ r := by omega
    simp only [h0, h12, this, ite_false, ite_true, true_and, false_and, or_false]
    split
    · rename_i h; simp [mem_slot, h]
    · rename_i h; simp [mem_slot, h]
  have h3 : 3 ≤ r := by omega
  simp only [h0, h12, h3, ite_false, true_and, false_and, false_or]
  by_cases hr : r < 3 + 8 * (2 * (f.numVars + 1))
  · simp only [hr, ite_true, true_and, Finset.mem_union, mem_slot]
    refine or_congr Iff.rfl ?_
    by_cases hv : Occurs L m k ((r - 3) / 8)
    · simp only [hv, ite_true, true_and]
      by_cases hp : IsPos m k
      · simp only [hp, ite_true, true_and, not_true_eq_false, false_and, or_false]
        split
        · rename_i h; simp [mem_slot, h]
        · rename_i h; simp [h]
      · simp only [hp, ite_false, false_and, not_false_eq_true, true_and, false_or]
        split
        · rename_i h
          have : ¬ ((r - 3) % 8 = 6 ∨ (r - 3) % 8 = 7) := by omega
          simp [mem_slot, h, this]
        · rename_i h
          split
          · rename_i h'; simp [mem_slot, h, h']
          · rename_i h'; simp [h, h']
    · simp [hv]
  · simp [hr, mem_slot]

/-- **The open cells of the board of the reduction.** -/
theorem mem_openRow_iff (f : ThreeCNF) {L : ℕ → ℕ} (hL : LitsOf f L) (r c : ℕ) :
    c ∈ (translate f).openRow r ↔ Open L f.numVars f.clauses.length r c := by
  have hlen : (translate f).clauses.length = f.clauses.length + 2 * (f.numVars + 1) := by
    simp [translate]
  rw [MCNF.mem_openRow]
  unfold Open
  refine or_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨k, hk, h⟩
    exact ⟨k, by omega, (compOpen_iff f hL r c k hk).1 h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, by omega, (compOpen_iff f hL r c k (by omega)).2 h⟩
  · unfold MCNF.colZ MCNF.m InSlot
    rw [hlen]; rfl

end OClearing
