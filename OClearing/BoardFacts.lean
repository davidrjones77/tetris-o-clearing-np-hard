import OClearing.Construction

/-!
# Facts about the reduction's board
-/

namespace OClearing.MCNF

variable (φ : MCNF)

theorem mem_foldr_union {α : Type*} (f : α → Finset ℕ) (l : List α) (c : ℕ) :
    c ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, c ∈ f a := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem mem_unionC (f : MClause → ℕ → Finset ℕ) (c : ℕ) :
    c ∈ φ.unionC f ↔ ∃ k, ∃ h : k < φ.clauses.length, c ∈ f φ.clauses[k] k := by
  unfold unionC
  rw [mem_foldr_union (fun Ck : MClause × ℕ => f Ck.1 Ck.2)]
  constructor
  · rintro ⟨⟨C, k⟩, hm, hc⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp hm
    exact ⟨k, h, by simpa [he] using hc⟩
  · rintro ⟨k, h, hc⟩
    exact ⟨(φ.clauses[k], k), by rw [List.mem_zipIdx_iff_getElem?]; simp [h], hc⟩

/-- Every opening of a compartment lies in its first six columns. -/
theorem compOpen_range {C : MClause} {k r c : ℕ} (h : c ∈ φ.compOpen C k r) :
    8 * k ≤ c ∧ c < 8 * k + 6 := by
  unfold compOpen extra slot colA colB colX at h
  split_ifs at h <;> simp at h <;> omega

theorem mem_openRow (r c : ℕ) :
    c ∈ φ.openRow r ↔ (∃ k, ∃ h : k < φ.clauses.length, c ∈ φ.compOpen φ.clauses[k] k r) ∨
      ((c = φ.colZ ∨ c = φ.colZ + 1) ∧ (r = 0 ∨ r = 4 + 8 * φ.n)) := by
  unfold openRow
  rw [Finset.mem_union, mem_unionC]
  apply or_congr Iff.rfl
  split_ifs with h <;> simp [slot, h]

theorem openRow_lt {r c : ℕ} (h : c ∈ φ.openRow r) : c < 8 * φ.m + 2 := by
  rcases (φ.mem_openRow r c).mp h with ⟨k, hk, hc⟩ | ⟨hc, -⟩
  · have := φ.compOpen_range hc; unfold m; omega
  · unfold colZ at hc; omega

/-- A set of columns made of aligned slots. -/
def SlotSet (S : Finset ℕ) : Prop := ∀ c ∈ S, (Even c → c + 1 ∈ S) ∧ (¬ Even c → c - 1 ∈ S)

theorem slotSet_empty : SlotSet ∅ := by intro c hc; simp at hc

theorem slotSet_union {S T : Finset ℕ} (hS : SlotSet S) (hT : SlotSet T) : SlotSet (S ∪ T) := by
  intro c hc
  rcases Finset.mem_union.mp hc with h | h
  · exact ⟨fun e => Finset.mem_union_left _ ((hS c h).1 e),
      fun e => Finset.mem_union_left _ ((hS c h).2 e)⟩
  · exact ⟨fun e => Finset.mem_union_right _ ((hT c h).1 e),
      fun e => Finset.mem_union_right _ ((hT c h).2 e)⟩

theorem slotSet_slot {x : ℕ} (hx : Even x) : SlotSet (slot x) := by
  intro c hc
  simp only [slot, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
  obtain ⟨j, rfl⟩ := hx
  rcases hc with rfl | rfl
  · exact ⟨fun _ => Or.inr rfl, fun h => absurd ⟨j, rfl⟩ h⟩
  · refine ⟨fun h => ?_, fun _ => Or.inl (by omega)⟩
    exact absurd h (Nat.not_even_iff_odd.mpr ⟨j, by ring⟩)

theorem even_colA (k : ℕ) : Even (colA k) := ⟨4 * k, by unfold colA; ring⟩
theorem even_colB (k : ℕ) : Even (colB k) := ⟨4 * k + 1, by unfold colB; ring⟩
theorem even_colX (C : MClause) (k : ℕ) : Even (colX C k) := by
  unfold colX; split_ifs
  · exact ⟨4 * k + 1, by ring⟩
  · exact ⟨4 * k + 2, by ring⟩

theorem compOpen_slotSet (C : MClause) (k r : ℕ) : SlotSet (φ.compOpen C k r) := by
  have hA := slotSet_slot (even_colA k)
  have hB := slotSet_slot (even_colB k)
  have hX := slotSet_slot (even_colX C k)
  unfold compOpen extra
  split_ifs
  all_goals first
    | exact slotSet_empty | exact hX | exact hA
    | exact slotSet_union hA slotSet_empty | exact slotSet_union hA hX
    | exact slotSet_union hA hB | exact slotSet_union hA (slotSet_union hB hX)

theorem openRow_slotSet (r : ℕ) : SlotSet (φ.openRow r) := by
  intro c hc
  rcases (φ.mem_openRow r c).mp hc with ⟨k, hk, hc'⟩ | ⟨hz, hr⟩
  · have := φ.compOpen_slotSet φ.clauses[k] k r c hc'
    exact ⟨fun e => (φ.mem_openRow r _).mpr (Or.inl ⟨k, hk, this.1 e⟩),
      fun e => (φ.mem_openRow r _).mpr (Or.inl ⟨k, hk, this.2 e⟩)⟩
  · have hz' : Even φ.colZ := ⟨4 * φ.m, by unfold colZ; ring⟩
    obtain ⟨j, hj⟩ := hz'
    constructor <;> intro hp <;> apply (φ.mem_openRow r _).mpr <;> right <;> refine ⟨?_, hr⟩
    · rcases hz with rfl | rfl
      · right; rfl
      · exact absurd hp (Nat.not_even_iff_odd.mpr ⟨j, by omega⟩)
    · rcases hz with rfl | rfl
      · exact absurd ⟨j, hj⟩ hp
      · left; omega

end OClearing.MCNF
