import OClearing.Twin

/-!
# Invariants along a clearing play

Bundles the invariants and shows that, in a play that empties an odd-width board, every lock
is at an even column, on two labelled rows, filling a designated pair; and the invariants
persist.
-/

namespace OClearing.LBoard

/-- All invariants, relative to the initial rows `ini`, `Hr` original rows, pairs `M`. -/
structure PlayInv (ini : ℕ → Finset ℕ) (Hr : ℕ) (M : ℕ → ℕ → ℕ → Prop) (L : LBoard) : Prop where
  odd : Odd L.W
  inv : L.Inv
  g0 : L.G0
  paired : L.Paired
  ordered : L.Ordered
  grows : L.Grows ini Hr
  pi : PI M L
  pairs : PairStructure ini Hr L.W M

theorem Paired.aligned {L : LBoard} (h : L.Paired) :
    ∀ e ∈ L.rows, e.1 ≠ none → Aligned (opn L.W e.2) := by
  intro e he hl c hc hodd
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hodd
  refine ⟨by have := hc.1; omega, fun hm => hc.2 ?_⟩
  have := (h e he hl (2 * k) (by simp) (by have := hc.1; omega)).mp (by simpa using hm)
  simpa using this

/-- What a single lock in a clearing play looks like. -/
def GoodLock (M : ℕ → ℕ → ℕ → Prop) (L : LBoard) (p : ℕ × ℕ) : Prop :=
  Even p.1 ∧ ∃ h : p.2 + 1 < L.rows.length, ∃ a b,
    (L.rows[p.2]).1 = some a ∧ (L.rows[p.2 + 1]'h).1 = some b ∧ M p.1 a b

theorem PlayInv.step {ini Hr M} {L L' : LBoard} {n : ℕ} {p : ℕ × ℕ} (hI : L.PlayInv ini Hr M)
    (hlock : L.toBoard.Lock p) (h : LPlays (L.place p) n L') (hE : L'.toBoard.IsEmpty) :
    GoodLock M L p ∧ (L.place p).PlayInv ini Hr M := by
  have hx := LPlays.first_lock_even hlock h hI.inv hI.g0 hI.paired.aligned hI.odd hE
  obtain ⟨h0, hl0⟩ := LPlays.first_lock_labelled hlock h hI.inv hI.odd hE (r := p.2) (Or.inl rfl)
  obtain ⟨h1, hl1⟩ := LPlays.first_lock_labelled hlock h hI.inv hI.odd hE (r := p.2 + 1) (Or.inr rfl)
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hl0
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hl1
  have hM := twin hI.pairs hI.ordered hI.grows hI.paired hI.pi hlock hx h1 ha hb
  refine ⟨⟨hx, h1, a, b, ha, hb, hM⟩, ⟨hI.odd, hI.inv.place hlock.1.free, hI.g0.place p,
    hI.paired.place hx, hI.ordered.place p, hI.grows.place p,
    PI.place hI.pairs hI.ordered hI.pi h1 ha hb hM, hI.pairs⟩⟩

end OClearing.LBoard

namespace OClearing

/-- A labelled play in which every lock `p`, made from board `L`, satisfies `P L p`. -/
inductive LPlaysP (P : LBoard → ℕ × ℕ → Prop) : LBoard → ℕ → LBoard → Prop
  | nil (L : LBoard) : LPlaysP P L 0 L
  | cons {L L' : LBoard} {n : ℕ} (p : ℕ × ℕ) :
      L.toBoard.Lock p → P L p → LPlaysP P (L.place p) n L' → LPlaysP P L (n + 1) L'

/-- In a play that empties the board, starting from the invariants, every lock is good and is
made from a board satisfying the invariants. -/
theorem LPlays.good {ini Hr M} {L L' : LBoard} {n : ℕ} (h : LPlays L n L')
    (hI : L.PlayInv ini Hr M) (hE : L'.toBoard.IsEmpty) :
    LPlaysP (fun L p => L.PlayInv ini Hr M ∧ L.GoodLock M p) L n L' := by
  induction h with
  | nil L => exact .nil L
  | cons p hlock hrest ih =>
    obtain ⟨hg, hI'⟩ := hI.step hlock hrest hE
    exact .cons p hlock ⟨hI, hg⟩ (ih hI' hE)

end OClearing
