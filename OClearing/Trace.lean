import OClearing.PlayInv

/-!
# Plays as lists of locks

A play is a list of lock positions; `L.state ps i` is the board after the first `i` locks.
Rows only disappear, so a row alive at a later state is alive at every earlier one.
-/

namespace OClearing.LBoard

/-- Place a list of pieces in order. -/
def placeAll (L : LBoard) (ps : List (ℕ × ℕ)) : LBoard := ps.foldl place L

/-- The board after the first `i` locks. -/
def state (L : LBoard) (ps : List (ℕ × ℕ)) (i : ℕ) : LBoard := L.placeAll (ps.take i)

/-- Every lock of `ps` is legal in turn. -/
def Legal (L : LBoard) : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: ps => L.toBoard.Lock p ∧ (L.place p).Legal ps

theorem _root_.OClearing.LPlays.toList {L L' : LBoard} {n : ℕ} (h : LPlays L n L') :
    ∃ ps : List (ℕ × ℕ), ps.length = n ∧ L.Legal ps ∧ L.placeAll ps = L' := by
  induction h with
  | nil L => exact ⟨[], rfl, trivial, rfl⟩
  | cons p hlock _ ih =>
    obtain ⟨ps, hl, hleg, he⟩ := ih
    exact ⟨p :: ps, by simp [hl], ⟨hlock, hleg⟩, he⟩

theorem ofList {L : LBoard} {ps : List (ℕ × ℕ)} (h : L.Legal ps) :
    LPlays L ps.length (L.placeAll ps) := by
  induction ps generalizing L with
  | nil => exact .nil L
  | cons p ps ih => exact .cons p h.1 (ih h.2)

theorem state_zero (L : LBoard) (ps) : L.state ps 0 = L := rfl

theorem state_succ (L : LBoard) (p : ℕ × ℕ) (ps) (i : ℕ) :
    L.state (p :: ps) (i + 1) = (L.place p).state ps i := rfl

/-- The row labelled `r` survives. -/
def Alive (L : LBoard) (r : ℕ) : Prop := ∃ e ∈ L.rows, e.1 = some r

theorem Alive.of_place {L : LBoard} {p : ℕ × ℕ} {r : ℕ} (h : (L.place p).Alive r) : L.Alive r := by
  obtain ⟨e, he, hl⟩ := h
  rw [place_rows, List.mem_filter, List.mem_mapIdx] at he
  obtain ⟨⟨i, hi, rfl⟩, -⟩ := he
  by_cases hli : i < L.rows.length
  · have hpi := L.padded_lt (y := p.2) hli hi
    refine ⟨_, List.getElem_mem hli, ?_⟩
    by_cases hc : i = p.2 ∨ i = p.2 + 1
    · rw [upd_of_eq hc, hpi] at hl; exact hl
    · rw [upd_of_ne hc, hpi] at hl; exact hl
  · have hpi := L.padded_ge (y := p.2) (by omega) hi
    by_cases hc : i = p.2 ∨ i = p.2 + 1
    · rw [upd_of_eq hc, hpi] at hl; simp at hl
    · rw [upd_of_ne hc, hpi] at hl; simp at hl

/-- Rows never come back. -/
theorem alive_mono {L : LBoard} {ps : List (ℕ × ℕ)} {i j : ℕ} (hij : i ≤ j) {r : ℕ}
    (h : (L.state ps j).Alive r) : (L.state ps i).Alive r := by
  induction ps generalizing L i j with
  | nil => simpa [state, placeAll] using h
  | cons p ps ih =>
    rcases i with _ | i
    · rcases j with _ | j
      · exact h
      · rw [state_succ] at h
        have := ih (L := L.place p) (Nat.zero_le j) h
        exact this.of_place
    · rcases j with _ | j
      · omega
      · rw [state_succ] at h ⊢; exact ih (by omega) h

theorem placeAll_cons (L : LBoard) (p) (ps) : L.placeAll (p :: ps) = (L.place p).placeAll ps := rfl

/-- In a play that empties the board, every state satisfies the invariants and every lock is
good. -/
theorem good_at {ini Hr M} {L : LBoard} {ps : List (ℕ × ℕ)} (hleg : L.Legal ps)
    (hE : (L.placeAll ps).toBoard.IsEmpty) (hI : L.PlayInv ini Hr M) :
    (L.state ps ps.length).PlayInv ini Hr M ∧
    ∀ i (hi : i < ps.length), (L.state ps i).PlayInv ini Hr M ∧
      (L.state ps i).GoodLock M ps[i] ∧ (L.state ps i).toBoard.Lock ps[i] := by
  induction ps generalizing L with
  | nil => exact ⟨hI, fun i hi => absurd hi (by simp)⟩
  | cons p ps ih =>
    obtain ⟨hg, hI'⟩ := hI.step hleg.1 (ofList hleg.2) hE
    obtain ⟨hfin, hrest⟩ := ih hleg.2 hE hI'
    refine ⟨hfin, fun i hi => ?_⟩
    rcases i with _ | i
    · exact ⟨hI, hg, hleg.1⟩
    · exact hrest i (by simpa using hi)

/-- **Every opening gets filled.** If cell `x` of row `r` is open now and the play empties the
board, then some lock of the play fills it, filling a designated pair containing `r`. -/
theorem filled_at {ini Hr M} {L : LBoard} {ps : List (ℕ × ℕ)} (hleg : L.Legal ps)
    (hE : (L.placeAll ps).toBoard.IsEmpty) (hI : L.PlayInv ini Hr M) {x r : ℕ} (hx : Even x)
    (ho : L.OpenAt x r) :
    ∃ i, ∃ hi : i < ps.length, (L.state ps i).OpenAt x r ∧ x = (ps[i]).1 ∧
      ∃ h : (ps[i]).2 + 1 < (L.state ps i).rows.length, ∃ a b,
        ((L.state ps i).rows[(ps[i]).2]).1 = some a ∧ ((L.state ps i).rows[(ps[i]).2 + 1]'h).1 = some b ∧
        M x a b ∧ (r = a ∨ r = b) := by
  induction ps generalizing L with
  | nil =>
    exfalso
    obtain ⟨-, e, he, hl, -⟩ := ho
    have h1 := hI.g0.nonempty e he (by rw [hl]; simp)
    have h2 := hE e.2 (List.mem_map_of_mem he)
    rw [h2] at h1; simp at h1
  | cons p ps ih =>
    obtain ⟨hg, hI'⟩ := hI.step hleg.1 (ofList hleg.2) hE
    obtain ⟨hpx, hy, a, b, ha, hb, hM⟩ := hg
    by_cases hfill : (x = p.1 ∨ x = p.1 + 1) ∧ (r = a ∨ r = b)
    · have hxp : x = p.1 := by
        rcases hfill.1 with h | h
        · exact h
        · exfalso; obtain ⟨k, hk⟩ := hx; obtain ⟨j, hj⟩ := hpx; omega
      refine ⟨0, by simp, ho, hxp, hy, a, b, ha, hb, hxp ▸ hM, hfill.2⟩
    · have ho' : (L.place p).OpenAt x r := (openAt_place hI.ordered hy ha hb x r).mpr ⟨ho, hfill⟩
      obtain ⟨i, hi, h1, h2, h3⟩ := ih hleg.2 hE hI' ho'
      exact ⟨i + 1, by simpa using hi, h1, h2, h3⟩

end OClearing.LBoard
