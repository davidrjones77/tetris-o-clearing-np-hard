import OClearingNP.Tableau
import NPComplete

/-!
# The decision problem and its encoding

An instance is an arbitrary rectangular board, given explicitly by its `H` rows of `W` cells, and
a number `N` of O pieces. It is encoded over `{0, 1}` as

  `0^W 1 0^H 1 (the W·H cells, row by row from the bottom, 1 = filled) 0^N 1`,

so the dimensions and the piece count are written in unary; `0^N` is the explicit list of the `N`
pieces of the sequence. `encode_injective` shows that the encoding is faithful and
`exists_encode_iff` characterises the strings that encode an instance.
-/

namespace OClearing

open NPComplete.BitEncoding (Bits encodeNat encodeNat_length encodeNat_getElem)

/-- **Instances of O-clearing**: a rectangular board (every one of the `H` rows is listed and lies
within the width) and a number of pieces. No other condition is imposed. -/
structure Instance where
  board : Board
  count : ℕ
  rows_length : board.rows.length = board.H
  rows_subset : ∀ s ∈ board.rows, s ⊆ Finset.range board.W

/-- **The O-clearing problem**: placing exactly `count` O pieces can empty the board. -/
def Instance.Clears (I : Instance) : Prop := Clearable I.board I.count

/-- The cells of a row, `true` for filled. -/
def rowBits (W : ℕ) (s : Finset ℕ) : Bits := (List.range W).map fun c => decide (c ∈ s)

/-- The encoding of an instance. -/
def Instance.encode (I : Instance) : Bits :=
  encodeNat I.board.W ++ (encodeNat I.board.H ++
    (I.board.rows.flatMap (rowBits I.board.W) ++ encodeNat I.count))

theorem rowBits_length (W : ℕ) (s : Finset ℕ) : (rowBits W s).length = W := by simp [rowBits]

theorem flatMap_rowBits_length (W : ℕ) (l : List (Finset ℕ)) :
    (l.flatMap (rowBits W)).length = l.length * W := by
  induction l with
  | nil => simp
  | cons s l ih => simp [rowBits_length, ih]; ring

theorem flatMap_rowBits_getD (W : ℕ) (l : List (Finset ℕ)) (r c : ℕ) (hc : c < W) :
    (l.flatMap (rowBits W)).getD (r * W + c) false = true ↔ c ∈ l.getD r ∅ := by
  induction l generalizing r with
  | nil => simp
  | cons s l ih =>
    rw [List.flatMap_cons]
    cases r with
    | zero =>
      rw [List.getD_append _ _ _ _ (by rw [rowBits_length]; omega)]
      simp [rowBits, hc, List.getD_eq_getElem?_getD]
    | succ r =>
      rw [List.getD_append_right _ _ _ _ (by rw [rowBits_length]; nlinarith), rowBits_length,
        show (r + 1) * W + c - W = r * W + c by rw [Nat.succ_mul]; omega, ih r,
        List.getD_cons_succ]

theorem encodeNat_getD (n i : ℕ) : (encodeNat n).getD i false = true ↔ i = n := by
  by_cases h : i < (encodeNat n).length
  · rw [List.getD_eq_getElem _ _ h, encodeNat_getElem]; simp
  · rw [List.getD_eq_default _ _ (by omega)]
    rw [encodeNat_length] at h
    simp; omega

theorem Instance.encode_length (I : Instance) :
    I.encode.length = I.board.W + I.board.H + 3 + I.board.H * I.board.W + I.count := by
  simp only [encode, List.length_append, encodeNat_length, flatMap_rowBits_length, I.rows_length]
  omega

/-- Every index of the cell block is of the form `r * W + c`. -/
theorem split_index {W H j : ℕ} (h : j < H * W) : ∃ r < H, ∃ c < W, j = r * W + c := by
  have hW : 0 < W := by rcases Nat.eq_zero_or_pos W with rfl | h' <;> simp_all
  refine ⟨j / W, Nat.div_lt_of_lt_mul (by rwa [mul_comm]), j % W, Nat.mod_lt _ hW, ?_⟩
  rw [mul_comm]; exact (Nat.div_add_mod j W).symm

theorem index_lt {W H r c : ℕ} (hr : r < H) (hc : c < W) : r * W + c < H * W := by
  have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at this; omega

/-- The cell `(c, r)` of the board is the bit at `W + H + 2 + (r * W + c)`. -/
theorem Instance.encode_cell (I : Instance) {r c : ℕ} (hr : r < I.board.H) (hc : c < I.board.W) :
    I.encode.getD (I.board.W + I.board.H + 2 + (r * I.board.W + c)) false = true ↔
      I.board.filled c r := by
  have hi := index_lt hr hc
  unfold encode
  rw [List.getD_append_right _ _ _ _ (by rw [encodeNat_length]; omega),
    List.getD_append_right _ _ _ _ (by rw [encodeNat_length, encodeNat_length]; omega),
    List.getD_append _ _ _ _ (by
      rw [encodeNat_length, encodeNat_length, flatMap_rowBits_length, I.rows_length]; omega),
    encodeNat_length, encodeNat_length,
    show I.board.W + I.board.H + 2 + (r * I.board.W + c) - (I.board.W + 1) - (I.board.H + 1) =
      r * I.board.W + c by omega, flatMap_rowBits_getD _ _ _ _ hc]
  rfl

/-- **The bits of an encoding.** -/
theorem Instance.encode_getD (I : Instance) (i : ℕ) : I.encode.getD i false = true ↔
    i = I.board.W ∨ i = I.board.W + 1 + I.board.H ∨
      i = I.board.W + I.board.H + 2 + I.board.H * I.board.W + I.count ∨
      ∃ r < I.board.H, ∃ c < I.board.W,
        i = I.board.W + I.board.H + 2 + (r * I.board.W + c) ∧ I.board.filled c r := by
  set W := I.board.W with hW
  set H := I.board.H with hH
  have hno : ∀ {i : ℕ}, i < W + H + 2 ∨ W + H + 2 + H * W ≤ i →
      ¬ ∃ r < H, ∃ c < W, i = W + H + 2 + (r * W + c) ∧ I.board.filled c r := by
    rintro i hi ⟨r, hr, c, hc, rfl, -⟩
    have := index_lt hr hc
    omega
  have hen : I.encode = encodeNat W ++ (encodeNat H ++
    (I.board.rows.flatMap (rowBits W) ++ encodeNat I.count)) := rfl
  have hlen : (I.board.rows.flatMap (rowBits W)).length = H * W := by
    rw [flatMap_rowBits_length, I.rows_length]
  by_cases h1 : i < W + 1
  · rw [hen, List.getD_append _ _ _ _ (by rw [encodeNat_length]; omega), encodeNat_getD]
    have := hno (i := i) (Or.inl (by omega))
    constructor
    · intro h; exact Or.inl h
    · rintro (h | h | h | h)
      · exact h
      · omega
      · omega
      · exact absurd h this
  by_cases h2 : i < W + H + 2
  · rw [hen, List.getD_append_right _ _ _ _ (by rw [encodeNat_length]; omega),
      List.getD_append _ _ _ _ (by rw [encodeNat_length, encodeNat_length]; omega),
      encodeNat_getD, encodeNat_length]
    have := hno (i := i) (Or.inl h2)
    constructor
    · intro h; exact Or.inr (Or.inl (by omega))
    · rintro (h | h | h | h)
      · omega
      · omega
      · omega
      · exact absurd h this
  by_cases h3 : i < W + H + 2 + H * W
  · obtain ⟨r, hr, c, hc, hj⟩ := split_index (show i - (W + H + 2) < H * W by omega)
    obtain rfl : i = W + H + 2 + (r * W + c) := by omega
    rw [I.encode_cell hr hc]
    constructor
    · intro h; exact Or.inr (Or.inr (Or.inr ⟨r, hr, c, hc, rfl, h⟩))
    · rintro (h | h | h | ⟨r', hr', c', hc', he, h⟩)
      · omega
      · omega
      · omega
      · have he' : r' * W + c' = r * W + c := by omega
        have hWpos : 0 < W := by omega
        have e1 : r' = r := by
          have := congrArg (· / W) he'
          simpa [Nat.add_div_of_dvd_right, Nat.mul_div_cancel _ hWpos, Nat.div_eq_of_lt hc,
            Nat.div_eq_of_lt hc'] using this
        subst e1
        obtain rfl : c' = c := by omega
        exact h
  · rw [hen, List.getD_append_right _ _ _ _ (by rw [encodeNat_length]; omega),
      List.getD_append_right _ _ _ _ (by rw [encodeNat_length, encodeNat_length]; omega),
      List.getD_append_right _ _ _ _ (by rw [encodeNat_length, encodeNat_length, hlen]; omega),
      encodeNat_getD, encodeNat_length, encodeNat_length, hlen]
    have := hno (i := i) (Or.inr (by omega))
    constructor
    · intro h; exact Or.inr (Or.inr (Or.inl (by omega)))
    · rintro (h | h | h | h)
      · omega
      · omega
      · omega
      · exact absurd h this

/-! ## Parsing -/

open Classical in
/-- The length of the run of zeros starting at `p` in a string of length `l`, whose ones are the
positions satisfying `b`. -/
noncomputable def zrun (b : ℕ → Prop) (l p : ℕ) : ℕ :=
  ∑ i ∈ Finset.range l, if (∀ j < i + 1, ¬ b (p + j)) ∧ p + i < l then 1 else 0

/-- Counting a downward closed predicate. -/
theorem lt_count_iff {Q : ℕ → Prop} [DecidablePred Q] (hQ : ∀ i j, i ≤ j → Q j → Q i) (l j : ℕ) :
    j < (∑ i ∈ Finset.range l, if Q i then 1 else 0) ↔ Q j ∧ j < l := by
  induction l generalizing j with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ]
    by_cases hl : Q l
    · have hall : (∑ i ∈ Finset.range l, if Q i then 1 else 0) = l := by
        rw [Finset.sum_congr rfl fun i hi =>
          ite_eq_left (hQ i l (Finset.mem_range.1 hi).le hl)]
        simp
      rw [hall, ite_eq_left hl]
      exact ⟨fun h => ⟨hQ j l (by omega) hl, h⟩, fun h => h.2⟩
    · rw [ite_eq_right hl, Nat.add_zero, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rcases Nat.lt_or_ge j l with h3 | h3
        · exact h3
        · obtain rfl : j = l := by omega
          exact absurd h1 hl

theorem lt_zrun_iff (b : ℕ → Prop) (l p j : ℕ) :
    j < zrun b l p ↔ (∀ i < j + 1, ¬ b (p + i)) ∧ p + j < l := by
  classical
  unfold zrun
  rw [lt_count_iff (Q := fun i => (∀ j < i + 1, ¬ b (p + j)) ∧ p + i < l)]
  · constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by omega⟩
  · rintro i j hij ⟨h1, h2⟩
    exact ⟨fun k hk => h1 k (by omega), by omega⟩

/-- A run of zeros ended by a one is measured correctly. -/
theorem zrun_eq {b : ℕ → Prop} {l p n : ℕ} (h0 : ∀ j < n, ¬ b (p + j)) (h1 : b (p + n))
    (hl : p + n < l) : zrun b l p = n := by
  refine le_antisymm ?_ ?_
  · by_contra hc
    exact ((lt_zrun_iff b l p n).1 (by omega)).1 n (by omega) h1
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    · have := (lt_zrun_iff b l p (n - 1)).2 ⟨fun i hi => h0 i (by omega), by omega⟩
      omega

theorem zrun_zero {b : ℕ → Prop} {l p j : ℕ} (h : j < zrun b l p) : ¬ b (p + j) :=
  ((lt_zrun_iff b l p j).1 h).1 j (by omega)

/-- The width read off a string. -/
noncomputable def pW (b : ℕ → Prop) (l : ℕ) : ℕ := zrun b l 0

/-- The height read off a string. -/
noncomputable def pH (b : ℕ → Prop) (l : ℕ) : ℕ := zrun b l (pW b l + 1)

/-- The first position of the piece count. -/
noncomputable def pE (b : ℕ → Prop) (l : ℕ) : ℕ := pW b l + pH b l + 2 + pH b l * pW b l

/-- The piece count read off a string. -/
noncomputable def pN (b : ℕ → Prop) (l : ℕ) : ℕ := zrun b l (pE b l)

/-- The cell in row `r` and column `c` read off a string. -/
def pCell (b : ℕ → Prop) (W H r c : ℕ) : Prop := b (W + H + 2 + (r * W + c))

/-- The string has the shape of an encoding. -/
def POk (b : ℕ → Prop) (l : ℕ) : Prop :=
  b (pW b l) ∧ b (pW b l + 1 + pH b l) ∧ b (pE b l + pN b l) ∧ l = pE b l + pN b l + 1

/-- The ones of a string. -/
def ones (s : Bits) (i : ℕ) : Prop := s.getD i false = true

namespace Instance

variable (I : Instance)

theorem parse_W : pW (ones I.encode) I.encode.length = I.board.W := by
  refine zrun_eq (fun j hj => ?_) ?_ (by rw [I.encode_length]; omega)
  · intro h
    rcases (I.encode_getD _).1 h with h | h | h | ⟨r, _, c, _, h, _⟩ <;> omega
  · exact (I.encode_getD _).2 (Or.inl (by omega))

theorem parse_H : pH (ones I.encode) I.encode.length = I.board.H := by
  unfold pH
  rw [I.parse_W]
  refine zrun_eq (fun j hj => ?_) ?_ (by rw [I.encode_length]; omega)
  · intro h
    rcases (I.encode_getD _).1 h with h | h | h | ⟨r, _, c, _, h, _⟩ <;> omega
  · exact (I.encode_getD _).2 (Or.inr (Or.inl rfl))

theorem parse_E : pE (ones I.encode) I.encode.length =
    I.board.W + I.board.H + 2 + I.board.H * I.board.W := by
  unfold pE; rw [I.parse_W, I.parse_H]

theorem parse_N : pN (ones I.encode) I.encode.length = I.count := by
  unfold pN
  rw [I.parse_E]
  refine zrun_eq (fun j hj => ?_) ?_ (by rw [I.encode_length]; omega)
  · intro h
    rcases (I.encode_getD _).1 h with h | h | h | ⟨r, hr, c, hc, h, _⟩
    · omega
    · omega
    · omega
    · have := index_lt hr hc; omega
  · exact (I.encode_getD _).2 (Or.inr (Or.inr (Or.inl rfl)))

theorem parse_ok : POk (ones I.encode) I.encode.length := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [I.parse_W]; exact (I.encode_getD _).2 (Or.inl rfl)
  · rw [I.parse_W, I.parse_H]; exact (I.encode_getD _).2 (Or.inr (Or.inl rfl))
  · rw [I.parse_E, I.parse_N]; exact (I.encode_getD _).2 (Or.inr (Or.inr (Or.inl rfl)))
  · rw [I.parse_E, I.parse_N, I.encode_length]; omega

/-- The matrix read off the encoding describes the board. -/
theorem rep : Rep I.board I.board.W I.board.H fun r c => r < I.board.H ∧ c < I.board.W ∧
    pCell (ones I.encode) I.board.W I.board.H r c := by
  refine ⟨rfl, rfl, I.rows_length.le, I.rows_subset, fun r c => ?_⟩
  constructor
  · intro h
    have h' := h
    unfold Board.filled at h'
    have hr : r < I.board.rows.length := by
      by_contra hr
      rw [List.getD_eq_default _ _ (by omega)] at h'
      simp at h'
    rw [List.getD_eq_getElem _ _ hr] at h'
    have hc : c < I.board.W := by simpa using I.rows_subset _ (List.getElem_mem hr) h'
    rw [I.rows_length] at hr
    exact ⟨hr, hc, (I.encode_cell hr hc).2 h⟩
  · rintro ⟨hr, hc, h⟩
    exact (I.encode_cell hr hc).1 h

end Instance

/-- Two strings of the same length with the same ones are equal. -/
theorem bits_ext {s t : Bits} (hl : s.length = t.length) (h : ∀ i, ones s i ↔ ones t i) :
    s = t := by
  refine List.ext_getElem hl fun i h1 h2 => ?_
  have := h i
  unfold ones at this
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact Bool.eq_iff_iff.2 this

open Classical in
/-- **The strings that encode an instance.** -/
theorem exists_encode_iff (s : Bits) : (∃ I : Instance, I.encode = s) ↔ POk (ones s) s.length := by
  constructor
  · rintro ⟨I, rfl⟩; exact I.parse_ok
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := h
    let W := pW (ones s) s.length
    let H := pH (ones s) s.length
    let I : Instance :=
      { board := ⟨W, H, (List.range H).map fun r => (Finset.range W).filter fun c =>
          pCell (ones s) W H r c⟩
        count := pN (ones s) s.length
        rows_length := by simp
        rows_subset := by
          intro t ht
          simp only [List.mem_map] at ht
          obtain ⟨r, -, rfl⟩ := ht
          exact Finset.filter_subset _ _ }
    have hE : pE (ones s) s.length = W + H + 2 + H * W := rfl
    have hfill : ∀ r < H, ∀ c < W, (I.board.filled c r ↔ pCell (ones s) W H r c) := by
      intro r hr c hc
      simp [I, Board.filled, hr, hc, List.getD_eq_getElem?_getD]
    refine ⟨I, bits_ext ?_ fun i => ?_⟩
    · rw [I.encode_length, h4, hE]; simp only [I]; omega
    · refine (I.encode_getD i).trans ?_
      change i = W ∨ i = W + 1 + H ∨ i = W + H + 2 + H * W + pN (ones s) s.length ∨
        (∃ r < H, ∃ c < W, i = W + H + 2 + (r * W + c) ∧ I.board.filled c r) ↔ ones s i
      constructor
      · rintro (rfl | rfl | rfl | ⟨r, hr, c, hc, rfl, hf⟩)
        · exact h1
        · exact h2
        · exact h3
        · exact (hfill r hr c hc).1 hf
      · intro hi
        by_cases c1 : i < W
        · have := zrun_zero (b := ones s) (l := s.length) (p := 0) c1
          rw [Nat.zero_add] at this; exact absurd hi this
        by_cases c2 : i = W
        · exact Or.inl c2
        by_cases c3 : i < W + 1 + H
        · have := zrun_zero (b := ones s) (l := s.length) (p := W + 1) (j := i - (W + 1))
            (show i - (W + 1) < H by omega)
          rw [show W + 1 + (i - (W + 1)) = i by omega] at this
          exact absurd hi this
        by_cases c4 : i = W + 1 + H
        · exact Or.inr (Or.inl c4)
        by_cases c5 : i < W + H + 2 + H * W
        · obtain ⟨r, hr, c, hc, hj⟩ := split_index (show i - (W + H + 2) < H * W by omega)
          obtain rfl : i = W + H + 2 + (r * W + c) := by omega
          exact Or.inr (Or.inr (Or.inr ⟨r, hr, c, hc, rfl, (hfill r hr c hc).2 hi⟩))
        by_cases c6 : i < W + H + 2 + H * W + pN (ones s) s.length
        · have := zrun_zero (b := ones s) (l := s.length) (p := pE (ones s) s.length)
            (j := i - (W + H + 2 + H * W)) (show _ < pN (ones s) s.length by omega)
          rw [hE, show W + H + 2 + H * W + (i - (W + H + 2 + H * W)) = i by omega] at this
          exact absurd hi this
        · refine Or.inr (Or.inr (Or.inl ?_))
          have : i < s.length := by
            by_contra hc
            unfold ones at hi
            rw [List.getD_eq_default _ _ (by omega)] at hi
            simp at hi
          rw [h4, hE] at this
          omega

/-- **The encoding is faithful.** -/
theorem Instance.encode_injective : Function.Injective Instance.encode := by
  intro I J h
  have hW : I.board.W = J.board.W := by rw [← I.parse_W, ← J.parse_W, h]
  have hH : I.board.H = J.board.H := by rw [← I.parse_H, ← J.parse_H, h]
  have hN : I.count = J.count := by rw [← I.parse_N, ← J.parse_N, h]
  have hrows : I.board.rows = J.board.rows := by
    refine List.ext_getElem (by rw [I.rows_length, J.rows_length, hH]) fun r h1 h2 => ?_
    ext c
    have e1 := I.rep.cell r c
    have e2 := J.rep.cell r c
    unfold Board.filled at e1 e2
    rw [List.getD_eq_getElem _ _ h1] at e1
    rw [List.getD_eq_getElem _ _ h2] at e2
    rw [e1, e2, h, hW, hH]
  obtain ⟨⟨W, H, rows⟩, N, _, _⟩ := I
  obtain ⟨⟨W', H', rows'⟩, N', _, _⟩ := J
  simp only at hW hH hN hrows
  subst hW hH hN hrows
  rfl

end OClearing
