import OClearing.Trace
import OClearing.Moves

/-!
# Abstract boards

During a play that never touches padding, a board is determined by the extra cells `ext r`
filled in each original row `r`: the surviving rows are the rows that are not full, in order.
Placing a piece on two adjacent surviving rows just adds its cells to `ext`.
-/

namespace OClearing.Abs

variable (W H : ℕ) (ini : ℕ → Finset ℕ)

def content (ext : ℕ → Finset ℕ) (r : ℕ) : Finset ℕ := ini r ∪ ext r

/-- Row `r` survives. -/
def alive (ext : ℕ → Finset ℕ) (r : ℕ) : Bool := decide (¬ full W (content ini ext r))

/-- The surviving rows, bottom to top. -/
def live (ext : ℕ → Finset ℕ) : List ℕ := (List.range H).filter (alive W ini ext)

/-- The board described by `ext`. -/
def board (ext : ℕ → Finset ℕ) : LBoard :=
  ⟨W, H, (live W H ini ext).map fun r => (some r, content ini ext r)⟩

/-- Add the cells `x, x+1` to rows `a` and `b`. -/
def add (ext : ℕ → Finset ℕ) (a b x : ℕ) (r : ℕ) : Finset ℕ :=
  if r = a ∨ r = b then ext r ∪ {x, x + 1} else ext r

/-- The index of the surviving row `a`. -/
def idx (ext : ℕ → Finset ℕ) (a : ℕ) : ℕ := ((List.range a).filter (alive W ini ext)).length

variable {W H ini}

theorem range'_split (s m n : ℕ) : List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n :=
  List.range'_append_1.symm

theorem range_split {a b H : ℕ} (hab : a < b) (hb : b < H) :
    List.range H = List.range a ++ a :: (List.range' (a + 1) (b - a - 1) ++
      b :: List.range' (b + 1) (H - b - 1)) := by
  rw [List.range_eq_range', List.range_eq_range']
  rw [show H = a + (H - a) by omega, range'_split, Nat.zero_add]
  congr 1
  rw [show H - a = (H - a - 1) + 1 by omega, List.range'_succ]
  congr 1
  rw [show H - a - 1 = (b - a - 1) + (H - b) by omega, range'_split]
  congr 1
  rw [show a + 1 + (b - a - 1) = b by omega]
  conv_lhs => rw [show H - b = (H - b - 1) + 1 by omega, List.range'_succ]
  congr 2; omega

/-- Splitting the surviving rows at two adjacent ones `a < b`. -/
theorem live_split {ext : ℕ → Finset ℕ} {a b : ℕ} (hab : a < b) (hb : b < H)
    (ha : alive W ini ext a) (hbl : alive W ini ext b)
    (hbet : ∀ c, a < c → c < b → alive W ini ext c = false) :
    live W H ini ext = (List.range a).filter (alive W ini ext) ++
      a :: b :: (List.range' (b + 1) (H - b - 1)).filter (alive W ini ext) := by
  unfold live
  rw [range_split hab hb, List.filter_append, List.filter_cons_of_pos ha, List.filter_append,
    List.filter_cons_of_pos hbl]
  have : (List.range' (a + 1) (b - a - 1)).filter (alive W ini ext) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    rw [List.mem_range'_1] at hc
    simp [hbet c (by omega) (by omega)]
  rw [this, List.nil_append]

theorem content_add (ext : ℕ → Finset ℕ) (a b x r : ℕ) :
    content ini (add ext a b x) r =
      if r = a ∨ r = b then content ini ext r ∪ {x, x + 1} else content ini ext r := by
  unfold content add; split_ifs <;> simp [Finset.union_assoc]

theorem alive_of_alive_add {ext : ℕ → Finset ℕ} {a b x r : ℕ}
    (h : alive W ini (add ext a b x) r) : alive W ini ext r := by
  unfold alive at *; rw [content_add] at h
  simp only [decide_eq_true_eq] at *
  intro hf; apply h; split_ifs
  · exact hf.trans Finset.subset_union_left
  · exact hf

theorem live_add (ext : ℕ → Finset ℕ) (a b x : ℕ) :
    live W H ini (add ext a b x) = (live W H ini ext).filter (alive W ini (add ext a b x)) := by
  unfold live; rw [List.filter_filter]
  congr 1; funext r
  by_cases h : alive W ini (add ext a b x) r
  · simp [h, alive_of_alive_add h]
  · simp [h]

theorem mapIdx_eq_self {α : Type*} (g : ℕ → α → α) (h : ∀ i x, g i x = x) (l : List α) :
    l.mapIdx g = l := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih => rw [List.mapIdx_cons, h, ih _ (fun i x => h (i + 1) x)]

/-- Updating positions `y = |P|` and `y + 1` of `P ++ u :: v :: Q`. -/
theorem mapIdx_two {α : Type*} (f : ℕ → α → α) (P : List α) (u v : α) (Q : List α)
    (hf : ∀ i x, i ≠ P.length → i ≠ P.length + 1 → f i x = x) :
    (P ++ u :: v :: Q).mapIdx f = P ++ f P.length u :: f (P.length + 1) v :: Q := by
  induction P generalizing f with
  | nil =>
    simp only [List.nil_append, List.mapIdx_cons, List.length_nil]
    rw [mapIdx_eq_self _ (fun i x => hf (i + 1 + 1) x (by simp) (by simp))]
  | cons p P ih =>
    rw [List.cons_append, List.mapIdx_cons, hf 0 p (by simp) (by simp),
      ih (fun i => f (i + 1)) (fun i x h1 h2 => hf (i + 1) x (by simp; omega) (by simp; omega))]
    simp

/-- **Placing a piece on two adjacent surviving rows** adds its cells to those rows. -/
theorem place_board {ext : ℕ → Finset ℕ} {a b : ℕ} (hab : a < b) (hb : b < H)
    (ha : alive W ini ext a) (hbl : alive W ini ext b)
    (hbet : ∀ c, a < c → c < b → alive W ini ext c = false) (x : ℕ) :
    (board W H ini ext).place (x, idx W ini ext a) = board W H ini (add ext a b x) := by
  have hsplit := live_split hab hb ha hbl hbet
  set P := (List.range a).filter (alive W ini ext) with hP
  set Q := (List.range' (b + 1) (H - b - 1)).filter (alive W ini ext) with hQ
  have hPa : ∀ r ∈ P, r < a := fun r hr => by
    rw [hP, List.mem_filter, List.mem_range] at hr; exact hr.1
  have hQb : ∀ r ∈ Q, b < r := fun r hr => by
    rw [hQ, List.mem_filter, List.mem_range'_1] at hr; omega
  let g := fun r => ((some r : Option ℕ), content ini ext r)
  let g' := fun r => ((some r : Option ℕ), content ini (add ext a b x) r)
  have hidx : idx W ini ext a = P.length := rfl
  have hrows : (board W H ini ext).rows = P.map g ++ g a :: g b :: Q.map g := by
    simp [board, hsplit, g]
  have hpad : (board W H ini ext).padded (idx W ini ext a) = (board W H ini ext).rows := by
    unfold LBoard.padded; rw [hrows, hidx]; simp
  have hupd : ((board W H ini ext).padded (idx W ini ext a)).mapIdx (LBoard.upd (x, idx W ini ext a))
      = (P ++ a :: b :: Q).map g' := by
    rw [hpad, hrows, mapIdx_two _ _ _ _ _ (fun i y h1 h2 => by
      unfold LBoard.upd; simp only [List.length_map] at h1 h2; rw [ite_eq_right (by simp only [hidx]; omega)])]
    simp only [List.length_map, List.map_append, List.map_cons, LBoard.upd, hidx]
    simp only [true_or, ite_true, or_true, ite_true]
    congr 1
    · apply List.map_congr_left; intro r hr
      have := hPa r hr; simp only [g, g', content_add]; rw [ite_eq_right (by omega)]
    · simp only [g, g', content_add, true_or, ite_true, or_true, List.cons.injEq, true_and]
      apply List.map_congr_left; intro r hr
      have := hQb r hr; rw [ite_eq_right (by omega)]
  have key : ((board W H ini ext).place (x, idx W ini ext a)).rows =
      (board W H ini (add ext a b x)).rows := by
    rw [LBoard.place_rows, hupd]
    show _ = (live W H ini (add ext a b x)).map g'
    rw [live_add, hsplit, List.filter_map]
    rfl
  have e1 : ((board W H ini ext).place (x, idx W ini ext a)).W = W := rfl
  have e2 : ((board W H ini ext).place (x, idx W ini ext a)).H = H := rfl
  revert key e1 e2
  generalize (board W H ini ext).place (x, idx W ini ext a) = L
  rcases L with ⟨W', H', rows'⟩
  intro key e1 e2
  simp only at key e1 e2
  subst e1 e2 key
  rfl

end OClearing.Abs

namespace OClearing.Abs

variable {W H : ℕ} {ini : ℕ → Finset ℕ}

theorem live_split1 (ext : ℕ → Finset ℕ) {a : ℕ} (ha : a ≤ H) :
    live W H ini ext = (List.range a).filter (alive W ini ext) ++
      (List.range' a (H - a)).filter (alive W ini ext) := by
  unfold live
  rw [List.range_eq_range', List.range_eq_range']
  conv_lhs => rw [show H = a + (H - a) by omega, range'_split, Nat.zero_add]
  rw [List.filter_append]

theorem mem_live {ext : ℕ → Finset ℕ} {r : ℕ} : r ∈ live W H ini ext ↔ r < H ∧ alive W ini ext r := by
  simp [live]

theorem live_sorted (ext : ℕ → Finset ℕ) : (live W H ini ext).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

/-- Rows at indices `≥ idx a` have labels `≥ a`; rows below have labels `< a`. -/
theorem live_get_ge {ext : ℕ → Finset ℕ} {a : ℕ} (ha : a ≤ H) {j : ℕ}
    (hj : j < (live W H ini ext).length) (hja : idx W ini ext a ≤ j) :
    a ≤ (live W H ini ext)[j] := by
  have hs := live_split1 (W := W) (ini := ini) ext ha
  have hmem : (live W H ini ext)[j] ∈ (List.range' a (H - a)).filter (alive W ini ext) := by
    have : (live W H ini ext)[j] = ((List.range a).filter (alive W ini ext) ++
        (List.range' a (H - a)).filter (alive W ini ext))[j]'(by rw [← hs]; exact hj) := by
      simp only [← hs]
    rw [this, List.getElem_append_right (by unfold idx at hja; omega)]
    exact List.getElem_mem _
  rw [List.mem_filter, List.mem_range'_1] at hmem; exact hmem.1.1

theorem live_get_lt {ext : ℕ → Finset ℕ} {a : ℕ} (ha : a ≤ H) {j : ℕ}
    (hj : j < (live W H ini ext).length) (hja : j < idx W ini ext a) :
    (live W H ini ext)[j] < a := by
  have hs := live_split1 (W := W) (ini := ini) ext ha
  have hmem : (live W H ini ext)[j] ∈ (List.range a).filter (alive W ini ext) := by
    have : (live W H ini ext)[j] = ((List.range a).filter (alive W ini ext) ++
        (List.range' a (H - a)).filter (alive W ini ext))[j]'(by rw [← hs]; exact hj) := by
      simp only [← hs]
    rw [this, List.getElem_append_left hja]
    exact List.getElem_mem _
  rw [List.mem_filter, List.mem_range] at hmem; exact hmem.1

/-- The surviving row `a` sits at index `idx a`, and the next survivor `b` right above it. -/
theorem live_get_idx {ext : ℕ → Finset ℕ} {a b : ℕ} (hab : a < b) (hb : b < H)
    (ha : alive W ini ext a) (hbl : alive W ini ext b)
    (hbet : ∀ c, a < c → c < b → alive W ini ext c = false) :
    ∃ h : idx W ini ext a + 1 < (live W H ini ext).length,
      (live W H ini ext)[idx W ini ext a] = a ∧ (live W H ini ext)[idx W ini ext a + 1] = b := by
  have hs := live_split hab hb ha hbl hbet
  have hlen : (live W H ini ext).length = idx W ini ext a + 2 +
      ((List.range' (b + 1) (H - b - 1)).filter (alive W ini ext)).length := by
    rw [hs]; simp [idx]; omega
  refine ⟨by omega, ?_, ?_⟩
  · simp only [hs, idx]; simp
  · simp only [hs, idx]; simp

end OClearing.Abs

namespace OClearing.Abs

variable {W H : ℕ} {ini : ℕ → Finset ℕ}

theorem filled_iff (ext : ℕ → Finset ℕ) (c j : ℕ) :
    (board W H ini ext).toBoard.filled c j ↔
      ∃ h : j < (live W H ini ext).length, c ∈ content ini ext (live W H ini ext)[j] := by
  rw [LBoard.filled_iff]; simp [board]

theorem free_of {ext : ℕ → Finset ℕ} {x y : ℕ} (hx : x + 1 < W) (hy : y + 1 < H + 2)
    (h : ∀ jj < 2, ∀ hj : y + jj < (live W H ini ext).length,
      x ∉ content ini ext (live W H ini ext)[y + jj] ∧
        x + 1 ∉ content ini ext (live W H ini ext)[y + jj]) :
    (board W H ini ext).toBoard.Free (x, y) := by
  refine ⟨hx, hy, fun i hi j hj hf => ?_⟩
  obtain ⟨hl, hm⟩ := (filled_iff ext _ _).mp hf
  interval_cases i
  · exact (h j hj hl).1 (by simpa using hm)
  · exact (h j hj hl).2 hm

theorem notin_of_free {ext : ℕ → Finset ℕ} {x y : ℕ} (hf : (board W H ini ext).toBoard.Free (x, y))
    {jj : ℕ} (hjj : jj < 2) (hj : y + jj < (live W H ini ext).length) {i : ℕ} (hi : i < 2) :
    x + i ∉ content ini ext (live W H ini ext)[y + jj] := fun hm =>
  hf.2.2 i hi jj hjj ((filled_iff ext _ _).mpr ⟨hj, hm⟩)

theorem idx_le (ext : ℕ → Finset ℕ) (a : ℕ) : idx W ini ext a ≤ a := by
  unfold idx
  exact (List.length_filter_le _ _).trans (by simp)

/-- **Drop to row `a`.** If column `x` is open in every surviving row from `a` upward, the
piece reaches the level of row `a`. -/
theorem reach_drop {ext : ℕ → Finset ℕ} {x a : ℕ} (hx : x + 1 < W) (ha : a ≤ H)
    (hopen : ∀ r, a ≤ r → r < H → alive W ini ext r →
      x ∉ content ini ext r ∧ x + 1 ∉ content ini ext r) :
    (board W H ini ext).toBoard.Reach (x, idx W ini ext a) := by
  apply Board.reach_drop (by show idx W ini ext a ≤ H; have := idx_le (W := W) (ini := ini) ext a; omega)
  intro y' hy' hyH
  change y' ≤ H at hyH
  refine free_of hx (by omega) ?_
  intro jj _ hj
  have hge := live_get_ge (ha := ha) hj (by omega)
  have hmem := (mem_live (W := W) (H := H) (ini := ini) (ext := ext)).mp (List.getElem_mem hj)
  exact hopen _ hge hmem.1 hmem.2

end OClearing.Abs
