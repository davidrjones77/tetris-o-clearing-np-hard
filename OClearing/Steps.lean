import OClearing.Route
import Mathlib.Algebra.Group.Action.Defs

/-!
# Composing schedule segments

`Steps ext n ext'`: `n` legal locks lead from the abstract board of `ext` to that of `ext'`,
and the total number of extra filled cells grows by `4 n`.
-/

namespace OClearing.Abs

variable {W H : ℕ} {ini : ℕ → Finset ℕ}

/-- Total number of extra filled cells in the rows `< H`. -/
def total (H : ℕ) (ext : ℕ → Finset ℕ) : ℕ := ((List.range H).map fun r => (ext r).card).sum

theorem legal_append {L : LBoard} (ps qs : List (ℕ × ℕ)) :
    L.Legal (ps ++ qs) ↔ L.Legal ps ∧ (L.placeAll ps).Legal qs := by
  induction ps generalizing L with
  | nil => simp [LBoard.Legal, LBoard.placeAll]
  | cons p ps ih =>
    simp only [List.cons_append, LBoard.Legal, ih, LBoard.placeAll_cons]; tauto

theorem placeAll_append (L : LBoard) (ps qs : List (ℕ × ℕ)) :
    L.placeAll (ps ++ qs) = (L.placeAll ps).placeAll qs := by
  simp [LBoard.placeAll, List.foldl_append]

variable (W H ini) in
/-- `n` legal locks lead from `ext` to `ext'`, adding `4 n` extra cells. -/
def Steps (ext : ℕ → Finset ℕ) (n : ℕ) (ext' : ℕ → Finset ℕ) : Prop :=
  (∃ ps : List (ℕ × ℕ), ps.length = n ∧ (board W H ini ext).Legal ps ∧
    (board W H ini ext).placeAll ps = board W H ini ext') ∧
  total H ext' = total H ext + 4 * n

theorem Steps.refl (ext : ℕ → Finset ℕ) : Steps W H ini ext 0 ext :=
  ⟨⟨[], rfl, trivial, rfl⟩, by simp⟩

theorem Steps.trans {e1 e2 e3 : ℕ → Finset ℕ} {n m : ℕ} (h1 : Steps W H ini e1 n e2)
    (h2 : Steps W H ini e2 m e3) : Steps W H ini e1 (n + m) e3 := by
  obtain ⟨⟨ps, hl, hg, he⟩, ht⟩ := h1
  obtain ⟨⟨qs, hl', hg', he'⟩, ht'⟩ := h2
  refine ⟨⟨ps ++ qs, by simp [hl, hl'], (legal_append _ _).mpr ⟨hg, he ▸ hg'⟩, ?_⟩, by omega⟩
  rw [placeAll_append, he, he']

theorem Steps.congr {e1 e2 e2' : ℕ → Finset ℕ} {n : ℕ} (h : Steps W H ini e1 n e2)
    (he : ∀ r, e2 r = e2' r) : Steps W H ini e1 n e2' := by
  have : e2 = e2' := funext he
  exact this ▸ h

theorem total_add {ext : ℕ → Finset ℕ} {a b x : ℕ} (hab : a < b) (hb : b < H)
    (ha : x ∉ ext a ∧ x + 1 ∉ ext a) (hb' : x ∉ ext b ∧ x + 1 ∉ ext b) :
    total H (add ext a b x) = total H ext + 4 := by
  unfold total
  have hcard : ∀ r, (add ext a b x r).card = (ext r).card + (if r = a ∨ r = b then 2 else 0) := by
    intro r; unfold add
    split_ifs with h
    · rcases h with rfl | rfl
      · rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_insert_right, ha.1, ha.2]),
          Finset.card_pair (by omega)]
      · rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_insert_right, hb'.1, hb'.2]),
          Finset.card_pair (by omega)]
    · simp
  simp only [hcard, List.sum_map_add]
  congr 1
  rw [List.sum_map_ite]
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_zero, add_zero]
  have : (List.range H).filter (fun r => decide (r = a ∨ r = b)) = [a, b] := by
    rw [range_split hab hb, List.filter_append, List.filter_cons_of_pos (by simp),
      List.filter_append, List.filter_cons_of_pos (by simp)]
    have e1 : (List.range a).filter (fun r => decide (r = a ∨ r = b)) = [] := by
      rw [List.filter_eq_nil_iff]; intro c hc; simp at hc ⊢; omega
    have e2 : (List.range' (a + 1) (b - a - 1)).filter (fun r => decide (r = a ∨ r = b)) = [] := by
      rw [List.filter_eq_nil_iff]; intro c hc; rw [List.mem_range'_1] at hc; simp; omega
    have e3 : (List.range' (b + 1) (H - b - 1)).filter (fun r => decide (r = a ∨ r = b)) = [] := by
      rw [List.filter_eq_nil_iff]; intro c hc; rw [List.mem_range'_1] at hc; simp; omega
    rw [e1, e2, e3]; rfl
  rw [this]; rfl

/-- **One lock** on adjacent surviving rows `a, b`, on cells open in both. -/
theorem Steps.single {ext : ℕ → Finset ℕ} {a b x : ℕ} (hab : Adj W H ini ext a b)
    (hoa : Opn ini ext x a) (hob : Opn ini ext x b)
    (hlock : (board W H ini ext).toBoard.Lock (x, idx W ini ext a)) :
    Steps W H ini ext 1 (add ext a b x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hab
  refine ⟨⟨[(x, idx W ini ext a)], rfl, ⟨hlock, trivial⟩, place_board h1 h2 h3 h4 h5 x⟩, ?_⟩
  refine total_add h1 h2 ⟨fun h => hoa.1 (Finset.mem_union_right _ h),
    fun h => hoa.2 (Finset.mem_union_right _ h)⟩
    ⟨fun h => hob.1 (Finset.mem_union_right _ h), fun h => hob.2 (Finset.mem_union_right _ h)⟩

/-- A loop of segments. -/
theorem Steps.loop (E : ℕ → ℕ → Finset ℕ) (c : ℕ → ℕ) (t : ℕ)
    (h : ∀ i < t, Steps W H ini (E i) (c i) (E (i + 1))) :
    Steps W H ini (E 0) ((List.range t).map c).sum (E t) := by
  induction t with
  | zero => simpa using Steps.refl (E 0)
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simpa using (ih fun i hi => h i (by omega)).trans (h t (by omega))

end OClearing.Abs

namespace OClearing.Abs

variable {W H : ℕ} {ini : ℕ → Finset ℕ} {ext : ℕ → Finset ℕ}

/-- **A routed lock.** Drop down column `xA` to the level of row `s` (next survivor `t`),
slide right by `e` to column `xA + e`, descend to the level of row `a`, and lock on the
pair `a, b`, supported from below. -/
theorem Steps.route {xA e a b s t : ℕ}
    (hdrop : ∀ r, s ≤ r → r < H → alive W ini ext r → Opn ini ext xA r)
    (hst : Adj W H ini ext s t)
    (hslide : ∀ i ≤ e, Opn ini ext (xA + i) s ∧ Opn ini ext (xA + i) t)
    (hdown : ∀ r, a ≤ r → r ≤ s → alive W ini ext r → Opn ini ext (xA + e) r)
    (has : a ≤ s) (hab : Adj W H ini ext a b) (hob : Opn ini ext (xA + e) b)
    (hW : xA + e + 1 < W)
    (hsupp : idx W ini ext a = 0 ∨
      ∃ d, Adj W H ini ext d a ∧ (xA + e ∈ content ini ext d ∨ xA + e + 1 ∈ content ini ext d)) :
    Steps W H ini ext 1 (add ext a b (xA + e)) := by
  have hsH : s < H := lt_trans hst.1 hst.2.1
  have h1 := reach_drop (x := xA) (a := s) (by omega) hsH.le hdrop
  have h2 := reach_slide h1 hst hW hslide
  have h3 := reach_down h2 has hsH hst.2.2.1 hW hdown
  have hidx := idx_le (W := W) (ini := ini) ext a
  have hl := lock_on h3 (by have := hab.1; have := hab.2.1; omega) hsupp
  exact Steps.single hab (hdown a le_rfl has hab.2.2.1) hob hl

theorem opn_mid {y r : ℕ} (h0 : Opn ini ext y r) (h2 : Opn ini ext (y + 2) r) : Opn ini ext (y + 1) r :=
  ⟨h0.2, h2.1⟩

end OClearing.Abs
