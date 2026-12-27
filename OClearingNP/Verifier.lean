import OClearingNP.Instance
import OClearingNP.Definable
import OClearingNP.Machine

/-!
# O-clearing is in NP

The certificate consists of the bits of a tableau (`Tableau.lean`): the boards after `0, …, N`
pieces and, for every piece, the sets of positions reached after `0, …, W (H + 2)` rounds of
moves. The verifier checks that the input has the shape of an encoding and that the tableau
conditions hold. It is a definable predicate of the paired input, so `Machine.lean` turns it into
a polynomial-time Turing machine.
-/

namespace OClearing

open NPComplete.BitEncoding (Bits)
open NPComplete.CookLevin (pairBits InNP)
open Lang

/-! ## Splitting the paired input -/

theorem pairBits_even (s w : Bits) {j : ℕ} (hj : j < s.length) : ones (pairBits s w) (2 * j) := by
  unfold ones
  induction s generalizing j with
  | nil => simp at hj
  | cons b s ih =>
    cases j with
    | zero => simp [pairBits]
    | succ j =>
      have := ih (j := j) (by simpa using hj)
      simpa [pairBits, Nat.mul_succ, List.getD_cons_succ] using this

theorem pairBits_sep (s w : Bits) : ¬ ones (pairBits s w) (2 * s.length) := by
  unfold ones
  induction s with
  | nil => simp [pairBits]
  | cons b s ih =>
    simpa [pairBits, Nat.mul_succ, List.getD_cons_succ] using ih

theorem pairBits_odd (s w : Bits) {j : ℕ} (hj : j < s.length) :
    ones (pairBits s w) (2 * j + 1) ↔ ones s j := by
  unfold ones
  induction s generalizing j with
  | nil => simp at hj
  | cons b s ih =>
    cases j with
    | zero => simp [pairBits]
    | succ j =>
      have := ih (j := j) (by simpa using hj)
      simpa [pairBits, Nat.mul_succ, List.getD_cons_succ] using this

theorem pairBits_witness (s w : Bits) (i : ℕ) :
    ones (pairBits s w) (2 * s.length + 1 + i) ↔ ones w i := by
  have h1 : pairBits s w = pairBits s [] ++ w := by simp [pairBits]
  have h2 : (pairBits s []).length = 2 * s.length + 1 := by
    rw [NPComplete.CookLevin.pairBits_length]; rfl
  unfold ones
  rw [h1, List.getD_append_right _ _ _ _ (by omega), h2, Nat.add_sub_cancel_left]

/-- The length of the instance part of a paired input. -/
noncomputable def lx (P : Bits) : ℕ := zrun (fun j => ¬ ones P (2 * j)) P.length 0

/-- The ones of the instance part. -/
def sb (P : Bits) (i : ℕ) : Prop := i < lx P ∧ ones P (2 * i + 1)

/-- The ones of the certificate part. -/
def wb (P : Bits) (i : ℕ) : Prop := ones P (2 * lx P + 1 + i)

theorem lx_pair (s w : Bits) : lx (pairBits s w) = s.length := by
  refine zrun_eq (fun j hj => ?_) ?_ ?_
  · rw [Nat.zero_add]; exact not_not.2 (pairBits_even s w hj)
  · rw [Nat.zero_add]; exact pairBits_sep s w
  · rw [NPComplete.CookLevin.pairBits_length]; omega

theorem sb_pair (s w : Bits) : sb (pairBits s w) = ones s := by
  funext i
  refine propext ?_
  unfold sb
  rw [lx_pair]
  constructor
  · rintro ⟨h1, h2⟩; exact (pairBits_odd s w h1).1 h2
  · intro h
    have hi : i < s.length := by
      by_contra hc
      unfold ones at h
      rw [List.getD_eq_default _ _ (by omega)] at h
      simp at h
    exact ⟨hi, (pairBits_odd s w hi).2 h⟩

theorem wb_pair (s w : Bits) : wb (pairBits s w) = ones w := by
  funext i
  unfold wb
  rw [lx_pair]
  exact propext (pairBits_witness s w i)

/-! ## The certificate -/

/-- The number of bits describing the boards. -/
def sTot (W H N : ℕ) : ℕ := (N + 1) * H * W

/-- The number of bits describing the movements. -/
def rTot (W H N : ℕ) : ℕ := N * (W * (H + 2) + 1) * (H + 2) * W

/-- The boards read off a certificate. -/
def cS (w : ℕ → Prop) (W H : ℕ) (t r c : ℕ) : Prop := r < H ∧ c < W ∧ w ((t * H + r) * W + c)

/-- The reachable sets read off a certificate. -/
def cR (w : ℕ → Prop) (W H N : ℕ) (t k y x : ℕ) : Prop :=
  w (sTot W H N + (((t * (W * (H + 2) + 1) + k) * (H + 2) + y) * W + x))

/-- **The verifier**: `b` holds the ones of an instance string of length `l`, `w` the ones of the
certificate. -/
def Accepts (b : ℕ → Prop) (l : ℕ) (w : ℕ → Prop) : Prop :=
  POk b l ∧ Tab (pW b l) (pH b l) (pN b l)
    (fun r c => r < pH b l ∧ c < pW b l ∧ pCell b (pW b l) (pH b l) r c)
    (cS w (pW b l) (pH b l)) (cR w (pW b l) (pH b l) (pN b l))

theorem Tab.congr {W H N : ℕ} {M0 : ℕ → ℕ → Prop} {S S' : ℕ → ℕ → ℕ → Prop}
    {R R' : ℕ → ℕ → ℕ → ℕ → Prop} (hS : ∀ t ≤ N, ∀ r c, S t r c ↔ S' t r c)
    (hR : ∀ t < N, ∀ k ≤ W * (H + 2), ∀ y < H + 2, ∀ x < W, (R t k y x ↔ R' t k y x))
    (h : Tab W H N M0 S R) : Tab W H N M0 S' R' := by
  have hS' : ∀ t ≤ N, S t = S' t := fun t ht => by
    funext r c; exact propext (hS t ht r c)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← hS' 0 (Nat.zero_le _)]; exact h1, by rw [← hS' N le_rfl]; exact h2, ?_⟩
  intro t ht
  obtain ⟨hr, x, hx, y, hy, hl, hs⟩ := h3 t ht
  rw [← hS' t ht.le, ← hS' (t + 1) (by omega)]
  have hR := hR t ht
  refine ⟨⟨fun y hy x hx => ?_, fun k hk y hy x hx h => ?_⟩, x, hx, y, hy,
    ⟨hl.1, (hR _ le_rfl y (by omega) x hx).1 hl.2.1, hl.2.2⟩, hs⟩
  · rw [← hR 0 (Nat.zero_le _) y hy x hx]; exact hr.1 y hy x hx
  · rw [← hR (k + 1) (by omega) y hy x hx] at h
    rcases hr.2 k hk y hy x hx h with h | ⟨hf, h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · exact Or.inl ((hR k (by omega) y hy x hx).1 h)
    · exact Or.inr ⟨hf, Or.inl h⟩
    · exact Or.inr ⟨hf, Or.inr (Or.inl ⟨h, (hR k (by omega) y hy _ h).1 h'⟩)⟩
    · exact Or.inr ⟨hf, Or.inr (Or.inr (Or.inl ⟨h, (hR k (by omega) y hy _ (by omega)).1 h'⟩))⟩
    · exact Or.inr ⟨hf, Or.inr (Or.inr (Or.inr ⟨h, (hR k (by omega) _ h x hx).1 h'⟩))⟩

theorem digit_div {W a c : ℕ} (hc : c < W) : (a * W + c) / W = a := by
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]

theorem digit_mod {W a c : ℕ} (hc : c < W) : (a * W + c) % W = c := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

theorem ones_map_range {n i : ℕ} (f : ℕ → Bool) (hi : i < n) :
    ones ((List.range n).map f) i ↔ f i = true := by
  unfold ones
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

open Classical in
/-- The certificate describing given boards and reachable sets. -/
noncomputable def mkCert (W H N : ℕ) (S : ℕ → ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → ℕ → Prop) : Bits :=
  (List.range (sTot W H N + rTot W H N)).map fun i =>
    if i < sTot W H N then decide (S (i / W / H) (i / W % H) (i % W))
    else
      let j := i - sTot W H N
      let q := j / W / (H + 2)
      decide (R (q / (W * (H + 2) + 1)) (q % (W * (H + 2) + 1)) (j / W % (H + 2)) (j % W))

theorem mkCert_length (W H N : ℕ) (S : ℕ → ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → ℕ → Prop) :
    (mkCert W H N S R).length = sTot W H N + rTot W H N := by simp [mkCert]

theorem mkCert_S {W H N : ℕ} {S : ℕ → ℕ → ℕ → Prop} {R : ℕ → ℕ → ℕ → ℕ → Prop} {t r c : ℕ}
    (ht : t ≤ N) (hr : r < H) (hc : c < W) :
    ones (mkCert W H N S R) ((t * H + r) * W + c) ↔ S t r c := by
  have hi : (t * H + r) * W + c < sTot W H N :=
    index_lt (index_lt (show t < N + 1 by omega) hr) hc
  unfold mkCert
  rw [ones_map_range _ (by omega)]
  simp [hi, digit_div hc, digit_mod hc, digit_div hr, digit_mod hr]

theorem mkCert_R {W H N : ℕ} {S : ℕ → ℕ → ℕ → Prop} {R : ℕ → ℕ → ℕ → ℕ → Prop} {t k y x : ℕ}
    (ht : t < N) (hk : k ≤ W * (H + 2)) (hy : y < H + 2) (hx : x < W) :
    cR (ones (mkCert W H N S R)) W H N t k y x ↔ R t k y x := by
  have hk' : k < W * (H + 2) + 1 := by omega
  have hi : ((t * (W * (H + 2) + 1) + k) * (H + 2) + y) * W + x < rTot W H N :=
    index_lt (index_lt (index_lt ht hk') hy) hx
  unfold cR mkCert
  rw [ones_map_range _ (by omega), ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left, digit_div hx, digit_mod hx, digit_div hy, digit_mod hy,
    digit_div hk', digit_mod hk', decide_eq_true_eq]

open Polynomial in
/-- The bound on the length of certificates. -/
noncomputable def certPoly : Polynomial ℕ :=
  (X + 1) * X * X + X * (X * (X + 2) + 1) * (X + 2) * X

theorem cert_bound {W H N L : ℕ} (hW : W ≤ L) (hH : H ≤ L) (hN : N ≤ L) :
    sTot W H N + rTot W H N ≤ certPoly.eval L := by
  have : certPoly.eval L = (L + 1) * L * L + L * (L * (L + 2) + 1) * (L + 2) * L := by
    simp [certPoly]
  rw [this]
  unfold sTot rTot
  gcongr

theorem accepts_encode (I : Instance) (w : ℕ → Prop) :
    Accepts (ones I.encode) I.encode.length w ↔ Tab I.board.W I.board.H I.count
      (fun r c => r < I.board.H ∧ c < I.board.W ∧
        pCell (ones I.encode) I.board.W I.board.H r c)
      (cS w I.board.W I.board.H) (cR w I.board.W I.board.H I.count) := by
  unfold Accepts
  rw [I.parse_W, I.parse_H, I.parse_N]
  exact and_iff_right I.parse_ok

/-- **Winning instances are exactly those with an accepted certificate**, and certificates have
polynomial length. -/
theorem clears_iff_accepts (I : Instance) : I.Clears ↔ ∃ w : Bits,
    w.length ≤ certPoly.eval I.encode.length ∧
      Accepts (ones I.encode) I.encode.length (ones w) := by
  unfold Instance.Clears
  rw [clearable_iff_tab I.rep]
  simp only [accepts_encode]
  constructor
  · rintro ⟨S, R, hS, h⟩
    refine ⟨mkCert I.board.W I.board.H I.count S R, ?_, h.congr (fun t ht r c => ?_)
      fun t ht k hk y hy x hx => (mkCert_R ht hk hy hx).symm⟩
    · rw [mkCert_length]
      refine cert_bound ?_ ?_ ?_ <;> rw [I.encode_length] <;> omega
    · unfold cS
      constructor
      · intro h1
        obtain ⟨hr, hc⟩ := hS t ht r c h1
        exact ⟨hr, hc, (mkCert_S ht hr hc).2 h1⟩
      · rintro ⟨hr, hc, h1⟩; exact (mkCert_S ht hr hc).1 h1
  · rintro ⟨w, -, h⟩
    exact ⟨_, _, fun t _ r c h1 => ⟨h1.1, h1.2.1⟩, h⟩

/-! ## Definability of the verifier -/

section Definable

variable {α : Type} [Ctx α]

theorem PB.ones {g : α → List Bool} (hg : Mor g) {u : α → ℕ} (hu : PT u) :
    PB fun a => ones (g a) (u a) := PB.bit hg hu

macro_rules
  | `(tactic| pt_step) => `(tactic| with_reducible (refine PB.ones ?_ ?_; pt_mor))

theorem PT.zrun {b : α → ℕ → Prop} (hb : PB fun x : α × ℕ => b x.1 x.2) {l p : α → ℕ} (hl : PT l)
    (hp : PT p) : PT fun a => zrun (b a) (l a) (p a) := by
  unfold OClearing.zrun; pt

theorem PT.lx {g : α → List Bool} (hg : Mor g) : PT fun a => lx (g a) := by
  have h : PT fun P : List Bool => OClearing.lx P := by
    unfold OClearing.lx; refine PT.zrun ?_ ?_ ?_ <;> pt
  exact h.comp hg

theorem PB.sb {g : α → List Bool} (hg : Mor g) {u : α → ℕ} (hu : PT u) :
    PB fun a => sb (g a) (u a) :=
  (PB.lt hu (PT.lx hg)).and (PB.ones hg (by pt))

theorem PB.wb {g : α → List Bool} (hg : Mor g) {u : α → ℕ} (hu : PT u) :
    PB fun a => wb (g a) (u a) :=
  PB.ones hg ((((PT.const 2).mul (PT.lx hg)).add (PT.const 1)).add hu)

theorem PT.pW {b : α → ℕ → Prop} (hb : PB fun x : α × ℕ => b x.1 x.2) {l : α → ℕ} (hl : PT l) :
    PT fun a => pW (b a) (l a) := PT.zrun hb hl (PT.const 0)

theorem PT.pH {b : α → ℕ → Prop} (hb : PB fun x : α × ℕ => b x.1 x.2) {l : α → ℕ} (hl : PT l) :
    PT fun a => pH (b a) (l a) := PT.zrun hb hl ((PT.pW hb hl).add (PT.const 1))

theorem PT.pE {b : α → ℕ → Prop} (hb : PB fun x : α × ℕ => b x.1 x.2) {l : α → ℕ} (hl : PT l) :
    PT fun a => pE (b a) (l a) :=
  (((PT.pW hb hl).add (PT.pH hb hl)).add (PT.const 2)).add ((PT.pH hb hl).mul (PT.pW hb hl))

theorem PT.pN {b : α → ℕ → Prop} (hb : PB fun x : α × ℕ => b x.1 x.2) {l : α → ℕ} (hl : PT l) :
    PT fun a => pN (b a) (l a) := PT.zrun hb hl (PT.pE hb hl)

theorem PB.POk {b : α → ℕ → Prop} (hb : PB fun x : α × ℕ => b x.1 x.2) {l : α → ℕ} (hl : PT l) :
    PB fun a => POk (b a) (l a) := by
  have h1 := PT.pW hb hl
  have h2 := PT.pH hb hl
  have h3 := PT.pE hb hl
  have h4 := PT.pN hb hl
  unfold OClearing.POk
  refine (PB.app hb Mor.id h1).and ((PB.app hb Mor.id ?_).and ((PB.app hb Mor.id ?_).and
    (PB.eq hl ?_))) <;> pt

variable {W H x y : α → ℕ} {M M' : α → ℕ → ℕ → Prop}

theorem PB.app2 {β : Type} [Ctx β] {M : β → ℕ → ℕ → Prop}
    (hM : PB fun x : (β × ℕ) × ℕ => M x.1.1 x.1.2 x.2) {k : α → β} (hk : Mor k) {u v : α → ℕ}
    (hu : PT u) (hv : PT v) : PB fun a => M (k a) (u a) (v a) :=
  PB.comp (p := fun x : (β × ℕ) × ℕ => M x.1.1 x.1.2 x.2) hM ((hk.pair hu).pair hv)

theorem PB.app3 {β : Type} [Ctx β] {M : β → ℕ → ℕ → ℕ → Prop}
    (hM : PB fun x : ((β × ℕ) × ℕ) × ℕ => M x.1.1.1 x.1.1.2 x.1.2 x.2) {k : α → β} (hk : Mor k)
    {u v w : α → ℕ} (hu : PT u) (hv : PT v) (hw : PT w) :
    PB fun a => M (k a) (u a) (v a) (w a) :=
  PB.comp (p := fun x : ((β × ℕ) × ℕ) × ℕ => M x.1.1.1 x.1.1.2 x.1.2 x.2) hM
    (((hk.pair hu).pair hv).pair hw)

macro_rules
  | `(tactic| pt_step) => `(tactic| with_reducible (refine PB.app2 (by assumption) ?_ ?_ ?_; pt_mor))
macro_rules
  | `(tactic| pt_step) => `(tactic| with_reducible (refine PB.app3 (by assumption) ?_ ?_ ?_ ?_; pt_mor))

theorem PB.TFree (hW : PT W) (hH : PT H) (hM : PB fun x : (α × ℕ) × ℕ => M x.1.1 x.1.2 x.2)
    (hx : PT x) (hy : PT y) : PB fun a => TFree (W a) (H a) (M a) (x a) (y a) := by
  unfold OClearing.TFree; pt

theorem PB.TAdd (hM : PB fun x : (α × ℕ) × ℕ => M x.1.1 x.1.2 x.2) (hx : PT x) (hy : PT y)
    {r c : α → ℕ} (hr : PT r) (hc : PT c) :
    PB fun a => TAdd (M a) (x a) (y a) (r a) (c a) := by
  unfold OClearing.TAdd; pt

theorem PB.TFull (hW : PT W) (hM : PB fun x : (α × ℕ) × ℕ => M x.1.1 x.1.2 x.2) (hx : PT x)
    (hy : PT y) {r : α → ℕ} (hr : PT r) :
    PB fun a => TFull (W a) (M a) (x a) (y a) (r a) := by
  unfold OClearing.TFull OClearing.TAdd; pt

theorem PT.TRank (hW : PT W) (hM : PB fun x : (α × ℕ) × ℕ => M x.1.1 x.1.2 x.2) (hx : PT x)
    (hy : PT y) {r : α → ℕ} (hr : PT r) :
    PT fun a => TRank (W a) (M a) (x a) (y a) (r a) := by
  unfold OClearing.TRank OClearing.TFull OClearing.TAdd; pt

theorem PB.TStep (hW : PT W) (hH : PT H) (hM : PB fun x : (α × ℕ) × ℕ => M x.1.1 x.1.2 x.2)
    (hM' : PB fun x : (α × ℕ) × ℕ => M' x.1.1 x.1.2 x.2) (hx : PT x) (hy : PT y) :
    PB fun a => TStep (W a) (H a) (M a) (M' a) (x a) (y a) := by
  have hrank : PT fun z : α × ℕ => OClearing.TRank (W z.1) (M z.1) (x z.1) (y z.1) z.2 := by
    refine PT.TRank ?_ ?_ ?_ ?_ ?_ <;> pt
  have key : ∀ T : α → ℕ → ℕ, PT (fun z : α × ℕ => T z.1 z.2) → PB fun a =>
      (∀ r < H a, ¬ OClearing.TFull (W a) (M a) (x a) (y a) r → ∀ c < W a,
        (M' a (T a r) c ↔ OClearing.TAdd (M a) (x a) (y a) r c)) ∧
      ∀ r < H a, T a (H a) ≤ r → ∀ c < W a, ¬ M' a r c := by
    intro T hT
    unfold OClearing.TFull OClearing.TAdd; pt
  exact key (fun a r => OClearing.TRank (W a) (M a) (x a) (y a) r) hrank

theorem PB.app4 {β : Type} [Ctx β] {R : β → ℕ → ℕ → ℕ → ℕ → Prop}
    (hR : PB fun x : (((β × ℕ) × ℕ) × ℕ) × ℕ => R x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
    {k : α → β} (hk : Mor k) {u v w z : α → ℕ} (hu : PT u) (hv : PT v) (hw : PT w) (hz : PT z) :
    PB fun a => R (k a) (u a) (v a) (w a) (z a) :=
  PB.comp (p := fun x : (((β × ℕ) × ℕ) × ℕ) × ℕ => R x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) hR
    ((((hk.pair hu).pair hv).pair hw).pair hz)

macro_rules
  | `(tactic| pt_step) => `(tactic| with_reducible
      (refine PB.app4 (by assumption) ?_ ?_ ?_ ?_ ?_; pt_mor))

theorem PB.TReach (hW : PT W) (hH : PT H) (hM : PB fun x : (α × ℕ) × ℕ => M x.1.1 x.1.2 x.2)
    {R : α → ℕ → ℕ → ℕ → Prop}
    (hR : PB fun x : ((α × ℕ) × ℕ) × ℕ => R x.1.1.1 x.1.1.2 x.1.2 x.2) {K : α → ℕ} (hK : PT K) :
    PB fun a => TReach (W a) (H a) (M a) (R a) (K a) := by
  unfold OClearing.TReach OClearing.TFree; pt

theorem PB.TLock (hW : PT W) (hH : PT H) (hM : PB fun x : (α × ℕ) × ℕ => M x.1.1 x.1.2 x.2)
    {R : α → ℕ → ℕ → ℕ → Prop}
    (hR : PB fun x : ((α × ℕ) × ℕ) × ℕ => R x.1.1.1 x.1.1.2 x.1.2 x.2) {K : α → ℕ} (hK : PT K)
    (hx : PT x) (hy : PT y) :
    PB fun a => TLock (W a) (H a) (M a) (R a) (K a) (x a) (y a) := by
  unfold OClearing.TLock OClearing.TFree; pt

theorem PB.Tab (hW : PT W) (hH : PT H) {N : α → ℕ} (hN : PT N)
    (hM : PB fun x : (α × ℕ) × ℕ => M x.1.1 x.1.2 x.2) {S : α → ℕ → ℕ → ℕ → Prop}
    (hS : PB fun x : ((α × ℕ) × ℕ) × ℕ => S x.1.1.1 x.1.1.2 x.1.2 x.2)
    {R : α → ℕ → ℕ → ℕ → ℕ → Prop}
    (hR : PB fun x : (((α × ℕ) × ℕ) × ℕ) × ℕ => R x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) :
    PB fun a => Tab (W a) (H a) (N a) (M a) (S a) (R a) := by
  unfold OClearing.Tab
  refine PB.and (by pt) (PB.and (by pt) (PB.ball hN (PB.and ?_ (PB.bex (by pt) (PB.bex (by pt)
    (PB.and ?_ ?_))))))
  · refine PB.TReach ?_ ?_ ?_ ?_ ?_ <;> pt
  · refine PB.TLock ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> pt
  · refine PB.TStep ?_ ?_ ?_ ?_ ?_ ?_ <;> pt

theorem PB.tabCert (hW : PT W) (hH : PT H) {N : α → ℕ} (hN : PT N) {b w : α → ℕ → Prop}
    (hb : PB fun x : α × ℕ => b x.1 x.2) (hw : PB fun x : α × ℕ => w x.1 x.2) :
    PB fun a => OClearing.Tab (W a) (H a) (N a)
      (fun r c => r < H a ∧ c < W a ∧ pCell (b a) (W a) (H a) r c)
      (cS (w a) (W a) (H a)) (cR (w a) (W a) (H a) (N a)) := by
  refine PB.Tab hW hH hN ?_ ?_ ?_
  · unfold pCell; pt
  · unfold cS; pt
  · unfold cR sTot; pt

theorem PB.Accepts {b w : α → ℕ → Prop} (hb : PB fun x : α × ℕ => b x.1 x.2) {l : α → ℕ}
    (hl : PT l) (hw : PB fun x : α × ℕ => w x.1 x.2) :
    PB fun a => Accepts (b a) (l a) (w a) :=
  (PB.POk hb hl).and (PB.tabCert (PT.pW hb hl) (PT.pH hb hl) (PT.pN hb hl) hb hw)

end Definable

/-- The verifier as a predicate of the paired input. -/
theorem verifier_definable : PB fun P : Bits => Accepts (sb P) (lx P) (wb P) :=
  PB.Accepts (PB.sb (Mor.fst Mor.id) (PT.fst_snd Mor.id)) (PT.lx Mor.id)
    (PB.wb (Mor.fst Mor.id) (PT.fst_snd Mor.id))

theorem accepts_pair (s w : Bits) : Accepts (sb (pairBits s w)) (lx (pairBits s w))
    (wb (pairBits s w)) ↔ Accepts (ones s) s.length (ones w) := by
  rw [sb_pair, lx_pair, wb_pair]

/-- A verifier term. -/
theorem exists_verifier : ∃ V : Tm, ∀ s w : Bits,
    V.eval (pairBits s w) (fun _ => 0) = 1 ↔ Accepts (ones s) s.length (ones w) := by
  obtain ⟨V, hV⟩ := verifier_definable
  refine ⟨V, fun s w => ?_⟩
  rw [← accepts_pair]
  constructor
  · intro h
    by_contra hc
    exact absurd (h.symm.trans ((hV (pairBits s w)).2 hc)) (by omega)
  · exact (hV (pairBits s w)).1

/-- **O-clearing is in NP.** -/
theorem oClearing_inNP : InNP Instance.encode Instance.Clears := by
  obtain ⟨V, hV⟩ := exists_verifier
  exact inNP_of_term _ _ certPoly (fun I w => Accepts (ones I.encode) I.encode.length (ones w))
    clears_iff_accepts V fun I w => hV I.encode w

end OClearing
