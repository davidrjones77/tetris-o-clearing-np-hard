import OClearing.StateF

/-!
# Routed locks in slot-state form
-/

namespace OClearing.Abs

variable {W H : ℕ} {ini : ℕ → Finset ℕ} {ext : ℕ → Finset ℕ}

/-- Below any surviving row other than `0` there is a nearest survivor, provided row `0` survives. -/
theorem exists_adj_below {a : ℕ} (h0 : alive W ini ext 0 = true) (ha : 0 < a) (haH : a < H)
    (hal : alive W ini ext a = true) : ∃ d, Adj W H ini ext d a := by
  classical
  let P : ℕ → Prop := fun d => alive W ini ext d = true
  refine ⟨Nat.findGreatest P (a - 1), ?_, haH, Nat.findGreatest_spec (P := P) (Nat.zero_le _) h0,
    hal, fun c h1 h2 => ?_⟩
  · have := Nat.findGreatest_le (P := P) (a - 1); omega
  · have := Nat.findGreatest_is_greatest (P := P) h1 (by omega)
    simpa [P] using this

/-- Support from the nearest survivor below. -/
theorem supp_of {a y : ℕ} (h0 : alive W ini ext 0 = true) (haH : a < H)
    (hal : alive W ini ext a = true)
    (hs : ∀ d < a, alive W ini ext d = true →
      (∀ c, d < c → c < a → alive W ini ext c = false) → y ∈ content ini ext d) :
    idx W ini ext a = 0 ∨ ∃ d, Adj W H ini ext d a ∧ (y ∈ content ini ext d ∨ y + 1 ∈ content ini ext d) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · left; have := idx_le (W := W) (ini := ini) ext 0; omega
  · right
    obtain ⟨d, hd⟩ := exists_adj_below h0 ha haH hal
    exact ⟨d, hd, Or.inl (hs d hd.1 hd.2.2.1 hd.2.2.2.2)⟩

/-- **A doubly routed lock**: drop, slide, descend, slide again, descend, lock. -/
theorem Steps.route2 {xA e1 e2 a b s1 t1 s2 t2 : ℕ}
    (hdrop : ∀ r, s1 ≤ r → r < H → alive W ini ext r → Opn ini ext xA r)
    (hst1 : Adj W H ini ext s1 t1)
    (hslide1 : ∀ i ≤ e1, Opn ini ext (xA + i) s1 ∧ Opn ini ext (xA + i) t1)
    (hdown1 : ∀ r, s2 ≤ r → r ≤ s1 → alive W ini ext r → Opn ini ext (xA + e1) r)
    (hs21 : s2 ≤ s1) (hst2 : Adj W H ini ext s2 t2)
    (hslide2 : ∀ i ≤ e2, Opn ini ext (xA + e1 + i) s2 ∧ Opn ini ext (xA + e1 + i) t2)
    (hdown2 : ∀ r, a ≤ r → r ≤ s2 → alive W ini ext r → Opn ini ext (xA + e1 + e2) r)
    (has : a ≤ s2) (hab : Adj W H ini ext a b) (hob : Opn ini ext (xA + e1 + e2) b)
    (hW : xA + e1 + e2 + 1 < W)
    (hsupp : idx W ini ext a = 0 ∨ ∃ d, Adj W H ini ext d a ∧
      (xA + e1 + e2 ∈ content ini ext d ∨ xA + e1 + e2 + 1 ∈ content ini ext d)) :
    Steps W H ini ext 1 (add ext a b (xA + e1 + e2)) := by
  have hs1H : s1 < H := lt_trans hst1.1 hst1.2.1
  have hs2H : s2 < H := lt_trans hst2.1 hst2.2.1
  have h1 := reach_drop (x := xA) (a := s1) (by omega) hs1H.le hdrop
  have h2 := reach_slide h1 hst1 (by omega) hslide1
  have h3 := reach_down h2 hs21 hs1H hst1.2.2.1 (by omega) hdown1
  have h4 := reach_slide h3 hst2 hW hslide2
  have h5 := reach_down h4 has hs2H hst2.2.2.1 hW hdown2
  have hidx := idx_le (W := W) (ini := ini) ext a
  have hl := lock_on h5 (by have := hab.1; have := hab.2.1; omega) hsupp
  exact Steps.single hab (hdown2 a le_rfl has hab.2.2.1) hob hl

end OClearing.Abs

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

/-- **Routed lock in slot-state form.** -/
theorem ext_route {f : ℕ → ℕ → Bool} {x0 e a b s t : ℕ} (hx0 : Even x0) (he : Even e)
    (hW : x0 + e + 1 < φ.width)
    (hdrop : ∀ r, s ≤ r → r < φ.height → alive φ.width φ.ini (φ.ext f) r = true →
      x0 ∈ φ.openRow r ∧ f r x0 = false)
    (hst : Adj φ.width φ.height φ.ini (φ.ext f) s t)
    (hslide : ∀ i ≤ e, Even i → (x0 + i ∈ φ.openRow s ∧ f s (x0 + i) = false) ∧
      (x0 + i ∈ φ.openRow t ∧ f t (x0 + i) = false))
    (hdown : ∀ r, a ≤ r → r ≤ s → alive φ.width φ.ini (φ.ext f) r = true →
      x0 + e ∈ φ.openRow r ∧ f r (x0 + e) = false)
    (has : a ≤ s) (hab : Adj φ.width φ.height φ.ini (φ.ext f) a b)
    (hob : x0 + e ∈ φ.openRow b ∧ f b (x0 + e) = false)
    (h0 : alive φ.width φ.ini (φ.ext f) 0 = true)
    (hsupp : ∀ d < a, alive φ.width φ.ini (φ.ext f) d = true →
      (∀ c, d < c → c < a → alive φ.width φ.ini (φ.ext f) c = false) →
      x0 + e ∈ content φ.ini (φ.ext f) d) :
    φ.St (φ.ext f) 1 (φ.ext (mark f a b (x0 + e))) := by
  have hev : ∀ i, Even i → Even (x0 + i) := fun i hi => Even.add hx0 hi
  have hW' : ∀ i ≤ e, x0 + i + 1 < φ.width := fun i hi => by omega
  have hopn : ∀ i ≤ e, Even i → Opn φ.ini (φ.ext f) (x0 + i) s ∧ Opn φ.ini (φ.ext f) (x0 + i) t :=
    fun i hi hie => ⟨(opn_iff (hev i hie) (hW' i hi)).mpr (hslide i hi hie).1,
      (opn_iff (hev i hie) (hW' i hi)).mpr (hslide i hi hie).2⟩
  have hda := hdown a le_rfl has hab.2.2.1
  have hst' := Steps.route (xA := x0) (e := e) (a := a) (b := b) (s := s) (t := t)
    (fun r h1 h2 h3 => by
      have h := opn_iff (φ := φ) (f := f) (r := r) hx0 (by omega)
      exact h.mpr (hdrop r h1 h2 h3))
    hst
    (fun i hi => by
      rcases Nat.even_or_odd i with hie | hio
      · exact hopn i hi hie
      · obtain ⟨j, rfl⟩ := hio
        obtain ⟨q, hq⟩ := he
        have h0' := hopn (2 * j) (by omega) ⟨j, by ring⟩
        have h2 := hopn (2 * j + 2) (by omega) ⟨j + 1, by ring⟩
        rw [show x0 + (2 * j + 2) = x0 + 2 * j + 2 by ring] at h2
        rw [show x0 + (2 * j + 1) = x0 + 2 * j + 1 by ring]
        exact ⟨opn_mid h0'.1 h2.1, opn_mid h0'.2 h2.2⟩)
    (fun r h1 h2 h3 => (opn_iff (hev e he) hW).mpr (hdown r h1 h2 h3))
    has hab ((opn_iff (hev e he) hW).mpr hob) hW
    (supp_of h0 (lt_trans hab.1 hab.2.1) hab.2.2.1 hsupp)
  exact hst'.congr fun r => add_ext (hev e he) hda.1 hob.1 r

theorem opn_slide {f : ℕ → ℕ → Bool} {x0 e s : ℕ} (hx0 : Even x0) (he : Even e)
    (hW : x0 + e + 1 < φ.width)
    (h : ∀ i ≤ e, Even i → x0 + i ∈ φ.openRow s ∧ f s (x0 + i) = false) :
    ∀ i ≤ e, Opn φ.ini (φ.ext f) (x0 + i) s := by
  have hev : ∀ i, Even i → Even (x0 + i) := fun i hi => Even.add hx0 hi
  have hopn : ∀ i ≤ e, Even i → Opn φ.ini (φ.ext f) (x0 + i) s :=
    fun i hi hie => (opn_iff (hev i hie) (by omega)).mpr (h i hi hie)
  intro i hi
  rcases Nat.even_or_odd i with hie | hio
  · exact hopn i hi hie
  · obtain ⟨j, rfl⟩ := hio
    obtain ⟨q, hq⟩ := he
    have h0' := hopn (2 * j) (by omega) ⟨j, by ring⟩
    have h2 := hopn (2 * j + 2) (by omega) ⟨j + 1, by ring⟩
    rw [show x0 + (2 * j + 2) = x0 + 2 * j + 2 by ring] at h2
    rw [show x0 + (2 * j + 1) = x0 + 2 * j + 1 by ring]
    exact opn_mid h0' h2

/-- **Doubly routed lock in slot-state form.** -/
theorem ext_route2 {f : ℕ → ℕ → Bool} {x0 e1 e2 a b s1 t1 s2 t2 : ℕ} (hx0 : Even x0)
    (he1 : Even e1) (he2 : Even e2) (hW : x0 + e1 + e2 + 1 < φ.width)
    (hdrop : ∀ r, s1 ≤ r → r < φ.height → alive φ.width φ.ini (φ.ext f) r = true →
      x0 ∈ φ.openRow r ∧ f r x0 = false)
    (hst1 : Adj φ.width φ.height φ.ini (φ.ext f) s1 t1)
    (hslide1 : ∀ i ≤ e1, Even i → (x0 + i ∈ φ.openRow s1 ∧ f s1 (x0 + i) = false) ∧
      (x0 + i ∈ φ.openRow t1 ∧ f t1 (x0 + i) = false))
    (hdown1 : ∀ r, s2 ≤ r → r ≤ s1 → alive φ.width φ.ini (φ.ext f) r = true →
      x0 + e1 ∈ φ.openRow r ∧ f r (x0 + e1) = false)
    (hs21 : s2 ≤ s1) (hst2 : Adj φ.width φ.height φ.ini (φ.ext f) s2 t2)
    (hslide2 : ∀ i ≤ e2, Even i → (x0 + e1 + i ∈ φ.openRow s2 ∧ f s2 (x0 + e1 + i) = false) ∧
      (x0 + e1 + i ∈ φ.openRow t2 ∧ f t2 (x0 + e1 + i) = false))
    (hdown2 : ∀ r, a ≤ r → r ≤ s2 → alive φ.width φ.ini (φ.ext f) r = true →
      x0 + e1 + e2 ∈ φ.openRow r ∧ f r (x0 + e1 + e2) = false)
    (has : a ≤ s2) (hab : Adj φ.width φ.height φ.ini (φ.ext f) a b)
    (hob : x0 + e1 + e2 ∈ φ.openRow b ∧ f b (x0 + e1 + e2) = false)
    (h0 : alive φ.width φ.ini (φ.ext f) 0 = true)
    (hsupp : ∀ d < a, alive φ.width φ.ini (φ.ext f) d = true →
      (∀ c, d < c → c < a → alive φ.width φ.ini (φ.ext f) c = false) →
      x0 + e1 + e2 ∈ content φ.ini (φ.ext f) d) :
    φ.St (φ.ext f) 1 (φ.ext (mark f a b (x0 + e1 + e2))) := by
  have hev : ∀ i, Even i → Even (x0 + i) := fun i hi => Even.add hx0 hi
  have hev1 : Even (x0 + e1) := hev e1 he1
  have hev2 : Even (x0 + e1 + e2) := Even.add hev1 he2
  have hda := hdown2 a le_rfl has hab.2.2.1
  have hst' := Steps.route2 (xA := x0) (e1 := e1) (e2 := e2) (a := a) (b := b) (s1 := s1) (t1 := t1)
    (s2 := s2) (t2 := t2)
    (fun r h1 h2 h3 => (opn_iff hx0 (by omega)).mpr (hdrop r h1 h2 h3))
    hst1
    (fun i hi => ⟨opn_slide hx0 he1 (by omega) (fun i hi hie => (hslide1 i hi hie).1) i hi,
      opn_slide hx0 he1 (by omega) (fun i hi hie => (hslide1 i hi hie).2) i hi⟩)
    (fun r h1 h2 h3 => (opn_iff hev1 (by omega)).mpr (hdown1 r h1 h2 h3))
    hs21 hst2
    (fun i hi => ⟨opn_slide hev1 he2 hW (fun i hi hie => (hslide2 i hi hie).1) i hi,
      opn_slide hev1 he2 hW (fun i hi hie => (hslide2 i hi hie).2) i hi⟩)
    (fun r h1 h2 h3 => (opn_iff hev2 hW).mpr (hdown2 r h1 h2 h3))
    has hab ((opn_iff hev2 hW).mpr hob) hW
    (supp_of h0 (lt_trans hab.1 hab.2.1) hab.2.2.1 hsupp)
  exact hst'.congr fun r => add_ext hev2 hda.1 hob.1 r

end OClearing.MCNF
