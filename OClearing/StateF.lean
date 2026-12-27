import OClearing.CompleteFrame
import OClearing.Pairs

/-!
# States as filled slots

A state is a Boolean function `f r x`: slot `x` of row `r` has been filled. Only slots open in
the original row matter.
-/

namespace OClearing.MCNF

open Abs

variable (φ : MCNF)

/-- The extra filled cells of the state `f`. -/
def ext (f : ℕ → ℕ → Bool) (r : ℕ) : Finset ℕ := (φ.openRow r).filter fun c => f r (c - c % 2)

variable {φ}

theorem mem_content_iff {f : ℕ → ℕ → Bool} {r c : ℕ} (hc : c < φ.width) :
    c ∈ content φ.ini (φ.ext f) r ↔ c ∉ φ.openRow r ∨ f r (c - c % 2) = true := by
  simp [content, ext, ini, hc]; tauto

theorem opn_iff {f : ℕ → ℕ → Bool} {r x : ℕ} (hx : Even x) (hxW : x + 1 < φ.width) :
    Opn φ.ini (φ.ext f) x r ↔ x ∈ φ.openRow r ∧ f r x = false := by
  have hS := φ.openRow_slotSet r
  have hx2 : x - x % 2 = x := by obtain ⟨k, rfl⟩ := hx; omega
  have hx3 : x + 1 - (x + 1) % 2 = x := by obtain ⟨k, rfl⟩ := hx; omega
  have hodd : ¬ Even (x + 1) := by obtain ⟨k, rfl⟩ := hx; rintro ⟨j, hj⟩; omega
  unfold Opn
  rw [mem_content_iff (by omega), mem_content_iff hxW, hx2, hx3]
  constructor
  · rintro ⟨h1, -⟩; push Not at h1; exact ⟨h1.1, by simpa using h1.2⟩
  · rintro ⟨h1, h2⟩
    have h1' : x + 1 ∈ φ.openRow r := (hS x h1).1 hx
    simp [h1, h1', h2]

theorem alive_iff {f : ℕ → ℕ → Bool} {r : ℕ} :
    alive φ.width φ.ini (φ.ext f) r = true ↔
      ∃ c < φ.width, c ∈ φ.openRow r ∧ f r (c - c % 2) = false := by
  unfold alive
  rw [decide_eq_true_iff]
  constructor
  · intro h
    by_contra hc; push Not at hc
    apply h; intro c hcW
    rw [Finset.mem_range] at hcW
    rw [mem_content_iff hcW]
    by_cases ho : c ∈ φ.openRow r
    · right; have := hc c hcW ho; simpa using this
    · left; exact ho
  · rintro ⟨c, hcW, ho, hf⟩ hfull
    have := (mem_content_iff hcW).mp (hfull (Finset.mem_range.mpr hcW))
    rcases this with h | h
    · exact h ho
    · rw [hf] at h; exact Bool.false_ne_true h

/-- Mark slot `x` of rows `a` and `b` as filled. -/
def mark (f : ℕ → ℕ → Bool) (a b x : ℕ) (r y : ℕ) : Bool :=
  f r y || decide ((r = a ∨ r = b) ∧ y = x)

theorem add_ext {f : ℕ → ℕ → Bool} {a b x : ℕ} (hx : Even x) (ha : x ∈ φ.openRow a)
    (hb : x ∈ φ.openRow b) (r : ℕ) : add (φ.ext f) a b x r = φ.ext (mark f a b x) r := by
  have hS := φ.openRow_slotSet
  have hx2 : x - x % 2 = x := by obtain ⟨k, rfl⟩ := hx; omega
  have hx3 : x + 1 - (x + 1) % 2 = x := by obtain ⟨k, rfl⟩ := hx; omega
  ext c
  simp only [add, ext, mark]
  split_ifs with hr
  · have hc1 : x + 1 ∈ φ.openRow r := by rcases hr with rfl | rfl <;> exact (hS _ x ‹_›).1 hx
    have hc0 : x ∈ φ.openRow r := by rcases hr with rfl | rfl <;> assumption
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨h1, h2⟩ | rfl | rfl)
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨hc0, Or.inr ⟨hr, hx2⟩⟩
      · exact ⟨hc1, Or.inr ⟨hr, hx3⟩⟩
    · rintro ⟨h1, h2 | ⟨-, h3⟩⟩
      · exact Or.inl ⟨h1, h2⟩
      · right; have : c % 2 = 0 ∨ c % 2 = 1 := by omega
        obtain ⟨k, rfl⟩ := hx; omega
  · simp only [Finset.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
    · rintro ⟨h1, h2 | ⟨h3, -⟩⟩
      · exact ⟨h1, h2⟩
      · exact absurd h3 hr

theorem ext_congr {f g : ℕ → ℕ → Bool} (h : ∀ r c, c ∈ φ.openRow r → f r (c - c % 2) = g r (c - c % 2))
    (r : ℕ) : φ.ext f r = φ.ext g r := by
  ext c; simp only [ext, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (h r c h1) ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (h r c h1).symm ▸ h2⟩

end OClearing.MCNF
