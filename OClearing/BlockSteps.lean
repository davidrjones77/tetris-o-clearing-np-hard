import OClearing.StateBlock
import OClearing.ExtRoute

/-!
# Generic locks inside a block
-/

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

/-- Mark slot `x` of local rows `ja, jb`. -/
def gmark (g : ℕ → ℕ → Bool) (ja jb x : ℕ) (j y : ℕ) : Bool :=
  g j y || decide ((j = ja ∨ j = jb) ∧ y = x)

theorem mark_stF_blk {v : ℕ} {T : ℕ → Bool} {g : ℕ → ℕ → Bool} {ja jb x : ℕ} (hja : ja < 8)
    (hjb : jb < 8) :
    mark (stF v T g) (3 + 8 * v + ja) (3 + 8 * v + jb) x = stF v T (gmark g ja jb x) := by
  funext r y
  unfold mark stF gmark
  split_ifs with h1 h2 h3
  · have : ¬ (r = 3 + 8 * v + ja ∨ r = 3 + 8 * v + jb) := by omega
    simp [this]
  · have : ¬ (r = 3 + 8 * v + ja ∨ r = 3 + 8 * v + jb) := by omega
    simp [this]
  · have : (r = 3 + 8 * v + ja ∨ r = 3 + 8 * v + jb) ↔ (r - 3 - 8 * v = ja ∨ r - 3 - 8 * v = jb) := by
      omega
    simp only [this]
  · have : ¬ (r = 3 + 8 * v + ja ∨ r = 3 + 8 * v + jb) := by omega
    simp [this]

theorem opn_blk {v : ℕ} {T : ℕ → Bool} {g : ℕ → ℕ → Bool} {j x : ℕ} (hj : j < 8) (hx : Even x)
    (hxW : x + 1 < φ.width) (ho : x ∈ φ.openRow (3 + 8 * v + j)) (hg : g j x = false) :
    Opn φ.ini (φ.ext (stF v T g)) x (3 + 8 * v + j) := by
  rw [opn_iff hx hxW]; exact ⟨ho, by rw [stF_cur hj]; exact hg⟩

theorem alive_blk {v : ℕ} {T : ℕ → Bool} {g : ℕ → ℕ → Bool} {j x : ℕ} (hj : j < 8) (hx : Even x)
    (hxW : x + 1 < φ.width) (ho : x ∈ φ.openRow (3 + 8 * v + j)) (hg : g j x = false) :
    alive φ.width φ.ini (φ.ext (stF v T g)) (3 + 8 * v + j) = true :=
  alive_of_open hx hxW ho (by rw [stF_cur hj]; exact hg)

theorem content_of_closed {f : ℕ → ℕ → Bool} {r c : ℕ} (hc : c < φ.width) (h : c ∉ φ.openRow r) :
    c ∈ content φ.ini (φ.ext f) r := (mem_content_iff hc).mpr (Or.inl h)

theorem even8 (k e : ℕ) (he : Even e) : Even (8 * k + e) := by
  obtain ⟨j, rfl⟩ := he; exact ⟨4 * k + j, by ring⟩

end OClearing.MCNF
