import OClearing.Funnel

/-!
# Movement lemmas

A piece reaches `(x, y)` by dropping straight down a column that is free at every level from
the spawn level to `y`, and slides along a level whose positions are all free.
-/

namespace OClearing.Board

variable {B : Board}

/-- **Drop.** If `(x, y')` is free for every level `y ≤ y' ≤ H`, the piece reaches `(x, y)`. -/
theorem reach_drop {x y : ℕ} (hy : y ≤ B.H) (hf : ∀ y', y ≤ y' → y' ≤ B.H → B.Free (x, y')) :
    B.Reach (x, y) := by
  suffices h : ∀ d, d ≤ B.H - y → B.Reach (x, B.H - d) by
    have := h (B.H - y) le_rfl; rwa [show B.H - (B.H - y) = y by omega] at this
  intro d
  induction d with
  | zero => intro _; exact .spawn x (hf _ hy le_rfl)
  | succ d ih =>
    intro hd
    have hr := ih (by omega)
    rw [show B.H - d = (B.H - (d + 1)) + 1 by omega] at hr
    exact .down hr (hf _ (by omega) (by omega))

/-- **Slide right.** -/
theorem reach_right {x y : ℕ} (hr : B.Reach (x, y)) :
    ∀ d, (∀ i ≤ d, B.Free (x + i, y)) → B.Reach (x + d, y) := by
  intro d
  induction d with
  | zero => intro _; exact hr
  | succ d ih =>
    intro hf
    exact .right (ih fun i hi => hf i (by omega)) (by simpa [Nat.add_assoc] using hf (d + 1) le_rfl)

/-- **Slide left.** -/
theorem reach_left {x y : ℕ} (hr : B.Reach (x, y)) :
    ∀ d, d ≤ x → (∀ i ≤ d, B.Free (x - i, y)) → B.Reach (x - d, y) := by
  intro d
  induction d with
  | zero => intro _ _; exact hr
  | succ d ih =>
    intro hd hf
    have h := ih (by omega) fun i hi => hf i (by omega)
    rw [show x - d = (x - (d + 1)) + 1 by omega] at h
    exact .left h (hf (d + 1) le_rfl)

/-- **Descend.** From a reachable position, drop through free levels down to `y`. -/
theorem reach_descend {x y z : ℕ} (hr : B.Reach (x, z)) (hyz : y ≤ z)
    (hf : ∀ y', y ≤ y' → y' < z → B.Free (x, y')) : B.Reach (x, y) := by
  suffices h : ∀ d, d ≤ z - y → B.Reach (x, z - d) by
    have := h (z - y) le_rfl; rwa [show z - (z - y) = y by omega] at this
  intro d
  induction d with
  | zero => intro _; simpa using hr
  | succ d ih =>
    intro hd
    have h := ih (by omega)
    rw [show z - d = (z - (d + 1)) + 1 by omega] at h
    exact .down h (hf _ (by omega) (by omega))

end OClearing.Board
