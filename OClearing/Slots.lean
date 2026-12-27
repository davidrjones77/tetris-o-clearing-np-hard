import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Set.Basic

/-!
# Pairing lemma

Every row that clears has its initially empty cells filled two at a time, by adjacent pairs
`{s, s+1}` (an O piece adds the cells `x, x+1` to each of its rows). If the empty cells form
aligned slots `{2k, 2k+1}`, the pairs must be exactly those slots.
-/

namespace OClearing

/-- If the disjoint pairs `{s, s+1}`, `s ∈ S`, lie in `E` and cover it, and every odd
`c ∈ E` has `c - 1 ∈ E` (as when `E` is a union of aligned slots `{2k, 2k+1}`), then every
`s ∈ S` is even. -/
theorem pairs_even (E S : Set ℕ)
    (hE : ∀ c ∈ E, ¬ Even c → c - 1 ∈ E)
    (hsub : ∀ s ∈ S, s ∈ E)
    (hcov : ∀ c ∈ E, ∃ t ∈ S, t = c ∨ t + 1 = c)
    (hdisj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → s + 1 < t ∨ t + 1 < s) :
    ∀ s ∈ S, Even s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hsS
    by_contra hodd
    -- `s` is odd, so `s ≥ 1` and its partner `s - 1` lies in `E`
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · exact absurd (h0 ▸ Even.zero) hodd
      · exact h0
    obtain ⟨t, htS, ht⟩ := hcov (s - 1) (hE s (hsub s hsS) hodd)
    rcases ht with ht | ht
    · -- the pair at `t = s - 1` overlaps the pair at `s`
      rcases hdisj s hsS t htS (by omega) with h1 | h1 <;> omega
    · -- `t = s - 2` is a smaller odd starting point
      have hst : s = t + 2 := by omega
      exact hodd (hst ▸ (ih t (by omega) htS).add even_two)

end OClearing
