import OClearing.StateF
import OClearing.Readers

/-!
# Block states of the schedule
-/

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

/-- The state while processing block `v`: target slots of hit clauses `T`, earlier blocks
full, local rows of block `v` filled according to `g`, the rest empty. -/
def stF (v : ℕ) (T : ℕ → Bool) (g : ℕ → ℕ → Bool) (r x : ℕ) : Bool :=
  if r = 1 ∨ r = 2 then T (x / 8)
  else if 3 ≤ r ∧ r < 3 + 8 * v then true
  else if 3 + 8 * v ≤ r ∧ r < 3 + 8 * v + 8 then g (r - 3 - 8 * v) x
  else false

theorem stF_target {v T g r x} (hr : r = 1 ∨ r = 2) : stF v T g r x = T (x / 8) := by
  simp [stF, hr]
theorem stF_anchor {v T g x} : stF v T g 0 x = false := by simp [stF]
theorem stF_done {v T g r x} (h1 : 3 ≤ r) (h2 : r < 3 + 8 * v) : stF v T g r x = true := by
  simp only [stF]; rw [ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]
theorem stF_cur {v T g j x} (hj : j < 8) : stF v T g (3 + 8 * v + j) x = g j x := by
  simp only [stF]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
theorem stF_later {v T g r x} (h : 3 + 8 * v + 8 ≤ r) : stF v T g r x = false := by
  simp only [stF]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem alive_of_open {f : ℕ → ℕ → Bool} {r x : ℕ} (hx : Even x) (hxW : x + 1 < φ.width)
    (ho : x ∈ φ.openRow r) (hf : f r x = false) : alive φ.width φ.ini (φ.ext f) r = true := by
  rw [alive_iff]
  refine ⟨x, by omega, ho, ?_⟩
  obtain ⟨k, rfl⟩ := hx; rw [show k + k - (k + k) % 2 = k + k by omega]; exact hf

theorem dead_of {f : ℕ → ℕ → Bool} {r : ℕ}
    (h : ∀ c < φ.width, c ∈ φ.openRow r → f r (c - c % 2) = true) :
    alive φ.width φ.ini (φ.ext f) r = false := by
  by_contra hc
  rw [Bool.not_eq_false, alive_iff] at hc
  obtain ⟨c, hc, ho, hf⟩ := hc
  rw [h c hc ho] at hf; exact absurd hf (by decide)

theorem colA_open {k r : ℕ} (hk : k < φ.clauses.length) (hr : 3 ≤ r) : 8 * k ∈ φ.openRow r := by
  have := (φ.col_open_iff (o := 0) hk (r := r) (by norm_num)).mpr (by rw [add_zero, compOpen_A]; exact hr)
  simpa using this

theorem width_gt {k : ℕ} (hk : k < φ.clauses.length) {e : ℕ} (he : e ≤ 5) : 8 * k + e + 1 < φ.width := by
  rw [width_eq]; unfold m; omega

/-- Rows of finished blocks are gone. -/
theorem dead_done {v T g r} (h1 : 3 ≤ r) (h2 : r < 3 + 8 * v) :
    alive φ.width φ.ini (φ.ext (stF v T g)) r = false :=
  dead_of fun _ _ _ => stF_done h1 h2

/-- Rows above the current block survive (with at least one clause). -/
theorem alive_later {v T g r} (hm : 0 < φ.m) (h : 3 + 8 * v + 8 ≤ r) :
    alive φ.width φ.ini (φ.ext (stF v T g)) r = true :=
  alive_of_open (x := 8 * 0) ⟨0, rfl⟩ (by simpa using φ.width_gt (k := 0) hm (e := 0) (by norm_num))
    (φ.colA_open hm (by omega)) (stF_later h)

/-- The anchor survives. -/
theorem alive_anchor {v T g} : alive φ.width φ.ini (φ.ext (stF v T g)) 0 = true :=
  alive_of_open (x := φ.colZ) ⟨4 * φ.m, by unfold colZ; ring⟩ (by rw [width_eq]; unfold colZ; omega)
    ((φ.mem_openRow_colZ 0).mpr (Or.inl rfl)) stF_anchor

end OClearing.MCNF

namespace OClearing.MCNF

open Abs

variable {φ : MCNF}

/-- Openings of local row `j` of block `v` at column `8k+2`. -/
theorem open2_blk {k v j : ℕ} (hk : k < φ.clauses.length) (hv : v < φ.n) (hj : j < 8) :
    8 * k + 2 ∈ φ.openRow (3 + 8 * v + j) ↔ v ∈ (φ.clauses[k]).vars ∧
      (if (φ.clauses[k]).pos then j = 4 ∨ j = 5 else j = 1 ∨ j = 2 ∨ j = 6 ∨ j = 7) := by
  rw [φ.col_open_iff hk (by norm_num), compOpen_2]
  have e1 : (3 + 8 * v + j - 3) / 8 = v := by omega
  have e2 : (3 + 8 * v + j - 3) % 8 = j := by omega
  rw [e1, e2]
  constructor
  · rintro (⟨-, h⟩ | ⟨-, -, h1, h2⟩)
    · omega
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; right; exact ⟨by omega, by omega, h1, h2⟩

/-- Openings of local row `j` of block `v` at column `8k+4`. -/
theorem open4_blk {k v j : ℕ} (hk : k < φ.clauses.length) (hv : v < φ.n) (hj : j < 8) :
    8 * k + 4 ∈ φ.openRow (3 + 8 * v + j) ↔ (φ.clauses[k]).pos = false ∧
      v ∈ (φ.clauses[k]).vars ∧ (j = 1 ∨ j = 2) := by
  rw [φ.col_open_iff hk (by norm_num), compOpen_4]
  have e1 : (3 + 8 * v + j - 3) / 8 = v := by omega
  have e2 : (3 + 8 * v + j - 3) % 8 = j := by omega
  rw [e1, e2]
  simp only [Bool.not_eq_true]
  constructor
  · rintro ⟨hp, h | ⟨-, -, h1, h2⟩⟩
    · omega
    · exact ⟨hp, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩; exact ⟨hp, Or.inr ⟨by omega, by omega, h1, h2⟩⟩

theorem open6_none {k r : ℕ} (hk : k < φ.clauses.length) : 8 * k + 6 ∉ φ.openRow r := by
  rw [φ.col_open_iff hk (by norm_num)]; exact φ.compOpen_6 _ _ _

theorem open2_tgt {k r : ℕ} (hk : k < φ.clauses.length) (hr : r = 1 ∨ r = 2) :
    8 * k + 2 ∈ φ.openRow r ↔ (φ.clauses[k]).pos = true := by
  rw [φ.col_open_iff hk (by norm_num), compOpen_2]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · omega
  · intro h; left; exact ⟨h, hr⟩

theorem open4_tgt {k r : ℕ} (hk : k < φ.clauses.length) (hr : r = 1 ∨ r = 2) :
    8 * k + 4 ∈ φ.openRow r ↔ (φ.clauses[k]).pos = false := by
  rw [φ.col_open_iff hk (by norm_num), compOpen_4]
  simp only [Bool.not_eq_true]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, Or.inl hr⟩

theorem openA_tgt {k r : ℕ} (hk : k < φ.clauses.length) (hr : r ≤ 2) : 8 * k ∉ φ.openRow r := by
  intro h
  have := (φ.col_open_iff (o := 0) hk (r := r) (by norm_num)).mp (by simpa using h)
  rw [add_zero, compOpen_A] at this; omega

theorem open_anchor {k e : ℕ} (hk : k < φ.clauses.length) (he : e < 8) : 8 * k + e ∉ φ.openRow 0 := by
  rw [φ.col_open_iff hk he]; unfold compOpen; simp

end OClearing.MCNF
