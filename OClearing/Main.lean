import OClearing.Construction
import OClearing.Funnel
import OClearing.Slots
import OClearing.Soundness
import OClearing.Final

/-!
# Main theorem

The reduction from monotone SAT: the board `φ.board` (width `8m+3`, height `8n+5`) can be
emptied by exactly `φ.count` O pieces iff the monotone formula `φ` is satisfiable. The library
`OClearingNP` combines this theorem with a polynomial-time reduction from 3-SAT and a
polynomial-time verifier, and concludes that O-only Tetris clearing is NP-complete.
-/

namespace OClearing

/-- Completeness: a satisfying assignment gives a clearing play. -/
theorem complete (φ : MCNF) (hφ : φ.WF) (h : φ.Sat) : Clearable φ.board φ.count := by
  obtain ⟨a, ha⟩ := h
  have hm : 0 < φ.m := List.length_pos_iff.mpr hφ.1
  obtain ⟨c1, h1⟩ := φ.all_blocks a φ.n le_rfl
  obtain ⟨c2, h2⟩ := MCNF.caps (φ := φ) (MCNF.Tall φ a φ.n)
  have h3 := MCNF.final_Z (φ := φ) (T := MCNF.Tall φ a φ.n) fun k hk => MCNF.Tall_all a hφ ha hk
  exact φ.clearable_of_steps hm ((h1.trans h2).trans h3)

/-- Soundness: a clearing play gives a satisfying assignment. -/
theorem sound (φ : MCNF) (_hφ : φ.WF) (h : Clearable φ.board φ.count) : φ.Sat :=
  φ.sound_of_clearable h

theorem reduction (φ : MCNF) (hφ : φ.WF) : φ.Sat ↔ Clearable φ.board φ.count :=
  ⟨complete φ hφ, sound φ hφ⟩

end OClearing
