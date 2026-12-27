import OClearingNP.Reduction

/-!
# Tetris clearing with only O pieces is NP-complete

The final theorems, stated with the complexity classes of the `np-complete` library
(github.com/starpos/lean-np-complete): `InNP` asks for certificates of polynomial length checked
by a deterministic one-tape Turing machine in polynomial time, `NPHard` for a polynomial-time
many-one reduction, computed by such a machine, from every language in `InNP`, and `NPComplete`
is their conjunction. The library proves the Cook–Levin theorem and the NP-hardness of 3-SAT.

* `oClearing_NPComplete`: the problem on instances (board, piece count) under `Instance.encode`.
* `oClearing_language_NPComplete`: the same problem as a set of bit strings. A string belongs to
  `ClearingLanguage` if it encodes an instance that can be cleared; every other string, malformed
  or not, is rejected.
-/

namespace OClearing

open NPComplete.BitEncoding (Bits)
open NPComplete.SAT (ValidThreeCNF ThreeSAT)
open NPComplete.CookLevin (InNP PolyTimeReduction)
open Lang

/-- **Tetris clearing with only O pieces is NP-complete.** -/
theorem oClearing_NPComplete :
    NPComplete.CookLevin.NPComplete Instance.encode fun I : Instance => Clearable I.board I.count :=
  NPComplete.CookLevin.NPComplete.of_threeSAT oClearing_inNP threeSAT_to_oClearing

/-! ## The problem as a set of strings -/

/-- **The language of O-clearing**: the encodings of the instances that can be cleared. -/
def ClearingLanguage (s : Bits) : Prop :=
  ∃ I : Instance, I.encode = s ∧ Clearable I.board I.count

theorem clearingLanguage_encode (I : Instance) :
    ClearingLanguage I.encode ↔ Clearable I.board I.count := by
  constructor
  · rintro ⟨J, hJ, h⟩
    obtain rfl := Instance.encode_injective hJ
    exact h
  · exact fun h => ⟨I, rfl, h⟩

theorem clearingLanguage_inNP : InNP (fun s : Bits => s) ClearingLanguage := by
  obtain ⟨V, hV⟩ := exists_verifier
  refine inNP_of_term _ _ certPoly (fun s w => Accepts (ones s) s.length (ones w)) (fun s => ?_) V
    hV
  constructor
  · rintro ⟨I, rfl, h⟩; exact (clears_iff_accepts I).1 h
  · rintro ⟨w, hw, h⟩
    obtain ⟨I, rfl⟩ := (exists_encode_iff s).2 h.1
    exact ⟨I, rfl, (clears_iff_accepts I).2 ⟨w, hw, h⟩⟩

/-- The reduction from 3-SAT to the set of strings. -/
def threeSAT_to_clearingLanguage : PolyTimeReduction ValidThreeCNF.encode (fun s : Bits => s)
    (ThreeSAT ∘ Subtype.val) ClearingLanguage where
  map f := (reduce f).encode
  computable := reduce_computable fun _ => rfl
  correct f := (reduce_correct f).trans (clearingLanguage_encode _).symm

/-- **The language of O-clearing is NP-complete**, as a set of bit strings. -/
theorem oClearing_language_NPComplete :
    NPComplete.CookLevin.NPComplete (fun s : Bits => s) ClearingLanguage :=
  NPComplete.CookLevin.NPComplete.of_threeSAT clearingLanguage_inNP threeSAT_to_clearingLanguage

end OClearing
