import OClearing
import OClearingNP

/-! Prints the axioms of the main theorems. Each should be `[propext, Classical.choice, Quot.sound]`. -/

-- The Tetris mathematics
#print axioms OClearing.reduction
#print axioms OClearing.reduction_eventual
#print axioms OClearing.reductionV
#print axioms OClearing.MCNF.size_bounds
#print axioms OClearing.clearable_iff_check
#print axioms OClearing.Board.mem_reachSet

-- NP-hardness of the source problem, from the np-complete library
#print axioms NPComplete.CookLevin.threeSAT_NPHard

-- The source reduction and the encoding
#print axioms OClearing.translate_sat
#print axioms OClearing.reduce_correct
#print axioms OClearing.Instance.encode_injective
#print axioms OClearing.exists_encode_iff

-- The polynomial-time reduction, NP membership and NP-completeness
#print axioms OClearing.threeSAT_to_oClearing
#print axioms OClearing.oClearing_NPHard
#print axioms OClearing.oClearing_inNP
#print axioms OClearing.oClearing_NPComplete
#print axioms OClearing.oClearing_language_NPComplete

-- NP-hardness of eventual clearing and of the rule variants
#print axioms OClearing.eventual_NPHard
#print axioms OClearing.variant_NPHard
#print axioms OClearing.variant_eventual_NPHard

-- Boards whose top rows are empty
#print axioms OClearing.MCNF.clearable_raise_iff
#print axioms OClearing.topFree_NPComplete
