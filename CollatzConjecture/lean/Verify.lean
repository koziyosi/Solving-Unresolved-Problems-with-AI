import CollatzRigorous

-- 1. Type-check all foundational theorems and main logical implications
#check @CollatzRigorous.syrIter_fundamental_eq
#check @CollatzRigorous.syrIter_upper_bound_no_drop
#check @CollatzRigorous.drift_threshold_implies_drop
#check @CollatzRigorous.conjecture_III_implies_collatz
#check @CollatzRigorous.conjecture_III_quant_implies_collatz
#check @CollatzRigorous.bohm_sontacchi_cycle_eq
#check @CollatzRigorous.cycleWeight_rotate_eq
#check @CollatzRigorous.gcd_cycleWeight_rotate_eq
#check @CollatzRigorous.nontrivial_cycle_trace_not_const
#check @CollatzRigorous.minimal_period_trace_primitive
#check @CollatzRigorous.conjecture_I_implies_no_nontrivial_cycles

-- 2. Axiom audit: verify ONLY standard Lean 4 axioms (no sorryAx, no custom axioms)
#print axioms CollatzRigorous.syrIter_fundamental_eq
#print axioms CollatzRigorous.drift_threshold_implies_drop
#print axioms CollatzRigorous.conjecture_III_implies_collatz
#print axioms CollatzRigorous.conjecture_III_quant_implies_collatz
#print axioms CollatzRigorous.bohm_sontacchi_cycle_eq
#print axioms CollatzRigorous.gcd_cycleWeight_rotate_eq
#print axioms CollatzRigorous.conjecture_I_implies_no_nontrivial_cycles

-- 3. Small concrete evaluations confirming definitions match Experiment 1 & Experiment 3
#eval (CollatzRigorous.syr 27, CollatzRigorous.syrVal 27)
#eval CollatzRigorous.syrTrace 10 27
#eval (CollatzRigorous.cycleWeight [1, 1, 3], CollatzRigorous.reducedDenom [1, 1, 3])
#eval (CollatzRigorous.cycleWeight [2, 2, 2], 2 ^ 6 - 3 ^ 3)
