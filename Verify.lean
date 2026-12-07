import ParityBias

-- Type-check all resolved theorems from Section 10 of arXiv:2611.38934:
#check @ParityBias.remark_10_2
#check @ParityBias.p_lt_q_od_eu
#check @ParityBias.conjecture_10_1
#check @ParityBias.conjecture_10_1_part2
#check @ParityBias.conjecture_10_3_part1
#check @ParityBias.conjecture_10_3_part2

-- Verify that every theorem depends ONLY on standard Lean 4 axioms:
#print axioms ParityBias.remark_10_2
#print axioms ParityBias.p_lt_q_od_eu
#print axioms ParityBias.conjecture_10_1
#print axioms ParityBias.conjecture_10_1_part2
#print axioms ParityBias.conjecture_10_3_part1
#print axioms ParityBias.conjecture_10_3_part2

-- Small-value sanity checks against arXiv:2611.38934:
-- 1. Convention (BW), Conjecture 10.1 Part 1 & Remark 10.2: (n, q_od^eu(n), q_ed^ou(n), p(n/2))
#eval [2, 4, 6, 8, 10, 12, 14].map fun n =>
  (n, ParityBias.q_od_eu n, ParityBias.q_ed_ou n, ParityBias.p (n / 2))

-- 2. Convention (A), Conjecture 10.1 Part 2 (odd n): (n, q_ed^ou(n), q_od^eu(n))
#eval [9, 11, 13, 15, 17, 19, 21].map fun n =>
  (n, ParityBias.q_ed_ou_A n, ParityBias.q_od_eu_A n)

-- 3. Convention (A), Conjecture 10.3 Part 1 (even n): (n, q_eu^od(n), 5 * q_od^eu(n))
#eval [2, 4, 6, 8, 10, 12, 14].map fun n =>
  (n, ParityBias.q_eu_od_A n, 5 * ParityBias.q_od_eu_A n)

-- 4. Convention (BW), Conjecture 10.3 Part 2: (n, p_ou^ed(n), 2 * p_ed^ou(n))
#eval [20, 21, 22, 23, 24, 25, 26].map fun n =>
  (n, ParityBias.p_ou_ed_BW n, 2 * ParityBias.p_ed_ou_BW n)
