/-
  CollatzRigorous/DriftReduction.lean
  ===================================
  Machine-verified reduction theorems for Rigorous Conjecture III:
  1. Pure-Nat no-drop upper bound: if `syrIter j n >= n` for all `j < K`, then
     `2^(cumVal K n) * syrIter K n * n^K <= n * (3 * n + 1)^K`.
  2. Drift-threshold descent lemma:
     `2^(cumVal K n) * n^K > (3 * n + 1)^K -> exists j <= K, j >= 1 /\ syrIter j n < n`.
  3. Strong-induction reduction:
     if every odd `n >= 3` has a finite Syracuse stopping time, then EVERY positive
     integer `m >= 1` reaches `1` under standard Collatz iteration.
  4. Formal implication `conjecture_III_implies_collatz`.
-/

import CollatzRigorous.Defs

namespace CollatzRigorous

/-- Formal statement of the full Collatz Conjecture on positive integers. -/
def CollatzConjecture : Prop :=
  ∀ m : Nat, m ≥ 1 → ∃ t : Nat, collatzIter t m = 1

/-- Formal statement of Rigorous Conjecture III (Effective Pointwise Syracuse Drift):
    Every odd `n >= 3` achieves the supercritical 2-adic valuation drift
    `2^(cumVal K n) * n^K > (3 * n + 1)^K` at some finite step `K >= 1`.
    (In our quantitative version III-a, `K <= floor(C_eff * ln n) + 10`, which strengthens this.) -/
def ConjectureIII_PointwiseDrift : Prop :=
  ∀ n : Nat, n % 2 = 1 → n ≥ 3 →
    ∃ K : Nat, K ≥ 1 ∧ 2 ^ cumVal K n * n ^ K > (3 * n + 1) ^ K

/-- Quantitative integer-bound form of Conjecture III-a:
    `K <= 19 * Nat.log2 n + 10` (since `1 / Lambda_Col * ln(2) = 12.607... < 19`). -/
def ConjectureIII_QuantitativeBound : Prop :=
  ∀ n : Nat, n % 2 = 1 → n ≥ 3 →
    ∃ K : Nat, 1 ≤ K ∧ K ≤ 19 * Nat.log2 n + 10 ∧
      2 ^ cumVal K n * n ^ K > (3 * n + 1) ^ K

theorem conjecture_III_quant_implies_drift :
    ConjectureIII_QuantitativeBound → ConjectureIII_PointwiseDrift := by
  intro h n hodd hn
  rcases h n hodd hn with ⟨K, hK1, _, hdrift⟩
  exact ⟨K, hK1, hdrift⟩

/-- Key one-step inequality when `m >= n`:
    `n * (3 * m + 1) <= (3 * n + 1) * m`. -/
theorem mul_three_add_one_le {n m : Nat} (h : n ≤ m) :
    n * (3 * m + 1) ≤ (3 * n + 1) * m := by
  calc
    n * (3 * m + 1) = 3 * n * m + n := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm n 3, Nat.mul_assoc]
    _ ≤ 3 * n * m + m := Nat.add_le_add_left h _
    _ = (3 * n + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]

/-- If the Syracuse orbit of `n` has not dropped below `n` during steps `0, 1, ..., K - 1`,
    then `2^(cumVal K n) * syrIter K n * n^K <= n * (3 * n + 1)^K`. -/
theorem syrIter_upper_bound_no_drop (n K : Nat)
    (hnodrop : ∀ j : Nat, j < K → n ≤ syrIter j n) :
    2 ^ cumVal K n * syrIter K n * n ^ K ≤ n * (3 * n + 1) ^ K := by
  induction K with
  | zero =>
    simp [cumVal, syrTrace, listSum, syrIter]
  | succ k ih =>
    have hprev : 2 ^ cumVal k n * syrIter k n * n ^ k ≤ n * (3 * n + 1) ^ k :=
      ih (fun j hj => hnodrop j (Nat.lt_succ_of_lt hj))
    have hge : n ≤ syrIter k n := hnodrop k (Nat.lt_succ_self k)
    have hstep : 2 ^ syrVal (syrIter k n) * syrIter (k + 1) n = 3 * syrIter k n + 1 := by
      rw [syrIter_succ_right]
      exact syr_spec (syrIter k n)
    have h1 : n * (2 ^ syrVal (syrIter k n) * syrIter (k + 1) n) ≤ (3 * n + 1) * syrIter k n := by
      rw [hstep]
      exact mul_three_add_one_le hge
    -- Multiply `h1` by `2^(cumVal k n) * n^k` and combine with `hprev`:
    have h2 :
        2 ^ cumVal (k + 1) n * syrIter (k + 1) n * n ^ (k + 1) =
        (2 ^ cumVal k n * n ^ k) * (n * (2 ^ syrVal (syrIter k n) * syrIter (k + 1) n)) := by
      rw [cumVal_succ_right, Nat.pow_add, Nat.pow_succ]
      ac_rfl
    have h3 :
        (2 ^ cumVal k n * n ^ k) * ((3 * n + 1) * syrIter k n) =
        (2 ^ cumVal k n * syrIter k n * n ^ k) * (3 * n + 1) := by
      ac_rfl
    calc
      2 ^ cumVal (k + 1) n * syrIter (k + 1) n * n ^ (k + 1)
          = (2 ^ cumVal k n * n ^ k) * (n * (2 ^ syrVal (syrIter k n) * syrIter (k + 1) n)) := h2
      _ ≤ (2 ^ cumVal k n * n ^ k) * ((3 * n + 1) * syrIter k n) := Nat.mul_le_mul_left _ h1
      _ = (2 ^ cumVal k n * syrIter k n * n ^ k) * (3 * n + 1) := h3
      _ ≤ (n * (3 * n + 1) ^ k) * (3 * n + 1) := Nat.mul_le_mul_right _ hprev
      _ = n * (3 * n + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- Supercritical 2-adic valuation drift guarantees a strict descent `syrIter j n < n`
    for some `1 <= j <= K`. -/
theorem drift_threshold_implies_drop {n K : Nat} (hn : n ≥ 1) (_hK : K ≥ 1)
    (hdrift : 2 ^ cumVal K n * n ^ K > (3 * n + 1) ^ K) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ K ∧ syrIter j n < n := by
  -- Proof by contradiction using decidable bounded search over j in 1..K
  by_cases hex : ∃ j : Nat, 1 ≤ j ∧ j ≤ K ∧ syrIter j n < n
  · exact hex
  · exfalso
    have hnodrop_all : ∀ j : Nat, j ≤ K → n ≤ syrIter j n := by
      intro j hj
      cases j with
      | zero => simp [syrIter]
      | succ j' =>
        have hnotlt : ¬ (syrIter (j' + 1) n < n) := by
          intro hlt
          exact hex ⟨j' + 1, Nat.succ_le_succ (Nat.zero_le _), hj, hlt⟩
        omega
    have hub := syrIter_upper_bound_no_drop n K (fun j hj => hnodrop_all j (Nat.le_of_lt hj))
    have hgeK : n ≤ syrIter K n := hnodrop_all K (Nat.le_refl K)
    have hmul : 2 ^ cumVal K n * n * n ^ K ≤ 2 ^ cumVal K n * syrIter K n * n ^ K := by
      exact Nat.mul_le_mul_right (n ^ K) (Nat.mul_le_mul_left (2 ^ cumVal K n) hgeK)
    have hcomb : n * (2 ^ cumVal K n * n ^ K) ≤ n * (3 * n + 1) ^ K := by
      have hcomm : n * (2 ^ cumVal K n * n ^ K) = 2 ^ cumVal K n * n * n ^ K := by ac_rfl
      rw [hcomm]
      exact Nat.le_trans hmul hub
    have hle : 2 ^ cumVal K n * n ^ K ≤ (3 * n + 1) ^ K :=
      Nat.le_of_mul_le_mul_left hcomb (by omega : 0 < n)
    omega

/-- If every odd integer `n >= 3` eventually drops strictly below `n` under `syrIter`,
    then every positive odd integer reaches `1` under `syrIter`. -/
theorem syr_reaches_one_of_all_drop
    (hdrop : ∀ n : Nat, n % 2 = 1 → n ≥ 3 → ∃ j : Nat, 1 ≤ j ∧ syrIter j n < n) :
    ∀ n : Nat, n % 2 = 1 → ∃ k : Nat, syrIter k n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hodd
    by_cases h1 : n = 1
    · exact ⟨0, by simp [syrIter, h1]⟩
    · have hn3 : n ≥ 3 := by omega
      rcases hdrop n hodd hn3 with ⟨j, _, hlt⟩
      have hjodd : syrIter j n % 2 = 1 := syrIter_odd hodd j
      rcases ih (syrIter j n) hlt hjodd with ⟨k, hk⟩
      exact ⟨j + k, by rw [syrIter_add, hk]⟩

/-- Reduction from Syracuse convergence on all odd integers to the full Collatz Conjecture
    on all positive integers `m >= 1`. -/
theorem collatz_of_syr_reaches_one
    (hsyr : ∀ n : Nat, n % 2 = 1 → ∃ k : Nat, syrIter k n = 1) :
    CollatzConjecture := by
  intro m hm
  have hodd : oddPart m % 2 = 1 := oddPart_odd hm
  rcases hsyr (oddPart m) hodd with ⟨k, hk⟩
  refine ⟨v2 m + (k + cumVal k (oddPart m)), ?_⟩
  rw [collatzIter_add, collatzIter_halves, syrIter_eq_collatzIter hodd k, hk]

/-- Main Implication Theorem (Conjecture III => Full Collatz Conjecture). -/
theorem conjecture_III_implies_collatz :
    ConjectureIII_PointwiseDrift → CollatzConjecture := by
  intro hdrift
  apply collatz_of_syr_reaches_one
  apply syr_reaches_one_of_all_drop
  intro n hodd hn3
  rcases hdrift n hodd hn3 with ⟨K, hK, hgt⟩
  rcases drift_threshold_implies_drop (by omega) hK hgt with ⟨j, hj1, _, hlt⟩
  exact ⟨j, hj1, hlt⟩

/-- Main Quantitative Implication Theorem (Conjecture III-a => Full Collatz Conjecture). -/
theorem conjecture_III_quant_implies_collatz :
    ConjectureIII_QuantitativeBound → CollatzConjecture :=
  fun h => conjecture_III_implies_collatz (conjecture_III_quant_implies_drift h)

end CollatzRigorous
