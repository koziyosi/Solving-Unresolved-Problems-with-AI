/-
  CollatzRigorous/Defs.lean
  =========================
  Foundational definitions and elementary arithmetic lemmas for the Collatz
  and Syracuse maps, 2-adic valuation, parity traces, and Bohm-Sontacchi weights.
  Pure Lean 4 (no external dependencies, no sorry/axiom/native_decide).
-/

namespace CollatzRigorous

/-- Standard Collatz step on natural numbers. -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iterate the standard Collatz map `t` times. -/
def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => collatzIter t (collatzStep n)

theorem collatzIter_add (a b n : Nat) :
    collatzIter (a + b) n = collatzIter b (collatzIter a n) := by
  induction a generalizing n with
  | zero =>
    simp [collatzIter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (collatzStep n)

/-- 2-adic valuation `v2 n` for `n > 0` (returns 0 for `n = 0`). -/
def v2 (n : Nat) : Nat :=
  if h : n > 0 ∧ n % 2 = 0 then
    1 + v2 (n / 2)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.1 (by decide)

/-- Odd part of `n`: divides out all factors of 2. -/
def oddPart (n : Nat) : Nat :=
  if h : n > 0 ∧ n % 2 = 0 then
    oddPart (n / 2)
  else
    n
termination_by n
decreasing_by
  exact Nat.div_lt_self h.1 (by decide)

theorem v2_oddPart_eq (n : Nat) : 2 ^ v2 n * oddPart n = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold v2 oddPart
    by_cases h : n > 0 ∧ n % 2 = 0
    · simp only [h, and_self, ↓reduceDIte]
      have hlt : n / 2 < n := Nat.div_lt_self h.1 (by decide)
      have hrec := ih (n / 2) hlt
      rw [Nat.pow_add, Nat.pow_one, Nat.mul_assoc, hrec]
      omega
    · simp only [h, ↓reduceDIte, Nat.pow_zero, Nat.one_mul]

theorem oddPart_odd {n : Nat} (hn : n > 0) : oddPart n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold oddPart
    by_cases h : n > 0 ∧ n % 2 = 0
    · simp only [h, and_self, ↓reduceDIte]
      have hlt : n / 2 < n := Nat.div_lt_self h.1 (by decide)
      have hpos : n / 2 > 0 := by omega
      exact ih (n / 2) hlt hpos
    · simp only [h, ↓reduceDIte]
      omega

theorem oddPart_pos {n : Nat} (hn : n > 0) : oddPart n > 0 := by
  have h := oddPart_odd hn
  omega

theorem v2_pos_of_even {n : Nat} (hn : n > 0) (heven : n % 2 = 0) : v2 n ≥ 1 := by
  unfold v2
  have h : n > 0 ∧ n % 2 = 0 := ⟨hn, heven⟩
  simp only [h, and_self, ↓reduceDIte]
  omega

theorem collatzIter_halves (n : Nat) :
    collatzIter (v2 n) n = oddPart n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold v2 oddPart
    by_cases h : n > 0 ∧ n % 2 = 0
    · simp only [h, and_self, ↓reduceDIte]
      have hlt : n / 2 < n := Nat.div_lt_self h.1 (by decide)
      have hstep : collatzStep n = n / 2 := by
        unfold collatzStep
        simp [h.2]
      rw [collatzIter_add]
      change collatzIter (v2 (n / 2)) (collatzStep n) = oddPart (n / 2)
      rw [hstep]
      exact ih (n / 2) hlt
    · simp only [h, ↓reduceDIte, collatzIter]

/-- Syracuse map on positive odd integers: `syr n = (3n + 1) / 2^{v2(3n + 1)}`. -/
def syr (n : Nat) : Nat := oddPart (3 * n + 1)

/-- 2-adic valuation attached to one Syracuse step: `a(n) = v2(3n + 1)`. -/
def syrVal (n : Nat) : Nat := v2 (3 * n + 1)

theorem syr_spec (n : Nat) : 2 ^ syrVal n * syr n = 3 * n + 1 :=
  v2_oddPart_eq (3 * n + 1)

theorem syr_odd (n : Nat) : syr n % 2 = 1 :=
  oddPart_odd (by omega)

theorem syr_pos (n : Nat) : syr n > 0 :=
  oddPart_pos (by omega)

theorem syrVal_pos {n : Nat} (hodd : n % 2 = 1) : syrVal n ≥ 1 :=
  v2_pos_of_even (by omega) (by omega)

theorem syr_eq_collatzIter {n : Nat} (hodd : n % 2 = 1) :
    collatzIter (1 + syrVal n) n = syr n := by
  have hstep : collatzStep n = 3 * n + 1 := by
    unfold collatzStep
    simp [hodd]
  rw [Nat.one_add]
  change collatzIter (syrVal n) (collatzStep n) = syr n
  rw [hstep]
  exact collatzIter_halves (3 * n + 1)

/-- `k`-fold iteration of the Syracuse map. -/
def syrIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => syrIter k (syr n)

theorem syrIter_succ_right (k n : Nat) :
    syrIter (k + 1) n = syr (syrIter k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (syr n)

theorem syrIter_add (a b n : Nat) :
    syrIter (a + b) n = syrIter b (syrIter a n) := by
  induction a generalizing n with
  | zero => simp [syrIter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (syr n)

theorem syrIter_odd {n : Nat} (hodd : n % 2 = 1) (k : Nat) :
    syrIter k n % 2 = 1 := by
  cases k with
  | zero => exact hodd
  | succ k =>
    rw [syrIter_succ_right]
    exact syr_odd _

theorem syrIter_pos {n : Nat} (hn : n > 0) (k : Nat) :
    syrIter k n > 0 := by
  cases k with
  | zero => exact hn
  | succ k =>
    rw [syrIter_succ_right]
    exact syr_pos _

/-- List of 2-adic valuations `[a_0, a_1, ..., a_{k-1}]` along `k` Syracuse steps from `n`. -/
def syrTrace : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => syrVal n :: syrTrace k (syr n)

theorem syrTrace_length (k n : Nat) : (syrTrace k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [syrTrace, ih]

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | a :: as => a + listSum as

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.add_assoc]

/-- Cumulative 2-adic valuation over `k` Syracuse steps. -/
def cumVal (k n : Nat) : Nat := listSum (syrTrace k n)

theorem syrTrace_succ_right (k n : Nat) :
    syrTrace (k + 1) n = syrTrace k n ++ [syrVal (syrIter k n)] := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change syrVal n :: syrTrace (k + 1) (syr n) =
      (syrVal n :: syrTrace k (syr n)) ++ [syrVal (syrIter k (syr n))]
    rw [ih (syr n)]
    rfl

theorem cumVal_succ_right (k n : Nat) :
    cumVal (k + 1) n = cumVal k n + syrVal (syrIter k n) := by
  unfold cumVal
  rw [syrTrace_succ_right, listSum_append]
  simp [listSum]

theorem syrIter_eq_collatzIter {n : Nat} (hodd : n % 2 = 1) (k : Nat) :
    collatzIter (k + cumVal k n) n = syrIter k n := by
  induction k with
  | zero =>
    simp [cumVal, syrTrace, listSum, collatzIter, syrIter]
  | succ k ih =>
    rw [cumVal_succ_right, syrIter_succ_right]
    have hidx : k + 1 + (cumVal k n + syrVal (syrIter k n)) =
        (k + cumVal k n) + (1 + syrVal (syrIter k n)) := by omega
    rw [hidx, collatzIter_add, ih]
    exact syr_eq_collatzIter (syrIter_odd hodd k)

/-- Bohm-Sontacchi cycle weight `W([a_0, ..., a_{K-1}]) = sum_{j=0}^{K-1} 3^{K-1-j} * 2^{A_j}`.
    Defined recursively from the left:
    `W([]) = 0`, `W(a :: rest) = 3^{rest.length} + 2^a * W(rest)`. -/
def cycleWeight : List Nat → Nat
  | [] => 0
  | a :: rest => 3 ^ rest.length + 2 ^ a * cycleWeight rest

theorem cycleWeight_append (xs ys : List Nat) :
    cycleWeight (xs ++ ys) = 3 ^ ys.length * cycleWeight xs + 2 ^ listSum xs * cycleWeight ys := by
  induction xs with
  | nil =>
    simp [cycleWeight, listSum]
  | cons a rest ih =>
    simp only [List.cons_append, cycleWeight, List.length_append, listSum]
    rw [ih, Nat.pow_add, Nat.pow_add]
    -- 3^(rest.length + ys.length) + 2^a * (3^ys.length * W(rest) + 2^(sum rest) * W(ys))
    -- = 3^ys.length * (3^rest.length + 2^a * W(rest)) + 2^a * 2^(sum rest) * W(ys)
    rw [Nat.mul_add, Nat.mul_add]
    have h1 : 3 ^ rest.length * 3 ^ ys.length = 3 ^ ys.length * 3 ^ rest.length := Nat.mul_comm _ _
    have h2 : 2 ^ a * (3 ^ ys.length * cycleWeight rest) =
        3 ^ ys.length * (2 ^ a * cycleWeight rest) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ a) (3 ^ ys.length), Nat.mul_assoc]
    have h3 : 2 ^ a * (2 ^ listSum rest * cycleWeight ys) =
        2 ^ a * 2 ^ listSum rest * cycleWeight ys := (Nat.mul_assoc _ _ _).symm
    rw [h1, h2, h3, Nat.add_assoc]

theorem cycleWeight_snoc (xs : List Nat) (a : Nat) :
    cycleWeight (xs ++ [a]) = 3 * cycleWeight xs + 2 ^ listSum xs := by
  rw [cycleWeight_append]
  simp [cycleWeight]

/-- Fundamental Syracuse linear identity:
    `2^{cumVal k n} * syrIter k n = 3^k * n + cycleWeight (syrTrace k n)`. -/
theorem syrIter_fundamental_eq (k n : Nat) :
    2 ^ cumVal k n * syrIter k n = 3 ^ k * n + cycleWeight (syrTrace k n) := by
  induction k with
  | zero =>
    simp [cumVal, syrTrace, listSum, syrIter, cycleWeight]
  | succ k ih =>
    rw [cumVal_succ_right, syrIter_succ_right, syrTrace_succ_right]
    rw [cycleWeight_snoc, Nat.pow_add, Nat.mul_assoc, syr_spec]
    -- LHS: 2^(cumVal k n) * (3 * syrIter k n + 1)
    rw [Nat.mul_add, Nat.mul_one]
    have hmul : 2 ^ cumVal k n * (3 * syrIter k n) = 3 * (2 ^ cumVal k n * syrIter k n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ cumVal k n) 3, Nat.mul_assoc]
    rw [hmul, ih, Nat.mul_add]
    have hpow : 3 * (3 ^ k * n) = 3 ^ (k + 1) * n := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
    rw [hpow]
    unfold cumVal
    omega

end CollatzRigorous
