/-
  CollatzRigorous/CycleRigidity.lean
  ==================================
  Machine-verified algebraic theorems for Rigorous Conjecture I:
  1. Bohm-Sontacchi Cycle Equation:
     any Syracuse cycle `syrIter K n = n` (`K >= 1`, odd `n >= 1`) satisfies
     `3^K < 2^S` and `n * (2^S - 3^K) = W(trace)`, hence `(2^S - 3^K) | W(trace)`.
  2. Cyclic Shift Weight Recurrence:
     `2^a * W(rest ++ [a]) + 3^(rest.length + 1) = 3 * W(a :: rest) + 2^(a + sum rest)`.
  3. Exact GCD Cyclic Shift Invariance:
     for `D = 2^S - 3^K > 0`, `Nat.gcd D (W(rest ++ [a])) = Nat.gcd D (W(a :: rest))`.
  4. Constant-Two Weight Identity:
     `W(replicate K 2) = 2^(2K) - 3^K` (proving `n = 1` is the unique cycle with constant trace `[2,...,2]`).
  5. Primitive Reduction & Main Implication Theorem:
     Rigorous Conjecture I (for every primitive non-constant positive list `a` with `2^S > 3^K`,
     the reduced denominator `Q(a) = (2^S - 3^K) / gcd(2^S - 3^K, W(a)) >= 2`)
     IMPLIES that no nontrivial positive integer Syracuse cycle exists!
-/

import CollatzRigorous.Defs

namespace CollatzRigorous

/-- All entries of a parity exponent list are positive (`>= 1`). -/
def AllPos (xs : List Nat) : Prop :=
  ∀ a ∈ xs, a ≥ 1

/-- A list is constant if every element equals the same value `c`. -/
def IsConstList (xs : List Nat) : Prop :=
  ∃ c : Nat, ∀ a ∈ xs, a = c

/-- Repeating a list `r` times. -/
def repeatList : Nat → List Nat → List Nat
  | 0, _ => []
  | r + 1, xs => xs ++ repeatList r xs

theorem repeatList_length (r : Nat) (xs : List Nat) :
    (repeatList r xs).length = r * xs.length := by
  induction r with
  | zero => simp [repeatList]
  | succ r ih =>
    simp [repeatList, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem repeatList_sum (r : Nat) (xs : List Nat) :
    listSum (repeatList r xs) = r * listSum xs := by
  induction r with
  | zero => simp [repeatList, listSum]
  | succ r ih =>
    simp [repeatList, listSum_append, ih, Nat.succ_mul, Nat.add_comm]

/-- A non-empty list is primitive if it is NOT a repetition `r >= 2` of a shorter list. -/
def IsPrimitive (xs : List Nat) : Prop :=
  xs.length ≥ 1 ∧ ∀ (r : Nat) (ys : List Nat), r ≥ 2 → xs = repeatList r ys → False

/-- Reduced denominator `Q(a) = (2^S - 3^K) / gcd(2^S - 3^K, W(a))` of the rational cycle. -/
def reducedDenom (xs : List Nat) : Nat :=
  let D := 2 ^ listSum xs - 3 ^ xs.length
  D / Nat.gcd D (cycleWeight xs)

/-- Formal statement of Rigorous Conjecture I (Basic Arithmetic Cycle Denominator Rigidity):
    For every primitive, non-constant positive list `xs` with `2^(sum xs) > 3^(xs.length)`,
    the reduced denominator satisfies `Q(xs) >= 2` (i.e., `2^S - 3^K` never divides `W(xs)`). -/
def ConjectureI_CycleDenominatorRigidity : Prop :=
  ∀ xs : List Nat,
    AllPos xs →
    IsPrimitive xs →
    ¬ IsConstList xs →
    3 ^ xs.length < 2 ^ listSum xs →
    reducedDenom xs ≥ 2

/-- Formal statement of the No Nontrivial Syracuse Cycles Theorem. -/
def NoNontrivialSyracuseCycles : Prop :=
  ∀ n K : Nat, n % 2 = 1 → n > 1 → K ≥ 1 → syrIter K n ≠ n

/-- `cycleWeight xs > 0` whenever `xs` is non-empty. -/
theorem cycleWeight_pos {xs : List Nat} (hne : xs.length ≥ 1) : cycleWeight xs > 0 := by
  cases xs with
  | nil => simp at hne
  | cons a rest =>
    simp only [cycleWeight]
    have h3 : 3 ^ rest.length ≥ 1 := Nat.one_le_pow _ _ (by decide)
    omega

/-- Bohm-Sontacchi Cycle Equation for any Syracuse periodic point `syrIter K n = n`. -/
theorem bohm_sontacchi_cycle_eq {n K : Nat} (_hn : n ≥ 1) (hK : K ≥ 1)
    (hcyc : syrIter K n = n) :
    3 ^ K < 2 ^ cumVal K n ∧
    n * (2 ^ cumVal K n - 3 ^ K) = cycleWeight (syrTrace K n) := by
  have hfund := syrIter_fundamental_eq K n
  rw [hcyc] at hfund
  have hWpos : cycleWeight (syrTrace K n) > 0 := by
    apply cycleWeight_pos
    rw [syrTrace_length]
    exact hK
  -- From 2^S * n = 3^K * n + W and W > 0, n >= 1:
  have hlt_mul : 3 ^ K * n < 2 ^ cumVal K n * n := by omega
  have hlt : 3 ^ K < 2 ^ cumVal K n := by
    by_cases hle : 2 ^ cumVal K n ≤ 3 ^ K
    · have : 2 ^ cumVal K n * n ≤ 3 ^ K * n := Nat.mul_le_mul_right n hle
      omega
    · omega
  refine ⟨hlt, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have hcomm1 : n * 2 ^ cumVal K n = 2 ^ cumVal K n * n := Nat.mul_comm _ _
  have hcomm2 : n * 3 ^ K = 3 ^ K * n := Nat.mul_comm _ _
  rw [hcomm1, hcomm2, hfund]
  omega

/-- Exact Cyclic Shift Identity for the Bohm-Sontacchi weight:
    `2^a * W(rest ++ [a]) + 3^(rest.length + 1) = 3 * W(a :: rest) + 2^(a + listSum rest)`. -/
theorem cycleWeight_rotate_eq (a : Nat) (rest : List Nat) :
    2 ^ a * cycleWeight (rest ++ [a]) + 3 ^ (rest.length + 1) =
    3 * cycleWeight (a :: rest) + 2 ^ (a + listSum rest) := by
  rw [cycleWeight_snoc]
  simp only [cycleWeight]
  rw [Nat.mul_add, Nat.mul_add, Nat.pow_add 2 a (listSum rest), Nat.pow_succ]
  have h1 : 2 ^ a * (3 * cycleWeight rest) = 3 * (2 ^ a * cycleWeight rest) := by ac_rfl
  have h2 : 3 ^ rest.length * 3 = 3 * 3 ^ rest.length := Nat.mul_comm _ _
  rw [h1, h2]
  omega

/-- Corollary: when `2^S > 3^K`, `2^a * W(rotate) = 3 * W(orig) + (2^S - 3^K)`. -/
theorem cycleWeight_rotate_sub (a : Nat) (rest : List Nat)
    (hgt : 3 ^ (rest.length + 1) < 2 ^ (a + listSum rest)) :
    2 ^ a * cycleWeight (rest ++ [a]) =
    3 * cycleWeight (a :: rest) + (2 ^ (a + listSum rest) - 3 ^ (rest.length + 1)) := by
  have heq := cycleWeight_rotate_eq a rest
  omega

/-- `2^S - 3^K` is coprime to `2` when `S >= 1` and `2^S > 3^K`. -/
theorem coprime_two_D {S K : Nat} (hS : S ≥ 1) (hgt : 3 ^ K < 2 ^ S) :
    Nat.gcd (2 ^ S - 3 ^ K) 2 = 1 := by
  have h2even : 2 ^ S % 2 = 0 := by
    cases S with
    | zero => omega
    | succ s =>
      rw [Nat.pow_succ]
      omega
  have h3odd : 3 ^ K % 2 = 1 := by
    induction K with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      omega
  have hDodd : (2 ^ S - 3 ^ K) % 2 = 1 := by omega
  rw [Nat.gcd_comm]
  rw [Nat.gcd_rec]
  rw [hDodd]
  decide

/-- `2^S - 3^K` is coprime to `3` when `K >= 1` and `2^S > 3^K`. -/
theorem coprime_three_D {S K : Nat} (hK : K ≥ 1) (hgt : 3 ^ K < 2 ^ S) :
    Nat.gcd (2 ^ S - 3 ^ K) 3 = 1 := by
  have h3div : 3 ^ K % 3 = 0 := by
    cases K with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      omega
  have h2ndiv_all : ∀ m : Nat, 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by
    intro m
    induction m with
    | zero => left; decide
    | succ s ih =>
      rw [Nat.pow_succ]
      rcases ih with h | h
      · right; omega
      · left; omega
  have h2ndiv : 2 ^ S % 3 = 1 ∨ 2 ^ S % 3 = 2 := h2ndiv_all S
  have hDmod : (2 ^ S - 3 ^ K) % 3 = 1 ∨ (2 ^ S - 3 ^ K) % 3 = 2 := by
    rcases h2ndiv with h | h
    · left; omega
    · right; omega
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases hDmod with h | h
  · rw [h]; decide
  · rw [h]; decide

/-- Helper: if `Nat.gcd d c = 1`, then `Nat.gcd d (c * x) = Nat.gcd d x`. -/
theorem gcd_mul_left_of_coprime {d c x : Nat} (hcop : Nat.gcd d c = 1) :
    Nat.gcd d (c * x) = Nat.gcd d x := by
  apply Nat.dvd_antisymm
  · have h1 : Nat.gcd d (c * x) ∣ d := Nat.gcd_dvd_left d (c * x)
    have h2 : Nat.gcd d (c * x) ∣ c * x := Nat.gcd_dvd_right d (c * x)
    have hcop' : Nat.gcd (Nat.gcd d (c * x)) c = 1 := by
      have hdiv : Nat.gcd (Nat.gcd d (c * x)) c ∣ Nat.gcd d c :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) h1) (Nat.gcd_dvd_right _ _)
      rw [hcop] at hdiv
      exact Nat.dvd_one.mp hdiv
    have h3 : Nat.gcd d (c * x) ∣ x := by
      exact (Nat.Coprime.dvd_of_dvd_mul_left hcop' h2)
    exact Nat.dvd_gcd h1 h3
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left d x) (Nat.dvd_trans (Nat.gcd_dvd_right d x) (Nat.dvd_mul_left x c))

theorem coprime_pow_of_coprime {d c a : Nat} (hcop : Nat.gcd d c = 1) :
    Nat.gcd d (c ^ a) = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    rw [gcd_mul_left_of_coprime hcop]
    exact ih

/-- Exact Cyclic Shift Invariance of `gcd(2^S - 3^K, W(a))`! -/
theorem gcd_cycleWeight_rotate_eq (a : Nat) (rest : List Nat) (ha : a ≥ 1)
    (hgt : 3 ^ (rest.length + 1) < 2 ^ (a + listSum rest)) :
    let D := 2 ^ (a + listSum rest) - 3 ^ (rest.length + 1)
    Nat.gcd D (cycleWeight (rest ++ [a])) = Nat.gcd D (cycleWeight (a :: rest)) := by
  intro D
  have hS : a + listSum rest ≥ 1 := by omega
  have hK : rest.length + 1 ≥ 1 := by omega
  have hcop2 : Nat.gcd D 2 = 1 := coprime_two_D hS hgt
  have hcop2a : Nat.gcd D (2 ^ a) = 1 := coprime_pow_of_coprime hcop2
  have hcop3 : Nat.gcd D 3 = 1 := coprime_three_D hK hgt
  have hrot : 2 ^ a * cycleWeight (rest ++ [a]) = 3 * cycleWeight (a :: rest) + D :=
    cycleWeight_rotate_sub a rest hgt
  calc
    Nat.gcd D (cycleWeight (rest ++ [a]))
        = Nat.gcd D (2 ^ a * cycleWeight (rest ++ [a])) := (gcd_mul_left_of_coprime hcop2a).symm
    _ = Nat.gcd D (3 * cycleWeight (a :: rest) + D) := by rw [hrot]
    _ = Nat.gcd D (3 * cycleWeight (a :: rest)) := by
        rw [Nat.gcd_comm, Nat.gcd_add_self_left, Nat.gcd_comm]
    _ = Nat.gcd D (cycleWeight (a :: rest)) := gcd_mul_left_of_coprime hcop3

/-- Constant-list identity for `a = [c, c, ..., c]`:
    `(2^c - 3) * W(replicate K c) = 2^(c * K) - 3^K` when `c >= 2`,
    and specifically for `c = 2`: `W(replicate K 2) = 2^(2 * K) - 3^K`. -/
theorem cycleWeight_replicate_two (K : Nat) :
    cycleWeight (List.replicate K 2) + 3 ^ K = 2 ^ (2 * K) := by
  induction K with
  | zero => simp [cycleWeight]
  | succ k ih =>
    simp only [List.replicate_succ, cycleWeight, List.length_replicate]
    have hpow2 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      have : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [this, Nat.pow_add]
    have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow2, hpow3]
    change 3 ^ k + 4 * cycleWeight (List.replicate k 2) + 3 * 3 ^ k = 4 * 2 ^ (2 * k)
    omega

/-- Constant-list bound for `c = 1`: `listSum (replicate K 1) = K`, so `2^S <= 3^K`. -/
theorem listSum_replicate (K c : Nat) : listSum (List.replicate K c) = K * c := by
  induction K with
  | zero => simp [listSum]
  | succ k ih =>
    simp [List.replicate_succ, listSum, ih, Nat.succ_mul, Nat.add_comm]

theorem pow_two_le_pow_three (K : Nat) : 2 ^ K ≤ 3 ^ K :=
  Nat.pow_le_pow_left (by decide : 2 ≤ 3) K

/-- For any constant list with `c >= 3` and `K >= 1`, `W(replicate K c) < 2^(c*K) - 3^K`.
    Proof: `(2^c - 3) * W + 3^K = 2^(c*K)` and `2^c - 3 >= 5 > 1`! -/
theorem cycleWeight_replicate_ge_three (K c : Nat) (hc : c ≥ 3) :
    (2 ^ c - 3) * cycleWeight (List.replicate K c) + 3 ^ K = 2 ^ (c * K) := by
  have h2c : 2 ^ c ≥ 8 := by
    have : 2 ^ 3 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    omega
  induction K with
  | zero => simp [cycleWeight]
  | succ k ih =>
    simp only [List.replicate_succ, cycleWeight, List.length_replicate]
    have hpow2 : 2 ^ (c * (k + 1)) = 2 ^ c * 2 ^ (c * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (c * k)) (2 ^ c)]
    have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow2, hpow3, Nat.mul_add]
    -- Need: (2^c - 3)*3^k + (2^c - 3)*(2^c * W) + 3*3^k = 2^c * 2^(c*k)
    have hswap : (2 ^ c - 3) * (2 ^ c * cycleWeight (List.replicate k c)) =
        2 ^ c * ((2 ^ c - 3) * cycleWeight (List.replicate k c)) := by ac_rfl
    rw [hswap]
    have hsum3 : (2 ^ c - 3) * 3 ^ k + 3 * 3 ^ k = 2 ^ c * 3 ^ k := by
      rw [← Nat.add_mul]
      have : 2 ^ c - 3 + 3 = 2 ^ c := by omega
      rw [this]
    have hmul_ih : 2 ^ c * ((2 ^ c - 3) * cycleWeight (List.replicate k c) + 3 ^ k) =
        2 ^ c * 2 ^ (c * k) := by rw [ih]
    rw [Nat.mul_add] at hmul_ih
    omega

theorem eq_replicate_of_isConst {xs : List Nat} {c : Nat} (h : ∀ a ∈ xs, a = c) :
    xs = List.replicate xs.length c := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have ha : a = c := h a (by simp)
    have hrest : rest = List.replicate rest.length c :=
      ih (fun x hx => h x (by simp [hx]))
    rw [List.length_cons, List.replicate_succ, ha]
    exact congrArg (c :: ·) hrest

/-- Every element of `syrTrace k n` for odd `n` is `>= 1`. -/
theorem syrTrace_allPos {n : Nat} (hodd : n % 2 = 1) (k : Nat) :
    AllPos (syrTrace k n) := by
  induction k generalizing n with
  | zero =>
    intro a ha
    simp [syrTrace] at ha
  | succ k ih =>
    intro a ha
    simp only [syrTrace, List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact syrVal_pos hodd
    · exact ih (syr_odd n) a hmem

/-- A nontrivial Syracuse cycle (`n > 1`) CANNOT have a constant trace! -/
theorem nontrivial_cycle_trace_not_const {n K : Nat} (hodd : n % 2 = 1) (hn : n > 1) (hK : K ≥ 1)
    (hcyc : syrIter K n = n) :
    ¬ IsConstList (syrTrace K n) := by
  rintro ⟨c, hc⟩
  have hrep : syrTrace K n = List.replicate K c := by
    have h1 := eq_replicate_of_isConst hc
    rw [syrTrace_length] at h1
    exact h1
  have hpos : AllPos (syrTrace K n) := syrTrace_allPos hodd K
  have hc1 : c ≥ 1 := by
    have hmem : c ∈ syrTrace K n := by
      rw [hrep]
      cases K with
      | zero => omega
      | succ k => simp [List.replicate_succ]
    exact hpos c hmem
  have ⟨hgt, heq⟩ := bohm_sontacchi_cycle_eq (by omega) hK hcyc
  have hsum : cumVal K n = K * c := by
    unfold cumVal
    rw [hrep, listSum_replicate]
  rw [hsum] at hgt heq
  rw [hrep] at heq
  by_cases hc_eq1 : c = 1
  · subst hc_eq1
    simp only [Nat.mul_one] at hgt
    have hle := pow_two_le_pow_three K
    omega
  · by_cases hc_eq2 : c = 2
    · subst hc_eq2
      have h2 := cycleWeight_replicate_two K
      have hmul2 : K * 2 = 2 * K := Nat.mul_comm K 2
      rw [hmul2] at hgt heq
      have hW : cycleWeight (List.replicate K 2) = 2 ^ (2 * K) - 3 ^ K := by omega
      rw [hW] at heq
      have hDpos : 2 ^ (2 * K) - 3 ^ K > 0 := by omega
      -- n * D = 1 * D with D > 0 implies n = 1, contradicting n > 1
      have : n * (2 ^ (2 * K) - 3 ^ K) = 1 * (2 ^ (2 * K) - 3 ^ K) := by
        rw [Nat.one_mul]; exact heq
      have hn1 : n = 1 := Nat.eq_of_mul_eq_mul_right hDpos this
      omega
    · have hc3 : c ≥ 3 := by omega
      have h3 := cycleWeight_replicate_ge_three K c hc3
      have hmulc : K * c = c * K := Nat.mul_comm K c
      rw [hmulc] at hgt heq
      have h2c : 2 ^ c ≥ 8 := by
        have : 2 ^ 3 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc3
        omega
      -- From (2^c - 3) * W = 2^(c*K) - 3^K = D and n * D = W with W > 0:
      have hWpos : cycleWeight (List.replicate K c) > 0 := by
        apply cycleWeight_pos
        simp [List.length_replicate]
        exact hK
      -- D = (2^c - 3) * W >= 5 * W > W, contradicting n * D = W (since n > 1)!
      have hD_eq : 2 ^ (c * K) - 3 ^ K = (2 ^ c - 3) * cycleWeight (List.replicate K c) := by omega
      rw [hD_eq] at heq
      have hge5 : 2 ^ c - 3 ≥ 5 := by omega
      have hbig : n * ((2 ^ c - 3) * cycleWeight (List.replicate K c)) ≥
          2 * (5 * cycleWeight (List.replicate K c)) := by
        exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hge5)
      omega

/-- Geometric series identity for `cycleWeight (repeatList r ys)`:
    If `W(ys) * (2^(r * S) - 3^(r * d)) = W(repeatList r ys) * (2^S - 3^d)`.
    Stated without subtraction so it holds unconditionally! -/
theorem cycleWeight_repeat_eq (r : Nat) (ys : List Nat) :
    cycleWeight (repeatList r ys) * 2 ^ listSum ys + cycleWeight ys * 3 ^ (r * ys.length) =
    cycleWeight (repeatList r ys) * 3 ^ ys.length + cycleWeight ys * 2 ^ (r * listSum ys) := by
  induction r with
  | zero =>
    simp [repeatList, cycleWeight]
  | succ r ih =>
    simp only [repeatList]
    rw [cycleWeight_append, repeatList_length]
    have hpow2 : 2 ^ ((r + 1) * listSum ys) = 2 ^ listSum ys * 2 ^ (r * listSum ys) := by
      rw [Nat.succ_mul, Nat.add_comm, Nat.pow_add]
    have hpow3 : 3 ^ ((r + 1) * ys.length) = 3 ^ ys.length * 3 ^ (r * ys.length) := by
      rw [Nat.succ_mul, Nat.add_comm, Nat.pow_add]
    rw [hpow2, hpow3]
    have hmul : 2 ^ listSum ys * (cycleWeight (repeatList r ys) * 2 ^ listSum ys + cycleWeight ys * 3 ^ (r * ys.length)) =
        2 ^ listSum ys * (cycleWeight (repeatList r ys) * 3 ^ ys.length + cycleWeight ys * 2 ^ (r * listSum ys)) := by
      rw [ih]
    rw [Nat.mul_add, Nat.mul_add] at hmul
    rw [Nat.add_mul, Nat.add_mul]
    have a1 : 3 ^ (r * ys.length) * cycleWeight ys * 2 ^ listSum ys =
        2 ^ listSum ys * (cycleWeight ys * 3 ^ (r * ys.length)) := by ac_rfl
    have a2 : 2 ^ listSum ys * cycleWeight (repeatList r ys) * 2 ^ listSum ys =
        2 ^ listSum ys * (cycleWeight (repeatList r ys) * 2 ^ listSum ys) := by ac_rfl
    have a3 : cycleWeight ys * (3 ^ ys.length * 3 ^ (r * ys.length)) =
        3 ^ (r * ys.length) * cycleWeight ys * 3 ^ ys.length := by ac_rfl
    have a4 : 2 ^ listSum ys * cycleWeight (repeatList r ys) * 3 ^ ys.length =
        2 ^ listSum ys * (cycleWeight (repeatList r ys) * 3 ^ ys.length) := by ac_rfl
    have a5 : cycleWeight ys * (2 ^ listSum ys * 2 ^ (r * listSum ys)) =
        2 ^ listSum ys * (cycleWeight ys * 2 ^ (r * listSum ys)) := by ac_rfl
    rw [a1, a2, a3, a4, a5]
    omega

/-- If `K0 >= 1` is the MINIMAL positive period of `n`, then `syrTrace K0 n` is PRIMITIVE! -/
theorem minimal_period_trace_primitive {n K0 : Nat} (hn : n ≥ 1) (hK0 : K0 ≥ 1)
    (hcyc : syrIter K0 n = n)
    (hmin : ∀ d : Nat, 1 ≤ d → d < K0 → syrIter d n ≠ n) :
    IsPrimitive (syrTrace K0 n) := by
  refine ⟨by rw [syrTrace_length]; exact hK0, ?_⟩
  intro r ys hr hrep
  have hlen : K0 = r * ys.length := by
    have h1 := congrArg List.length hrep
    rw [syrTrace_length, repeatList_length] at h1
    exact h1
  have hd_pos : ys.length ≥ 1 := by
    by_cases h0 : ys.length = 0
    · rw [h0, Nat.mul_zero] at hlen; omega
    · omega
  have hd_lt : ys.length < K0 := by
    have : 2 * ys.length ≤ r * ys.length := Nat.mul_le_mul_right ys.length hr
    omega
  -- Compare `syrTrace (ys.length) n` with `ys`: since `syrTrace K0 n = ys ++ repeatList (r-1) ys`
  -- wait: `syrTrace (a + b) n = syrTrace a n ++ syrTrace b (syrIter a n)`!
  have htrace_add : ∀ a b m : Nat, syrTrace (a + b) m = syrTrace a m ++ syrTrace b (syrIter a m) := by
    intro a
    induction a with
    | zero => intro b m; simp [syrTrace, syrIter]
    | succ a iha =>
      intro b m
      rw [Nat.succ_add]
      simp only [syrTrace, syrIter, List.cons_append]
      rw [iha b (syr m)]
  have hys_eq : ys = syrTrace ys.length n := by
    cases r with
    | zero => omega
    | succ r' =>
      have hK0_split : K0 = ys.length + r' * ys.length := by
        rw [hlen, Nat.succ_mul, Nat.add_comm]
      have h1 : syrTrace K0 n = syrTrace ys.length n ++ syrTrace (r' * ys.length) (syrIter ys.length n) := by
        rw [hK0_split]; exact htrace_add ys.length (r' * ys.length) n
      have h2 : syrTrace K0 n = ys ++ repeatList r' ys := hrep
      rw [h1] at h2
      have htake := congrArg (List.take ys.length) h2
      rw [List.take_left' (syrTrace_length ys.length n)] at htake
      rw [List.take_left' (rfl : ys.length = ys.length)] at htake
      exact htake.symm
  -- Now use `cycleWeight_repeat_eq` + `bohm_sontacchi_cycle_eq` to deduce `syrIter ys.length n = n`!
  have ⟨hgt_full, hBS_full⟩ := bohm_sontacchi_cycle_eq hn hK0 hcyc
  have hS_full : cumVal K0 n = r * listSum ys := by
    unfold cumVal; rw [hrep, repeatList_sum]
  let d := ys.length
  let S := listSum ys
  let W := cycleWeight ys
  let Wr := cycleWeight (repeatList r ys)
  have hrep_id : Wr * 2 ^ S + W * 3 ^ (r * d) = Wr * 3 ^ d + W * 2 ^ (r * S) :=
    cycleWeight_repeat_eq r ys
  have hgt_rs : 3 ^ (r * d) < 2 ^ (r * S) := by
    rw [hS_full, hlen] at hgt_full
    exact hgt_full
  have hDfull_pos : 2 ^ (r * S) - 3 ^ (r * d) > 0 := Nat.sub_pos_of_lt hgt_rs
  have hWr_eq : Wr = n * (2 ^ (r * S) - 3 ^ (r * d)) := by
    rw [hrep, hS_full, hlen] at hBS_full
    exact hBS_full.symm
  have hDfull_eq : (2 ^ (r * S) - 3 ^ (r * d)) * (n * 2 ^ S) =
      (2 ^ (r * S) - 3 ^ (r * d)) * (n * 3 ^ d + W) := by
    have hL : (2 ^ (r * S) - 3 ^ (r * d)) * (n * 2 ^ S) = Wr * 2 ^ S := by
      rw [hWr_eq]; ac_rfl
    have hR1 : (2 ^ (r * S) - 3 ^ (r * d)) * (n * 3 ^ d) = Wr * 3 ^ d := by
      rw [hWr_eq]; ac_rfl
    have hR2 : (2 ^ (r * S) - 3 ^ (r * d)) * W + W * 3 ^ (r * d) = W * 2 ^ (r * S) := by
      rw [Nat.mul_comm _ W, Nat.mul_sub_left_distrib]
      have hle : W * 3 ^ (r * d) ≤ W * 2 ^ (r * S) :=
        Nat.mul_le_mul_left W (Nat.le_of_lt hgt_rs)
      omega
    rw [Nat.mul_add, hL, hR1]
    omega
  have hshort : n * 2 ^ S = n * 3 ^ d + W :=
    Nat.eq_of_mul_eq_mul_left hDfull_pos hDfull_eq
  have hfund_d := syrIter_fundamental_eq d n
  have hS_d : cumVal d n = S := by
    unfold cumVal; rw [← hys_eq]
  have hW_d : cycleWeight (syrTrace d n) = W := by rw [← hys_eq]
  rw [hS_d, hW_d] at hfund_d
  have h2S_pos : 2 ^ S > 0 := Nat.pow_pos (by decide : 0 < 2)
  have heq_mul : 2 ^ S * syrIter d n = 2 ^ S * n := by
    rw [hfund_d, Nat.mul_comm (3 ^ d) n, Nat.mul_comm (2 ^ S) n]
    exact hshort.symm
  have hcyc_d : syrIter d n = n := Nat.eq_of_mul_eq_mul_left h2S_pos heq_mul
  exact hmin d hd_pos hd_lt hcyc_d

/-- Existence of a minimal positive period from any positive period (strong induction on `K`). -/
theorem exists_minimal_period {n K : Nat} (hK : K ≥ 1) (hcyc : syrIter K n = n) :
    ∃ K0 : Nat, K0 ≥ 1 ∧ syrIter K0 n = n ∧ ∀ d : Nat, 1 ≤ d → d < K0 → syrIter d n ≠ n := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    by_cases hmin : ∀ d : Nat, 1 ≤ d → d < K → syrIter d n ≠ n
    · exact ⟨K, hK, hcyc, hmin⟩
    · -- Use bounded search over `d < K` to extract a smaller period constructively
      have hex : ∃ d : Nat, 1 ≤ d ∧ d < K ∧ syrIter d n = n := by
        -- Classical negation of universal quantifier
        exact Classical.byContradiction fun hno =>
          hmin fun d hd1 hdlt heq => hno ⟨d, hd1, hdlt, heq⟩
      rcases hex with ⟨d, hd1, hdlt, hcycd⟩
      exact ih d hdlt hd1 hcycd

/-- Main Implication Theorem (Conjecture I => No Nontrivial Positive Integer Syracuse Cycles). -/
theorem conjecture_I_implies_no_nontrivial_cycles :
    ConjectureI_CycleDenominatorRigidity → NoNontrivialSyracuseCycles := by
  intro hconj n K hodd hn hK hcyc
  rcases exists_minimal_period hK hcyc with ⟨K0, hK0, hcyc0, hmin0⟩
  have hallpos : AllPos (syrTrace K0 n) := syrTrace_allPos hodd K0
  have hprim : IsPrimitive (syrTrace K0 n) :=
    minimal_period_trace_primitive (by omega) hK0 hcyc0 hmin0
  have hnotconst : ¬ IsConstList (syrTrace K0 n) :=
    nontrivial_cycle_trace_not_const hodd hn hK0 hcyc0
  have ⟨hgt, hBS⟩ := bohm_sontacchi_cycle_eq (by omega) hK0 hcyc0
  have hlen : (syrTrace K0 n).length = K0 := syrTrace_length K0 n
  have hsum : listSum (syrTrace K0 n) = cumVal K0 n := rfl
  have hQge2 : reducedDenom (syrTrace K0 n) ≥ 2 :=
    hconj (syrTrace K0 n) hallpos hprim hnotconst (by rw [hlen, hsum]; exact hgt)
  -- But `hBS` says `n * D = W`, so `D | W`, hence `gcd D W = D`, hence `reducedDenom = D / D = 1`!
  unfold reducedDenom at hQge2
  rw [hlen, hsum] at hQge2
  dsimp only at hQge2
  have hDpos : 2 ^ cumVal K0 n - 3 ^ K0 > 0 := by omega
  have hdvd : (2 ^ cumVal K0 n - 3 ^ K0) ∣ cycleWeight (syrTrace K0 n) :=
    ⟨n, by rw [Nat.mul_comm]; exact hBS.symm⟩
  have hgcd : Nat.gcd (2 ^ cumVal K0 n - 3 ^ K0) (cycleWeight (syrTrace K0 n)) =
      2 ^ cumVal K0 n - 3 ^ K0 := Nat.gcd_eq_left hdvd
  rw [hgcd, Nat.div_self hDpos] at hQge2
  omega

end CollatzRigorous
