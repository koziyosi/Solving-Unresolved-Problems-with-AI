import ParityBias.Partitions
import ParityBias.Conjecture10_1

namespace ParityBias

/-!
# Resolution of Conjecture 10.3 (Part 1) of Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934)

We prove that in Convention (A), for every even integer `n ≥ 2`:
  `q_{eu}^{od, (A)}(n) > 5 * q_{od}^{eu, (A)}(n)`.

The proof follows Remark 10.4 via two completely explicit combinatorial inequalities:
1. `q_{od}^{eu, (A)}(2m) + p(m) ≤ q_{eu}^{od, (A)}(2m)` for all `m ≥ 1`
   (combining the Theorem 1.7 staircase injection with pure even partitions `doubleParts`).
2. `4 * q_{od}^{eu, (A)}(2m) < p(m)` for all `m ≥ 1`
   (proved for all `m ≥ 22` by an explicit 4-to-1 injection `psi4` into `P(m) \ {[m]}`,
    and for `1 ≤ m ≤ 21` by an exact bijection to small stripped partitions + kernel verification).
-/

/-! ### Definitions in Convention (A) -/

/-- `Q_{eu}^{od, (A)}(n) = Q_{eu}^{od, (BW)}(n)`: non-unitary partitions of `n` with unrestricted
    even parts lying below distinct odd parts (single-parity partitions allowed). -/
def IsQEuOdA (n : Nat) (l : List Nat) : Prop :=
  IsPartition n l ∧
  (∀ x ∈ l, 2 ≤ x) ∧
  (l.filter (fun x => x % 2 == 1)).Nodup ∧
  (∀ o ∈ l, ∀ e ∈ l, o % 2 = 1 → e % 2 = 0 → o > e)

/-- `Q_{od}^{eu, (A)}(n)`: non-unitary partitions of `n` with distinct odd parts lying below
    unrestricted even parts, containing at least one odd part (Convention A). -/
def IsQOdEuA (n : Nat) (l : List Nat) : Prop :=
  IsQOdEu n l ∧ (∃ o ∈ l, o % 2 = 1)

def isQEuOdAB (l : List Nat) : Bool :=
  l.all (fun x => decide (2 ≤ x)) &&
  nodupB (l.filter (fun x => x % 2 == 1)) &&
  l.all (fun o => l.all (fun e => decide (o % 2 = 1 → e % 2 = 0 → o > e)))

def isQOdEuAB (l : List Nat) : Bool :=
  isQOdEuB l && l.any (fun x => x % 2 == 1)

theorem isQEuOdAB_eq_true_iff (l : List Nat) :
    isQEuOdAB l = true ↔
      (∀ x ∈ l, 2 ≤ x) ∧
      (l.filter (fun x => x % 2 == 1)).Nodup ∧
      (∀ o ∈ l, ∀ e ∈ l, o % 2 = 1 → e % 2 = 0 → o > e) := by
  simp only [isQEuOdAB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, nodupB_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem isQOdEuAB_eq_true_iff (l : List Nat) :
    isQOdEuAB l = true ↔
      (∀ x ∈ l, 2 ≤ x) ∧
      (l.filter (fun x => x % 2 == 1)).Nodup ∧
      (∀ e ∈ l, ∀ o ∈ l, e % 2 = 0 → o % 2 = 1 → e > o) ∧
      (∃ o ∈ l, o % 2 = 1) := by
  simp only [isQOdEuAB, Bool.and_eq_true, isQOdEuB_eq_true_iff, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩

def q_eu_od_A (n : Nat) : Nat :=
  ((partitions n).filter isQEuOdAB).length

def q_od_eu_A (n : Nat) : Nat :=
  ((partitions n).filter isQOdEuAB).length

theorem mem_filter_qEuOdA_iff (n : Nat) (l : List Nat) :
    l ∈ (partitions n).filter isQEuOdAB ↔ IsQEuOdA n l := by
  rw [List.mem_filter, mem_partitions_iff, isQEuOdAB_eq_true_iff, IsQEuOdA]

theorem mem_filter_qOdEuA_iff (n : Nat) (l : List Nat) :
    l ∈ (partitions n).filter isQOdEuAB ↔ IsQOdEuA n l := by
  rw [List.mem_filter, mem_partitions_iff, isQOdEuAB_eq_true_iff, IsQOdEuA, IsQOdEu]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4⟩, h5⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Part 1: Theorem 1.7 staircase injection (`q_od_eu_A (2m) + p m ≤ q_eu_od_A (2m)`) -/

theorem filter_even_append_odd {l : List Nat}
    (hpw : l.Pairwise (· ≥ ·))
    (hsep : ∀ e ∈ l, ∀ o ∈ l, e % 2 = 0 → o % 2 = 1 → e > o) :
    l.filter (fun x => x % 2 == 0) ++ l.filter (fun x => x % 2 == 1) = l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hpw_xs := (List.pairwise_cons.mp hpw).2
    have hge_xs := (List.pairwise_cons.mp hpw).1
    have hsep_xs : ∀ e ∈ xs, ∀ o ∈ xs, e % 2 = 0 → o % 2 = 1 → e > o :=
      fun e he o ho => hsep e (List.mem_cons_of_mem _ he) o (List.mem_cons_of_mem _ ho)
    by_cases hx : x % 2 = 0
    · have h0 : (x % 2 == 0) = true := beq_iff_eq.mpr hx
      have h1 : (x % 2 == 1) = false := beq_false_of_ne (by omega)
      simp only [List.filter_cons, h0, h1, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      rw [ih hpw_xs hsep_xs]
    · have hx1 : x % 2 = 1 := by omega
      have h0 : (x % 2 == 0) = false := beq_false_of_ne (by omega)
      have h1 : (x % 2 == 1) = true := beq_iff_eq.mpr hx1
      have hno_ev : xs.filter (fun y => y % 2 == 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [beq_iff_eq]
        intro hy0
        have hgt := hsep y (List.mem_cons_of_mem _ hy) x (by simp) hy0 hx1
        have hle := hge_xs y hy
        omega
      have hall_od : xs.filter (fun y => y % 2 == 1) = xs := by
        rw [List.filter_eq_self]
        intro y hy
        simp only [beq_iff_eq]
        by_cases hy1 : y % 2 = 1
        · exact hy1
        · have hy0 : y % 2 = 0 := by omega
          have hgt := hsep y (List.mem_cons_of_mem _ hy) x (by simp) hy0 hx1
          have hle := hge_xs y hy
          omega
      simp only [List.filter_cons, h0, h1, ↓reduceIte, Bool.false_eq_true, hno_ev, hall_od,
                 List.nil_append]

/-- Add odd staircase `2r-1, 2r-3, ..., 1` to the elements of a list of length `r`. -/
def addOddStair : List Nat → List Nat
  | [] => []
  | x :: xs => (x + (2 * xs.length + 1)) :: addOddStair xs

/-- Subtract odd staircase `2r-1, 2r-3, ..., 1` from the elements of a list of length `r`. -/
def subOddStair : List Nat → List Nat
  | [] => []
  | x :: xs => (x - (2 * xs.length + 1)) :: subOddStair xs

theorem addOddStair_length (l : List Nat) : (addOddStair l).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [addOddStair, ih]

theorem subOddStair_length (l : List Nat) : (subOddStair l).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [subOddStair, ih]

theorem addOddStair_sum (l : List Nat) :
    (addOddStair l).sum = l.sum + l.length * l.length := by
  induction l with
  | nil => simp [addOddStair]
  | cons x xs ih =>
    simp only [addOddStair, List.sum_cons, List.length_cons, ih]
    have hsq : (xs.length + 1) * (xs.length + 1) = xs.length * xs.length + 2 * xs.length + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega

theorem head_ge_two_len_add_one {x : Nat} {xs : List Nat}
    (hpw : (x :: xs).Pairwise (· > ·))
    (hodd : ∀ y ∈ x :: xs, y % 2 = 1)
    (hge3 : ∀ y ∈ x :: xs, 3 ≤ y) :
    2 * xs.length + 3 ≤ x := by
  induction xs generalizing x with
  | nil =>
    have := hge3 x (by simp)
    omega
  | cons y ys ih =>
    have hp := List.pairwise_cons.mp hpw
    have hxy : x > y := hp.1 y (by simp)
    have hx1 := hodd x (by simp)
    have hy1 := hodd y (by simp)
    have hy_ge := ih hp.2 (fun z hz => hodd z (List.mem_cons_of_mem _ hz))
      (fun z hz => hge3 z (List.mem_cons_of_mem _ hz))
    simp only [List.length_cons]
    omega

theorem subOddStair_sum {l : List Nat}
    (hpw : l.Pairwise (· > ·)) (hodd : ∀ y ∈ l, y % 2 = 1) (hge3 : ∀ y ∈ l, 3 ≤ y) :
    (subOddStair l).sum + l.length * l.length = l.sum := by
  induction l with
  | nil => simp [subOddStair]
  | cons x xs ih =>
    have hge := head_ge_two_len_add_one hpw hodd hge3
    have hrec := ih (List.pairwise_cons.mp hpw).2
      (fun z hz => hodd z (List.mem_cons_of_mem _ hz))
      (fun z hz => hge3 z (List.mem_cons_of_mem _ hz))
    simp only [subOddStair, List.sum_cons, List.length_cons]
    have hsq : (xs.length + 1) * (xs.length + 1) = xs.length * xs.length + 2 * xs.length + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega

theorem subOddStair_addOddStair (l : List Nat) : subOddStair (addOddStair l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [addOddStair, subOddStair, addOddStair_length, ih]
    congr 1
    omega

theorem addOddStair_subOddStair {l : List Nat}
    (hpw : l.Pairwise (· > ·)) (hodd : ∀ y ∈ l, y % 2 = 1) (hge3 : ∀ y ∈ l, 3 ≤ y) :
    addOddStair (subOddStair l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hge := head_ge_two_len_add_one hpw hodd hge3
    have hrec := ih (List.pairwise_cons.mp hpw).2
      (fun z hz => hodd z (List.mem_cons_of_mem _ hz))
      (fun z hz => hge3 z (List.mem_cons_of_mem _ hz))
    simp only [subOddStair, addOddStair, subOddStair_length, hrec]
    congr 1
    omega

theorem addOddStair_mem_odd {l : List Nat} (hev : ∀ x ∈ l, x % 2 = 0) :
    ∀ x ∈ addOddStair l, x % 2 = 1 := by
  induction l with
  | nil => simp [addOddStair]
  | cons a xs ih =>
    intro y hy
    simp only [addOddStair, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have := hev a (by simp); omega
    · exact ih (fun z hz => hev z (List.mem_cons_of_mem _ hz)) y hy

theorem addOddStair_mem_gt {l : List Nat} {c : Nat} (hge : ∀ x ∈ l, c ≤ x) :
    ∀ x ∈ addOddStair l, c < x := by
  induction l with
  | nil => simp [addOddStair]
  | cons a xs ih =>
    intro y hy
    simp only [addOddStair, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have := hge a (by simp); omega
    · exact ih (fun z hz => hge z (List.mem_cons_of_mem _ hz)) y hy

theorem addOddStair_le_head {x : Nat} {xs : List Nat} (hpw : (x :: xs).Pairwise (· ≥ ·)) :
    ∀ y ∈ addOddStair xs, x + (2 * xs.length + 1) > y := by
  induction xs generalizing x with
  | nil => simp [addOddStair]
  | cons a tl ih =>
    intro y hy
    simp only [addOddStair, List.mem_cons] at hy
    have hp := List.pairwise_cons.mp hpw
    have hxa : x ≥ a := hp.1 a (by simp)
    rcases hy with rfl | hy
    · simp only [List.length_cons]; omega
    · have ha_y := ih hp.2 y hy
      simp only [List.length_cons]; omega

theorem addOddStair_pairwise_gt {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) :
    (addOddStair l).Pairwise (· > ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [addOddStair]
    apply List.pairwise_cons.mpr
    exact ⟨addOddStair_le_head hpw, ih (List.pairwise_cons.mp hpw).2⟩

theorem subOddStair_mem_even {l : List Nat}
    (hpw : l.Pairwise (· > ·)) (hodd : ∀ x ∈ l, x % 2 = 1) (hge3 : ∀ x ∈ l, 3 ≤ x) :
    ∀ x ∈ subOddStair l, x % 2 = 0 := by
  induction l with
  | nil => simp [subOddStair]
  | cons a xs ih =>
    intro y hy
    simp only [subOddStair, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have hge := head_ge_two_len_add_one hpw hodd hge3
      have ha1 := hodd a (by simp)
      omega
    · exact ih (List.pairwise_cons.mp hpw).2
        (fun z hz => hodd z (List.mem_cons_of_mem _ hz))
        (fun z hz => hge3 z (List.mem_cons_of_mem _ hz)) y hy

theorem subOddStair_mem_ge_two {l : List Nat}
    (hpw : l.Pairwise (· > ·)) (hodd : ∀ x ∈ l, x % 2 = 1) (hge3 : ∀ x ∈ l, 3 ≤ x) :
    ∀ x ∈ subOddStair l, 2 ≤ x := by
  induction l with
  | nil => simp [subOddStair]
  | cons a xs ih =>
    intro y hy
    simp only [subOddStair, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have hge := head_ge_two_len_add_one hpw hodd hge3
      omega
    · exact ih (List.pairwise_cons.mp hpw).2
        (fun z hz => hodd z (List.mem_cons_of_mem _ hz))
        (fun z hz => hge3 z (List.mem_cons_of_mem _ hz)) y hy

theorem subOddStair_mem_lt {l : List Nat} {c : Nat}
    (hle : ∀ x ∈ l, x ≤ c) (hpos : ∀ x ∈ l, 1 ≤ x) :
    ∀ x ∈ subOddStair l, x < c := by
  induction l with
  | nil => simp [subOddStair]
  | cons a xs ih =>
    intro y hy
    simp only [subOddStair, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have := hle a (by simp); have := hpos a (by simp); omega
    · exact ih (fun z hz => hle z (List.mem_cons_of_mem _ hz))
        (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) y hy

theorem subOddStair_le_head {x : Nat} {xs : List Nat}
    (hpw : (x :: xs).Pairwise (· > ·))
    (hodd : ∀ y ∈ x :: xs, y % 2 = 1)
    (hge3 : ∀ y ∈ x :: xs, 3 ≤ y) :
    ∀ y ∈ subOddStair xs, x - (2 * xs.length + 1) ≥ y := by
  induction xs generalizing x with
  | nil => simp [subOddStair]
  | cons a tl ih =>
    intro y hy
    simp only [subOddStair, List.mem_cons] at hy
    have hp := List.pairwise_cons.mp hpw
    have hxa : x > a := hp.1 a (by simp)
    have hx1 := hodd x (by simp)
    have ha1 := hodd a (by simp)
    have ha_ge := head_ge_two_len_add_one hp.2
      (fun z hz => hodd z (List.mem_cons_of_mem _ hz))
      (fun z hz => hge3 z (List.mem_cons_of_mem _ hz))
    rcases hy with rfl | hy
    · simp only [List.length_cons]; omega
    · have hay := ih hp.2
        (fun z hz => hodd z (List.mem_cons_of_mem _ hz))
        (fun z hz => hge3 z (List.mem_cons_of_mem _ hz)) y hy
      simp only [List.length_cons]; omega

theorem subOddStair_pairwise_ge {l : List Nat}
    (hpw : l.Pairwise (· > ·)) (hodd : ∀ y ∈ l, y % 2 = 1) (hge3 : ∀ y ∈ l, 3 ≤ y) :
    (subOddStair l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [subOddStair]
    apply List.pairwise_cons.mpr
    exact ⟨subOddStair_le_head hpw hodd hge3,
           ih (List.pairwise_cons.mp hpw).2
              (fun z hz => hodd z (List.mem_cons_of_mem _ hz))
              (fun z hz => hge3 z (List.mem_cons_of_mem _ hz))⟩

theorem nodup_of_pairwise_gt {l : List Nat} (hpw : l.Pairwise (· > ·)) : l.Nodup :=
  hpw.imp fun h => by omega

/-- Theorem 1.7 staircase injection `Q_{od}^{eu, (A)}(n) → Q_{eu}^{od, (A)}(n)`.
    Always produces at least one odd part! -/
def phi17 (l : List Nat) : List Nat :=
  let ev := l.filter (fun x => x % 2 == 0)
  let od := l.filter (fun x => x % 2 == 1)
  if ev.isEmpty then
    l
  else
    let r := min ev.length od.length
    let newOdd := addOddStair (ev.take r) ++ od.take (od.length - r)
    let newEv  := ev.drop r ++ subOddStair (od.drop (od.length - r))
    newOdd ++ newEv

/-- Left inverse of `phi17`. -/
def phi17Inv (l : List Nat) : List Nat :=
  let od := l.filter (fun x => x % 2 == 1)
  let ev := l.filter (fun x => x % 2 == 0)
  if ev.isEmpty then
    l
  else
    let r := min ev.length od.length
    let origEv := subOddStair (od.take r) ++ ev.take (ev.length - r)
    let origOd := od.drop r ++ addOddStair (ev.drop (ev.length - r))
    origEv ++ origOd

theorem pairwise_gt_take {l : List Nat} (hpw : l.Pairwise (· > ·)) (k : Nat) :
    (l.take k).Pairwise (· > ·) := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons]
      have hp := List.pairwise_cons.mp hpw
      apply List.pairwise_cons.mpr
      exact ⟨fun y hy => hp.1 y (List.mem_of_mem_take hy), ih hp.2 k'⟩

theorem pairwise_gt_drop {l : List Nat} (hpw : l.Pairwise (· > ·)) (k : Nat) :
    (l.drop k).Pairwise (· > ·) := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => exact hpw
    | succ k' => exact ih (List.pairwise_cons.mp hpw).2 k'

theorem pairwise_ge_take {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) (k : Nat) :
    (l.take k).Pairwise (· ≥ ·) := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons]
      have hp := List.pairwise_cons.mp hpw
      apply List.pairwise_cons.mpr
      exact ⟨fun y hy => hp.1 y (List.mem_of_mem_take hy), ih hp.2 k'⟩

theorem pairwise_ge_drop {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) (k : Nat) :
    (l.drop k).Pairwise (· ≥ ·) := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => exact hpw
    | succ k' => exact ih (List.pairwise_cons.mp hpw).2 k'

theorem phi17_mem_qEuOdA {n : Nat} {l : List Nat} (hl : IsQOdEuA n l) :
    IsQEuOdA n (phi17 l) ∧ (∃ o ∈ phi17 l, o % 2 = 1) := by
  rcases hl with ⟨⟨⟨hpw, hpos1, hsum⟩, hge2, hnd_od, hsep⟩, ⟨o0, ho0_mem, ho0_odd⟩⟩
  unfold phi17
  let ev := l.filter (fun x => x % 2 == 0)
  let od := l.filter (fun x => x % 2 == 1)
  have hdecomp : ev ++ od = l := filter_even_append_odd hpw hsep
  have hev_all : ∀ x ∈ ev, x % 2 = 0 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hod_all : ∀ x ∈ od, x % 2 = 1 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hod_ge3 : ∀ x ∈ od, 3 ≤ x := fun x hx => by
    have h2 := hge2 x (List.mem_filter.mp hx).1
    have h1 := hod_all x hx
    omega
  have hod_pos : 0 < od.length := by
    have : o0 ∈ od := List.mem_filter.mpr ⟨ho0_mem, by simpa using ho0_odd⟩
    exact List.length_pos_of_mem this
  change IsQEuOdA n (if ev.isEmpty then l else _) ∧ (∃ o ∈ (if ev.isEmpty then l else _), o % 2 = 1)
  by_cases hev_empty : ev.isEmpty = true
  · simp only [hev_empty, ↓reduceIte]
    have hev_nil : ev = [] := List.isEmpty_iff.mp hev_empty
    have hno_ev : ∀ e ∈ l, e % 2 = 0 → False := by
      intro e he he0
      have : e ∈ ev := List.mem_filter.mpr ⟨he, by simpa using he0⟩
      rw [hev_nil] at this; simp at this
    refine ⟨⟨⟨hpw, hpos1, hsum⟩, hge2, hnd_od, ?_⟩, ⟨o0, ho0_mem, ho0_odd⟩⟩
    intro o _ e he _ he0
    exact (hno_ev e he he0).elim
  · simp only [hev_empty, Bool.false_eq_true, ↓reduceIte]
    have hev_pos : 0 < ev.length := by
      cases hev_eq : ev with
      | nil => simp [hev_eq] at hev_empty
      | cons _ _ => simp
    let r := min ev.length od.length
    have hr_pos : 0 < r := by omega
    have hpw_ev : ev.Pairwise (· ≥ ·) := hpw.filter _
    have hpw_od : od.Pairwise (· ≥ ·) := hpw.filter _
    have hpw_od_gt : od.Pairwise (· > ·) := pairwise_gt_of_ge_nodup hpw_od hnd_od
    let e1 := ev.take r
    let e2 := ev.drop r
    let o1 := od.take (od.length - r)
    let o2 := od.drop (od.length - r)
    have he1_len : e1.length = r := by simp [e1, r]
    have ho2_len : o2.length = r := by simp [o2]; omega
    have he_sep : ∀ x ∈ ev, ∀ y ∈ od, x > y := by
      intro x hx y hy
      exact hsep x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
        (hev_all x hx) (hod_all y hy)
    have he1_all : ∀ x ∈ e1, x % 2 = 0 := fun x hx => hev_all x (List.mem_of_mem_take hx)
    have he2_all : ∀ x ∈ e2, x % 2 = 0 := fun x hx => hev_all x (List.mem_of_mem_drop hx)
    have ho1_all : ∀ x ∈ o1, x % 2 = 1 := fun x hx => hod_all x (List.mem_of_mem_take hx)
    have ho2_all : ∀ x ∈ o2, x % 2 = 1 := fun x hx => hod_all x (List.mem_of_mem_drop hx)
    have ho2_ge3 : ∀ x ∈ o2, 3 ≤ x := fun x hx => hod_ge3 x (List.mem_of_mem_drop hx)
    have ho2_gt : o2.Pairwise (· > ·) := pairwise_gt_drop hpw_od_gt _
    have hnewOdd_all : ∀ x ∈ addOddStair e1 ++ o1, x % 2 = 1 := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact addOddStair_mem_odd he1_all x hx
      · exact ho1_all x hx
    have hnewEv_all : ∀ x ∈ e2 ++ subOddStair o2, x % 2 = 0 := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact he2_all x hx
      · exact subOddStair_mem_even ho2_gt ho2_all ho2_ge3 x hx
    have hnewOdd_gt : (addOddStair e1 ++ o1).Pairwise (· > ·) := by
      rw [List.pairwise_append]
      refine ⟨addOddStair_pairwise_gt (pairwise_ge_take hpw_ev r),
              pairwise_gt_take hpw_od_gt _, ?_⟩
      intro x hx y hy
      have hy_od : y ∈ od := List.mem_of_mem_take hy
      have he1_ge : ∀ z ∈ e1, y ≤ z := fun z hz => by
        have := he_sep z (List.mem_of_mem_take hz) y hy_od; omega
      exact addOddStair_mem_gt he1_ge x hx
    have hnewEv_ge : (e2 ++ subOddStair o2).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨pairwise_ge_drop hpw_ev r,
              subOddStair_pairwise_ge ho2_gt ho2_all ho2_ge3, ?_⟩
      intro x hx y hy
      have hx_ev : x ∈ ev := List.mem_of_mem_drop hx
      have ho2_le : ∀ z ∈ o2, z ≤ x := fun z hz => by
        have := he_sep x hx_ev z (List.mem_of_mem_drop hz); omega
      have := subOddStair_mem_lt ho2_le (fun z hz => by have := ho2_ge3 z hz; omega) y hy
      omega
    have hsep_new : ∀ x ∈ addOddStair e1 ++ o1, ∀ y ∈ e2 ++ subOddStair o2, x > y := by
      intro x hx y hy
      rw [List.mem_append] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · -- x ∈ addOddStair e1, y ∈ e2: every element of e1 ≥ every element of e2
        have he1_ge_y : ∀ z ∈ e1, y ≤ z := by
          intro z hz
          have hpw_app : (e1 ++ e2).Pairwise (· ≥ ·) := by
            rw [List.take_append_drop]; exact hpw_ev
          exact (List.pairwise_append.mp hpw_app).2.2 z hz y hy
        exact addOddStair_mem_gt he1_ge_y x hx
      · -- x ∈ addOddStair e1, y ∈ subOddStair o2
        have : ∃ z ∈ o2, y < z := by
          cases ho2_eq : o2 with
          | nil => simp [ho2_eq, subOddStair] at hy
          | cons a tl =>
            have hle : ∀ u ∈ a :: tl, u ≤ a := by
              intro u hu
              simp only [List.mem_cons] at hu
              rcases hu with rfl | hu
              · omega
              · have := (List.pairwise_cons.mp (ho2_eq ▸ ho2_gt)).1 u hu; omega
            exact ⟨a, by simp, subOddStair_mem_lt hle (fun z hz => by have := ho2_ge3 z (ho2_eq ▸ hz); omega) y (ho2_eq ▸ hy)⟩
        rcases this with ⟨z, hz, hyz⟩
        have he1_ge_z : ∀ u ∈ e1, z ≤ u := fun u hu => by
          have := he_sep u (List.mem_of_mem_take hu) z (List.mem_of_mem_drop hz); omega
        have hxz := addOddStair_mem_gt he1_ge_z x hx
        omega
      · -- x ∈ o1, y ∈ e2: impossible! Because r = min(ev.len, od.len), at least one of e2, o1 is empty!
        have : e2 = [] ∨ o1 = [] := by
          by_cases hle : ev.length ≤ od.length
          · left; exact List.drop_eq_nil_of_le (by omega)
          · right; have : od.length - r = 0 := by omega
            simp [o1, this]
        rcases this with h | h <;> simp [h] at hx hy
      · -- x ∈ o1, y ∈ subOddStair o2: every element of o2 < x
        have ho2_le_x : ∀ z ∈ o2, z ≤ x := by
          intro z hz
          have hpw_app : (o1 ++ o2).Pairwise (· > ·) := by
            rw [List.take_append_drop]; exact hpw_od_gt
          have := (List.pairwise_append.mp hpw_app).2.2 x hx z hz
          omega
        exact subOddStair_mem_lt ho2_le_x (fun z hz => by have := ho2_ge3 z hz; omega) y hy
    have hnew_pw : ((addOddStair e1 ++ o1) ++ (e2 ++ subOddStair o2)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      exact ⟨hnewOdd_gt.imp fun h => by omega, hnewEv_ge,
             fun x hx y hy => by have := hsep_new x hx y hy; omega⟩
    have hnew_ge2 : ∀ x ∈ (addOddStair e1 ++ o1) ++ (e2 ++ subOddStair o2), 2 ≤ x := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_append] at hx
        rcases hx with hx | hx
        · have he1_ge2 : ∀ z ∈ e1, 2 ≤ z := fun z hz =>
            hge2 z (List.mem_filter.mp (List.mem_of_mem_take hz)).1
          have := addOddStair_mem_gt he1_ge2 x hx; omega
        · exact hge2 x (List.mem_filter.mp (List.mem_of_mem_take hx)).1
      · rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hge2 x (List.mem_filter.mp (List.mem_of_mem_drop hx)).1
        · exact subOddStair_mem_ge_two ho2_gt ho2_all ho2_ge3 x hx
    have hnew_sum : ((addOddStair e1 ++ o1) ++ (e2 ++ subOddStair o2)).sum = n := by
      rw [List.sum_append, List.sum_append, List.sum_append]
      rw [addOddStair_sum e1]
      have hsub := subOddStair_sum ho2_gt ho2_all ho2_ge3
      have he_sum : e1.sum + e2.sum = ev.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have ho_sum : o1.sum + o2.sum = od.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have htot : ev.sum + od.sum = n := by
        rw [← List.sum_append, hdecomp, hsum]
      rw [he1_len]
      rw [ho2_len] at hsub
      omega
    have hfilt_odd : ((addOddStair e1 ++ o1) ++ (e2 ++ subOddStair o2)).filter (fun x => x % 2 == 1) =
        addOddStair e1 ++ o1 := by
      rw [List.filter_append]
      have h1 : (addOddStair e1 ++ o1).filter (fun x => x % 2 == 1) = addOddStair e1 ++ o1 := by
        rw [List.filter_eq_self]; intro x hx; simpa using hnewOdd_all x hx
      have h2 : (e2 ++ subOddStair o2).filter (fun x => x % 2 == 1) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; have := hnewEv_all x hx; simp; omega
      rw [h1, h2, List.append_nil]
    have hhas_odd : ∃ o ∈ (addOddStair e1 ++ o1) ++ (e2 ++ subOddStair o2), o % 2 = 1 := by
      have hlen : 0 < (addOddStair e1).length := by rw [addOddStair_length, he1_len]; exact hr_pos
      cases ha_eq : addOddStair e1 with
      | nil => simp [ha_eq] at hlen
      | cons a tl =>
        refine ⟨a, by simp, ?_⟩
        exact addOddStair_mem_odd he1_all a (by rw [ha_eq]; simp)
    refine ⟨⟨⟨hnew_pw, fun x hx => by have := hnew_ge2 x hx; omega, hnew_sum⟩, hnew_ge2, ?_, ?_⟩, hhas_odd⟩
    · rw [hfilt_odd]; exact nodup_of_pairwise_gt hnewOdd_gt
    · intro o ho e he ho1 he0
      rw [List.mem_append] at ho he
      rcases ho with ho | ho
      · rcases he with he | he
        · have := hnewOdd_all e he; omega
        · exact hsep_new o ho e he
      · have := hnewEv_all o ho; omega

theorem phi17Inv_phi17 {n : Nat} {l : List Nat} (hl : IsQOdEuA n l) :
    phi17Inv (phi17 l) = l := by
  rcases hl with ⟨⟨⟨hpw, _hpos1, _hsum⟩, hge2, hnd_od, hsep⟩, ⟨o0, ho0_mem, ho0_odd⟩⟩
  let ev := l.filter (fun x => x % 2 == 0)
  let od := l.filter (fun x => x % 2 == 1)
  have hdecomp : ev ++ od = l := filter_even_append_odd hpw hsep
  have hev_all : ∀ x ∈ ev, x % 2 = 0 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hod_all : ∀ x ∈ od, x % 2 = 1 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hod_ge3 : ∀ x ∈ od, 3 ≤ x := fun x hx => by
    have h2 := hge2 x (List.mem_filter.mp hx).1
    have h1 := hod_all x hx
    omega
  have hod_pos : 0 < od.length := List.length_pos_of_mem (List.mem_filter.mpr ⟨ho0_mem, by simpa using ho0_odd⟩)
  unfold phi17 phi17Inv
  change (let l' := if ev.isEmpty then l
          else
            let r := min ev.length od.length
            let newOdd := addOddStair (ev.take r) ++ od.take (od.length - r)
            let newEv := ev.drop r ++ subOddStair (od.drop (od.length - r))
            newOdd ++ newEv
          let od' := l'.filter (fun x => x % 2 == 1)
          let ev' := l'.filter (fun x => x % 2 == 0)
          if ev'.isEmpty then l'
          else
            let r := min ev'.length od'.length
            let origEv := subOddStair (od'.take r) ++ ev'.take (ev'.length - r)
            let origOd := od'.drop r ++ addOddStair (ev'.drop (ev'.length - r))
            origEv ++ origOd) = l
  by_cases hev_empty : ev.isEmpty = true
  · dsimp only
    simp only [hev_empty, ↓reduceIte]
    have : (l.filter (fun x => x % 2 == 0)).isEmpty = true := hev_empty
    simp only [this, ↓reduceIte]
  · dsimp only
    simp only [hev_empty, Bool.false_eq_true, ↓reduceIte]
    have hev_pos : 0 < ev.length := by
      cases hev_eq : ev with
      | nil => simp [hev_eq] at hev_empty
      | cons _ _ => simp
    let r := min ev.length od.length
    have hr_pos : 0 < r := by omega
    have hpw_od : od.Pairwise (· ≥ ·) := hpw.filter _
    have hpw_od_gt : od.Pairwise (· > ·) := pairwise_gt_of_ge_nodup hpw_od hnd_od
    let e1 := ev.take r
    let e2 := ev.drop r
    let o1 := od.take (od.length - r)
    let o2 := od.drop (od.length - r)
    have he1_len : e1.length = r := by simp [e1, r]
    have ho2_len : o2.length = r := by simp [o2]; omega
    have he1_all : ∀ x ∈ e1, x % 2 = 0 := fun x hx => hev_all x (List.mem_of_mem_take hx)
    have he2_all : ∀ x ∈ e2, x % 2 = 0 := fun x hx => hev_all x (List.mem_of_mem_drop hx)
    have ho1_all : ∀ x ∈ o1, x % 2 = 1 := fun x hx => hod_all x (List.mem_of_mem_take hx)
    have ho2_all : ∀ x ∈ o2, x % 2 = 1 := fun x hx => hod_all x (List.mem_of_mem_drop hx)
    have ho2_ge3 : ∀ x ∈ o2, 3 ≤ x := fun x hx => hod_ge3 x (List.mem_of_mem_drop hx)
    have ho2_gt : o2.Pairwise (· > ·) := pairwise_gt_drop hpw_od_gt _
    let newOdd := addOddStair e1 ++ o1
    let newEv  := e2 ++ subOddStair o2
    have hnewOdd_all : ∀ x ∈ newOdd, x % 2 = 1 := by
      intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact addOddStair_mem_odd he1_all x hx
      · exact ho1_all x hx
    have hnewEv_all : ∀ x ∈ newEv, x % 2 = 0 := by
      intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact he2_all x hx
      · exact subOddStair_mem_even ho2_gt ho2_all ho2_ge3 x hx
    have hfilt_odd : (newOdd ++ newEv).filter (fun x => x % 2 == 1) = newOdd := by
      rw [List.filter_append]
      have h1 : newOdd.filter (fun x => x % 2 == 1) = newOdd := by
        rw [List.filter_eq_self]; intro x hx; simpa using hnewOdd_all x hx
      have h2 : newEv.filter (fun x => x % 2 == 1) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; have := hnewEv_all x hx; simp; omega
      rw [h1, h2, List.append_nil]
    have hfilt_ev : (newOdd ++ newEv).filter (fun x => x % 2 == 0) = newEv := by
      rw [List.filter_append]
      have h1 : newOdd.filter (fun x => x % 2 == 0) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; have := hnewOdd_all x hx; simp; omega
      have h2 : newEv.filter (fun x => x % 2 == 0) = newEv := by
        rw [List.filter_eq_self]; intro x hx; simpa using hnewEv_all x hx
      rw [h1, h2, List.nil_append]
    have hnewOdd_len : newOdd.length = od.length := by
      simp [newOdd, addOddStair_length, he1_len, o1]; omega
    have hnewEv_len : newEv.length = ev.length := by
      simp [newEv, subOddStair_length, ho2_len, e2]; omega
    have hnewEv_not_empty : newEv.isEmpty = false := by
      cases h : newEv with
      | nil => simp [h] at hnewEv_len; omega
      | cons _ _ => rfl
    change (if ((newOdd ++ newEv).filter (fun x => x % 2 == 0)).isEmpty then newOdd ++ newEv
            else _) = l
    rw [hfilt_ev, hnewEv_not_empty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hr_eq : min newEv.length newOdd.length = r := by rw [hnewEv_len, hnewOdd_len]
    have he2_len : e2.length = newEv.length - r := by
      rw [hnewEv_len]; simp [e2]
    have htake_odd : newOdd.take r = addOddStair e1 := by
      dsimp only [newOdd]
      rw [List.take_left' (by rw [addOddStair_length, he1_len])]
    have hdrop_odd : newOdd.drop r = o1 := by
      dsimp only [newOdd]
      rw [List.drop_left' (by rw [addOddStair_length, he1_len])]
    have htake_ev : newEv.take (newEv.length - r) = e2 := by
      dsimp only [newEv]
      rw [← he2_len, List.take_left' rfl]
    have hdrop_ev : newEv.drop (newEv.length - r) = subOddStair o2 := by
      dsimp only [newEv]
      rw [← he2_len, List.drop_left' rfl]
    rw [hfilt_odd, hr_eq, htake_odd, hdrop_odd, htake_ev, hdrop_ev]
    rw [subOddStair_addOddStair, addOddStair_subOddStair ho2_gt ho2_all ho2_ge3]
    rw [List.take_append_drop, List.take_append_drop, hdecomp]

theorem doubleParts_mem_qEuOdA {m : Nat} {μ : List Nat} (hμ : IsPartition m μ) :
    IsQEuOdA (2 * m) (doubleParts μ) := by
  rcases hμ with ⟨hpw, hpos, hsum⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [doubleParts, List.pairwise_map]; exact hpw.imp fun h => by omega
  · intro x hx; rw [doubleParts, List.mem_map] at hx
    rcases hx with ⟨u, hu, rfl⟩; have := hpos u hu; omega
  · rw [doubleParts, sum_map_mul_two, hsum]
  · intro x hx; rw [doubleParts, List.mem_map] at hx
    rcases hx with ⟨u, hu, rfl⟩; have := hpos u hu; omega
  · have hnil : (doubleParts μ).filter (fun x => x % 2 == 1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx; rw [doubleParts, List.mem_map] at hx
      rcases hx with ⟨u, _, rfl⟩; simp
    rw [hnil]; exact List.nodup_nil
  · intro o ho _ _ ho1 _
    rw [doubleParts, List.mem_map] at ho
    rcases ho with ⟨u, _, rfl⟩; omega

/-- Remark 10.4 lower bound: `q_{od}^{eu, (A)}(2m) + p(m) ≤ q_{eu}^{od, (A)}(2m)` for all `m`. -/
theorem q_od_eu_A_add_p_le_q_eu_od_A (m : Nat) :
    q_od_eu_A (2 * m) + p m ≤ q_eu_od_A (2 * m) := by
  unfold q_od_eu_A p q_eu_od_A
  let xs1 : List (List Nat ⊕ List Nat) := ((partitions (2 * m)).filter isQOdEuAB).map Sum.inl
  let xs2 : List (List Nat ⊕ List Nat) := (partitions m).map Sum.inr
  let xs : List (List Nat ⊕ List Nat) := xs1 ++ xs2
  let f : (List Nat ⊕ List Nat) → List Nat := fun s =>
    match s with
    | Sum.inl l => phi17 l
    | Sum.inr μ => doubleParts μ
  have hlen_xs : xs.length = ((partitions (2 * m)).filter isQOdEuAB).length + (partitions m).length := by
    simp [xs, xs1, xs2]
  rw [← hlen_xs]
  apply length_le_of_inj_on_nodup f
  · rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact ((nodup_partitions (2 * m)).filter _).imp fun hne heq => hne (Sum.inl.inj heq)
    · rw [List.Nodup, List.pairwise_map]
      exact (nodup_partitions m).imp fun hne heq => hne (Sum.inr.inj heq)
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨a, _, rfl⟩; rcases hy with ⟨b, _, rfl⟩
      cases hxy
  · exact (nodup_partitions (2 * m)).filter _
  · intro s hs
    rw [mem_filter_qEuOdA_iff]
    rw [List.mem_append] at hs
    rcases hs with hs | hs
    · rw [List.mem_map] at hs
      rcases hs with ⟨l, hl, rfl⟩
      exact (phi17_mem_qEuOdA ((mem_filter_qOdEuA_iff (2 * m) l).mp hl)).1
    · rw [List.mem_map] at hs
      rcases hs with ⟨μ, hμ, rfl⟩
      exact doubleParts_mem_qEuOdA ((mem_partitions_iff m μ).mp hμ)
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [List.mem_append] at hs₁ hs₂
    rcases hs₁ with hs₁ | hs₁ <;> rcases hs₂ with hs₂ | hs₂
    · rw [List.mem_map] at hs₁ hs₂
      rcases hs₁ with ⟨l₁, hl₁, rfl⟩; rcases hs₂ with ⟨l₂, hl₂, rfl⟩
      have h1 := phi17Inv_phi17 ((mem_filter_qOdEuA_iff (2 * m) l₁).mp hl₁)
      have h2 := phi17Inv_phi17 ((mem_filter_qOdEuA_iff (2 * m) l₂).mp hl₂)
      dsimp only [f] at heq
      rw [← h1, ← h2, heq]
    · rw [List.mem_map] at hs₁ hs₂
      rcases hs₁ with ⟨l₁, hl₁, rfl⟩; rcases hs₂ with ⟨μ₂, _, rfl⟩
      dsimp only [f] at heq
      rcases (phi17_mem_qEuOdA ((mem_filter_qOdEuA_iff (2 * m) l₁).mp hl₁)).2 with ⟨o, ho, ho1⟩
      rw [heq, doubleParts, List.mem_map] at ho
      rcases ho with ⟨u, _, rfl⟩
      omega
    · rw [List.mem_map] at hs₁ hs₂
      rcases hs₁ with ⟨μ₁, _, rfl⟩; rcases hs₂ with ⟨l₂, hl₂, rfl⟩
      dsimp only [f] at heq
      rcases (phi17_mem_qEuOdA ((mem_filter_qOdEuA_iff (2 * m) l₂).mp hl₂)).2 with ⟨o, ho, ho1⟩
      rw [← heq, doubleParts, List.mem_map] at ho
      rcases ho with ⟨u, _, rfl⟩
      omega
    · rw [List.mem_map] at hs₁ hs₂
      rcases hs₁ with ⟨μ₁, _, rfl⟩; rcases hs₂ with ⟨μ₂, _, rfl⟩
      dsimp only [f] at heq
      rw [doubleParts_injective heq]

/-! ### Part 2: Stripping bijection `(r, w) ↔ Q_{od}^{eu, (A)}(2m)` -/

/-- Reconstruct a partition in `Q_{od}^{eu, (A)}(2m)` from `(r, w)` where `w` has length `ell + 2r`. -/
def unstripQOdEuA (r : Nat) (w : List Nat) : List Nat :=
  let ell := w.length - 2 * r
  let a := (w.take ell).map (· + 2 * r)
  let b := addA (w.drop ell)
  a.map (2 * ·) ++ b.map (fun x => 2 * x + 1)

/-- Strip `l ∈ Q_{od}^{eu, (A)}(2m)` to `(r, w)`. -/
def stripQOdEuA (l : List Nat) : Nat × List Nat :=
  let ev := l.filter (fun x => x % 2 == 0)
  let od := l.filter (fun x => x % 2 == 1)
  let r := od.length / 2
  let a := ev.map (· / 2)
  let b := od.map (fun o => (o - 1) / 2)
  (r, a.map (· - 2 * r) ++ stripA b)

theorem stripQOdEuA_props {m : Nat} {l : List Nat} (hl : IsQOdEuA (2 * m) l) :
    let (r, w) := stripQOdEuA l
    1 ≤ r ∧ 2 * r ≤ w.length ∧
    w.Pairwise (· ≥ ·) ∧ (∀ x ∈ w, 1 ≤ x) ∧
    w.sum + 2 * r * (w.length - r) = m ∧
    unstripQOdEuA r w = l := by
  rcases hl with ⟨⟨⟨hpw, _hpos1, hsum⟩, hge2, hnd_od, hsep⟩, ⟨o0, ho0_mem, ho0_odd⟩⟩
  let ev := l.filter (fun x => x % 2 == 0)
  let od := l.filter (fun x => x % 2 == 1)
  let r := od.length / 2
  let ell := ev.length
  let a := ev.map (· / 2)
  let b := od.map (fun o => (o - 1) / 2)
  let w := a.map (· - 2 * r) ++ stripA b
  have hdecomp : ev ++ od = l := filter_even_append_odd hpw hsep
  have hev_all : ∀ x ∈ ev, x % 2 = 0 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hod_all : ∀ x ∈ od, x % 2 = 1 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hod_ge3 : ∀ x ∈ od, 3 ≤ x := fun x hx => by
    have h2 := hge2 x (List.mem_filter.mp hx).1
    have h1 := hod_all x hx; omega
  have hev_ge2 : ∀ x ∈ ev, 2 ≤ x := fun x hx => hge2 x (List.mem_filter.mp hx).1
  have hsum_split : ev.sum + od.sum = 2 * m := by
    rw [← List.sum_append, hdecomp, hsum]
  have hev_mod : ev.sum % 2 = 0 := sum_mod_two_of_all_even hev_all
  have hod_mod : od.sum % 2 = od.length % 2 := sum_mod_two_of_all_odd hod_all
  have hod_pos : 0 < od.length := List.length_pos_of_mem (List.mem_filter.mpr ⟨ho0_mem, by simpa using ho0_odd⟩)
  have hod_len_eq : od.length = 2 * r := by omega
  have hr1 : 1 ≤ r := by omega
  have ha_len : a.length = ell := by simp [a, ell]
  have hb_len : b.length = 2 * r := by simp [b, hod_len_eq]
  have hpw_ev : ev.Pairwise (· ≥ ·) := hpw.filter _
  have hpw_od : od.Pairwise (· ≥ ·) := hpw.filter _
  have hpw_od_gt : od.Pairwise (· > ·) := pairwise_gt_of_ge_nodup hpw_od hnd_od
  have ha_ge : a.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]; exact hpw_ev.imp fun h => by omega
  have hb_gt : b.Pairwise (· > ·) := by
    rw [List.pairwise_map]
    exact hpw_od_gt.imp_of_mem fun {x y} hx hy hgt => by
      have := hod_all x hx; have := hod_all y hy; omega
  have hb_pos : ∀ x ∈ b, 1 ≤ x := by
    intro x hx; rw [List.mem_map] at hx
    rcases hx with ⟨o, ho, rfl⟩; have := hod_ge3 o ho; omega
  have hab_sep : ∀ ai ∈ a, ∀ bj ∈ b, ai > bj := by
    intro ai hai bj hbj
    rw [List.mem_map] at hai hbj
    rcases hai with ⟨e, he, rfl⟩; rcases hbj with ⟨o, ho, rfl⟩
    have he0 := hev_all e he
    have ho1 := hod_all o ho
    have hgt := hsep e (List.mem_filter.mp he).1 o (List.mem_filter.mp ho).1 he0 ho1
    omega
  have hb_head_ge : ∃ b1 btl, b = b1 :: btl ∧ 2 * r ≤ b1 := by
    cases hb_eq : b with
    | nil => simp [hb_eq] at hb_len; omega
    | cons b1 btl =>
      have hlen : btl.length + 1 = 2 * r := by rw [← hb_len, hb_eq]; simp
      have hge := head_ge_length_of_pairwise_gt (hb_eq ▸ hb_gt) (fun z hz => hb_pos z (hb_eq ▸ hz))
      exact ⟨b1, btl, rfl, by omega⟩
  have ha_ge_2r1 : ∀ ai ∈ a, 2 * r + 1 ≤ ai := by
    intro ai hai
    rcases hb_head_ge with ⟨b1, btl, hbeq, hb1_ge⟩
    have hgt := hab_sep ai hai b1 (by rw [hbeq]; simp)
    omega
  have hw_len : w.length = ell + 2 * r := by
    simp [w, ha_len, stripA_length, hb_len]
  have hw_pw : w.Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, stripA_pairwise_ge hb_gt, ?_⟩
    · rw [List.pairwise_map]; exact ha_ge.imp fun h => by omega
    · intro x hx y hy
      rw [List.mem_map] at hx
      rcases hx with ⟨ai, hai, rfl⟩
      rcases hb_head_ge with ⟨b1, btl, hbeq, _⟩
      have htl_len : btl.length = 2 * r - 1 := by
        have : btl.length + 1 = 2 * r := by rw [← hb_len, hbeq]; simp
        omega
      have hai_b1 : ai > b1 := hab_sep ai hai b1 (by rw [hbeq]; simp)
      rw [hbeq, stripA, List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · have := stripA_le_head (hbeq ▸ hb_gt) y hy; omega
  have hw_ge1 : ∀ x ∈ w, 1 ≤ x := by
    intro x hx; rw [List.mem_append] at hx
    rcases hx with hx | hx
    · rw [List.mem_map] at hx
      rcases hx with ⟨ai, hai, rfl⟩
      have := ha_ge_2r1 ai hai; omega
    · exact stripA_mem_ge_one hb_gt hb_pos x hx
  have hev_sum : ev.sum = 2 * a.sum := by
    have hback : a.map (2 * ·) = ev := by
      dsimp only [a]; rw [List.map_map]; apply map_eq_self
      intro e he; have := hev_all e he; simp only [Function.comp_apply]; omega
    rw [← hback, sum_map_mul_two]
  have hod_sum : od.sum = 2 * b.sum + 2 * r := by
    have hback : b.map (fun x => 2 * x + 1) = od := by
      dsimp only [b]; rw [List.map_map]; apply map_eq_self
      intro o ho; have := hod_all o ho; have := hod_ge3 o ho; simp only [Function.comp_apply]; omega
    rw [← hback, sum_map_two_mul_add_one, hb_len]
  have ha_shift_sum : (a.map (· - 2 * r)).sum + ell * (2 * r) = a.sum := by
    have := sum_map_sub_const (2 * r) a (fun ai hai => by have := ha_ge_2r1 ai hai; omega)
    simpa [ha_len] using this
  have hb_strip_sum : (stripA b).sum + (2 * r) * (2 * r - 1) / 2 = b.sum := by
    simpa [hb_len] using stripA_sum hb_gt hb_pos
  have htri_2r : (2 * r) * (2 * r - 1) / 2 = r * (2 * r - 1) := by
    have : (2 * r) * (2 * r - 1) = 2 * (r * (2 * r - 1)) := by
      rw [Nat.mul_assoc]
    rw [this]; omega
  have hw_sum : w.sum + 2 * r * (w.length - r) = m := by
    have hwa : w.sum = (a.map (· - 2 * r)).sum + (stripA b).sum := List.sum_append
    have hmul1 : 2 * r * (w.length - r) = ell * (2 * r) + 2 * r * r := by
      rw [hw_len]
      have hsub : ell + 2 * r - r = ell + r := by omega
      rw [hsub, Nat.mul_add, Nat.mul_comm (2 * r) ell]
    have hmul2 : r * (2 * r - 1) + r = 2 * r * r := by
      have h2r : 2 * r = (2 * r - 1) + 1 := by omega
      calc r * (2 * r - 1) + r = r * ((2 * r - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = r * (2 * r) := by rw [← h2r]
        _ = 2 * r * r := by rw [Nat.mul_comm r (2 * r), Nat.mul_assoc, Nat.mul_comm r r]
    omega
  have hunstrip : unstripQOdEuA r w = l := by
    unfold unstripQOdEuA
    dsimp only
    have hell_eq : w.length - 2 * r = ell := by rw [hw_len]; omega
    rw [hell_eq]
    have htake : w.take ell = a.map (· - 2 * r) := by
      dsimp only [w]; rw [List.take_left' (by simp [ha_len])]
    have hdrop : w.drop ell = stripA b := by
      dsimp only [w]; rw [List.drop_left' (by simp [ha_len])]
    rw [htake, hdrop, addA_stripA hb_gt hb_pos]
    have ha_back : (a.map (· - 2 * r)).map (· + 2 * r) = a := by
      rw [List.map_map]; apply map_eq_self
      intro ai hai; have := ha_ge_2r1 ai hai; simp only [Function.comp_apply]; omega
    have hev_back : a.map (2 * ·) = ev := by
      dsimp only [a]; rw [List.map_map]; apply map_eq_self
      intro e he; have := hev_all e he; simp only [Function.comp_apply]; omega
    have hod_back : b.map (fun x => 2 * x + 1) = od := by
      dsimp only [b]; rw [List.map_map]; apply map_eq_self
      intro o ho; have := hod_all o ho; have := hod_ge3 o ho; simp only [Function.comp_apply]; omega
    rw [ha_back, hev_back, hod_back, hdecomp]
  have h2r_le : 2 * r ≤ w.length := by rw [hw_len]; omega
  exact ⟨hr1, h2r_le, hw_pw, hw_ge1, hw_sum, hunstrip⟩

/-! ### Part 3: Explicit 4-to-1 injection `psi4 : Q_{od}^{eu, (A)}(2m) × {0,1,2,3} → P(m) \ {[m]}` for `m ≥ 22` -/

/-- Turn a weakly decreasing positive list `u` of length `M` with `u.sum + M ≤ m` into a partition of `m`
    having `M` parts ≥ 2 (namely `u.map (· + 1)`) followed by `m - M - u.sum` ones. -/
def toPartM (m : Nat) (u : List Nat) : List Nat :=
  u.map (· + 1) ++ List.replicate (m - u.length - u.sum) 1

def psi4 (m : Nat) (p : List Nat × Nat) : List Nat :=
  let (l, c) := p
  let (r, w) := stripQOdEuA l
  let Lw := w.length
  let ell := Lw - 2 * r
  if 5 ≤ Lw then
    let D1 := (2 * r - 1) * ell + 2 * r * (r - 1)
    let k := 4 * (r - 1) + c
    addHead (D1 - k) (w.map (· + 1)) ++ List.replicate k 1
  else
    match r, w with
    | 1, [w1, w2] =>
      let d := w1 - w2
      if c ≤ d then
        toPartM m [w2 + c, w2]
      else
        let t :=
          if m % 2 == 0 then
            if c == 1 then 0 else if c == 2 then 1 else if d == 0 then 2 else 3
          else
            if c == 2 then 0 else 1
        if t == 0 then List.replicate m 1 else toPartM m [m - 1 - t]
    | 1, [w1, w2, w3] =>
      let d := w1 - w2
      if c ≤ d + 1 then
        toPartM m [w2 + c, w2, w3]
      else
        let cp := if c == 2 then 4 else if d == 0 then 5 else 6
        toPartM m [w3 + cp, w3]
    | 1, [w1, w2, w3, w4] =>
      let d := w1 - w2
      if c ≤ d + 2 then
        toPartM m [w2 + c, w2, w3, w4]
      else
        toPartM m [w3 + 4, w3, w4]
    | 2, [w1, w2, w3, w4] =>
      let d := w1 - w2
      if c ≤ d then
        toPartM m [w2 + c + 4, w2, w3, w4]
      else
        let cp :=
          if c == 1 then 5
          else if c == 2 then (if d == 0 then 6 else 7)
          else if d == 0 then 8 else if d == 1 then 9 else 10
        toPartM m [w3 + cp, w3, w4]
    | _, _ => []

def psi4Inv (m : Nat) (μ : List Nat) : List Nat × Nat :=
  let k := μ.count 1
  let M := μ.length - k
  let u := (μ.take M).map (· - 1)
  if 5 ≤ M then
    let r := k / 4 + 1
    let c := k % 4
    let ell := M - 2 * r
    let D1 := (2 * r - 1) * ell + 2 * r * (r - 1)
    let w := subHead (D1 - k) u
    (unstripQOdEuA r w, c)
  else
    match u with
    | [] =>
      if m % 2 == 0 then
        let w2 := (m - 2) / 2
        (unstripQOdEuA 1 [w2, w2], 1)
      else
        let w2 := (m - 3) / 2
        (unstripQOdEuA 1 [w2 + 1, w2], 2)
    | [u1] =>
      let t := m - 1 - u1
      let (c, d) :=
        if m % 2 == 0 then
          if t == 1 then (2, 0) else if t == 2 then (3, 0) else (3, 2)
        else
          (3, 1)
      let w2 := (m - 2 - d) / 2
      (unstripQOdEuA 1 [w2 + d, w2], c)
    | [u1, u2] =>
      let diff := u1 - u2
      if diff ≤ 3 then
        (unstripQOdEuA 1 [m - 2 - u2, u2], diff)
      else
        let (c, d) := if diff == 4 then (2, 0) else if diff == 5 then (3, 0) else (3, 1)
        let w2 := (m - 4 - d - u2) / 2
        (unstripQOdEuA 1 [w2 + d, w2, u2], c)
    | [u1, u2, u3] =>
      let diff := u1 - u2
      if diff ≤ 3 then
        (unstripQOdEuA 1 [m - 4 - u2 - u3, u2, u3], diff)
      else if diff == 4 then
        let w2 := (m - 6 - u2 - u3) / 2
        (unstripQOdEuA 1 [w2, w2, u2, u3], 3)
      else
        let (c, d) :=
          if diff == 5 then (1, 0)
          else if diff == 6 then (2, 0)
          else if diff == 7 then (2, 1)
          else if diff == 8 then (3, 0)
          else if diff == 9 then (3, 1)
          else (3, 2)
        let w2 := (m - 8 - d - u2 - u3) / 2
        (unstripQOdEuA 2 [w2 + d, w2, u2, u3], c)
    | [u1, u2, u3, u4] =>
      let diff := u1 - u2
      if diff ≤ 3 then
        (unstripQOdEuA 1 [m - 6 - u2 - u3 - u4, u2, u3, u4], diff)
      else
        (unstripQOdEuA 2 [m - 8 - u2 - u3 - u4, u2, u3, u4], diff - 4)
    | _ => ([], 0)

theorem toPartM_isPartition {m : Nat} {u : List Nat}
    (hpw : u.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ u, 1 ≤ x) (hsum : u.sum + u.length ≤ m) :
    IsPartition m (toPartM m u) := by
  unfold toPartM
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]; exact hpw.imp fun h => by omega
    · rw [List.pairwise_replicate]; exact Or.inr (Nat.le_refl 1)
    · intro x hx y hy
      rw [List.mem_map] at hx
      rcases hx with ⟨a, ha, rfl⟩
      have := hpos a ha
      have hy1 : y = 1 := (List.mem_replicate.mp hy).2
      omega
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · rw [List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩; have := hpos a ha; omega
    · have := (List.mem_replicate.mp hx).2; omega
  · rw [List.sum_append, sum_map_add_const 1 u, sum_replicate_one]
    omega

theorem toPartM_count_one {m : Nat} {u : List Nat} (hpos : ∀ x ∈ u, 1 ≤ x) :
    (toPartM m u).count 1 = m - u.length - u.sum := by
  unfold toPartM
  rw [List.count_append, List.count_replicate]
  have hc0 : (u.map (· + 1)).count 1 = 0 := by
    apply count_one_eq_zero_of_ge_two
    intro x hx; rw [List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩; have := hpos a ha; omega
  simp [hc0]

theorem toPartM_take_M {m : Nat} {u : List Nat} (hpos : ∀ x ∈ u, 1 ≤ x) :
    let μ := toPartM m u
    ((μ.take (μ.length - μ.count 1)).map (· - 1)) = u := by
  dsimp only
  rw [toPartM_count_one hpos]
  unfold toPartM
  have hlen : (u.map (· + 1) ++ List.replicate (m - u.length - u.sum) 1).length -
      (m - u.length - u.sum) = u.length := by
    simp
  rw [hlen, List.take_left' (by simp), map_sub_one_map_add_one]

theorem D1_ge_k_of_ge5 {r ell c : Nat} (hr : 1 ≤ r) (hLw : 5 ≤ ell + 2 * r) (hc : c ≤ 3) :
    4 * (r - 1) + c ≤ (2 * r - 1) * ell + 2 * r * (r - 1) := by
  rcases Nat.eq_or_lt_of_le hr with rfl | hr2
  · simp at hLw ⊢; omega
  · have hr2' : 2 ≤ r := hr2
    rcases Nat.eq_or_lt_of_le hr2' with rfl | hr3
    · simp at hLw ⊢; omega
    · have h3 : 3 ≤ r := hr3
      have hsq : 4 * (r - 1) + 3 ≤ 2 * r * (r - 1) := by
        have h1 : 2 * r * (r - 1) = (2 * r) * (r - 1) := rfl
        have h2 : 6 * (r - 1) ≤ (2 * r) * (r - 1) := Nat.mul_le_mul_right (r - 1) (by omega)
        omega
      omega

theorem delta_D1_identity (r ell : Nat) (hr : 1 ≤ r) :
    (ell + 2 * r) + ((2 * r - 1) * ell + 2 * r * (r - 1)) = 2 * r * (ell + r) := by
  have h1 : (2 * r - 1) * ell + ell = 2 * r * ell := by
    have : 2 * r = (2 * r - 1) + 1 := by omega
    calc (2 * r - 1) * ell + ell = ((2 * r - 1) + 1) * ell := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 * r * ell := by rw [← this]
  have h2 : 2 * r * (r - 1) + 2 * r = 2 * r * r := by
    have : r = (r - 1) + 1 := by omega
    calc 2 * r * (r - 1) + 2 * r = 2 * r * ((r - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 * r * r := by rw [← this]
  rw [Nat.mul_add]
  omega

theorem psi4_mem_partitions {m : Nat} (hm : 22 ≤ m) {l : List Nat} {c : Nat}
    (hl : IsQOdEuA (2 * m) l) (hc : c ≤ 3) :
    IsPartition m (psi4 m (l, c)) := by
  have hst := stripQOdEuA_props hl
  unfold psi4
  dsimp only
  rcases hpair : stripQOdEuA l with ⟨r, w⟩
  rw [hpair] at hst
  rcases hst with ⟨hr1, h2r_le, hw_pw, hw_ge1, hw_sum, _⟩
  dsimp only
  by_cases hLw5 : 5 ≤ w.length
  · simp only [hLw5, ↓reduceIte]
    have hD1_ge : 4 * (r - 1) + c ≤ (2 * r - 1) * (w.length - 2 * r) + 2 * r * (r - 1) :=
      D1_ge_k_of_ge5 hr1 (by omega) hc
    have hw1_pw : (w.map (· + 1)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]; exact hw_pw.imp fun h => by omega
    have hw1_ge2 : ∀ x ∈ w.map (· + 1), 2 ≤ x := by
      intro x hx; rw [List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩; have := hw_ge1 u hu; omega
    have hw1_ne : w.map (· + 1) ≠ [] := by
      intro h; have hlen : (w.map (· + 1)).length = 0 := by rw [h]; rfl
      rw [List.length_map] at hlen; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨addHead_pairwise_ge hw1_pw, ?_, ?_⟩
      · rw [List.pairwise_replicate]; exact Or.inr (Nat.le_refl 1)
      · intro x hx y hy
        have := addHead_mem_ge hw1_ge2 x hx
        have hy1 : y = 1 := (List.mem_replicate.mp hy).2
        omega
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · have := addHead_mem_ge hw1_ge2 x hx; omega
      · have := (List.mem_replicate.mp hx).2; omega
    · rw [List.sum_append, addHead_sum _ _ hw1_ne, sum_map_add_const 1 w, sum_replicate_one]
      have hid := delta_D1_identity r (w.length - 2 * r) hr1
      have hsub1 : (w.length - 2 * r) + 2 * r = w.length := by omega
      have hsub2 : (w.length - 2 * r) + r = w.length - r := by omega
      rw [hsub1, hsub2] at hid
      omega
  · simp only [hLw5, ↓reduceIte]
    have hLw_le4 : w.length ≤ 4 := by omega
    have hr_le2 : r ≤ 2 := by omega
    rcases Nat.eq_or_lt_of_le hr1 with rfl | hr2
    · -- r = 1, w.length ∈ {2, 3, 4}
      match hw_eq : w with
      | [w1, w2] =>
        have hsum' : w1 + w2 + 2 = m := by simp at hw_sum; omega
        have hw12 : w1 ≥ w2 := (List.pairwise_cons.mp hw_pw).1 w2 (by simp)
        have hw2_1 : 1 ≤ w2 := hw_ge1 w2 (by simp)
        by_cases hcd : c ≤ w1 - w2
        · simp only [hcd, ↓reduceIte]
          apply toPartM_isPartition
          · simp
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega
          · simp; omega
        · simp only [hcd, ↓reduceIte]
          by_cases hev : (m % 2 == 0) = true
          · simp only [hev, ↓reduceIte]
            by_cases hc1 : (c == 1) = true
            · simp only [hc1, ↓reduceIte, beq_self_eq_true]
              refine ⟨?_, ?_, sum_replicate_one m⟩
              · rw [List.pairwise_replicate]; exact Or.inr (Nat.le_refl 1)
              · intro x hx; have := (List.mem_replicate.mp hx).2; omega
            · simp only [hc1, ↓reduceIte, Bool.false_eq_true]
              by_cases hc2 : (c == 2) = true
              · simp only [hc2, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
                apply toPartM_isPartition
                · simp
                · intro x hx; simp at hx; omega
                · simp; omega
              · simp only [hc2, ↓reduceIte, Bool.false_eq_true]
                by_cases hd0 : (w1 - w2 == 0) = true
                · simp only [hd0, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
                  apply toPartM_isPartition
                  · simp
                  · intro x hx; simp at hx; omega
                  · simp; omega
                · simp only [hd0, ↓reduceIte, Bool.false_eq_true, Nat.reduceBEq]
                  apply toPartM_isPartition
                  · simp
                  · intro x hx; simp at hx; omega
                  · simp; omega
          · simp only [hev, ↓reduceIte, Bool.false_eq_true]
            by_cases hc2 : (c == 2) = true
            · simp only [hc2, ↓reduceIte, beq_self_eq_true]
              refine ⟨?_, ?_, sum_replicate_one m⟩
              · rw [List.pairwise_replicate]; exact Or.inr (Nat.le_refl 1)
              · intro x hx; have := (List.mem_replicate.mp hx).2; omega
            · simp only [hc2, ↓reduceIte, Bool.false_eq_true, Nat.reduceBEq]
              apply toPartM_isPartition
              · simp
              · intro x hx; simp at hx; omega
              · simp; omega
      | [w1, w2, w3] =>
        have hsum' : w1 + w2 + w3 + 4 = m := by simp at hw_sum; omega
        have hw12 : w1 ≥ w2 := (List.pairwise_cons.mp hw_pw).1 w2 (by simp)
        have hw23 : w2 ≥ w3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hw_pw).2).1 w3 (by simp)
        have hw3_1 : 1 ≤ w3 := hw_ge1 w3 (by simp)
        by_cases hcd : c ≤ w1 - w2 + 1
        · simp only [hcd, ↓reduceIte]
          apply toPartM_isPartition
          · simp; omega
          · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega
          · simp; omega
        · simp only [hcd, ↓reduceIte]
          apply toPartM_isPartition
          · simp
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega
          · simp
            split
            · omega
            · split <;> omega
      | [w1, w2, w3, w4] =>
        have hsum' : w1 + w2 + w3 + w4 + 6 = m := by simp at hw_sum; omega
        have hw12 : w1 ≥ w2 := (List.pairwise_cons.mp hw_pw).1 w2 (by simp)
        have hw23 : w2 ≥ w3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hw_pw).2).1 w3 (by simp)
        have hw34 : w3 ≥ w4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hw_pw).2).2).1 w4 (by simp)
        have hw4_1 : 1 ≤ w4 := hw_ge1 w4 (by simp)
        by_cases hcd : c ≤ w1 - w2 + 2
        · simp only [hcd, ↓reduceIte]
          apply toPartM_isPartition
          · simp; omega
          · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega
          · simp; omega
        · simp only [hcd, ↓reduceIte]
          apply toPartM_isPartition
          · simp; omega
          · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega
          · simp; omega
      | [] | [_] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp at h2r_le hLw_le4
    · -- r = 2, w.length = 4
      have hr_eq : r = 2 := by omega
      subst hr_eq
      match hw_eq : w with
      | [w1, w2, w3, w4] =>
        have hsum' : w1 + w2 + w3 + w4 + 8 = m := by simp at hw_sum; omega
        have hw12 : w1 ≥ w2 := (List.pairwise_cons.mp hw_pw).1 w2 (by simp)
        have hw23 : w2 ≥ w3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hw_pw).2).1 w3 (by simp)
        have hw34 : w3 ≥ w4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hw_pw).2).2).1 w4 (by simp)
        have hw4_1 : 1 ≤ w4 := hw_ge1 w4 (by simp)
        by_cases hcd : c ≤ w1 - w2
        · simp only [hcd, ↓reduceIte]
          apply toPartM_isPartition
          · simp; omega
          · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega
          · simp; omega
        · simp only [hcd, ↓reduceIte]
          apply toPartM_isPartition
          · simp; omega
          · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega
          · simp
            split
            · omega
            · split
              · split <;> omega
              · split
                · omega
                · split <;> omega
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp at h2r_le hLw_le4

theorem psi4_ne_singleton {m : Nat} (hm : 22 ≤ m) {l : List Nat} {c : Nat}
    (hl : IsQOdEuA (2 * m) l) (hc : c ≤ 3) :
    psi4 m (l, c) ≠ [m] := by
  have hst := stripQOdEuA_props hl
  unfold psi4
  dsimp only
  rcases hpair : stripQOdEuA l with ⟨r, w⟩
  rw [hpair] at hst
  rcases hst with ⟨hr1, h2r_le, hw_pw, hw_ge1, hw_sum, _⟩
  dsimp only
  by_cases hLw5 : 5 ≤ w.length
  · simp only [hLw5, ↓reduceIte]
    intro heq
    have hlen := congrArg List.length heq
    simp [addHead_length] at hlen
    omega
  · simp only [hLw5, ↓reduceIte]
    have hLw_le4 : w.length ≤ 4 := by omega
    have hr_le2 : r ≤ 2 := by omega
    rcases Nat.eq_or_lt_of_le hr1 with rfl | hr2
    · match hw_eq : w with
      | [w1, w2] =>
        by_cases hcd : c ≤ w1 - w2
        · simp only [hcd, ↓reduceIte, toPartM]
          intro heq
          have hlen := congrArg List.length heq
          simp at hlen
        · simp only [hcd, ↓reduceIte]
          intro heq
          have hlen := congrArg List.length heq
          by_cases hev : (m % 2 == 0) = true
          · simp only [hev, ↓reduceIte] at hlen
            by_cases hc1 : (c == 1) = true
            · simp only [hc1, ↓reduceIte, beq_self_eq_true, List.length_replicate, List.length_cons, List.length_nil] at hlen; omega
            · simp only [hc1, ↓reduceIte, Bool.false_eq_true] at hlen
              by_cases hc2 : (c == 2) = true
              · simp only [hc2, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true, toPartM, List.length_append, List.length_map, List.length_replicate, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hlen; omega
              · simp only [hc2, ↓reduceIte, Bool.false_eq_true] at hlen
                by_cases hd0 : (w1 - w2 == 0) = true
                · simp only [hd0, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true, toPartM, List.length_append, List.length_map, List.length_replicate, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hlen; omega
                · simp only [hd0, ↓reduceIte, Bool.false_eq_true, Nat.reduceBEq, toPartM, List.length_append, List.length_map, List.length_replicate, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hlen; omega
          · simp only [hev, ↓reduceIte, Bool.false_eq_true] at hlen
            by_cases hc2 : (c == 2) = true
            · simp only [hc2, ↓reduceIte, beq_self_eq_true, List.length_replicate, List.length_cons, List.length_nil] at hlen; omega
            · simp only [hc2, ↓reduceIte, Bool.false_eq_true, Nat.reduceBEq, toPartM, List.length_append, List.length_map, List.length_replicate, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hlen; omega
      | [w1, w2, w3] =>
        by_cases hcd : c ≤ w1 - w2 + 1 <;>
          (simp only [hcd, ↓reduceIte, toPartM]; intro heq; have hlen := congrArg List.length heq; simp at hlen)
      | [w1, w2, w3, w4] =>
        by_cases hcd : c ≤ w1 - w2 + 2 <;>
          (simp only [hcd, ↓reduceIte, toPartM]; intro heq; have hlen := congrArg List.length heq; simp at hlen)
      | [] | [_] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp at h2r_le hLw_le4
    · have hr_eq : r = 2 := by omega
      subst hr_eq
      match hw_eq : w with
      | [w1, w2, w3, w4] =>
        by_cases hcd : c ≤ w1 - w2 <;>
          (simp only [hcd, ↓reduceIte, toPartM]; intro heq; have hlen := congrArg List.length heq; simp at hlen)
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp at h2r_le hLw_le4

theorem psi4Inv_toPartM {m : Nat} {u : List Nat}
    (hpos : ∀ x ∈ u, 1 ≤ x) (_hM : u.length ≤ 4) :
    let μ := toPartM m u
    μ.length - μ.count 1 = u.length ∧
    (μ.take u.length).map (· - 1) = u := by
  dsimp only
  have h1 : (toPartM m u).length - (toPartM m u).count 1 = u.length := by
    rw [toPartM_count_one hpos]; unfold toPartM; simp
  refine ⟨h1, ?_⟩
  have h2 := toPartM_take_M (m := m) hpos
  dsimp only at h2
  rw [h1] at h2
  exact h2

theorem psi4Inv_psi4 {m : Nat} (hm : 22 ≤ m) {l : List Nat} {c : Nat}
    (hl : IsQOdEuA (2 * m) l) (hc : c ≤ 3) :
    psi4Inv m (psi4 m (l, c)) = (l, c) := by
  have hst := stripQOdEuA_props hl
  unfold psi4
  dsimp only
  rcases hpair : stripQOdEuA l with ⟨r, w⟩
  rw [hpair] at hst
  rcases hst with ⟨hr1, h2r_le, hw_pw, hw_ge1, hw_sum, hunstrip⟩
  dsimp only
  by_cases hLw5 : 5 ≤ w.length
  · simp only [hLw5, ↓reduceIte]
    unfold psi4Inv
    let ell := w.length - 2 * r
    let D1 := (2 * r - 1) * ell + 2 * r * (r - 1)
    let k := 4 * (r - 1) + c
    have hw1_ge2 : ∀ x ∈ addHead (D1 - k) (w.map (· + 1)), 2 ≤ x := by
      apply addHead_mem_ge
      intro x hx; rw [List.mem_map] at hx
      rcases hx with ⟨a, ha, rfl⟩; have := hw_ge1 a ha; omega
    have hc0 : (addHead (D1 - k) (w.map (· + 1))).count 1 = 0 :=
      count_one_eq_zero_of_ge_two hw1_ge2
    have hcount : (addHead (D1 - k) (w.map (· + 1)) ++ List.replicate k 1).count 1 = k := by
      rw [List.count_append, hc0, List.count_replicate]; simp
    have hM : (addHead (D1 - k) (w.map (· + 1)) ++ List.replicate k 1).length - k = w.length := by
      simp [addHead_length]
    dsimp only
    rw [hcount, hM]
    simp only [hLw5, ↓reduceIte]
    have hr_rec : k / 4 + 1 = r := by omega
    have hc_rec : k % 4 = c := by omega
    rw [hr_rec, hc_rec]
    have htake : (addHead (D1 - k) (w.map (· + 1)) ++ List.replicate k 1).take w.length =
        addHead (D1 - k) (w.map (· + 1)) := by
      rw [List.take_left' (by simp [addHead_length])]
    rw [htake]
    have hsub_map : subHead (D1 - k) ((addHead (D1 - k) (w.map (· + 1))).map (· - 1)) = w := by
      cases w with
      | nil => simp [addHead, subHead]
      | cons x xs =>
        simp only [List.map_cons, addHead, subHead, map_sub_one_map_add_one]
        congr 1; omega
    rw [hsub_map, hunstrip]
  · simp only [hLw5, ↓reduceIte]
    have hLw_le4 : w.length ≤ 4 := by omega
    have hr_le2 : r ≤ 2 := by omega
    rcases Nat.eq_or_lt_of_le hr1 with rfl | hr2
    · match hw_eq : w with
      | [w1, w2] =>
        have hsum' : w1 + w2 + 2 = m := by simp at hw_sum; omega
        have hw12 : w1 ≥ w2 := (List.pairwise_cons.mp hw_pw).1 w2 (by simp)
        have hw2_1 : 1 ≤ w2 := hw_ge1 w2 (by simp)
        by_cases hcd : c ≤ w1 - w2
        · simp only [hcd, ↓reduceIte]
          have hinv := psi4Inv_toPartM (m := m) (u := [w2 + c, w2])
            (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega) (by simp)
          unfold psi4Inv; dsimp only
          rw [hinv.1, hinv.2]
          simp only [show ¬(5 ≤ ([w2 + c, w2] : List Nat).length) by simp, ↓reduceIte]
          have hdiff : w2 + c - w2 = c := by omega
          have hle3 : c ≤ 3 := hc
          simp only [hdiff, hle3, ↓reduceIte]
          have hw1_rec : m - 2 - w2 = w1 := by omega
          rw [hw1_rec, hunstrip]
        · simp only [hcd, ↓reduceIte]
          by_cases hev : (m % 2 == 0) = true
          · have hm0 : m % 2 = 0 := beq_iff_eq.mp hev
            simp only [hev, ↓reduceIte]
            by_cases hc1 : (c == 1) = true
            · have hc1' : c = 1 := beq_iff_eq.mp hc1
              have hd0 : w1 = w2 := by omega
              simp only [hc1, ↓reduceIte, beq_self_eq_true]
              unfold psi4Inv; dsimp only
              have hcnt : (List.replicate m 1).count 1 = m := by simp
              rw [hcnt, List.length_replicate, Nat.sub_self]
              simp [hev]
              have hw2_rec : (m - 2) / 2 = w2 := by omega
              subst hd0; rw [hw2_rec, hunstrip, hc1']; exact ⟨rfl, rfl⟩
            · simp only [hc1, ↓reduceIte, Bool.false_eq_true]
              have hc1' : c ≠ 1 := by simpa using hc1
              by_cases hc2 : (c == 2) = true
              · have hc2' : c = 2 := beq_iff_eq.mp hc2
                have hd0 : w1 = w2 := by omega
                simp only [hc2, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
                have hinv := psi4Inv_toPartM (m := m) (u := [m - 1 - 1])
                  (fun x hx => by simp at hx; omega) (by simp)
                unfold psi4Inv; dsimp only
                rw [hinv.1, hinv.2]
                simp [hev]
                have ht : m - 1 - (m - 1 - 1) = 1 := by omega
                have hw2_rec : (m - 2) / 2 = w2 := by omega
                subst hd0; simp [ht, hw2_rec, hunstrip, hc2']
              · have hc2' : c ≠ 2 := by simpa using hc2
                have hc3' : c = 3 := by omega
                simp only [hc2, ↓reduceIte, Bool.false_eq_true]
                by_cases hd0 : (w1 - w2 == 0) = true
                · have hd0' : w1 = w2 := by have := beq_iff_eq.mp hd0; omega
                  simp only [hd0, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
                  have hinv := psi4Inv_toPartM (m := m) (u := [m - 1 - 2])
                    (fun x hx => by simp at hx; omega) (by simp)
                  unfold psi4Inv; dsimp only
                  rw [hinv.1, hinv.2]
                  simp [hev]
                  have ht : m - 1 - (m - 1 - 2) = 2 := by omega
                  have hw2_rec : (m - 2) / 2 = w2 := by omega
                  subst hd0'; simp [ht, hw2_rec, hunstrip, hc3']
                · have hd2' : w1 = w2 + 2 := by
                    have : w1 - w2 ≠ 0 := by simpa using hd0
                    omega
                  simp only [hd0, ↓reduceIte, Bool.false_eq_true, Nat.reduceBEq]
                  have hinv := psi4Inv_toPartM (m := m) (u := [m - 1 - 3])
                    (fun x hx => by simp at hx; omega) (by simp)
                  unfold psi4Inv; dsimp only
                  rw [hinv.1, hinv.2]
                  simp [hev]
                  have ht : m - 1 - (m - 1 - 3) = 3 := by omega
                  have hw2_rec : (m - 2 - 2) / 2 = w2 := by omega
                  simp [ht, hw2_rec, ← hd2', hunstrip, hc3']
          · have hm1 : m % 2 = 1 := by
              have : m % 2 ≠ 0 := by simpa using hev
              omega
            have hd1' : w1 = w2 + 1 := by omega
            simp only [hev, ↓reduceIte, Bool.false_eq_true]
            by_cases hc2 : (c == 2) = true
            · have hc2' : c = 2 := beq_iff_eq.mp hc2
              simp only [hc2, ↓reduceIte, beq_self_eq_true]
              unfold psi4Inv; dsimp only
              have hcnt : (List.replicate m 1).count 1 = m := by simp
              rw [hcnt, List.length_replicate, Nat.sub_self]
              simp [hev]
              have hw2_rec : (m - 3) / 2 = w2 := by omega
              rw [hw2_rec, ← hd1', hunstrip, hc2']; exact ⟨rfl, rfl⟩
            · have hc2' : c ≠ 2 := by simpa using hc2
              have hc3' : c = 3 := by omega
              simp only [hc2, ↓reduceIte, Bool.false_eq_true, Nat.reduceBEq]
              have hinv := psi4Inv_toPartM (m := m) (u := [m - 1 - 1])
                (fun x hx => by simp at hx; omega) (by simp)
              unfold psi4Inv; dsimp only
              rw [hinv.1, hinv.2]
              simp [hev]
              have hw2_rec : (m - 2 - 1) / 2 = w2 := by omega
              rw [hw2_rec, ← hd1', hunstrip, hc3']; exact ⟨rfl, rfl⟩
      | [w1, w2, w3] =>
        have hsum' : w1 + w2 + w3 + 4 = m := by simp at hw_sum; omega
        have hw12 : w1 ≥ w2 := (List.pairwise_cons.mp hw_pw).1 w2 (by simp)
        have hw23 : w2 ≥ w3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hw_pw).2).1 w3 (by simp)
        have hw3_1 : 1 ≤ w3 := hw_ge1 w3 (by simp)
        by_cases hcd : c ≤ w1 - w2 + 1
        · simp only [hcd, ↓reduceIte]
          have hinv := psi4Inv_toPartM (m := m) (u := [w2 + c, w2, w3])
            (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega) (by simp)
          unfold psi4Inv; dsimp only
          rw [hinv.1, hinv.2]
          simp only [show ¬(5 ≤ ([w2 + c, w2, w3] : List Nat).length) by simp, ↓reduceIte]
          have hdiff : w2 + c - w2 = c := by omega
          simp only [hdiff, hc, ↓reduceIte]
          have hw1_rec : m - 4 - w2 - w3 = w1 := by omega
          rw [hw1_rec, hunstrip]
        · simp only [hcd, ↓reduceIte]
          by_cases hc2 : (c == 2) = true
          · have hc2' : c = 2 := beq_iff_eq.mp hc2
            have hd0 : w1 = w2 := by omega
            simp only [hc2, ↓reduceIte]
            have hinv := psi4Inv_toPartM (m := m) (u := [w3 + 4, w3])
              (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega) (by simp)
            unfold psi4Inv; dsimp only
            rw [hinv.1, hinv.2]
            have hdiff : w3 + 4 - w3 = 4 := by omega
            simp [hdiff]
            have hw2_rec : (m - 4 - w3) / 2 = w2 := by omega
            subst hd0; rw [hw2_rec, hunstrip, hc2']; exact ⟨rfl, rfl⟩
          · have hc2' : c ≠ 2 := by simpa using hc2
            have hc3' : c = 3 := by omega
            simp only [hc2, ↓reduceIte, Bool.false_eq_true]
            by_cases hd0 : (w1 - w2 == 0) = true
            · have hd0' : w1 = w2 := by have := beq_iff_eq.mp hd0; omega
              simp only [hd0, ↓reduceIte]
              have hinv := psi4Inv_toPartM (m := m) (u := [w3 + 5, w3])
                (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega) (by simp)
              unfold psi4Inv; dsimp only
              rw [hinv.1, hinv.2]
              have hdiff : w3 + 5 - w3 = 5 := by omega
              simp [hdiff]
              have hw2_rec : (m - 4 - w3) / 2 = w2 := by omega
              subst hd0'; rw [hw2_rec, hunstrip, hc3']; exact ⟨rfl, rfl⟩
            · have hd1' : w1 = w2 + 1 := by
                have : w1 - w2 ≠ 0 := by simpa using hd0
                omega
              simp only [hd0, ↓reduceIte, Bool.false_eq_true]
              have hinv := psi4Inv_toPartM (m := m) (u := [w3 + 6, w3])
                (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega) (by simp)
              unfold psi4Inv; dsimp only
              rw [hinv.1, hinv.2]
              have hdiff : w3 + 6 - w3 = 6 := by omega
              simp [hdiff]
              have hw2_rec : (m - 4 - 1 - w3) / 2 = w2 := by omega
              rw [hw2_rec, ← hd1', hunstrip, hc3']; exact ⟨rfl, rfl⟩
      | [w1, w2, w3, w4] =>
        have hsum' : w1 + w2 + w3 + w4 + 6 = m := by simp at hw_sum; omega
        have hw12 : w1 ≥ w2 := (List.pairwise_cons.mp hw_pw).1 w2 (by simp)
        have hw23 : w2 ≥ w3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hw_pw).2).1 w3 (by simp)
        have hw34 : w3 ≥ w4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hw_pw).2).2).1 w4 (by simp)
        have hw4_1 : 1 ≤ w4 := hw_ge1 w4 (by simp)
        by_cases hcd : c ≤ w1 - w2 + 2
        · simp only [hcd, ↓reduceIte]
          have hinv := psi4Inv_toPartM (m := m) (u := [w2 + c, w2, w3, w4])
            (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega) (by simp)
          unfold psi4Inv; dsimp only
          rw [hinv.1, hinv.2]
          simp only [show ¬(5 ≤ ([w2 + c, w2, w3, w4] : List Nat).length) by simp, ↓reduceIte]
          have hdiff : w2 + c - w2 = c := by omega
          simp only [hdiff, hc, ↓reduceIte]
          have hw1_rec : m - 6 - w2 - w3 - w4 = w1 := by omega
          rw [hw1_rec, hunstrip]
        · have hc3' : c = 3 := by omega
          have hd0' : w1 = w2 := by omega
          simp only [hcd, ↓reduceIte]
          have hinv := psi4Inv_toPartM (m := m) (u := [w3 + 4, w3, w4])
            (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega) (by simp)
          unfold psi4Inv; dsimp only
          rw [hinv.1, hinv.2]
          have hdiff : w3 + 4 - w3 = 4 := by omega
          simp [hdiff]
          have hw2_rec : (m - 6 - w3 - w4) / 2 = w2 := by omega
          subst hd0'; rw [hw2_rec, hunstrip, hc3']; exact ⟨rfl, rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp at h2r_le hLw_le4
    · have hr_eq : r = 2 := by omega
      subst hr_eq
      match hw_eq : w with
      | [w1, w2, w3, w4] =>
        have hsum' : w1 + w2 + w3 + w4 + 8 = m := by simp at hw_sum; omega
        have hw12 : w1 ≥ w2 := (List.pairwise_cons.mp hw_pw).1 w2 (by simp)
        have hw23 : w2 ≥ w3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hw_pw).2).1 w3 (by simp)
        have hw34 : w3 ≥ w4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hw_pw).2).2).1 w4 (by simp)
        have hw4_1 : 1 ≤ w4 := hw_ge1 w4 (by simp)
        by_cases hcd : c ≤ w1 - w2
        · simp only [hcd, ↓reduceIte]
          have hinv := psi4Inv_toPartM (m := m) (u := [w2 + c + 4, w2, w3, w4])
            (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega) (by simp)
          unfold psi4Inv; dsimp only
          rw [hinv.1, hinv.2]
          simp only [show ¬(5 ≤ ([w2 + c + 4, w2, w3, w4] : List Nat).length) by simp, ↓reduceIte]
          have hdiff : w2 + c + 4 - w2 = c + 4 := by omega
          have hgt3 : ¬(c + 4 ≤ 3) := by omega
          simp only [hdiff, hgt3, ↓reduceIte]
          have hw1_rec : m - 8 - w2 - w3 - w4 = w1 := by omega
          have hc_rec : c + 4 - 4 = c := by omega
          rw [hw1_rec, hc_rec, hunstrip]
        · simp only [hcd, ↓reduceIte]
          by_cases hc1 : (c == 1) = true
          · have hc1' : c = 1 := beq_iff_eq.mp hc1
            have hd0' : w1 = w2 := by omega
            simp only [hc1, ↓reduceIte]
            have hinv := psi4Inv_toPartM (m := m) (u := [w3 + 5, w3, w4])
              (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega) (by simp)
            unfold psi4Inv; dsimp only
            rw [hinv.1, hinv.2]
            have hdiff : w3 + 5 - w3 = 5 := by omega
            simp [hdiff]
            have hw2_rec : (m - 8 - w3 - w4) / 2 = w2 := by omega
            subst hd0'; rw [hw2_rec, hunstrip, hc1']; exact ⟨rfl, rfl⟩
          · have hc1' : c ≠ 1 := by simpa using hc1
            simp only [hc1, ↓reduceIte, Bool.false_eq_true]
            by_cases hc2 : (c == 2) = true
            · have hc2' : c = 2 := beq_iff_eq.mp hc2
              simp only [hc2, ↓reduceIte]
              by_cases hd0 : (w1 - w2 == 0) = true
              · have hd0' : w1 = w2 := by have := beq_iff_eq.mp hd0; omega
                simp only [hd0, ↓reduceIte]
                have hinv := psi4Inv_toPartM (m := m) (u := [w3 + 6, w3, w4])
                  (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega) (by simp)
                unfold psi4Inv; dsimp only
                rw [hinv.1, hinv.2]
                have hdiff : w3 + 6 - w3 = 6 := by omega
                simp [hdiff]
                have hw2_rec : (m - 8 - w3 - w4) / 2 = w2 := by omega
                subst hd0'; rw [hw2_rec, hunstrip, hc2']; exact ⟨rfl, rfl⟩
              · have hd1' : w1 = w2 + 1 := by
                  have : w1 - w2 ≠ 0 := by simpa using hd0
                  omega
                simp only [hd0, ↓reduceIte, Bool.false_eq_true]
                have hinv := psi4Inv_toPartM (m := m) (u := [w3 + 7, w3, w4])
                  (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega) (by simp)
                unfold psi4Inv; dsimp only
                rw [hinv.1, hinv.2]
                have hdiff : w3 + 7 - w3 = 7 := by omega
                simp [hdiff]
                have hw2_rec : (m - 8 - 1 - w3 - w4) / 2 = w2 := by omega
                rw [hw2_rec, ← hd1', hunstrip, hc2']; exact ⟨rfl, rfl⟩
            · have hc2' : c ≠ 2 := by simpa using hc2
              have hc3' : c = 3 := by omega
              simp only [hc2, ↓reduceIte, Bool.false_eq_true]
              by_cases hd0 : (w1 - w2 == 0) = true
              · have hd0' : w1 = w2 := by have := beq_iff_eq.mp hd0; omega
                simp only [hd0, ↓reduceIte]
                have hinv := psi4Inv_toPartM (m := m) (u := [w3 + 8, w3, w4])
                  (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega) (by simp)
                unfold psi4Inv; dsimp only
                rw [hinv.1, hinv.2]
                have hdiff : w3 + 8 - w3 = 8 := by omega
                simp [hdiff]
                have hw2_rec : (m - 8 - w3 - w4) / 2 = w2 := by omega
                subst hd0'; rw [hw2_rec, hunstrip, hc3']; exact ⟨rfl, rfl⟩
              · simp only [hd0, ↓reduceIte, Bool.false_eq_true]
                by_cases hd1 : (w1 - w2 == 1) = true
                · have hd1' : w1 = w2 + 1 := by have := beq_iff_eq.mp hd1; omega
                  simp only [hd1, ↓reduceIte]
                  have hinv := psi4Inv_toPartM (m := m) (u := [w3 + 9, w3, w4])
                    (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega) (by simp)
                  unfold psi4Inv; dsimp only
                  rw [hinv.1, hinv.2]
                  have hdiff : w3 + 9 - w3 = 9 := by omega
                  simp [hdiff]
                  have hw2_rec : (m - 8 - 1 - w3 - w4) / 2 = w2 := by omega
                  rw [hw2_rec, ← hd1', hunstrip, hc3']; exact ⟨rfl, rfl⟩
                · have hd2' : w1 = w2 + 2 := by
                    have : w1 - w2 ≠ 0 := by simpa using hd0
                    have : w1 - w2 ≠ 1 := by simpa using hd1
                    omega
                  simp only [hd1, ↓reduceIte, Bool.false_eq_true]
                  have hinv := psi4Inv_toPartM (m := m) (u := [w3 + 10, w3, w4])
                    (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega) (by simp)
                  unfold psi4Inv; dsimp only
                  rw [hinv.1, hinv.2]
                  have hdiff : w3 + 10 - w3 = 10 := by omega
                  simp [hdiff]
                  have hw2_rec : (m - 8 - 2 - w3 - w4) / 2 = w2 := by omega
                  rw [hw2_rec, ← hd2', hunstrip, hc3']; exact ⟨rfl, rfl⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp at h2r_le hLw_le4

theorem nodup_flatMap_colors {α : Type} {xs : List α} (hxs : xs.Nodup) :
    (xs.flatMap (fun l => [(l, 0), (l, 1), (l, 2), (l, 3)])).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    have hnd := List.nodup_cons.mp hxs
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨by simp, ih hnd.2, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨b, hb, hxb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hxb
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hxb with h | h | h | h <;>
      simp at h <;>
      exact hnd.1 (h ▸ hb)

theorem length_flatMap_colors {α : Type} (xs : List α) :
    (xs.flatMap (fun l => [(l, 0), (l, 1), (l, 2), (l, 3)])).length = 4 * xs.length := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [ih]; omega

theorem four_mul_q_od_eu_A_lt_p_ge22 (m : Nat) (hm : 22 ≤ m) :
    4 * q_od_eu_A (2 * m) < p m := by
  unfold q_od_eu_A p
  let base := (partitions (2 * m)).filter isQOdEuAB
  let xs := base.flatMap (fun l => [(l, 0), (l, 1), (l, 2), (l, 3)])
  rw [← length_flatMap_colors base]
  apply length_lt_of_inj_on_nodup (psi4 m) [m]
  · exact nodup_flatMap_colors ((nodup_partitions (2 * m)).filter _)
  · exact nodup_partitions m
  · intro x hx
    rw [mem_partitions_iff]
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨l, hl, hxl⟩
    have hl' := (mem_filter_qOdEuA_iff (2 * m) l).mp hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxl
    rcases hxl with rfl | rfl | rfl | rfl <;> exact psi4_mem_partitions hm hl' (by omega)
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [List.mem_flatMap] at hx₁ hx₂
    rcases hx₁ with ⟨l₁, hl₁, hx₁⟩; rcases hx₂ with ⟨l₂, hl₂, hx₂⟩
    have hl₁' := (mem_filter_qOdEuA_iff (2 * m) l₁).mp hl₁
    have hl₂' := (mem_filter_qOdEuA_iff (2 * m) l₂).mp hl₂
    have h1 : psi4Inv m (psi4 m x₁) = x₁ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁
      rcases hx₁ with rfl | rfl | rfl | rfl <;> exact psi4Inv_psi4 hm hl₁' (by omega)
    have h2 : psi4Inv m (psi4 m x₂) = x₂ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₂
      rcases hx₂ with rfl | rfl | rfl | rfl <;> exact psi4Inv_psi4 hm hl₂' (by omega)
    rw [← h1, ← h2, heq]
  · rw [mem_partitions_iff]
    refine ⟨by simp, ?_, by simp⟩
    intro x hx; simp at hx; omega
  · intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨l, hl, hxl⟩
    have hl' := (mem_filter_qOdEuA_iff (2 * m) l).mp hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxl
    rcases hxl with rfl | rfl | rfl | rfl <;> exact psi4_ne_singleton hm hl' (by omega)

/-! ### Part 4: Small cases `1 ≤ m ≤ 21` via structural recursion + stripped injection -/

/-- Structurally recursive partition enumeration (kernel-reducible for `decide`). -/
def partitionsAuxFuel : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | fuel + 1, maxPart, rem =>
    match rem, maxPart with
    | 0, _ => [[]]
    | _ + 1, 0 => []
    | rem' + 1, k + 1 =>
      let withHead :=
        if k + 1 ≤ rem' + 1 then
          (partitionsAuxFuel fuel (k + 1) (rem' + 1 - (k + 1))).map ((k + 1) :: ·)
        else []
      withHead ++ partitionsAuxFuel fuel k (rem' + 1)

theorem partitionsAuxFuel_eq (maxPart rem fuel : Nat) (hf : maxPart + rem + 1 ≤ fuel) :
    partitionsAuxFuel fuel maxPart rem = partitionsAux maxPart rem := by
  induction maxPart, rem using partitionsAux.induct generalizing fuel with
  | case1 maxPart =>
    cases fuel with
    | zero => omega
    | succ fuel' => simp [partitionsAuxFuel, partitionsAux]
  | case2 rem' =>
    cases fuel with
    | zero => omega
    | succ fuel' => simp [partitionsAuxFuel, partitionsAux]
  | case3 rem' k ih1 ih2 =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      rw [partitionsAuxFuel, partitionsAux]
      by_cases hle : k + 1 ≤ rem' + 1
      · simp only [hle, ↓reduceIte]
        rw [ih1 hle fuel' (by omega), ih2 fuel' (by omega)]
      · simp only [hle, ↓reduceIte]
        rw [ih2 fuel' (by omega)]

def partitionsFast (n : Nat) : List (List Nat) :=
  partitionsAuxFuel (2 * n + 1) n n

theorem partitionsFast_eq (n : Nat) : partitionsFast n = partitions n :=
  partitionsAuxFuel_eq n n (2 * n + 1) (by omega)

/-- Fast O(n^2) DP for `p(n)` (and partition counts by exact length) using only integer arrays/lists. -/
def pCountAuxFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, maxPart, rem =>
    match rem, maxPart with
    | 0, _ => 1
    | _ + 1, 0 => 0
    | rem' + 1, k + 1 =>
      (if k + 1 ≤ rem' + 1 then pCountAuxFuel fuel (k + 1) (rem' + 1 - (k + 1)) else 0) +
      pCountAuxFuel fuel k (rem' + 1)

theorem pCountAuxFuel_eq (fuel maxPart rem : Nat) :
    pCountAuxFuel fuel maxPart rem = (partitionsAuxFuel fuel maxPart rem).length := by
  induction fuel generalizing maxPart rem with
  | zero => rfl
  | succ f ih =>
    cases rem with
    | zero => simp [pCountAuxFuel, partitionsAuxFuel]
    | succ rem' =>
      cases maxPart with
      | zero => simp [pCountAuxFuel, partitionsAuxFuel]
      | succ k =>
        simp only [pCountAuxFuel, partitionsAuxFuel, List.length_append]
        by_cases hle : k + 1 ≤ rem' + 1
        · simp only [hle, ↓reduceIte, List.length_map, ih]
        · simp only [hle, ↓reduceIte, List.length_nil, Nat.zero_add, ih]

/-- DP table `dp[rem]` = number of partitions of `rem` using parts ≤ `k`, updated cleanly via structural recursion. -/
def dpStep (part : Nat) (dp : List Nat) : List Nat :=
  let rec go (i : Nat) (acc : List Nat) : List Nat :=
    match i with
    | 0 => acc.reverse
    | i' + 1 =>
      let idx := dp.length - 1 - i'
      let cur := dp.getD idx 0
      let add := if part ≤ idx then acc.getD (part - 1) 0 else 0
      go i' ((cur + add) :: acc)
  go dp.length []

/-- Simpler and super-fast kernel DP: build the table `p(0..N)` by adding one part at a time,
    or even simpler: count partitions with exact length `len` using a tiny recursive function with memo-free DP!
    Wait: for `m ≤ 21`, let's compute `p(m)` via a 2D DP table `T(k, s)` = count of partitions of `s` with maxPart ≤ `k`! -/
def pTableRow (k : Nat) (prev : List Nat) : List Nat :=
  -- prev[s] = pCount(k-1, s). Build cur[s] = prev[s] + (if k ≤ s then cur[s - k] else 0)
  let rec go (s : Nat) (rem : List Nat) (acc : List Nat) : List Nat :=
    match rem with
    | [] => acc.reverse
    | v :: vs =>
      let add := if k ≤ s then acc.getD (k - 1) 0 else 0
      go (s + 1) vs ((v + add) :: acc)
  go 0 prev []

/-- Exact count of partitions of `rem` with parts ≤ `maxPart` and exact length `len`. -/
def pLenCountFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, maxPart, rem, len =>
    match rem, maxPart with
    | 0, _ => if len == 0 then 1 else 0
    | _ + 1, 0 => 0
    | rem' + 1, k + 1 =>
      (if k + 1 ≤ rem' + 1 ∧ 1 ≤ len then pLenCountFuel fuel (k + 1) (rem' + 1 - (k + 1)) (len - 1) else 0) +
      pLenCountFuel fuel k (rem' + 1) len

theorem pLenCountFuel_eq (fuel maxPart rem len : Nat) :
    pLenCountFuel fuel maxPart rem len =
      ((partitionsAuxFuel fuel maxPart rem).filter (fun w => w.length == len)).length := by
  induction fuel generalizing maxPart rem len with
  | zero => rfl
  | succ f ih =>
    cases rem with
    | zero =>
      simp only [pLenCountFuel, partitionsAuxFuel, List.filter_cons, List.filter_nil, List.length_nil]
      cases len <;> simp
    | succ rem' =>
      cases maxPart with
      | zero => simp [pLenCountFuel, partitionsAuxFuel]
      | succ k =>
        simp only [pLenCountFuel, partitionsAuxFuel, List.filter_append, List.length_append, ih]
        congr 1
        by_cases hle : k + 1 ≤ rem' + 1
        · simp only [hle, ↓reduceIte, true_and]
          rw [List.filter_map]
          cases len with
          | zero =>
            simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte]
            have hnil : (partitionsAuxFuel f (k + 1) (rem' + 1 - (k + 1))).filter
                ((fun w => w.length == 0) ∘ fun x => (k + 1) :: x) = [] := by
              rw [List.filter_eq_nil_iff]; intro w _; simp
            rw [List.length_map, hnil]; rfl
          | succ len' =>
            simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, List.length_map]
            have hcomp : ((fun w : List Nat => w.length == len' + 1) ∘ fun x => (k + 1) :: x) =
                (fun x : List Nat => x.length == len') := by
              funext x; simp
            rw [hcomp]
        · simp only [hle, false_and, ↓reduceIte, List.filter_nil, List.length_nil]

theorem nodup_flatMap_of_disjoint {α β : Type} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup)
    (hf : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    have hnd := List.nodup_cons.mp hxs
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp),
            ih hnd.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb))
               (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne),
            ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨b, hb, hxb⟩
    have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
    exact hdisj a (by simp) b (List.mem_cons_of_mem _ hb) hne x hx hxb

/-- Fast enumeration of stripped pairs `(r, w)` for `Q_{od}^{eu, (A)}(2m)`. -/
def enumStrippedQOdEuA (m : Nat) : List (Nat × List Nat) :=
  (List.range m).flatMap fun r0 =>
    let r := r0 + 1
    if 2 * r * r + 2 * r ≤ m then
      (List.range (m + 1)).flatMap fun ell =>
        let s := m - 2 * r * (ell + r)
        if 2 * r * (ell + r) ≤ m then
          ((partitionsFast s).filter (fun w => w.length == ell + 2 * r)).map (fun w => (r, w))
        else []
    else []

theorem nodup_enumStrippedQOdEuA (m : Nat) : (enumStrippedQOdEuA m).Nodup := by
  unfold enumStrippedQOdEuA
  apply nodup_flatMap_of_disjoint (List.nodup_range)
  · intro r0 _
    dsimp only
    split
    · apply nodup_flatMap_of_disjoint (List.nodup_range)
      · intro ell _
        split
        · rw [List.Nodup, List.pairwise_map, partitionsFast_eq]
          exact ((nodup_partitions _).filter _).imp fun hne heq => hne (Prod.mk.inj heq).2
        · exact List.nodup_nil
      · intro e1 _ e2 _ hne x hx1 hx2
        split at hx1
        · split at hx2
          · rw [List.mem_map] at hx1 hx2
            rcases hx1 with ⟨w1, hw1, rfl⟩
            rcases hx2 with ⟨w2, hw2, heq⟩
            have hw_eq : w1 = w2 := (Prod.mk.inj heq).2.symm
            subst hw_eq
            have h1 := beq_iff_eq.mp (List.mem_filter.mp hw1).2
            have h2 := beq_iff_eq.mp (List.mem_filter.mp hw2).2
            exact hne (by omega)
          · simp at hx2
        · simp at hx1
    · exact List.nodup_nil
  · intro r1 _ r2 _ hne x hx1 hx2
    dsimp only at hx1 hx2
    split at hx1
    · split at hx2
      · rw [List.mem_flatMap] at hx1 hx2
        rcases hx1 with ⟨e1, _, he1⟩; rcases hx2 with ⟨e2, _, he2⟩
        split at he1
        · split at he2
          · rw [List.mem_map] at he1 he2
            rcases he1 with ⟨w1, _, rfl⟩; rcases he2 with ⟨w2, _, heq⟩
            have hreq := (Prod.mk.inj heq).1
            exact hne (by omega)
          · simp at he2
        · simp at he1
      · simp at hx2
    · simp at hx1

theorem q_od_eu_A_le_enumStripped (m : Nat) :
    q_od_eu_A (2 * m) ≤ (enumStrippedQOdEuA m).length := by
  unfold q_od_eu_A
  apply length_le_of_inj_on_nodup stripQOdEuA
  · exact (nodup_partitions (2 * m)).filter _
  · exact nodup_enumStrippedQOdEuA m
  · intro l hl
    have hst := stripQOdEuA_props ((mem_filter_qOdEuA_iff (2 * m) l).mp hl)
    rcases hpair : stripQOdEuA l with ⟨r, w⟩
    rw [hpair] at hst
    rcases hst with ⟨hr1, h2r_le, hw_pw, hw_ge1, hw_sum, _⟩
    have hw_sum_ge : w.length ≤ w.sum := by
      have hge1_sum : ∀ ls : List Nat, (∀ x ∈ ls, 1 ≤ x) → ls.length ≤ ls.sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons a tl ih =>
          have ha := hls a (by simp)
          have htl := ih (fun y hy => hls y (List.mem_cons_of_mem _ hy))
          simp; omega
      exact hge1_sum w hw_ge1
    have h2r_sq_le : 2 * r * r + 2 * r ≤ m := by
      have h1 : 2 * r * r ≤ 2 * r * (w.length - r) := Nat.mul_le_mul_left (2 * r) (by omega)
      omega
    have hr_lt_m : r - 1 < m := by
      have h1 : 1 * 1 ≤ r * r := Nat.mul_le_mul hr1 hr1
      omega
    let ell := w.length - 2 * r
    have hsub : ell + r = w.length - r := by omega
    have h2r_ell_le : 2 * r * (ell + r) ≤ m := by rw [hsub]; omega
    have hs_eq : m - 2 * r * (ell + r) = w.sum := by rw [hsub]; omega
    unfold enumStrippedQOdEuA
    rw [List.mem_flatMap]
    refine ⟨r - 1, List.mem_range.mpr hr_lt_m, ?_⟩
    have hr_eq : r - 1 + 1 = r := by omega
    dsimp only
    rw [hr_eq]
    simp only [h2r_sq_le, ↓reduceIte]
    rw [List.mem_flatMap]
    refine ⟨ell, List.mem_range.mpr (by omega), ?_⟩
    simp only [h2r_ell_le, ↓reduceIte, hs_eq, List.mem_map, List.mem_filter, partitionsFast_eq,
               mem_partitions_iff, beq_iff_eq]
    exact ⟨w, ⟨⟨hw_pw, hw_ge1, rfl⟩, by omega⟩, rfl⟩
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1 := stripQOdEuA_props ((mem_filter_qOdEuA_iff (2 * m) l₁).mp hl₁)
    have h2 := stripQOdEuA_props ((mem_filter_qOdEuA_iff (2 * m) l₂).mp hl₂)
    rcases hp1 : stripQOdEuA l₁ with ⟨r₁, w₁⟩
    rcases hp2 : stripQOdEuA l₂ with ⟨r₂, w₂⟩
    rw [hp1] at h1 heq
    rw [hp2] at h2 heq
    have hr : r₁ = r₂ := (Prod.mk.inj heq).1
    have hw : w₁ = w₂ := (Prod.mk.inj heq).2
    rw [← h1.2.2.2.2.2, ← h2.2.2.2.2.2, hr, hw]

/-- Pure-integer count matching `(enumStrippedQOdEuA m).length` (no list allocation!). -/
def countStrippedQOdEuA (m : Nat) : Nat :=
  ((List.range m).map fun r0 =>
    let r := r0 + 1
    if 2 * r * r + 2 * r ≤ m then
      ((List.range (m + 1)).map fun ell =>
        let s := m - 2 * r * (ell + r)
        if 2 * r * (ell + r) ≤ m then
          pLenCountFuel (2 * s + 1) s s (ell + 2 * r)
        else 0).sum
    else 0).sum

theorem sum_map_length {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun a => (f a).length)).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, ih]

theorem countStrippedQOdEuA_eq (m : Nat) :
    countStrippedQOdEuA m = (enumStrippedQOdEuA m).length := by
  unfold countStrippedQOdEuA enumStrippedQOdEuA
  rw [sum_map_length]
  congr 1
  apply List.map_congr_left
  intro r0 _
  dsimp only
  split
  · rw [sum_map_length]
    congr 1
    apply List.map_congr_left
    intro ell _
    split
    · rw [List.length_map, partitionsFast, ← pLenCountFuel_eq]
    · rfl
  · rfl

theorem pCountFast_eq (m : Nat) : pCountAuxFuel (2 * m + 1) m m = p m := by
  rw [pCountAuxFuel_eq, ← partitionsFast, partitionsFast_eq]; rfl

theorem small_cases_counts :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].all
      (fun m => decide (4 * countStrippedQOdEuA m < pCountAuxFuel (2 * m + 1) m m))) = true := by
  decide

theorem four_mul_q_od_eu_A_lt_p (m : Nat) (hm : 1 ≤ m) :
    4 * q_od_eu_A (2 * m) < p m := by
  by_cases hm22 : 22 ≤ m
  · exact four_mul_q_od_eu_A_lt_p_ge22 m hm22
  · have hmem : m ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hsmall := List.all_eq_true.mp small_cases_counts m hmem
    rw [decide_eq_true_eq, countStrippedQOdEuA_eq, pCountFast_eq] at hsmall
    have hle := q_od_eu_A_le_enumStripped m
    omega

/-! ### Main Theorem: Conjecture 10.3 (Part 1) -/

/-- **Resolution of Conjecture 10.3 (Part 1)** of Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934):
    In Convention (A), `q_{eu}^{od}(n) > 5 * q_{od}^{eu}(n)` for every even integer `n ≥ 2`. -/
theorem conjecture_10_3_part1 (n : Nat) (hn : 2 ≤ n) (heven : n % 2 = 0) :
    q_eu_od_A n > 5 * q_od_eu_A n := by
  have hm_eq : n = 2 * (n / 2) := by omega
  have hm1 : 1 ≤ n / 2 := by omega
  rw [hm_eq]
  have h1 : q_od_eu_A (2 * (n / 2)) + p (n / 2) ≤ q_eu_od_A (2 * (n / 2)) :=
    q_od_eu_A_add_p_le_q_eu_od_A (n / 2)
  have h2 : 4 * q_od_eu_A (2 * (n / 2)) < p (n / 2) :=
    four_mul_q_od_eu_A_lt_p (n / 2) hm1
  omega

end ParityBias
