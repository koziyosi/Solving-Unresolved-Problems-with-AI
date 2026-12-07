import ParityBias.Partitions

namespace ParityBias

/-!
# Resolution of Conjecture 10.1 (Part 1) and Remark 10.2 of Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934)

We prove that in Convention (BW):
1. For all `m ≥ 1`, `q_ed^{ou}(2 * m) ≤ p(m)` via an explicit length-preserving injection `psi`.
2. For all even `n > 6`, `q_od^{eu}(n) > q_ed^{ou}(n)`.
-/

/-! ### Definitions of the two non-unitary partition families in Convention (BW) -/

/-- `Q_{ed}^{ou, (BW)}(n)`: non-unitary partitions of `n` with distinct even parts lying below
    unrestricted odd parts (allowing single-parity partitions). -/
def IsQEdOu (n : Nat) (l : List Nat) : Prop :=
  IsPartition n l ∧
  (∀ x ∈ l, 2 ≤ x) ∧
  (l.filter (fun x => x % 2 == 0)).Nodup ∧
  (∀ o ∈ l, ∀ e ∈ l, o % 2 = 1 → e % 2 = 0 → o > e)

/-- `Q_{od}^{eu, (BW)}(n)`: non-unitary partitions of `n` with distinct odd parts lying below
    unrestricted even parts (allowing single-parity partitions). -/
def IsQOdEu (n : Nat) (l : List Nat) : Prop :=
  IsPartition n l ∧
  (∀ x ∈ l, 2 ≤ x) ∧
  (l.filter (fun x => x % 2 == 1)).Nodup ∧
  (∀ e ∈ l, ∀ o ∈ l, e % 2 = 0 → o % 2 = 1 → e > o)

def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs

theorem nodupB_eq_true_iff (l : List Nat) : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons x xs ih =>
    simp [nodupB, List.nodup_cons, ih]

def isQEdOuB (l : List Nat) : Bool :=
  l.all (fun x => decide (2 ≤ x)) &&
  nodupB (l.filter (fun x => x % 2 == 0)) &&
  l.all (fun o => l.all (fun e => decide (o % 2 = 1 → e % 2 = 0 → o > e)))

def isQOdEuB (l : List Nat) : Bool :=
  l.all (fun x => decide (2 ≤ x)) &&
  nodupB (l.filter (fun x => x % 2 == 1)) &&
  l.all (fun e => l.all (fun o => decide (e % 2 = 0 → o % 2 = 1 → e > o)))

theorem isQEdOuB_eq_true_iff (l : List Nat) :
    isQEdOuB l = true ↔
      (∀ x ∈ l, 2 ≤ x) ∧
      (l.filter (fun x => x % 2 == 0)).Nodup ∧
      (∀ o ∈ l, ∀ e ∈ l, o % 2 = 1 → e % 2 = 0 → o > e) := by
  simp only [isQEdOuB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, nodupB_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem isQOdEuB_eq_true_iff (l : List Nat) :
    isQOdEuB l = true ↔
      (∀ x ∈ l, 2 ≤ x) ∧
      (l.filter (fun x => x % 2 == 1)).Nodup ∧
      (∀ e ∈ l, ∀ o ∈ l, e % 2 = 0 → o % 2 = 1 → e > o) := by
  simp only [isQOdEuB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, nodupB_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-- Counting function `q_{ed}^{ou, (BW)}(n)`. -/
def q_ed_ou (n : Nat) : Nat :=
  ((partitions n).filter isQEdOuB).length

/-- Counting function `q_{od}^{eu, (BW)}(n)`. -/
def q_od_eu (n : Nat) : Nat :=
  ((partitions n).filter isQOdEuB).length

theorem mem_filter_qEdOu_iff (n : Nat) (l : List Nat) :
    l ∈ (partitions n).filter isQEdOuB ↔ IsQEdOu n l := by
  rw [List.mem_filter, mem_partitions_iff, isQEdOuB_eq_true_iff, IsQEdOu]

theorem mem_filter_qOdEu_iff (n : Nat) (l : List Nat) :
    l ∈ (partitions n).filter isQOdEuB ↔ IsQOdEu n l := by
  rw [List.mem_filter, mem_partitions_iff, isQOdEuB_eq_true_iff, IsQOdEu]

/-! ### Helper lemmas on lists, parity separation, and staircases -/

theorem map_eq_self {α : Type} {f : α → α} {l : List α} (h : ∀ x ∈ l, f x = x) :
    l.map f = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sum_replicate_one (r : Nat) : (List.replicate r 1).sum = r := by
  induction r with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]; omega

theorem sum_map_mul_two (l : List Nat) : (l.map (2 * ·)).sum = 2 * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem sum_map_two_mul_add_one (l : List Nat) :
    (l.map (fun x => 2 * x + 1)).sum = 2 * l.sum + l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem sum_map_add_const (c : Nat) (l : List Nat) :
    (l.map (· + c)).sum = l.sum + l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul]
    omega

theorem sum_map_sub_const (c : Nat) (l : List Nat) (h : ∀ x ∈ l, c ≤ x) :
    (l.map (· - c)).sum + l.length * c = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : c ≤ x := h x (by simp)
    have hxs : ∀ y ∈ xs, c ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hrec := ih hxs
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_mul]
    omega

theorem filter_odd_append_even {l : List Nat}
    (hpw : l.Pairwise (· ≥ ·))
    (hsep : ∀ o ∈ l, ∀ e ∈ l, o % 2 = 1 → e % 2 = 0 → o > e) :
    l.filter (fun x => x % 2 == 1) ++ l.filter (fun x => x % 2 == 0) = l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hpw_xs := (List.pairwise_cons.mp hpw).2
    have hge_xs := (List.pairwise_cons.mp hpw).1
    have hsep_xs : ∀ o ∈ xs, ∀ e ∈ xs, o % 2 = 1 → e % 2 = 0 → o > e :=
      fun o ho e he => hsep o (List.mem_cons_of_mem _ ho) e (List.mem_cons_of_mem _ he)
    by_cases hx : x % 2 = 1
    · have h1 : (x % 2 == 1) = true := beq_iff_eq.mpr hx
      have h0 : (x % 2 == 0) = false := beq_false_of_ne (by omega)
      simp only [List.filter_cons, h1, h0, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      rw [ih hpw_xs hsep_xs]
    · have hx0 : x % 2 = 0 := by omega
      have h1 : (x % 2 == 1) = false := beq_false_of_ne (by omega)
      have h0 : (x % 2 == 0) = true := beq_iff_eq.mpr hx0
      have hno_odd : xs.filter (fun y => y % 2 == 1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [beq_iff_eq]
        intro hy1
        have hgt := hsep y (List.mem_cons_of_mem _ hy) x (by simp) hy1 hx0
        have hle := hge_xs y hy
        omega
      have hall_even : xs.filter (fun y => y % 2 == 0) = xs := by
        rw [List.filter_eq_self]
        intro y hy
        simp only [beq_iff_eq]
        by_cases hy0 : y % 2 = 0
        · exact hy0
        · have hy1 : y % 2 = 1 := by omega
          have hgt := hsep y (List.mem_cons_of_mem _ hy) x (by simp) hy1 hx0
          have hle := hge_xs y hy
          omega
      simp only [List.filter_cons, h1, h0, ↓reduceIte, Bool.false_eq_true, hno_odd, hall_even,
                 List.nil_append]

theorem sum_mod_two_of_all_even {l : List Nat} (h : ∀ x ∈ l, x % 2 = 0) :
    l.sum % 2 = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons]
    omega

theorem sum_mod_two_of_all_odd {l : List Nat} (h : ∀ x ∈ l, x % 2 = 1) :
    l.sum % 2 = l.length % 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem pairwise_gt_of_ge_nodup {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) (hnd : l.Nodup) :
    l.Pairwise (· > ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp hpw
    have hn := List.nodup_cons.mp hnd
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih hp.2 hn.2⟩
    intro y hy
    have hge := hp.1 y hy
    have hne : x ≠ y := fun h => hn.1 (h ▸ hy)
    omega

theorem pairwise_gt_div_two {l : List Nat} (hpw : l.Pairwise (· > ·)) (hev : ∀ x ∈ l, x % 2 = 0) :
    (l.map (· / 2)).Pairwise (· > ·) := by
  rw [List.pairwise_map]
  exact hpw.imp_of_mem fun {a b} ha hb hgt => by
    have ha0 := hev a ha
    have hb0 := hev b hb
    omega

theorem pairwise_ge_sub_one_div_two {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) :
    (l.map (fun x => (x - 1) / 2)).Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]
  exact hpw.imp fun h => by omega

/-! ### Staircase stripping on strictly decreasing positive lists -/

def stripA : List Nat → List Nat
  | [] => []
  | x :: xs => (x - xs.length) :: stripA xs

def addA : List Nat → List Nat
  | [] => []
  | x :: xs => (x + xs.length) :: addA xs

theorem stripA_length (a : List Nat) : (stripA a).length = a.length := by
  induction a with
  | nil => rfl
  | cons _ xs ih => simp [stripA, ih]

theorem addA_length (w : List Nat) : (addA w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ xs ih => simp [addA, ih]

theorem head_ge_length_of_pairwise_gt {x : Nat} {xs : List Nat}
    (hpw : (x :: xs).Pairwise (· > ·)) (hpos : ∀ y ∈ x :: xs, 1 ≤ y) :
    xs.length + 1 ≤ x := by
  induction xs generalizing x with
  | nil =>
    have := hpos x (by simp)
    omega
  | cons y ys ih =>
    have hp := List.pairwise_cons.mp hpw
    have hxy : x > y := hp.1 y (by simp)
    have hy_ge : ys.length + 1 ≤ y :=
      ih hp.2 (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
    simp only [List.length_cons]
    omega

theorem stripA_mem_ge_one {a : List Nat} (hpw : a.Pairwise (· > ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    ∀ u ∈ stripA a, 1 ≤ u := by
  induction a with
  | nil => simp [stripA]
  | cons x xs ih =>
    intro u hu
    simp only [stripA, List.mem_cons] at hu
    rcases hu with rfl | hu
    · have hlen := head_ge_length_of_pairwise_gt hpw hpos
      omega
    · exact ih (List.pairwise_cons.mp hpw).2 (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) u hu

theorem stripA_le_head {x : Nat} {xs : List Nat}
    (hpw : (x :: xs).Pairwise (· > ·)) :
    ∀ u ∈ stripA xs, x - xs.length ≥ u := by
  induction xs generalizing x with
  | nil => simp [stripA]
  | cons y ys ih =>
    intro u hu
    simp only [stripA, List.mem_cons] at hu
    have hp := List.pairwise_cons.mp hpw
    have hxy : x > y := hp.1 y (by simp)
    rcases hu with rfl | hu
    · simp only [List.length_cons]
      omega
    · have hy_u : y - ys.length ≥ u := ih hp.2 u hu
      simp only [List.length_cons]
      omega

theorem stripA_pairwise_ge {a : List Nat} (hpw : a.Pairwise (· > ·)) :
    (stripA a).Pairwise (· ≥ ·) := by
  induction a with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [stripA]
    apply List.pairwise_cons.mpr
    exact ⟨stripA_le_head hpw, ih (List.pairwise_cons.mp hpw).2⟩

theorem triangular_step (n : Nat) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => simp
  | succ k =>
    have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      have : k + 2 = k + 2 := rfl
      rw [Nat.mul_comm (k + 2) (k + 1), Nat.mul_add, Nat.mul_comm (k + 1) 2]
    rw [h1, Nat.add_sub_cancel]
    omega

theorem stripA_sum {a : List Nat} (hpw : a.Pairwise (· > ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    (stripA a).sum + a.length * (a.length - 1) / 2 = a.sum := by
  induction a with
  | nil => simp [stripA]
  | cons x xs ih =>
    have hlen := head_ge_length_of_pairwise_gt hpw hpos
    have hrec := ih (List.pairwise_cons.mp hpw).2 (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
    simp only [stripA, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
    have htri := triangular_step xs.length
    omega

theorem addA_stripA {a : List Nat} (hpw : a.Pairwise (· > ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    addA (stripA a) = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hlen := head_ge_length_of_pairwise_gt hpw hpos
    have hrec := ih (List.pairwise_cons.mp hpw).2 (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
    simp only [stripA, addA, stripA_length, hrec]
    congr 1
    omega

/-! ### Explicit injection `psi` and its left-inverse `psiInv` -/

def addHead (d : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x + d) :: xs

def subHead (d : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x - d) :: xs

def delta (r ℓ : Nat) : Nat :=
  if ℓ < 3 then
    if ℓ = 2 then 2 * r + 1 else 0
  else
    ℓ * (ℓ - 3) / 2 + 2 * (ℓ - 2) * r

/-- Explicit map `Ψ : Q_{ed}^{ou, (BW)}(2m) → P(m)`. -/
def psi (l : List Nat) : List Nat :=
  let od := l.filter (fun x => x % 2 == 1)
  let ev := l.filter (fun x => x % 2 == 0)
  let r := od.length / 2
  let ℓ := ev.length
  let a := ev.map (· / 2)
  let b := od.map (fun o => (o - 1) / 2)
  let w := b.map (· - (ℓ - 1)) ++ stripA a
  let d := delta r ℓ
  if ℓ < 3 then
    addHead d w ++ List.replicate r 1
  else
    addHead d (w.map (· + 1)) ++ List.replicate r 1

/-- Left inverse `Ψ⁻¹` on the image of `psi`. -/
def psiInv (μ : List Nat) : List Nat :=
  let L := μ.length
  let R := L / 3
  let ones := μ.count 1
  let r := min R ones
  let ℓ := L - 3 * r
  let d := delta r ℓ
  let head := μ.take (L - r)
  let w :=
    if ℓ < 3 then
      subHead d head
    else
      (subHead d head).map (· - 1)
  let b := (w.take (2 * r)).map (· + (ℓ - 1))
  let a := addA (w.drop (2 * r))
  b.map (fun x => 2 * x + 1) ++ a.map (fun x => 2 * x)

theorem addHead_length (d : Nat) (w : List Nat) : (addHead d w).length = w.length := by
  cases w <;> rfl

theorem addHead_sum (d : Nat) (w : List Nat) (hw : w ≠ []) :
    (addHead d w).sum = w.sum + d := by
  cases w with
  | nil => contradiction
  | cons x xs => simp [addHead]; omega

theorem addHead_pairwise_ge {d : Nat} {w : List Nat} (hpw : w.Pairwise (· ≥ ·)) :
    (addHead d w).Pairwise (· ≥ ·) := by
  cases w with
  | nil => exact List.Pairwise.nil
  | cons x xs =>
    have hp := List.pairwise_cons.mp hpw
    apply List.pairwise_cons.mpr
    exact ⟨fun y hy => by have := hp.1 y hy; omega, hp.2⟩

theorem addHead_mem_ge {d c : Nat} {w : List Nat} (h : ∀ x ∈ w, c ≤ x) :
    ∀ x ∈ addHead d w, c ≤ x := by
  cases w with
  | nil => simp [addHead]
  | cons x xs =>
    intro y hy
    simp only [addHead, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have := h x (by simp); omega
    · exact h y (List.mem_cons_of_mem _ hy)

theorem subHead_addHead (d : Nat) (w : List Nat) : subHead d (addHead d w) = w := by
  cases w with
  | nil => rfl
  | cons x xs => simp [addHead, subHead]

theorem map_sub_one_map_add_one (w : List Nat) :
    (w.map (· + 1)).map (· - 1) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem map_sub_one_addHead_map_add_one (d : Nat) (w : List Nat) :
    (subHead d (addHead d (w.map (· + 1)))).map (· - 1) = w := by
  rw [subHead_addHead, map_sub_one_map_add_one]

theorem count_one_eq_zero_of_ge_two {l : List Nat} (h : ∀ x ∈ l, 2 ≤ x) :
    l.count 1 = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  have := h 1 hmem
  omega

theorem delta_sum_identity (r ℓ : Nat) (hℓ : 3 ≤ ℓ) :
    2 * r + ℓ + (ℓ * (ℓ - 3) / 2 + 2 * (ℓ - 2) * r) + r =
    2 * r * (ℓ - 1) + ℓ * (ℓ - 1) / 2 + r := by
  have h1 : ℓ * (ℓ - 1) = ℓ * (ℓ - 3) + 2 * ℓ := by
    have hsub : ℓ - 1 = (ℓ - 3) + 2 := by omega
    rw [hsub, Nat.mul_add]
    omega
  have hdiv : ℓ * (ℓ - 1) / 2 = ℓ * (ℓ - 3) / 2 + ℓ := by
    rw [h1]
    omega
  have hmul : 2 * r * (ℓ - 1) = 2 * r + 2 * (ℓ - 2) * r := by
    have hsub : ℓ - 1 = 1 + (ℓ - 2) := by omega
    rw [hsub, Nat.mul_add]
    have hcomm : 2 * r * (ℓ - 2) = 2 * (ℓ - 2) * r := by
      rw [Nat.mul_right_comm]
    omega
  omega

/-! ### Core theorems: `psi` maps `Q_{ed}^{ou, (BW)}(2m)` into `P(m)` and has left-inverse `psiInv` -/

theorem psi_mem_partitions {m : Nat} (hm : 1 ≤ m) {l : List Nat} (hl : IsQEdOu (2 * m) l) :
    IsPartition m (psi l) := by
  rcases hl with ⟨⟨hpw, _hpos1, hsum⟩, hge2, hnd_ev, hsep⟩
  let od := l.filter (fun x => x % 2 == 1)
  let ev := l.filter (fun x => x % 2 == 0)
  let r := od.length / 2
  let ℓ := ev.length
  let a := ev.map (· / 2)
  let b := od.map (fun o => (o - 1) / 2)
  let w := b.map (· - (ℓ - 1)) ++ stripA a

  have hdecomp : od ++ ev = l := filter_odd_append_even hpw hsep
  have hod_all : ∀ x ∈ od, x % 2 = 1 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hev_all : ∀ x ∈ ev, x % 2 = 0 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hod_ge3 : ∀ x ∈ od, 3 ≤ x := fun x hx => by
    have h2 := hge2 x (List.mem_filter.mp hx).1
    have h1 := hod_all x hx
    omega
  have hev_ge2 : ∀ x ∈ ev, 2 ≤ x := fun x hx => hge2 x (List.mem_filter.mp hx).1

  have hsum_split : od.sum + ev.sum = 2 * m := by
    rw [← List.sum_append, hdecomp, hsum]
  have hev_sum_mod : ev.sum % 2 = 0 := sum_mod_two_of_all_even hev_all
  have hod_sum_mod : od.sum % 2 = od.length % 2 := sum_mod_two_of_all_odd hod_all
  have hod_len_even : od.length % 2 = 0 := by omega
  have hod_len_eq : od.length = 2 * r := by omega

  have ha_len : a.length = ℓ := by simp [a, ℓ]
  have hb_len : b.length = 2 * r := by simp [b, hod_len_eq]

  have hpw_od : od.Pairwise (· ≥ ·) := hpw.filter _
  have hpw_ev : ev.Pairwise (· ≥ ·) := hpw.filter _
  have hpw_ev_gt : ev.Pairwise (· > ·) := pairwise_gt_of_ge_nodup hpw_ev hnd_ev
  have ha_gt : a.Pairwise (· > ·) := pairwise_gt_div_two hpw_ev_gt hev_all
  have ha_pos : ∀ x ∈ a, 1 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨e, he, rfl⟩
    have := hev_ge2 e he
    omega
  have hb_ge : b.Pairwise (· ≥ ·) := pairwise_ge_sub_one_div_two hpw_od
  have hb_pos : ∀ x ∈ b, 1 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨o, ho, rfl⟩
    have := hod_ge3 o ho
    omega

  have hba_sep : ∀ bj ∈ b, ∀ ai ∈ a, bj ≥ ai := by
    intro bj hbj ai hai
    rw [List.mem_map] at hbj
    rw [List.mem_map] at hai
    rcases hbj with ⟨o, ho, rfl⟩
    rcases hai with ⟨e, he, rfl⟩
    have ho_l : o ∈ l := (List.mem_filter.mp ho).1
    have he_l : e ∈ l := (List.mem_filter.mp he).1
    have ho1 := hod_all o ho
    have he0 := hev_all e he
    have hgt := hsep o ho_l e he_l ho1 he0
    omega

  have hb_ge_ell : ∀ bj ∈ b, ℓ ≤ bj := by
    intro bj hbj
    cases ha_eq : a with
    | nil =>
      have : ℓ = 0 := by rw [← ha_len, ha_eq]; rfl
      omega
    | cons a1 atl =>
      have ha1_ge : atl.length + 1 ≤ a1 :=
        head_ge_length_of_pairwise_gt (ha_eq ▸ ha_gt) (fun z hz => ha_pos z (ha_eq ▸ hz))
      have hbj_a1 : bj ≥ a1 := hba_sep bj hbj a1 (by rw [ha_eq]; simp)
      have hlen_eq : ℓ = atl.length + 1 := by rw [← ha_len, ha_eq]; simp
      omega

  have hb_shift_ge1 : ∀ x ∈ b.map (· - (ℓ - 1)), 1 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨bj, hbj, rfl⟩
    have h1 := hb_pos bj hbj
    have h2 := hb_ge_ell bj hbj
    omega

  have hstrip_ge1 : ∀ x ∈ stripA a, 1 ≤ x := stripA_mem_ge_one ha_gt ha_pos

  have hw_ge1 : ∀ x ∈ w, 1 ≤ x := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hb_shift_ge1 x hx
    · exact hstrip_ge1 x hx

  have hb_shift_ge_strip : ∀ x ∈ b.map (· - (ℓ - 1)), ∀ y ∈ stripA a, x ≥ y := by
    intro x hx y hy
    rw [List.mem_map] at hx
    rcases hx with ⟨bj, hbj, rfl⟩
    cases ha_eq : a with
    | nil => simp [ha_eq, stripA] at hy
    | cons a1 atl =>
      have hlen_eq : ℓ = atl.length + 1 := by rw [← ha_len, ha_eq]; simp
      have hbj_a1 : bj ≥ a1 := hba_sep bj hbj a1 (by rw [ha_eq]; simp)
      rw [ha_eq, stripA, List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · have hy_le : a1 - atl.length ≥ y := stripA_le_head (ha_eq ▸ ha_gt) y hy
        omega

  have hw_pw : w.Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, stripA_pairwise_ge ha_gt, hb_shift_ge_strip⟩
    rw [List.pairwise_map]
    exact hb_ge.imp fun h => by omega

  have hev_sum : ev.sum = 2 * a.sum := by
    have hback : a.map (2 * ·) = ev := by
      dsimp only [a]
      rw [List.map_map]
      apply map_eq_self
      intro e he
      have := hev_all e he
      simp only [Function.comp_apply]
      omega
    rw [← hback, sum_map_mul_two]

  have hod_sum : od.sum = 2 * b.sum + 2 * r := by
    have hback : b.map (fun x => 2 * x + 1) = od := by
      dsimp only [b]
      rw [List.map_map]
      apply map_eq_self
      intro o ho
      have := hod_all o ho
      have := hod_ge3 o ho
      simp only [Function.comp_apply]
      omega
    rw [← hback, sum_map_two_mul_add_one, hb_len]

  have habr_sum : a.sum + b.sum + r = m := by omega

  have hw_len : w.length = 2 * r + ℓ := by
    simp [w, hb_len, stripA_length, ha_len]

  have hw_ne_nil : w ≠ [] := by
    intro hnil
    have h0 : w.length = 0 := by rw [hnil]; rfl
    rw [hw_len] at h0
    have hr0 : r = 0 := by omega
    have hℓ0 : ℓ = 0 := by omega
    have ha_nil : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb_nil : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [ha_nil, hb_nil, hr0] at habr_sum
    omega

  have hb_shift_sum : (b.map (· - (ℓ - 1))).sum + (2 * r) * (ℓ - 1) = b.sum := by
    have := sum_map_sub_const (ℓ - 1) b (fun bj hbj => by have := hb_ge_ell bj hbj; omega)
    simpa [hb_len] using this

  have ha_strip_sum : (stripA a).sum + ℓ * (ℓ - 1) / 2 = a.sum := by
    simpa [ha_len] using stripA_sum ha_gt ha_pos

  have hw_sum : w.sum + 2 * r * (ℓ - 1) + ℓ * (ℓ - 1) / 2 = a.sum + b.sum := by
    have hwa : w.sum = (b.map (· - (ℓ - 1))).sum + (stripA a).sum := List.sum_append
    omega

  change IsPartition m (if ℓ < 3 then addHead (delta r ℓ) w ++ List.replicate r 1
                        else addHead (delta r ℓ) (w.map (· + 1)) ++ List.replicate r 1)
  by_cases hlt3 : ℓ < 3
  · simp only [hlt3, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨addHead_pairwise_ge hw_pw, ?_, ?_⟩
      · rw [List.pairwise_replicate]; exact Or.inr (Nat.le_refl 1)
      · intro x hx y hy
        have hx1 := addHead_mem_ge hw_ge1 x hx
        have hy1 : y = 1 := (List.mem_replicate.mp hy).2
        omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact addHead_mem_ge hw_ge1 x hx
      · have := (List.mem_replicate.mp hx).2; omega
    · rw [List.sum_append, addHead_sum _ w hw_ne_nil, sum_replicate_one]
      simp only [delta, hlt3, ↓reduceIte]
      have hcases : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [h0] at hw_sum ⊢; simp at hw_sum ⊢; omega
      · rw [h1] at hw_sum ⊢; simp at hw_sum ⊢; omega
      · rw [h2] at hw_sum ⊢; simp at hw_sum ⊢; omega
  · simp only [hlt3, ↓reduceIte]
    have hℓ3 : 3 ≤ ℓ := by omega
    have hw1_pw : (w.map (· + 1)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]
      exact hw_pw.imp fun h => by omega
    have hw1_ge2 : ∀ x ∈ w.map (· + 1), 2 ≤ x := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩
      have := hw_ge1 u hu
      omega
    have hw1_ne_nil : w.map (· + 1) ≠ [] := by
      intro h; exact hw_ne_nil (List.map_eq_nil_iff.mp h)
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨addHead_pairwise_ge hw1_pw, ?_, ?_⟩
      · rw [List.pairwise_replicate]; exact Or.inr (Nat.le_refl 1)
      · intro x hx y hy
        have hx2 := addHead_mem_ge hw1_ge2 x hx
        have hy1 : y = 1 := (List.mem_replicate.mp hy).2
        omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · have := addHead_mem_ge hw1_ge2 x hx; omega
      · have := (List.mem_replicate.mp hx).2; omega
    · rw [List.sum_append, addHead_sum _ _ hw1_ne_nil, sum_map_add_const 1 w,
          sum_replicate_one]
      simp only [delta, hlt3, ↓reduceIte, hw_len]
      have hid := delta_sum_identity r ℓ hℓ3
      omega

theorem psiInv_psi {m : Nat} {l : List Nat} (hl : IsQEdOu (2 * m) l) :
    psiInv (psi l) = l := by
  rcases hl with ⟨⟨hpw, _hpos1, hsum⟩, hge2, hnd_ev, hsep⟩
  let od := l.filter (fun x => x % 2 == 1)
  let ev := l.filter (fun x => x % 2 == 0)
  let r := od.length / 2
  let ℓ := ev.length
  let a := ev.map (· / 2)
  let b := od.map (fun o => (o - 1) / 2)
  let w := b.map (· - (ℓ - 1)) ++ stripA a

  have hdecomp : od ++ ev = l := filter_odd_append_even hpw hsep
  have hod_all : ∀ x ∈ od, x % 2 = 1 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hev_all : ∀ x ∈ ev, x % 2 = 0 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hod_ge3 : ∀ x ∈ od, 3 ≤ x := fun x hx => by
    have h2 := hge2 x (List.mem_filter.mp hx).1
    have h1 := hod_all x hx
    omega
  have hev_ge2 : ∀ x ∈ ev, 2 ≤ x := fun x hx => hge2 x (List.mem_filter.mp hx).1

  have hsum_split : od.sum + ev.sum = 2 * m := by
    rw [← List.sum_append, hdecomp, hsum]
  have hev_sum_mod : ev.sum % 2 = 0 := sum_mod_two_of_all_even hev_all
  have hod_sum_mod : od.sum % 2 = od.length % 2 := sum_mod_two_of_all_odd hod_all
  have hod_len_even : od.length % 2 = 0 := by omega
  have hod_len_eq : od.length = 2 * r := by omega

  have ha_len : a.length = ℓ := by simp [a, ℓ]
  have hb_len : b.length = 2 * r := by simp [b, hod_len_eq]
  have hw_len : w.length = 2 * r + ℓ := by simp [w, hb_len, stripA_length, ha_len]

  have hpw_ev : ev.Pairwise (· ≥ ·) := hpw.filter _
  have hpw_ev_gt : ev.Pairwise (· > ·) := pairwise_gt_of_ge_nodup hpw_ev hnd_ev
  have ha_gt : a.Pairwise (· > ·) := pairwise_gt_div_two hpw_ev_gt hev_all
  have ha_pos : ∀ x ∈ a, 1 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨e, he, rfl⟩
    have := hev_ge2 e he
    omega
  have hb_pos : ∀ x ∈ b, 1 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨o, ho, rfl⟩
    have := hod_ge3 o ho
    omega
  have hba_sep : ∀ bj ∈ b, ∀ ai ∈ a, bj ≥ ai := by
    intro bj hbj ai hai
    rw [List.mem_map] at hbj
    rw [List.mem_map] at hai
    rcases hbj with ⟨o, ho, rfl⟩
    rcases hai with ⟨e, he, rfl⟩
    have hgt := hsep o (List.mem_filter.mp ho).1 e (List.mem_filter.mp he).1
      (hod_all o ho) (hev_all e he)
    omega
  have hb_ge_ell : ∀ bj ∈ b, ℓ ≤ bj := by
    intro bj hbj
    cases ha_eq : a with
    | nil =>
      have : ℓ = 0 := by rw [← ha_len, ha_eq]; rfl
      omega
    | cons a1 atl =>
      have ha1_ge : atl.length + 1 ≤ a1 :=
        head_ge_length_of_pairwise_gt (ha_eq ▸ ha_gt) (fun z hz => ha_pos z (ha_eq ▸ hz))
      have hbj_a1 : bj ≥ a1 := hba_sep bj hbj a1 (by rw [ha_eq]; simp)
      have hlen_eq : ℓ = atl.length + 1 := by rw [← ha_len, ha_eq]; simp
      omega
  have hw_ge1 : ∀ x ∈ w, 1 ≤ x := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · rw [List.mem_map] at hx
      rcases hx with ⟨bj, hbj, rfl⟩
      have := hb_pos bj hbj; have := hb_ge_ell bj hbj; omega
    · exact stripA_mem_ge_one ha_gt ha_pos x hx

  have hrecover_w :
      ((w.take (2 * r)).map (· + (ℓ - 1))).map (fun x => 2 * x + 1) ++
      (addA (w.drop (2 * r))).map (fun x => 2 * x) = l := by
    have htake : w.take (2 * r) = b.map (· - (ℓ - 1)) := by
      dsimp only [w]
      rw [List.take_left' (by simp [hb_len])]
    have hdrop : w.drop (2 * r) = stripA a := by
      dsimp only [w]
      rw [List.drop_left' (by simp [hb_len])]
    rw [htake, hdrop, addA_stripA ha_gt ha_pos]
    have hb_back : (b.map (· - (ℓ - 1))).map (· + (ℓ - 1)) = b := by
      rw [List.map_map]
      apply map_eq_self
      intro bj hbj
      have := hb_ge_ell bj hbj
      simp only [Function.comp_apply]
      omega
    rw [hb_back]
    have hod_back : b.map (fun x => 2 * x + 1) = od := by
      dsimp only [b]
      rw [List.map_map]
      apply map_eq_self
      intro o ho
      have := hod_all o ho; have := hod_ge3 o ho
      simp only [Function.comp_apply]
      omega
    have hev_back : a.map (fun x => 2 * x) = ev := by
      dsimp only [a]
      rw [List.map_map]
      apply map_eq_self
      intro e he
      have := hev_all e he
      simp only [Function.comp_apply]
      omega
    rw [hod_back, hev_back, hdecomp]

  unfold psiInv
  let μ := psi l
  have hμ_eq : μ = if ℓ < 3 then addHead (delta r ℓ) w ++ List.replicate r 1
                    else addHead (delta r ℓ) (w.map (· + 1)) ++ List.replicate r 1 := rfl

  have hL : μ.length = ℓ + 3 * r := by
    rw [hμ_eq]
    split
    · simp [addHead_length, hw_len]; omega
    · simp [addHead_length, hw_len]; omega

  have hR : μ.length / 3 = r + ℓ / 3 := by
    rw [hL]
    omega

  have hcount : min (μ.length / 3) (μ.count 1) = r := by
    rw [hR, hμ_eq]
    by_cases hlt3 : ℓ < 3
    · simp only [hlt3, ↓reduceIte, List.count_append, List.count_replicate]
      have hdiv0 : ℓ / 3 = 0 := by omega
      simp only [hdiv0, Nat.add_zero, beq_self_eq_true, ↓reduceIte]
      omega
    · simp only [hlt3, ↓reduceIte, List.count_append, List.count_replicate]
      have hge2_head : ∀ x ∈ addHead (delta r ℓ) (w.map (· + 1)), 2 ≤ x := by
        apply addHead_mem_ge
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨u, hu, rfl⟩
        have := hw_ge1 u hu
        omega
      have hc0 : (addHead (delta r ℓ) (w.map (· + 1))).count 1 = 0 :=
        count_one_eq_zero_of_ge_two hge2_head
      simp only [hc0, Nat.zero_add, beq_self_eq_true, ↓reduceIte]
      omega

  have hℓ_rec : μ.length - 3 * r = ℓ := by
    rw [hL]
    omega

  have htake_len : μ.length - r = 2 * r + ℓ := by
    rw [hL]
    omega

  change (let L := μ.length
    let R := L / 3
    let ones := μ.count 1
    let r' := min R ones
    let ℓ' := L - 3 * r'
    let d := delta r' ℓ'
    let head := μ.take (L - r')
    let w' := if ℓ' < 3 then subHead d head else (subHead d head).map (· - 1)
    let b' := (w'.take (2 * r')).map (· + (ℓ' - 1))
    let a' := addA (w'.drop (2 * r'))
    b'.map (fun x => 2 * x + 1) ++ a'.map (fun x => 2 * x)) = l
  dsimp only
  rw [hcount, hℓ_rec, htake_len]
  by_cases hlt3 : ℓ < 3
  · simp only [hlt3, ↓reduceIte]
    have hhead : μ.take (2 * r + ℓ) = addHead (delta r ℓ) w := by
      rw [hμ_eq]
      simp only [hlt3, ↓reduceIte]
      rw [List.take_left' (by rw [addHead_length, hw_len])]
    rw [hhead, subHead_addHead]
    exact hrecover_w
  · simp only [hlt3, ↓reduceIte]
    have hhead : μ.take (2 * r + ℓ) = addHead (delta r ℓ) (w.map (· + 1)) := by
      rw [hμ_eq]
      simp only [hlt3, ↓reduceIte]
      rw [List.take_left' (by rw [addHead_length, List.length_map, hw_len])]
    rw [hhead, map_sub_one_addHead_map_add_one]
    exact hrecover_w

/-! ### Main Theorem 1: Remark 10.2 (`q_{ed}^{ou, (BW)}(2m) ≤ p(m)` for all `m ≥ 1`) -/

theorem remark_10_2 (m : Nat) (hm : 1 ≤ m) :
    q_ed_ou (2 * m) ≤ p m := by
  unfold q_ed_ou p
  apply length_le_of_inj_on_nodup psi
  · exact (nodup_partitions (2 * m)).filter _
  · exact nodup_partitions m
  · intro l hl
    rw [mem_partitions_iff]
    exact psi_mem_partitions hm ((mem_filter_qEdOu_iff (2 * m) l).mp hl)
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1 := psiInv_psi ((mem_filter_qEdOu_iff (2 * m) l₁).mp hl₁)
    have h2 := psiInv_psi ((mem_filter_qEdOu_iff (2 * m) l₂).mp hl₂)
    rw [← h1, ← h2, heq]

/-! ### Main Theorem 2: Conjecture 10.1 (10.1) (`q_{od}^{eu, (BW)}(n) > q_{ed}^{ou, (BW)}(n)` for all even `n > 6`) -/

/-- Doubling every part embeds `P(m)` into `Q_{od}^{eu, (BW)}(2m)` (as pure even partitions). -/
def doubleParts (μ : List Nat) : List Nat :=
  μ.map (2 * ·)

theorem doubleParts_mem_qOdEu {m : Nat} {μ : List Nat} (hμ : IsPartition m μ) :
    IsQOdEu (2 * m) (doubleParts μ) := by
  rcases hμ with ⟨hpw, hpos, hsum⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [doubleParts, List.pairwise_map]
    exact hpw.imp fun h => by omega
  · intro x hx
    rw [doubleParts, List.mem_map] at hx
    rcases hx with ⟨u, hu, rfl⟩
    have := hpos u hu; omega
  · rw [doubleParts, sum_map_mul_two, hsum]
  · intro x hx
    rw [doubleParts, List.mem_map] at hx
    rcases hx with ⟨u, hu, rfl⟩
    have := hpos u hu; omega
  · have hnil : (doubleParts μ).filter (fun x => x % 2 == 1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [doubleParts, List.mem_map] at hx
      rcases hx with ⟨u, _, rfl⟩
      simp
    rw [hnil]
    exact List.nodup_nil
  · intro e _ o ho _ ho1
    rw [doubleParts, List.mem_map] at ho
    rcases ho with ⟨u, _, rfl⟩
    omega

theorem doubleParts_injective {μ₁ μ₂ : List Nat} (h : doubleParts μ₁ = doubleParts μ₂) :
    μ₁ = μ₂ := by
  induction μ₁ generalizing μ₂ with
  | nil =>
    cases μ₂ with
    | nil => rfl
    | cons _ _ => simp [doubleParts] at h
  | cons a tl ih =>
    cases μ₂ with
    | nil => simp [doubleParts] at h
    | cons b tl2 =>
      simp only [doubleParts, List.map_cons, List.cons.injEq] at h
      have hab : a = b := by omega
      rw [hab, ih h.2]

/-- The witness partition `(2m - 3, 3) ∈ Q_{od}^{eu, (BW)}(2m)` for `m ≥ 4`,
    which contains odd parts and therefore does not lie in the image of `doubleParts`. -/
def witness (m : Nat) : List Nat := [2 * m - 3, 3]

theorem witness_mem_qOdEu {m : Nat} (hm : 4 ≤ m) :
    IsQOdEu (2 * m) (witness m) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [witness, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
               List.Pairwise.nil, and_true]
    refine ⟨fun y hy => by omega, fun y hy => by cases hy⟩
  · intro x hx
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · simp [witness]; omega
  · intro x hx
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · have hodd : (2 * m - 3) % 2 = 1 := by omega
    have h1 : ((2 * m - 3) % 2 == 1) = true := beq_iff_eq.mpr hodd
    have hfilt : (witness m).filter (fun x => x % 2 == 1) = [2 * m - 3, 3] := by
      simp [witness, h1]
    rw [hfilt]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
               List.nodup_nil, and_true, not_false_eq_true]
    omega
  · intro e he _ _ he0 _
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> omega

theorem doubleParts_ne_witness {m : Nat} (μ : List Nat) :
    doubleParts μ ≠ witness m := by
  intro h
  have h3 : 3 ∈ doubleParts μ := by rw [h]; simp [witness]
  rw [doubleParts, List.mem_map] at h3
  rcases h3 with ⟨u, _, hu⟩
  omega

/-- Strict inequality `p(m) < q_{od}^{eu, (BW)}(2m)` for all `m ≥ 4`. -/
theorem p_lt_q_od_eu (m : Nat) (hm : 4 ≤ m) :
    p m < q_od_eu (2 * m) := by
  unfold p q_od_eu
  apply length_lt_of_inj_on_nodup doubleParts (witness m)
  · exact nodup_partitions m
  · exact (nodup_partitions (2 * m)).filter _
  · intro μ hμ
    rw [mem_filter_qOdEu_iff]
    exact doubleParts_mem_qOdEu ((mem_partitions_iff m μ).mp hμ)
  · intro μ₁ _ μ₂ _ h
    exact doubleParts_injective h
  · rw [mem_filter_qOdEu_iff]
    exact witness_mem_qOdEu hm
  · intro μ _
    exact doubleParts_ne_witness μ

/-- **Resolution of Conjecture 10.1 (10.1)** of Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934):
    In Convention (BW), `q_{od}^{eu}(n) > q_{ed}^{ou}(n)` for every even integer `n > 6`. -/
theorem conjecture_10_1 (n : Nat) (hn : n > 6) (heven : n % 2 = 0) :
    q_od_eu n > q_ed_ou n := by
  have hm_eq : n = 2 * (n / 2) := by omega
  have hm4 : 4 ≤ n / 2 := by omega
  have hm1 : 1 ≤ n / 2 := by omega
  rw [hm_eq]
  have h1 : q_ed_ou (2 * (n / 2)) ≤ p (n / 2) := remark_10_2 (n / 2) hm1
  have h2 : p (n / 2) < q_od_eu (2 * (n / 2)) := p_lt_q_od_eu (n / 2) hm4
  omega

end ParityBias
