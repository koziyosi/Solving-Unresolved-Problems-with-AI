import ParityBias.Partitions
import ParityBias.Conjecture10_1
import ParityBias.Conjecture10_3_1
import ParityBias.Conjecture10_1_Part2_Cert

namespace ParityBias

/-!
# Resolution of Conjecture 10.1 (Part 2) of Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934)

We prove that in Convention (A), for every odd integer `n > 15`:
  `q_{ed}^{ou, (A)}(n) > q_{od}^{eu, (A)}(n)`.

Structure of the proof (writing `n = 2 * m + 1`, `m ≥ 8`):
1. **Stripping bijections**:
   - `Q_{od}^{eu, (A)}(2m+1) ↔ O(m)`: pairs `(a, b)` with `a` unrestricted, `b` strict odd-length,
     all `a_i > b_j`, and `a.sum + b.sum + b.length / 2 = m`.
   - `Q_{ed}^{ou, (A)}(2m+1) ↔ E(m)`: pairs `(c, d)` with `c` unrestricted odd-length, `d` strict non-empty,
     all `c_i ≥ d_j`, and `c.sum + d.sum + c.length / 2 = m`.
2. **Main bijection `phiMain`**:
   Establishes an exact bijection between `O(m) \ Bad(m)` and `E(m) \ Unused(m)`, hence
     `q_{ed}^{ou, (A)}(2m+1) + |Bad(m)| = q_{od}^{eu, (A)}(2m+1) + |Unused(m)|`
   for every `m : Nat`.
3. **Small cases `8 ≤ m ≤ 187`**:
   Expresses `|Bad(m)|` and `|Unused_d(m)|` in terms of `pExact k s`, connected to the
   kernel-verified binary tree `qPartTree` in `Conjecture10_1_Part2_Cert.lean`.
4. **Asymptotic strict injection (`m ≥ 188`)**:
   An explicit invertible injection `mapAll : Bad(m) ↪ Unused(m)` combining an infinite
   gap-free tiling (all `u ≥ 4` and almost all `u ≤ 3`) with 8 pigeonhole gap-subtraction
   classes and a strict witness of `d`-length `6`.
-/

/-! ### Section 1: Convention (A) definition for `q_ed_ou_A` and stripping bijections -/

/-- `Q_{ed}^{ou, (A)}(n)`: non-unitary partitions of `n` with distinct even parts lying below
    unrestricted odd parts, containing at least one even part (Convention A). -/
def IsQEdOuA (n : Nat) (l : List Nat) : Prop :=
  IsQEdOu n l ∧ (∃ e ∈ l, e % 2 = 0)

def isQEdOuAB (l : List Nat) : Bool :=
  isQEdOuB l && l.any (fun x => x % 2 == 0)

theorem isQEdOuAB_eq_true_iff (l : List Nat) :
    isQEdOuAB l = true ↔
      (∀ x ∈ l, 2 ≤ x) ∧
      (l.filter (fun x => x % 2 == 0)).Nodup ∧
      (∀ o ∈ l, ∀ e ∈ l, o % 2 = 1 → e % 2 = 0 → o > e) ∧
      (∃ e ∈ l, e % 2 = 0) := by
  simp only [isQEdOuAB, Bool.and_eq_true, isQEdOuB_eq_true_iff, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩

/-- Counting function `q_{ed}^{ou, (A)}(n)`. -/
def q_ed_ou_A (n : Nat) : Nat :=
  ((partitions n).filter isQEdOuAB).length

theorem mem_filter_qEdOuA_iff (n : Nat) (l : List Nat) :
    l ∈ (partitions n).filter isQEdOuAB ↔ IsQEdOuA n l := by
  rw [List.mem_filter, mem_partitions_iff, isQEdOuAB_eq_true_iff, IsQEdOuA, IsQEdOu]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4⟩, h5⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

/-! #### Basic list helpers -/

private theorem length_eq_of_bij_on_nodup' {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {xs : List α} {ys : List β} (f : α → β) (g : β → α)
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hf : ∀ x ∈ xs, f x ∈ ys) (hg : ∀ y ∈ ys, g y ∈ xs)
    (hfg : ∀ x ∈ xs, g (f x) = x) (hgf : ∀ y ∈ ys, f (g y) = y) :
    xs.length = ys.length := by
  have h1 : xs.length ≤ ys.length :=
    length_le_of_inj_on_nodup f hxs hys hf (fun x1 hx1 x2 hx2 heq => by
      have := congrArg g heq; rw [hfg x1 hx1, hfg x2 hx2] at this; exact this)
  have h2 : ys.length ≤ xs.length :=
    length_le_of_inj_on_nodup g hys hxs hg (fun y1 hy1 y2 hy2 heq => by
      have := congrArg f heq; rw [hgf y1 hy1, hgf y2 hy2] at this; exact this)
  omega

private theorem length_lt_of_inj_with_witness {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {xs : List α} {ys : List β} (f : α → β) (w : β)
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hf : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2)
    (hw_mem : w ∈ ys) (hw_miss : ∀ x ∈ xs, f x ≠ w) :
    xs.length < ys.length := by
  let ys' := ys.filter (fun y => !(y == w))
  have hle : xs.length ≤ ys'.length := by
    apply length_le_of_inj_on_nodup f hxs (hys.filter _)
    · intro x hx
      rw [List.mem_filter]
      refine ⟨hf x hx, ?_⟩
      cases h : (f x == w)
      · rfl
      · exact absurd (beq_iff_eq.mp h) (hw_miss x hx)
    · exact hinj
  have hsplit : (ys.filter (fun y => y == w)).length + ys'.length = ys.length := by
    dsimp only [ys']
    have : ∀ l : List β, (l.filter (fun y => y == w)).length + (l.filter (fun y => !(y == w))).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        cases h : (a == w) <;> simp [h] <;> omega
    exact this ys
  have hw_in_filt : w ∈ ys.filter (fun y => y == w) := by
    rw [List.mem_filter]; exact ⟨hw_mem, beq_self_eq_true w⟩
  have hpos : 1 ≤ (ys.filter (fun y => y == w)).length := by
    cases h : ys.filter (fun y => y == w) with
    | nil => rw [h] at hw_in_filt; simp at hw_in_filt
    | cons _ _ => simp
  omega

private theorem length_filter_add_not' {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih => cases hp : p a <;> simp [hp] <;> omega

private theorem dropLast_append_getLast' {α : Type} :
    ∀ (l : List α) (h : l ≠ []), l.dropLast ++ [l.getLast h] = l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: tl, _ => congrArg (a :: ·) (dropLast_append_getLast' (b :: tl) (List.cons_ne_nil b tl))

private theorem strict_of_ge_nodup {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) (hnd : l.Nodup) :
    l.Pairwise (· > ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    have hpc := List.pairwise_cons.mp hpw
    have hnc := List.nodup_cons.mp hnd
    refine List.pairwise_cons.mpr ⟨?_, ih hpc.2 hnc.2⟩
    intro b hb
    have hge := hpc.1 b hb
    have hne : a ≠ b := fun h => hnc.1 (h ▸ hb)
    omega

private theorem filter_odd_append_even' {l : List Nat}
    (hpw : l.Pairwise (· ≥ ·))
    (hsep : ∀ o ∈ l, ∀ e ∈ l, o % 2 = 1 → e % 2 = 0 → o > e) :
    l.filter (fun x => x % 2 == 1) ++ l.filter (fun x => x % 2 == 0) = l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    have hsep_xs : ∀ o ∈ xs, ∀ e ∈ xs, o % 2 = 1 → e % 2 = 0 → o > e :=
      fun o ho e he => hsep o (List.mem_cons_of_mem _ ho) e (List.mem_cons_of_mem _ he)
    have hih := ih hpw_c.2 hsep_xs
    by_cases hx : x % 2 = 1
    · have h1 : (x % 2 == 1) = true := by simp [hx]
      have h0 : (x % 2 == 0) = false := by cases h : (x % 2 == 0); rfl; have := beq_iff_eq.mp h; omega
      simp only [List.filter_cons, h1, h0, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact congrArg (x :: ·) hih
    · have hx0 : x % 2 = 0 := by omega
      have h1 : (x % 2 == 1) = false := by cases h : (x % 2 == 1); rfl; have := beq_iff_eq.mp h; omega
      have h0 : (x % 2 == 0) = true := by simp [hx0]
      have hno_odd : xs.filter (fun y => y % 2 == 1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        cases h : (y % 2 == 1)
        · simp
        · exfalso
          have hy1 : y % 2 = 1 := beq_iff_eq.mp h
          have hgt := hsep y (List.mem_cons_of_mem _ hy) x (by simp) hy1 hx0
          have hge := hpw_c.1 y hy
          omega
      simp only [List.filter_cons, h1, h0, ↓reduceIte, Bool.false_eq_true, hno_odd, List.nil_append]
      rw [hno_odd, List.nil_append] at hih
      exact congrArg (x :: ·) hih

private theorem sum_map_double (l : List Nat) : (l.map (2 * ·)).sum = 2 * l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sum_map_two_mul_add_one' (l : List Nat) :
    (l.map (fun x => 2 * x + 1)).sum = 2 * l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem sum_map_div2 (l : List Nat) (h : ∀ x ∈ l, x % 2 = 0) :
    2 * (l.map (· / 2)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := h a (by simp)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega

private theorem sum_map_sub1_div2 (l : List Nat) (h : ∀ x ∈ l, x % 2 = 1) :
    2 * (l.map (fun x => (x - 1) / 2)).sum + l.length = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := h a (by simp)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]; omega

/-! #### Stripped spaces `O(m)` and `E(m)` -/

def IsO (m : Nat) (a b : List Nat) : Prop :=
  a.Pairwise (· ≥ ·) ∧ (∀ x ∈ a, 1 ≤ x) ∧
  b.Pairwise (· > ·) ∧ (∀ x ∈ b, 1 ≤ x) ∧ b.length % 2 = 1 ∧
  (∀ x ∈ a, ∀ y ∈ b, x > y) ∧
  a.sum + b.sum + b.length / 2 = m

def IsE (m : Nat) (c d : List Nat) : Prop :=
  c.Pairwise (· ≥ ·) ∧ (∀ x ∈ c, 1 ≤ x) ∧ c.length % 2 = 1 ∧
  d.Pairwise (· > ·) ∧ (∀ x ∈ d, 1 ≤ x) ∧ d ≠ [] ∧
  (∀ x ∈ c, ∀ y ∈ d, x ≥ y) ∧
  c.sum + d.sum + c.length / 2 = m

def stripO (l : List Nat) : List Nat × List Nat :=
  ((l.filter (fun x => x % 2 == 0)).map (· / 2),
   (l.filter (fun x => x % 2 == 1)).map (fun x => (x - 1) / 2))

def unstripO (p : List Nat × List Nat) : List Nat :=
  p.1.map (2 * ·) ++ p.2.map (fun x => 2 * x + 1)

def stripE (l : List Nat) : List Nat × List Nat :=
  ((l.filter (fun x => x % 2 == 1)).map (fun x => (x - 1) / 2),
   (l.filter (fun x => x % 2 == 0)).map (· / 2))

def unstripE (p : List Nat × List Nat) : List Nat :=
  p.1.map (fun x => 2 * x + 1) ++ p.2.map (2 * ·)

def oList (m : Nat) : List (List Nat × List Nat) :=
  ((partitions (2 * m + 1)).filter isQOdEuAB).map stripO

def eList (m : Nat) : List (List Nat × List Nat) :=
  ((partitions (2 * m + 1)).filter isQEdOuAB).map stripE

theorem oList_length (m : Nat) : (oList m).length = q_od_eu_A (2 * m + 1) := by
  simp [oList, q_od_eu_A]

theorem eList_length (m : Nat) : (eList m).length = q_ed_ou_A (2 * m + 1) := by
  simp [eList, q_ed_ou_A]

theorem unstripO_stripO {n : Nat} {l : List Nat} (hl : IsQOdEuA n l) :
    unstripO (stripO l) = l := by
  rcases hl with ⟨⟨⟨hpw, hpos, _⟩, hge2, _, hsep⟩, _⟩
  unfold unstripO stripO; dsimp only
  simp only [List.map_map]
  have h1 : (l.filter (fun x => x % 2 == 0)).map ((2 * ·) ∘ (· / 2)) = l.filter (fun x => x % 2 == 0) := by
    have := List.map_congr_left (l := l.filter (fun x => x % 2 == 0))
      (f := (2 * ·) ∘ (· / 2)) (g := id) (fun x hx => by
        have hx0 : x % 2 = 0 := by simpa using (List.mem_filter.mp hx).2
        dsimp only [Function.comp_def, id]; omega)
    rw [this, List.map_id]
  have h2 : (l.filter (fun x => x % 2 == 1)).map ((fun x => 2 * x + 1) ∘ (fun x => (x - 1) / 2)) =
      l.filter (fun x => x % 2 == 1) := by
    have := List.map_congr_left (l := l.filter (fun x => x % 2 == 1))
      (f := (fun x => 2 * x + 1) ∘ (fun x => (x - 1) / 2)) (g := id) (fun x hx => by
        have hx1 : x % 2 = 1 := by simpa using (List.mem_filter.mp hx).2
        dsimp only [Function.comp_def, id]; omega)
    rw [this, List.map_id]
  rw [h1, h2]
  exact filter_even_append_odd hpw hsep

theorem stripO_unstripO {m : Nat} {a b : List Nat} (_ : IsO m a b) :
    stripO (unstripO (a, b)) = (a, b) := by
  unfold stripO unstripO; dsimp only
  have hf0 : (a.map (2 * ·) ++ b.map (fun x => 2 * x + 1)).filter (fun x => x % 2 == 0) = a.map (2 * ·) := by
    rw [List.filter_append]
    have h1 : (a.map (2 * ·)).filter (fun x => x % 2 == 0) = a.map (2 * ·) :=
      List.filter_eq_self.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
    have h2 : (b.map (fun x => 2 * x + 1)).filter (fun x => x % 2 == 0) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
    rw [h1, h2, List.append_nil]
  have hf1 : (a.map (2 * ·) ++ b.map (fun x => 2 * x + 1)).filter (fun x => x % 2 == 1) = b.map (fun x => 2 * x + 1) := by
    rw [List.filter_append]
    have h1 : (a.map (2 * ·)).filter (fun x => x % 2 == 1) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
    have h2 : (b.map (fun x => 2 * x + 1)).filter (fun x => x % 2 == 1) = b.map (fun x => 2 * x + 1) :=
      List.filter_eq_self.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
    rw [h1, h2, List.nil_append]
  rw [hf0, hf1, List.map_map, List.map_map]
  apply Prod.ext
  · have := List.map_congr_left (l := a) (f := (· / 2) ∘ (2 * ·)) (g := id)
      (fun x _ => by dsimp only [Function.comp_def, id]; omega)
    rw [this, List.map_id]
  · have := List.map_congr_left (l := b) (f := (fun x => (x - 1) / 2) ∘ (fun x => 2 * x + 1)) (g := id)
      (fun x _ => by dsimp only [Function.comp_def, id]; omega)
    rw [this, List.map_id]

theorem unstripE_stripE {n : Nat} {l : List Nat} (hl : IsQEdOuA n l) :
    unstripE (stripE l) = l := by
  rcases hl with ⟨⟨⟨hpw, _, _⟩, _, _, hsep⟩, _⟩
  unfold unstripE stripE; dsimp only
  simp only [List.map_map]
  have h1 : (l.filter (fun x => x % 2 == 1)).map ((fun x => 2 * x + 1) ∘ (fun x => (x - 1) / 2)) =
      l.filter (fun x => x % 2 == 1) := by
    have := List.map_congr_left (l := l.filter (fun x => x % 2 == 1))
      (f := (fun x => 2 * x + 1) ∘ (fun x => (x - 1) / 2)) (g := id) (fun x hx => by
        have hx1 : x % 2 = 1 := by simpa using (List.mem_filter.mp hx).2
        dsimp only [Function.comp_def, id]; omega)
    rw [this, List.map_id]
  have h2 : (l.filter (fun x => x % 2 == 0)).map ((2 * ·) ∘ (· / 2)) = l.filter (fun x => x % 2 == 0) := by
    have := List.map_congr_left (l := l.filter (fun x => x % 2 == 0))
      (f := (2 * ·) ∘ (· / 2)) (g := id) (fun x hx => by
        have hx0 : x % 2 = 0 := by simpa using (List.mem_filter.mp hx).2
        dsimp only [Function.comp_def, id]; omega)
    rw [this, List.map_id]
  rw [h1, h2]
  exact filter_odd_append_even' hpw hsep

theorem stripE_unstripE {m : Nat} {c d : List Nat} (_ : IsE m c d) :
    stripE (unstripE (c, d)) = (c, d) := by
  unfold stripE unstripE; dsimp only
  have hf1 : (c.map (fun x => 2 * x + 1) ++ d.map (2 * ·)).filter (fun x => x % 2 == 1) = c.map (fun x => 2 * x + 1) := by
    rw [List.filter_append]
    have h1 : (c.map (fun x => 2 * x + 1)).filter (fun x => x % 2 == 1) = c.map (fun x => 2 * x + 1) :=
      List.filter_eq_self.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
    have h2 : (d.map (2 * ·)).filter (fun x => x % 2 == 1) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
    rw [h1, h2, List.append_nil]
  have hf0 : (c.map (fun x => 2 * x + 1) ++ d.map (2 * ·)).filter (fun x => x % 2 == 0) = d.map (2 * ·) := by
    rw [List.filter_append]
    have h1 : (c.map (fun x => 2 * x + 1)).filter (fun x => x % 2 == 0) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
    have h2 : (d.map (2 * ·)).filter (fun x => x % 2 == 0) = d.map (2 * ·) :=
      List.filter_eq_self.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
    rw [h1, h2, List.nil_append]
  rw [hf1, hf0, List.map_map, List.map_map]
  apply Prod.ext
  · have := List.map_congr_left (l := c) (f := (fun x => (x - 1) / 2) ∘ (fun x => 2 * x + 1)) (g := id)
      (fun x _ => by dsimp only [Function.comp_def, id]; omega)
    rw [this, List.map_id]
  · have := List.map_congr_left (l := d) (f := (· / 2) ∘ (2 * ·)) (g := id)
      (fun x _ => by dsimp only [Function.comp_def, id]; omega)
    rw [this, List.map_id]

theorem nodup_oList (m : Nat) : (oList m).Nodup := by
  unfold oList
  rw [List.Nodup, List.pairwise_map]
  have hall : ∀ l ∈ (partitions (2 * m + 1)).filter isQOdEuAB, IsQOdEuA (2 * m + 1) l :=
    fun l hl => (mem_filter_qOdEuA_iff _ l).mp hl
  have hnd2 := (nodup_partitions (2 * m + 1)).filter isQOdEuAB
  generalize (partitions (2 * m + 1)).filter isQOdEuAB = L at hall hnd2 ⊢
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    have hnc := List.nodup_cons.mp hnd2
    refine List.pairwise_cons.mpr ⟨?_, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hnc.2⟩
    intro b hb heq
    have h1 := unstripO_stripO (hall a (by simp))
    have h2 := unstripO_stripO (hall b (List.mem_cons_of_mem _ hb))
    have : a = b := by rw [← h1, ← h2, heq]
    exact hnc.1 (this ▸ hb)

theorem nodup_eList (m : Nat) : (eList m).Nodup := by
  unfold eList
  rw [List.Nodup, List.pairwise_map]
  have hall : ∀ l ∈ (partitions (2 * m + 1)).filter isQEdOuAB, IsQEdOuA (2 * m + 1) l :=
    fun l hl => (mem_filter_qEdOuA_iff _ l).mp hl
  have hnd2 := (nodup_partitions (2 * m + 1)).filter isQEdOuAB
  generalize (partitions (2 * m + 1)).filter isQEdOuAB = L at hall hnd2 ⊢
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    have hnc := List.nodup_cons.mp hnd2
    refine List.pairwise_cons.mpr ⟨?_, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hnc.2⟩
    intro b hb heq
    have h1 := unstripE_stripE (hall a (by simp))
    have h2 := unstripE_stripE (hall b (List.mem_cons_of_mem _ hb))
    have : a = b := by rw [← h1, ← h2, heq]
    exact hnc.1 (this ▸ hb)

theorem mem_oList_iff (m : Nat) (p : List Nat × List Nat) :
    p ∈ oList m ↔ IsO m p.1 p.2 := by
  rcases p with ⟨a, b⟩
  unfold oList
  rw [List.mem_map]
  constructor
  · rintro ⟨l, hl, hst⟩
    rw [mem_filter_qOdEuA_iff] at hl
    rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hge2, hnd_o, hsep⟩, _⟩
    have hsplit := filter_even_append_odd hpw hsep
    unfold stripO at hst
    rcases Prod.mk.inj hst with ⟨ha_eq, hb_eq⟩
    subst ha_eq; subst hb_eq
    have hev_all : ∀ x ∈ l.filter (fun x => x % 2 == 0), x % 2 = 0 :=
      fun x hx => by simpa using (List.mem_filter.mp hx).2
    have hod_all : ∀ x ∈ l.filter (fun x => x % 2 == 1), x % 2 = 1 :=
      fun x hx => by simpa using (List.mem_filter.mp hx).2
    have hpw_e : (l.filter (fun x => x % 2 == 0)).Pairwise (· ≥ ·) :=
      (List.pairwise_append.mp (hsplit ▸ hpw)).1
    have hpw_o : (l.filter (fun x => x % 2 == 1)).Pairwise (· > ·) :=
      strict_of_ge_nodup (List.pairwise_append.mp (hsplit ▸ hpw)).2.1 hnd_o
    have hsum_split : (l.filter (fun x => x % 2 == 0)).sum + (l.filter (fun x => x % 2 == 1)).sum = 2 * m + 1 := by
      have := congrArg List.sum hsplit; rw [List.sum_append, hsum] at this; exact this
    have hs1 := sum_map_div2 (l.filter (fun x => x % 2 == 0)) hev_all
    have hs2 := sum_map_sub1_div2 (l.filter (fun x => x % 2 == 1)) hod_all
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_map]; exact hpw_e.imp (fun h => by omega)
    · intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
      have := hge2 y (List.mem_filter.mp hy).1; have := hev_all y hy; omega
    · rw [List.pairwise_map]
      have hpw_o2 : ∀ x y, x ∈ l.filter (fun z => z % 2 == 1) → y ∈ l.filter (fun z => z % 2 == 1) → x > y → (x - 1) / 2 > (y - 1) / 2 := by
        intro x y hx hy hgt; have := hod_all x hx; have := hod_all y hy; omega
      clear hsum hsum_split hs1 hs2 hpw_e hsplit
      generalize l.filter (fun z => z % 2 == 1) = L at hod_all hpw_o hpw_o2 ⊢
      induction L with
      | nil => exact List.Pairwise.nil
      | cons u tl ih =>
        have hpc := List.pairwise_cons.mp hpw_o
        refine List.pairwise_cons.mpr ⟨?_, ih (fun z hz => hod_all z (List.mem_cons_of_mem _ hz)) hpc.2
          (fun x y hx hy => hpw_o2 x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))⟩
        intro v hv; exact hpw_o2 u v (by simp) (List.mem_cons_of_mem _ hv) (hpc.1 v hv)
    · intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
      have := hge2 y (List.mem_filter.mp hy).1; have := hod_all y hy; omega
    · simp only [List.length_map]; omega
    · intro x hx y hy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨e, he, rfl⟩; rcases hy with ⟨o, ho, rfl⟩
      have hgt := hsep e (List.mem_filter.mp he).1 o (List.mem_filter.mp ho).1 (hev_all e he) (hod_all o ho)
      have := hev_all e he; have := hod_all o ho; omega
    · simp only [List.length_map]; omega
  · intro ho
    refine ⟨unstripO (a, b), ?_, stripO_unstripO ho⟩
    rw [mem_filter_qOdEuA_iff]
    rcases ho with ⟨hpw_a, hpos_a, hpw_b, hpos_b, hblen, hsep, hsum⟩
    have hf1 : (unstripO (a, b)).filter (fun x => x % 2 == 1) = b.map (fun x => 2 * x + 1) := by
      unfold unstripO; rw [List.filter_append]
      have h1 : (a.map (2 * ·)).filter (fun x => x % 2 == 1) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
      have h2 : (b.map (fun x => 2 * x + 1)).filter (fun x => x % 2 == 1) = b.map (fun x => 2 * x + 1) :=
        List.filter_eq_self.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
      rw [h1, h2, List.nil_append]
    have hbne : b ≠ [] := by intro h; rw [h] at hblen; simp at hblen
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · unfold unstripO; rw [List.pairwise_append]
      refine ⟨by rw [List.pairwise_map]; exact hpw_a.imp (fun h => by omega),
              by rw [List.pairwise_map]; exact hpw_b.imp (fun h => by omega), ?_⟩
      intro x hx y hy; rw [List.mem_map] at hx hy
      rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
      have := hsep u hu v hv; omega
    · intro x hx; unfold unstripO at hx; rw [List.mem_append, List.mem_map, List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩; have := hpos_a u hu; omega; have := hpos_b v hv; omega
    · unfold unstripO; rw [List.sum_append, sum_map_double, sum_map_two_mul_add_one']; dsimp only at hblen hsum ⊢; omega
    · intro x hx; unfold unstripO at hx; rw [List.mem_append, List.mem_map, List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩; have := hpos_a u hu; omega; have := hpos_b v hv; omega
    · rw [hf1, List.Nodup, List.pairwise_map]
      exact hpw_b.imp (fun h => by omega)
    · intro e he o ho hev hod
      unfold unstripO at he ho; rw [List.mem_append, List.mem_map, List.mem_map] at he ho
      rcases he with ⟨u, hu, rfl⟩ | ⟨u, _, rfl⟩
      · rcases ho with ⟨v, _, rfl⟩ | ⟨v, hv, rfl⟩
        · omega
        · have := hsep u hu v hv; omega
      · omega
    · cases hb : b with
      | nil => exact absurd hb hbne
      | cons b0 _ =>
        exact ⟨2 * b0 + 1, by unfold unstripO; dsimp only; simp, by omega⟩

theorem mem_eList_iff (m : Nat) (p : List Nat × List Nat) :
    p ∈ eList m ↔ IsE m p.1 p.2 := by
  rcases p with ⟨c, d⟩
  unfold eList
  rw [List.mem_map]
  constructor
  · rintro ⟨l, hl, hst⟩
    rw [mem_filter_qEdOuA_iff] at hl
    rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hge2, hnd_e, hsep⟩, ⟨e0, he0, he0_ev⟩⟩
    have hsplit := filter_odd_append_even' hpw hsep
    unfold stripE at hst
    rcases Prod.mk.inj hst with ⟨hc_eq, hd_eq⟩
    subst hc_eq; subst hd_eq
    dsimp only
    have hod_all : ∀ x ∈ l.filter (fun x => x % 2 == 1), x % 2 = 1 :=
      fun x hx => by simpa using (List.mem_filter.mp hx).2
    have hev_all : ∀ x ∈ l.filter (fun x => x % 2 == 0), x % 2 = 0 :=
      fun x hx => by simpa using (List.mem_filter.mp hx).2
    have hpw_o : (l.filter (fun x => x % 2 == 1)).Pairwise (· ≥ ·) :=
      (List.pairwise_append.mp (hsplit ▸ hpw)).1
    have hpw_e : (l.filter (fun x => x % 2 == 0)).Pairwise (· > ·) :=
      strict_of_ge_nodup (List.pairwise_append.mp (hsplit ▸ hpw)).2.1 hnd_e
    have hsum_split : (l.filter (fun x => x % 2 == 1)).sum + (l.filter (fun x => x % 2 == 0)).sum = 2 * m + 1 := by
      have := congrArg List.sum hsplit; rw [List.sum_append, hsum] at this; exact this
    have hs1 := sum_map_sub1_div2 (l.filter (fun x => x % 2 == 1)) hod_all
    have hs2 := sum_map_div2 (l.filter (fun x => x % 2 == 0)) hev_all
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_map]; exact hpw_o.imp (fun h => by omega)
    · intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
      have := hge2 y (List.mem_filter.mp hy).1; have := hod_all y hy; omega
    · simp only [List.length_map]; omega
    · rw [List.pairwise_map]
      have hpw_e2 : ∀ x y, x ∈ l.filter (fun z => z % 2 == 0) → y ∈ l.filter (fun z => z % 2 == 0) → x > y → x / 2 > y / 2 := by
        intro x y hx hy hgt; have := hev_all x hx; have := hev_all y hy; omega
      clear hsum hsum_split hs1 hs2 hpw_o hsplit
      generalize l.filter (fun z => z % 2 == 0) = L at hev_all hpw_e hpw_e2 ⊢
      induction L with
      | nil => exact List.Pairwise.nil
      | cons u tl ih =>
        have hpc := List.pairwise_cons.mp hpw_e
        refine List.pairwise_cons.mpr ⟨?_, ih (fun z hz => hev_all z (List.mem_cons_of_mem _ hz)) hpc.2
          (fun x y hx hy => hpw_e2 x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))⟩
        intro v hv; exact hpw_e2 u v (by simp) (List.mem_cons_of_mem _ hv) (hpc.1 v hv)
    · intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
      have := hge2 y (List.mem_filter.mp hy).1; have := hev_all y hy; omega
    · intro hnil
      have he0_in : e0 ∈ l.filter (fun x => x % 2 == 0) := List.mem_filter.mpr ⟨he0, by simp [he0_ev]⟩
      have : e0 / 2 ∈ (l.filter (fun x => x % 2 == 0)).map (· / 2) := List.mem_map.mpr ⟨e0, he0_in, rfl⟩
      rw [hnil] at this; simp at this
    · intro x hx y hy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨o, ho, rfl⟩; rcases hy with ⟨e, he, rfl⟩
      have hgt := hsep o (List.mem_filter.mp ho).1 e (List.mem_filter.mp he).1 (hod_all o ho) (hev_all e he)
      have := hod_all o ho; have := hev_all e he; omega
    · simp only [List.length_map]; omega
  · intro he
    refine ⟨unstripE (c, d), ?_, stripE_unstripE he⟩
    rw [mem_filter_qEdOuA_iff]
    dsimp only at he
    rcases he with ⟨hpw_c, hpos_c, hclen, hpw_d, hpos_d, hdne, hsep, hsum⟩
    have hf0 : (unstripE (c, d)).filter (fun x => x % 2 == 0) = d.map (2 * ·) := by
      unfold unstripE; rw [List.filter_append]
      have h1 : (c.map (fun x => 2 * x + 1)).filter (fun x => x % 2 == 0) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
      have h2 : (d.map (2 * ·)).filter (fun x => x % 2 == 0) = d.map (2 * ·) :=
        List.filter_eq_self.mpr (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; simp)
      rw [h1, h2, List.nil_append]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · unfold unstripE; rw [List.pairwise_append]
      refine ⟨by rw [List.pairwise_map]; exact hpw_c.imp (fun h => by omega),
              by rw [List.pairwise_map]; exact hpw_d.imp (fun h => by omega), ?_⟩
      intro x hx y hy; rw [List.mem_map] at hx hy
      rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
      have := hsep u hu v hv; omega
    · intro x hx; unfold unstripE at hx; rw [List.mem_append, List.mem_map, List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩; have := hpos_c u hu; omega; have := hpos_d v hv; omega
    · unfold unstripE; rw [List.sum_append, sum_map_two_mul_add_one', sum_map_double]; dsimp only at hclen hsum ⊢; omega
    · intro x hx; unfold unstripE at hx; rw [List.mem_append, List.mem_map, List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩; have := hpos_c u hu; omega; have := hpos_d v hv; omega
    · rw [hf0, List.Nodup, List.pairwise_map]
      exact hpw_d.imp (fun h => by omega)
    · intro o ho e he hod hev
      unfold unstripE at ho he; rw [List.mem_append, List.mem_map, List.mem_map] at ho he
      rcases ho with ⟨u, hu, rfl⟩ | ⟨u, _, rfl⟩
      · rcases he with ⟨v, _, rfl⟩ | ⟨v, hv, rfl⟩
        · omega
        · have := hsep u hu v hv; omega
      · omega
    · cases hd : d with
      | nil => exact absurd hd hdne
      | cons d0 _ =>
        exact ⟨2 * d0, by unfold unstripE; dsimp only; simp, by omega⟩

/-! ### Section 2: Main bijection `phiMain` (`O(m) \ Bad(m) ↔ E(m) \ Unused(m)`) -/

def isBadPair (p : List Nat × List Nat) : Bool :=
  decide (p.1.length % 2 = 0 ∧ p.2.length = 1)

def isUnusedPair (p : List Nat × List Nat) : Bool :=
  let v := p.1.length / 2
  let t := p.2.length
  if v = 0 then decide (p.1.headD 0 - p.2.headD 0 ≤ t / 2)
  else decide (p.1[0]! - p.1[1]! ≤ v + (t - 1) / 2)

def badList (m : Nat) : List (List Nat) :=
  ((oList m).filter isBadPair).map (fun p => p.1 ++ p.2)

def unusedList (m : Nat) : List (List Nat × List Nat) :=
  (eList m).filter isUnusedPair

theorem nodup_unusedList (m : Nat) : (unusedList m).Nodup :=
  (nodup_eList m).filter _

theorem mem_unusedList_iff (m : Nat) (p : List Nat × List Nat) :
    p ∈ unusedList m ↔ IsE m p.1 p.2 ∧ isUnusedPair p = true := by
  unfold unusedList; rw [List.mem_filter, mem_eList_iff]

def IsBad (m : Nat) (l : List Nat) : Prop :=
  IsPartition m l ∧ l.length % 2 = 1 ∧
  ∀ (h : l ≠ []), ∀ x ∈ l.dropLast, x > l.getLast h

theorem badList_length (m : Nat) : (badList m).length = ((oList m).filter isBadPair).length := by
  simp [badList]

theorem nodup_badList (m : Nat) : (badList m).Nodup := by
  unfold badList
  rw [List.Nodup, List.pairwise_map]
  have hall : ∀ p ∈ (oList m).filter isBadPair, p.2.length = 1 := fun p hp => by
    rw [List.mem_filter] at hp; exact (decide_eq_true_eq.mp hp.2).2
  have hnd := (nodup_oList m).filter isBadPair
  generalize (oList m).filter isBadPair = L at hall hnd ⊢
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    have hnc := List.nodup_cons.mp hnd
    refine List.pairwise_cons.mpr ⟨?_, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hnc.2⟩
    intro b hb heq
    have ha1 := hall a (by simp)
    have hb1 := hall b (List.mem_cons_of_mem _ hb)
    have h1 := List.append_inj_left' heq (ha1.trans hb1.symm)
    have h2 := List.append_inj_right' heq (ha1.trans hb1.symm)
    have hab : a = b := Prod.ext h1 h2
    exact hnc.1 (hab ▸ hb)

theorem mem_badList_iff (m : Nat) (l : List Nat) :
    l ∈ badList m ↔ IsBad m l := by
  unfold badList
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    rw [List.mem_filter, mem_oList_iff] at hp
    dsimp only at hp ⊢
    rcases hp with ⟨⟨hpw_a, hpos_a, hpw_b, hpos_b, _, hsep, hsum⟩, hbad⟩
    simp only [isBadPair, decide_eq_true_eq] at hbad
    cases b with
    | nil => simp at hbad
    | cons b0 tl =>
      cases tl with
      | cons _ _ => simp at hbad
      | nil =>
        have hlen_sum : (a ++ [b0]).length = a.length + 1 := by simp
        refine ⟨⟨List.pairwise_append.mpr ⟨hpw_a, by simp, fun x hx y hy => by
                  simp at hy; rw [hy]; exact Nat.le_of_lt (hsep x hx b0 (by simp))⟩,
                 fun x hx => by rw [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | heq; exact hpos_a x hx; rw [heq]; exact hpos_b b0 (by simp),
                 by simp at hsum ⊢; omega⟩,
                by omega, ?_⟩
        intro hne x hx
        have hdl : (a ++ [b0]).dropLast = a := by simp [List.dropLast_append_of_ne_nil]
        have hgl : (a ++ [b0]).getLast hne = b0 := by simp
        rw [hdl] at hx; rw [hgl]
        exact hsep x hx b0 (by simp)
  · rintro ⟨⟨hpw, hpos, hsum⟩, hlen, hlast_lt⟩
    have hne : l ≠ [] := by intro h; subst h; simp at hlen
    have hdl := dropLast_append_getLast' l hne
    refine ⟨(l.dropLast, [l.getLast hne]), ?_, hdl⟩
    rw [List.mem_filter, mem_oList_iff]
    dsimp only
    have hdl_len : l.dropLast.length + 1 = l.length := by
      have := congrArg List.length hdl; simp only [List.length_append, List.length_singleton] at this; exact this
    refine ⟨⟨(List.pairwise_append.mp (hdl ▸ hpw)).1,
             fun x hx => hpos x (hdl ▸ List.mem_append_left _ hx),
             by simp,
             fun x hx => by simp at hx; rw [hx]; exact hpos _ (List.getLast_mem hne),
             by simp,
             fun x hx y hy => by simp at hy; rw [hy]; exact hlast_lt hne x hx,
             by have hs := congrArg List.sum hdl; simp only [List.sum_append, List.sum_singleton, hsum] at hs; simp only [List.sum_singleton, List.length_singleton]; omega⟩,
            by simp only [isBadPair, decide_eq_true_eq, List.length_singleton]; exact ⟨by omega, trivial⟩⟩

def phiMain (p : List Nat × List Nat) : List Nat × List Nat :=
  let a := p.1
  let b := p.2
  let r := b.length / 2
  let u := a.length / 2
  if a.length % 2 = 1 then
    match a with
    | [] => ([], [])
    | a0 :: aRest => ((a0 + u + r) :: aRest.map (· - 1), b)
  else
    match b with
    | [] => ([], [])
    | b0 :: bRest =>
      match a with
      | [] => ([b0 + r], bRest)
      | a0 :: aRest => ((a0 + u + r - 1) :: (aRest.map (· - 1) ++ [b0]), bRest)

def phiMainInv (p : List Nat × List Nat) : List Nat × List Nat :=
  let c := p.1
  let d := p.2
  let v := c.length / 2
  let t := d.length
  let r := t / 2
  if t % 2 = 1 then
    match c with
    | [] => ([], [])
    | c0 :: cRest => ((c0 - v - r) :: cRest.map (· + 1), d)
  else
    match c with
    | [] => ([], [])
    | c0 :: cRest =>
      if v = 0 then ([], (c0 - r) :: d)
      else
        if h : cRest = [] then ([], [])
        else ((c0 + 1 - v - r) :: cRest.dropLast.map (· + 1), cRest.getLast h :: d)

private theorem sum_map_sub1 {l : List Nat} (h : ∀ x ∈ l, 1 ≤ x) :
    (l.map (· - 1)).sum + l.length = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := h a (by simp)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem sum_map_add1 (l : List Nat) :
    (l.map (· + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem phiMain_props {m : Nat} {a b : List Nat}
    (ho : IsO m a b) (hnb : isBadPair (a, b) = false) :
    IsE m (phiMain (a, b)).1 (phiMain (a, b)).2 ∧
    isUnusedPair (phiMain (a, b)) = false ∧
    phiMainInv (phiMain (a, b)) = (a, b) := by
  rcases ho with ⟨hpw_a, hpos_a, hpw_b, hpos_b, hblen, hsep, hsum⟩
  have hnb' : ¬ (a.length % 2 = 0 ∧ b.length = 1) := by
    unfold isBadPair at hnb; rw [decide_eq_false_iff_not] at hnb; exact hnb
  have hbne : b ≠ [] := by intro h; rw [h] at hblen; simp at hblen
  unfold phiMain; dsimp only
  by_cases ha_odd : a.length % 2 = 1
  · simp only [ha_odd, ↓reduceIte]
    cases a with
    | nil => simp at ha_odd
    | cons a0 aRest =>
      have hpw_ac := List.pairwise_cons.mp hpw_a
      have hge2_rest : ∀ x ∈ aRest, 2 ≤ x := fun x hx => by
        cases hb : b with
        | nil => exact absurd hb hbne
        | cons b0 _ =>
          have h1 := hsep x (List.mem_cons_of_mem _ hx) b0 (by rw [hb]; simp)
          have h2 := hpos_b b0 (by rw [hb]; simp); omega
      have hge1_rest : ∀ x ∈ aRest, 1 ≤ x := fun x hx => by have := hge2_rest x hx; omega
      have hsub := sum_map_sub1 hge1_rest
      have hlen_u : (a0 :: aRest).length / 2 = aRest.length / 2 := by simp at ha_odd ⊢; omega
      have hlen_rest_ev : aRest.length % 2 = 0 := by simp at ha_odd; omega
      have hsum_c : (a0 + (a0 :: aRest).length / 2 + b.length / 2) + (aRest.map (· - 1)).sum + b.sum +
          ((a0 + (a0 :: aRest).length / 2 + b.length / 2) :: aRest.map (· - 1)).length / 2 = m := by
        simp only [List.length_cons, List.length_map, List.sum_cons] at hsum ⊢; omega
      refine ⟨⟨?_, ?_, ?_, hpw_b, hpos_b, hbne, ?_, ?_⟩, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, by rw [List.pairwise_map]; exact hpw_ac.2.imp (fun h => by omega)⟩
        intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
        have := hpw_ac.1 x hx; omega
      · intro x hx; simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨y, hy, rfl⟩
        · have := hpos_a a0 (by simp); omega
        · have := hge2_rest y hy; omega
      · simp; omega
      · intro x hx y hy
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨z, hz, rfl⟩
        · have := hsep a0 (by simp) y hy; omega
        · have := hsep z (List.mem_cons_of_mem _ hz) y hy; omega
      · simpa only [List.sum_cons] using hsum_c
      · unfold isUnusedPair; dsimp only
        cases aRest with
        | nil =>
          simp only [List.map_nil, List.length_singleton, show (1 : Nat) / 2 = 0 by decide, ↓reduceIte, List.headD_cons, decide_eq_false_iff_not]
          cases hb : b with
          | nil => exact absurd hb hbne
          | cons b0 btl =>
            have := hsep a0 (by simp) b0 (by rw [hb]; simp)
            simp only [List.headD_cons]; omega
        | cons a1 aRest' =>
          have hv_pos : (aRest'.length + 1 + 1) / 2 ≠ 0 := by omega
          simp only [List.length_cons, List.length_map, hv_pos, ↓reduceIte, List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ, decide_eq_false_iff_not]
          have ha01 : a0 ≥ a1 := hpw_ac.1 a1 (by simp)
          have ha1_2 : 2 ≤ a1 := hge2_rest a1 (by simp)
          omega
      · unfold phiMainInv; dsimp only
        simp only [hblen, ↓reduceIte, List.length_cons, List.length_map, List.map_map]
        apply Prod.ext
        · dsimp only; congr 1
          · omega
          · have := List.map_congr_left (l := aRest) (f := (· + 1) ∘ (· - 1)) (g := id)
              (fun x hx => by have := hge1_rest x hx; dsimp only [Function.comp_def, id]; omega)
            rw [this, List.map_id]
        · rfl
  · simp only [ha_odd, ↓reduceIte]
    have ha_ev : a.length % 2 = 0 := by omega
    have hb_ge3 : 3 ≤ b.length := by
      have : b.length ≠ 1 := fun h => hnb' ⟨ha_ev, h⟩
      omega
    cases b with
    | nil => exact absurd rfl hbne
    | cons b0 bRest =>
      have hpw_bc := List.pairwise_cons.mp hpw_b
      have hbRest_ne : bRest ≠ [] := by intro h; subst h; simp at hb_ge3
      have hbRest_ev : bRest.length % 2 = 0 := by simp at hblen; omega
      have hbr_pos : 1 ≤ (b0 :: bRest).length / 2 := by simp at hb_ge3 ⊢; omega
      cases a with
      | nil =>
        refine ⟨⟨by simp, fun x hx => by simp at hx; subst hx; have := hpos_b b0 (by simp); omega, by simp,
                 hpw_bc.2, fun x hx => hpos_b x (List.mem_cons_of_mem _ hx), hbRest_ne, ?_, ?_⟩, ?_, ?_⟩
        · intro x hx y hy; simp at hx; subst hx; have := hpw_bc.1 y hy; omega
        · simp at hsum ⊢; omega
        · unfold isUnusedPair; dsimp only
          simp only [List.length_singleton, show (1 : Nat) / 2 = 0 by decide, ↓reduceIte, List.headD_cons]
          cases hbr : bRest with
          | nil => exact absurd hbr hbRest_ne
          | cons b1 btl =>
            have hgt := hpw_bc.1 b1 (by rw [hbr]; simp)
            rw [hbr] at hbRest_ev
            have hnot : ¬ b0 + (b0 :: b1 :: btl).length / 2 - b1 ≤ (b1 :: btl).length / 2 := by
              simp only [List.length_cons] at hbRest_ev ⊢; omega
            exact decide_eq_false hnot
        · unfold phiMainInv; dsimp only
          have hne1 : ¬ bRest.length % 2 = 1 := by omega
          simp only [hne1, ↓reduceIte, List.length_singleton, show (1 : Nat) / 2 = 0 by decide]
          apply Prod.ext; rfl
          dsimp only; congr 1; simp only [List.length_cons]; omega
      | cons a0 aRest =>
        have hpw_ac := List.pairwise_cons.mp hpw_a
        have haRest_ne : aRest ≠ [] := by intro h; subst h; simp at ha_ev
        have hge2_rest : ∀ x ∈ aRest, 2 ≤ x := fun x hx => by
          have h1 := hsep x (List.mem_cons_of_mem _ hx) b0 (by simp)
          have h2 := hpos_b b0 (by simp); omega
        have hge1_rest : ∀ x ∈ aRest, 1 ≤ x := fun x hx => by have := hge2_rest x hx; omega
        have hsub := sum_map_sub1 hge1_rest
        have hu_pos : 1 ≤ (a0 :: aRest).length / 2 := by
          cases aRest with | nil => exact absurd rfl haRest_ne | cons _ _ => simp; omega
        have hc_len : ((a0 + (a0 :: aRest).length / 2 + (b0 :: bRest).length / 2 - 1) :: (aRest.map (· - 1) ++ [b0])).length =
            (a0 :: aRest).length + 1 := by simp
        refine ⟨⟨?_, ?_, ?_, hpw_bc.2, fun x hx => hpos_b x (List.mem_cons_of_mem _ hx), hbRest_ne, ?_, ?_⟩, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
          · intro y hy; rw [List.mem_append, List.mem_map, List.mem_singleton] at hy
            rcases hy with ⟨x, hx, rfl⟩ | heq
            · have := hpw_ac.1 x hx; omega
            · rw [heq]; have := hsep a0 (by simp) b0 (by simp); omega
          · rw [List.pairwise_append]
            refine ⟨by rw [List.pairwise_map]; exact hpw_ac.2.imp (fun h => by omega), by simp, ?_⟩
            intro x hx y hy; rw [List.mem_map] at hx; simp at hy; rw [hy]
            rcases hx with ⟨z, hz, rfl⟩
            have := hsep z (List.mem_cons_of_mem _ hz) b0 (by simp); omega
        · intro x hx
          simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | ⟨y, hy, rfl⟩ | heq
          · have := hpos_a a0 (by simp); omega
          · have := hge2_rest y hy; omega
          · rw [heq]; exact hpos_b b0 (by simp)
        · rw [hc_len]; omega
        · intro x hx y hy
          simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | ⟨z, hz, rfl⟩ | heq
          · have := hsep a0 (by simp) y (List.mem_cons_of_mem _ hy); omega
          · have := hsep z (List.mem_cons_of_mem _ hz) y (List.mem_cons_of_mem _ hy); omega
          · rw [heq]; exact Nat.le_of_lt (hpw_bc.1 y hy)
        · rw [hc_len, List.sum_cons, List.sum_append, List.sum_singleton]
          simp only [List.sum_cons, List.length_cons] at hsum ha_ev hblen ⊢; omega
        · unfold isUnusedPair; dsimp only
          rw [hc_len]
          have hv_pos : ((a0 :: aRest).length + 1) / 2 ≠ 0 := by omega
          simp only [hv_pos, ↓reduceIte, List.getElem!_cons_zero, List.getElem!_cons_succ, decide_eq_false_iff_not]
          cases aRest with
          | nil => exact absurd rfl haRest_ne
          | cons a1 aRest' =>
            simp only [List.map_cons, List.cons_append, List.getElem!_cons_zero]
            have ha01 : a0 ≥ a1 := hpw_ac.1 a1 (by simp)
            have ha1_2 : 2 ≤ a1 := hge2_rest a1 (by simp)
            simp only [List.length_cons] at ha_ev hb_ge3 ⊢; omega
        · unfold phiMainInv; dsimp only
          rw [hc_len]
          have hne1 : ¬ bRest.length % 2 = 1 := by omega
          have hv_pos : ((a0 :: aRest).length + 1) / 2 ≠ 0 := by omega
          have hne_app : aRest.map (· - 1) ++ [b0] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil b0 [])
          simp only [hne1, hv_pos, hne_app, ↓reduceIte, ↓reduceDIte]
          apply Prod.ext
          · dsimp only
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b0 []), List.dropLast_singleton, List.append_nil, List.map_map]
            congr 1
            · simp only [List.length_cons] at ha_ev hblen ⊢; omega
            · have := List.map_congr_left (l := aRest) (f := (· + 1) ∘ (· - 1)) (g := id)
                (fun x hx => by have := hge1_rest x hx; dsimp only [Function.comp_def, id]; omega)
              rw [this, List.map_id]
          · dsimp only
            congr 1; simp

theorem main_gap_ineq (m : Nat) :
    q_od_eu_A (2 * m + 1) + (unusedList m).length ≤ q_ed_ou_A (2 * m + 1) + (badList m).length := by
  have ho_split := length_filter_add_not' (oList m) isBadPair
  have he_split := length_filter_add_not' (eList m) isUnusedPair
  have hle : ((oList m).filter (fun p => !isBadPair p)).length ≤
      ((eList m).filter (fun p => !isUnusedPair p)).length := by
    apply length_le_of_inj_on_nodup phiMain ((nodup_oList m).filter _) ((nodup_eList m).filter _)
    · intro p hp
      rcases p with ⟨a, b⟩
      rw [List.mem_filter, mem_oList_iff] at hp
      have hnb : isBadPair (a, b) = false := by cases h : isBadPair (a, b) <;> simp [h] at hp ⊢
      have hpr := phiMain_props hp.1 hnb
      rw [List.mem_filter, mem_eList_iff]
      exact ⟨hpr.1, by simp [hpr.2.1]⟩
    · intro p1 hp1 p2 hp2 heq
      rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
      rw [List.mem_filter, mem_oList_iff] at hp1 hp2
      have hnb1 : isBadPair (a1, b1) = false := by cases h : isBadPair (a1, b1) <;> simp [h] at hp1 ⊢
      have hnb2 : isBadPair (a2, b2) = false := by cases h : isBadPair (a2, b2) <;> simp [h] at hp2 ⊢
      have h1 := (phiMain_props hp1.1 hnb1).2.2
      have h2 := (phiMain_props hp2.1 hnb2).2.2
      rw [← h1, ← h2, heq]
  rw [oList_length] at ho_split
  rw [eList_length] at he_split
  rw [badList_length]
  change q_od_eu_A (2 * m + 1) + ((eList m).filter isUnusedPair).length ≤
    q_ed_ou_A (2 * m + 1) + ((oList m).filter isBadPair).length
  omega

/-! ### Section 3: Small cases `8 ≤ m ≤ 187` via `Conjecture10_1_Part2_Cert` -/

def partExactList (k s : Nat) : List (List Nat) :=
  (partitions s).filter (fun l => decide (l.length = k))

def pExact (k s : Nat) : Nat := (partExactList k s).length

theorem nodup_partExactList (k s : Nat) : (partExactList k s).Nodup :=
  (nodup_partitions s).filter _

theorem mem_partExactList_iff (k s : Nat) (l : List Nat) :
    l ∈ partExactList k s ↔ IsPartition s l ∧ l.length = k := by
  unfold partExactList; rw [List.mem_filter, mem_partitions_iff, decide_eq_true_eq]

private theorem sum_ge_length {l : List Nat} (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := h a (by simp)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]; omega

theorem pExact_zero (s : Nat) : pExact 0 s = if s = 0 then 1 else 0 := by
  unfold pExact
  cases s with
  | zero => simp [partExactList, partitions, partitionsAux]
  | succ s' =>
    have hnil : partExactList 0 (s' + 1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl; rw [mem_partExactList_iff] at hl
      cases l with
      | nil => have := hl.1.2.2; simp at this
      | cons _ _ => have := hl.2; simp at this
    simp [hnil]

theorem pExact_lt (k s : Nat) (h : s < k) : pExact k s = 0 := by
  unfold pExact
  have hnil : partExactList k s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl; rw [mem_partExactList_iff] at hl
    have hge := sum_ge_length hl.1.2.1
    rw [hl.1.2.2, hl.2] at hge; omega
  simp [hnil]

theorem pExact_rec (k s : Nat) :
    pExact (k + 1) (s + 1) =
      pExact k s + (if k + 1 ≤ s + 1 then pExact (k + 1) (s + 1 - (k + 1)) else 0) := by
  unfold pExact
  have hsplit := length_filter_add_not' (partExactList (k + 1) (s + 1)) (fun l => decide (l.getLast? = some 1))
  have h1 : ((partExactList (k + 1) (s + 1)).filter (fun l => decide (l.getLast? = some 1))).length =
      (partExactList k s).length := by
    apply length_eq_of_bij_on_nodup' (fun l => l.dropLast) (fun l => l ++ [1])
      ((nodup_partExactList _ _).filter _) (nodup_partExactList _ _)
    · intro l hl
      rw [List.mem_filter, mem_partExactList_iff, decide_eq_true_eq] at hl
      rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hlen⟩, hgl⟩
      have hne : l ≠ [] := by intro h; subst h; simp at hgl
      have hgl_eq : l.getLast hne = 1 := by
        have := List.getLast?_eq_some_getLast hne; rw [hgl] at this; exact (Option.some.inj this).symm
      have hdl := dropLast_append_getLast' l hne; rw [hgl_eq] at hdl
      rw [mem_partExactList_iff]
      refine ⟨⟨(List.pairwise_append.mp (hdl ▸ hpw)).1,
               fun x hx => hpos x (hdl ▸ List.mem_append_left _ hx),
               by have := congrArg List.sum hdl; simp [hsum] at this; omega⟩,
              by have := congrArg List.length hdl; simp only [List.length_append, List.length_singleton, hlen] at this; omega⟩
    · intro l hl
      rw [mem_partExactList_iff] at hl
      rcases hl with ⟨⟨hpw, hpos, hsum⟩, hlen⟩
      rw [List.mem_filter, mem_partExactList_iff, decide_eq_true_eq]
      refine ⟨⟨⟨List.pairwise_append.mpr ⟨hpw, by simp, fun x hx y hy => by simp at hy; subst hy; exact hpos x hx⟩,
                fun x hx => by rw [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact hpos x hx; omega,
                by simp [hsum]⟩,
               by simp [hlen]⟩,
              by simp [List.getLast?_append]⟩
    · intro l hl
      rw [List.mem_filter, mem_partExactList_iff, decide_eq_true_eq] at hl
      have hne : l ≠ [] := by intro h; subst h; simp at hl
      have hgl_eq : l.getLast hne = 1 := by
        have := List.getLast?_eq_some_getLast hne; rw [hl.2] at this; exact (Option.some.inj this).symm
      have hdl := dropLast_append_getLast' l hne; rw [hgl_eq] at hdl; exact hdl
    · intro l _; simp [List.dropLast_append_of_ne_nil]
  have h2 : ((partExactList (k + 1) (s + 1)).filter (fun l => !decide (l.getLast? = some 1))).length =
      if k + 1 ≤ s + 1 then (partExactList (k + 1) (s + 1 - (k + 1))).length else 0 := by
    by_cases hle : k + 1 ≤ s + 1
    · simp only [hle, ↓reduceIte]
      apply length_eq_of_bij_on_nodup' (fun l => l.map (· - 1)) (fun l => l.map (· + 1))
        ((nodup_partExactList _ _).filter _) (nodup_partExactList _ _)
      · intro l hl
        rw [List.mem_filter, mem_partExactList_iff] at hl
        rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hlen⟩, hne1⟩
        have hne : l ≠ [] := by intro h; subst h; simp at hlen
        have hgl_ne : l.getLast hne ≠ 1 := by
          intro h; have : l.getLast? = some 1 := by rw [List.getLast?_eq_some_getLast hne, h]
          simp [this] at hne1
        have hdl := dropLast_append_getLast' l hne
        have hge2 : ∀ x ∈ l, 2 ≤ x := fun x hx => by
          have hpw' := hpw; rw [← hdl] at hpw'
          have hge_last : x ≥ l.getLast hne := by
            rw [← hdl, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact (List.pairwise_append.mp hpw').2.2 x hx _ (List.mem_singleton_self _)
            · exact Nat.le_refl _
          have := hpos _ (List.getLast_mem hne); omega
        have hsub := sum_map_sub1 (fun x hx => by have := hge2 x hx; omega)
        rw [mem_partExactList_iff]
        refine ⟨⟨by rw [List.pairwise_map]; exact hpw.imp (fun h => by omega),
                 fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hge2 y hy; omega,
                 by omega⟩,
                by simp [hlen]⟩
      · intro l hl
        rw [mem_partExactList_iff] at hl
        rcases hl with ⟨⟨hpw, hpos, hsum⟩, hlen⟩
        have hadd := sum_map_add1 l
        rw [List.mem_filter, mem_partExactList_iff]
        refine ⟨⟨⟨by rw [List.pairwise_map]; exact hpw.imp (fun h => by omega),
                  fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hpos y hy; omega,
                  by omega⟩,
                 by simp [hlen]⟩, ?_⟩
        have hne : l ≠ [] := by intro h; subst h; simp at hlen
        have hgl_pos : 1 ≤ l.getLast hne := hpos _ (List.getLast_mem hne)
        have hne0 : l.getLast? ≠ some 0 := by
          rw [List.getLast?_eq_some_getLast hne]; intro h; have := Option.some.inj h; omega
        simp [hne0]
      · intro l hl
        rw [List.mem_filter, mem_partExactList_iff] at hl
        simp only [List.map_map]
        have := List.map_congr_left (l := l) (f := (· + 1) ∘ (· - 1)) (g := id)
          (fun x hx => by have := hl.1.1.2.1 x hx; dsimp only [Function.comp_def, id]; omega)
        rw [this, List.map_id]
      · intro l _
        simp only [List.map_map]
        have := List.map_congr_left (l := l) (f := (· - 1) ∘ (· + 1)) (g := id)
          (fun x _ => by dsimp only [Function.comp_def, id]; omega)
        rw [this, List.map_id]
    · simp only [hle, ↓reduceIte]
      have hnil : (partExactList (k + 1) (s + 1)).filter (fun l => !decide (l.getLast? = some 1)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl; rw [List.mem_filter, mem_partExactList_iff] at hl
        have hge := sum_ge_length hl.1.1.2.1
        rw [hl.1.1.2.2, hl.1.2] at hge; omega
      simp [hnil]
  omega

theorem pExact_eq_of_gt (k r : Nat) (h : r ≤ k) : pExact k (k + r) = pExact r (r + r) := by
  induction k with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; rfl
  | succ k' ih =>
    by_cases heq : r = k' + 1
    · subst heq; rfl
    · have hlt : r < k' + 1 := by omega
      have hrec := pExact_rec k' (k' + r)
      have heq1 : k' + r + 1 = k' + 1 + r := by omega
      rw [heq1] at hrec
      have hle : k' + 1 ≤ k' + 1 + r := by omega
      simp only [hle, ↓reduceIte, show k' + 1 + r - (k' + 1) = r by omega] at hrec
      rw [pExact_lt (k' + 1) r hlt, Nat.add_zero] at hrec
      rw [hrec, Nat.add_zero, ih (by omega)]

theorem qPartGet_eq (k r : Nat) (hk : k ≤ 74) (hkr : k + r ≤ 186) :
    qPartGet k r = pExact k (k + r) := by
  suffices ∀ N k r, k + r < N → k ≤ 74 → k + r ≤ 186 → qPartGet k r = pExact k (k + r) from
    this (k + r + 1) k r (by omega) hk hkr
  intro N
  induction N with
  | zero => intro k r h; omega
  | succ N' ih =>
    intro k r hlt hk hkr
    have hchk := checkQPart_all k r hk hkr
    unfold checkQPartCell at hchk
    have hd : (k * 192 + r) / 192 = k := by omega
    have hrm : (k * 192 + r) % 192 = r := by omega
    have hbd : (decide (k > 74) || decide (k + r > 186)) = false := by
      have h1 : ¬ k > 74 := by omega
      have h2 : ¬ k + r > 186 := by omega
      simp [h1, h2]
    simp only [hd, hrm, hbd, Bool.false_eq_true, ↓reduceIte] at hchk
    cases k with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hchk
      rw [hchk, Nat.zero_add, pExact_zero]
    | succ k' =>
      have hnz : (k' + 1 == 0) = false := by simp
      simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hrk : r < k' + 1
      · simp only [hrk, ↓reduceIte, beq_iff_eq] at hchk
        rw [hchk, ih r r (by omega) (by omega) (by omega), pExact_eq_of_gt (k' + 1) r (by omega)]
      · simp only [hrk, ↓reduceIte, beq_iff_eq, Nat.add_sub_cancel] at hchk
        have hrec := pExact_rec k' (k' + r)
        have hle : k' + 1 ≤ k' + r + 1 := by omega
        simp only [hle, ↓reduceIte] at hrec
        have heq1 : k' + r + 1 = k' + 1 + r := by omega
        have heq2 : k' + 1 + r - (k' + 1) = k' + 1 + (r - (k' + 1)) := by omega
        rw [heq1, heq2] at hrec
        rw [hchk, ih k' r (by omega) (by omega) (by omega),
            ih (k' + 1) (r - (k' + 1)) (by omega) hk (by omega), ← hrec]

theorem pExactCert_eq (k s : Nat) (hs : s ≤ 186) (hbd : k ≤ 74 ∨ s - k ≤ 74) :
    pExactCert k s = pExact k s := by
  unfold pExactCert
  by_cases hlt : s < k
  · simp only [hlt, ↓reduceIte]; exact (pExact_lt k s hlt).symm
  · simp only [hlt, ↓reduceIte]
    by_cases hk74 : k ≤ 74
    · simp only [hk74, ↓reduceIte]
      have h := qPartGet_eq k (s - k) hk74 (by omega)
      have heq : k + (s - k) = s := by omega
      rw [heq] at h; exact h
    · simp only [hk74, ↓reduceIte]
      have hr74 : s - k ≤ 74 := by omega
      have h := qPartGet_eq (s - k) (s - k) hr74 (by omega)
      have heq := pExact_eq_of_gt k (s - k) (by omega)
      have heq2 : k + (s - k) = s := by omega
      rw [heq2] at heq
      rw [h, ← heq]

/-! #### Exact formula for `(badList m).length` and lower bound for `(unusedList m).length` -/

private theorem length_flatMap_eq_sum' {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun a => (f a).length)).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, ih]

private theorem nodup_flatMap_disjoint' {α β : Type} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup) (hf : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    have hnd := List.nodup_cons.mp hxs
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ?_, ?_⟩
    · apply ih hnd.2
      · intro b hb; exact hf b (List.mem_cons_of_mem _ hb)
      · intro b hb c hc hbc; exact hdisj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hbc
    · intro y hy1 z hz2 hyz
      subst hyz; rw [List.mem_flatMap] at hz2
      rcases hz2 with ⟨b, hb, hyb⟩
      exact hdisj a (by simp) b (List.mem_cons_of_mem _ hb) (fun h => hnd.1 (h ▸ hb)) y hy1 hyb

private theorem sum_map_add_const' (l : List Nat) (c : Nat) :
    (l.map (· + c)).sum = l.sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul]; omega

private theorem sum_map_sub_const' {l : List Nat} {c : Nat} (h : ∀ x ∈ l, c ≤ x) :
    (l.map (· - c)).sum + l.length * c = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := h a (by simp)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]; omega

theorem badList_length_eq (m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 187) :
    (badList m).length = badCert m := by
  have hsplit := length_filter_add_not' (badList m) (fun l => decide (l.length = 1))
  have hu0 : ((badList m).filter (fun l => decide (l.length = 1))).length = 1 := by
    have hbij : ((badList m).filter (fun l => decide (l.length = 1))).length = ([[m]] : List (List Nat)).length := by
      apply length_eq_of_bij_on_nodup' (fun _ => [m]) (fun l => l) ((nodup_badList m).filter _) (by simp)
      · intro _ _; simp
      · intro l hl; simp at hl; subst hl
        rw [List.mem_filter, mem_badList_iff, decide_eq_true_eq]
        exact ⟨⟨⟨by simp, fun x hx => by simp at hx; subst hx; omega, by simp⟩, by simp, fun _ x hx => by simp at hx⟩, rfl⟩
      · intro l hl; rw [List.mem_filter, mem_badList_iff, decide_eq_true_eq] at hl
        cases l with
        | nil => simp at hl
        | cons a tl =>
          cases tl with
          | cons _ _ => simp at hl
          | nil => have := hl.1.1.2.2; simp at this; subst this; rfl
      · intro l hl; simp at hl; subst hl; rfl
    simpa using hbij
  let remBad := (badList m).filter (fun l => !decide (l.length = 1))
  let bucket (u b : Nat) : List (List Nat) :=
    remBad.filter (fun l => decide (l.length = 2 * u + 1 ∧ l.getLast? = some b))
  have hbucket_len : ∀ u b, 1 ≤ u → 1 ≤ b → (2 * u + 1) * b ≤ m →
      (bucket u b).length = pExact (2 * u) (m - (2 * u + 1) * b) := by
    intro u b hu hb hbm
    unfold pExact
    apply length_eq_of_bij_on_nodup' (fun l => l.dropLast.map (· - b)) (fun μ => μ.map (· + b) ++ [b])
      (((nodup_badList m).filter _).filter _) (nodup_partExactList _ _)
    · intro l hl
      rw [List.mem_filter, List.mem_filter, mem_badList_iff, decide_eq_true_eq] at hl
      rcases hl with ⟨⟨⟨⟨hpw, hpos, hsum⟩, _, hgt⟩, _⟩, hlen, hgl⟩
      have hne : l ≠ [] := by intro h; subst h; simp at hlen
      have hgl_eq : l.getLast hne = b := by
        have := List.getLast?_eq_some_getLast hne; rw [hgl] at this; exact (Option.some.inj this).symm
      have hdl := dropLast_append_getLast' l hne; rw [hgl_eq] at hdl
      have hdl_len : l.dropLast.length = 2 * u := by
        have := congrArg List.length hdl; simp only [List.length_append, List.length_singleton, hlen] at this; omega
      have hdl_gt : ∀ x ∈ l.dropLast, b + 1 ≤ x := fun x hx => by
        have := hgt hne x hx; rw [hgl_eq] at this; omega
      have hsub := sum_map_sub_const' (c := b) (fun x hx => by have := hdl_gt x hx; omega)
      have hdl_sum : l.dropLast.sum + b = m := by
        have := congrArg List.sum hdl; simp [hsum] at this; exact this
      rw [mem_partExactList_iff]
      refine ⟨⟨by rw [List.pairwise_map]; exact (List.pairwise_append.mp (hdl ▸ hpw)).1.imp (fun h => by omega),
               fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hdl_gt y hy; omega,
               by
                 rw [hdl_len] at hsub
                 have hmul : (2 * u + 1) * b = 2 * u * b + b := by rw [Nat.add_mul, Nat.one_mul]
                 omega⟩,
              by rw [List.length_map, hdl_len]⟩
    · intro μ hμ
      rw [mem_partExactList_iff] at hμ
      rcases hμ with ⟨⟨hpw, hpos, hsum⟩, hlen⟩
      have hadd := sum_map_add_const' μ b
      rw [List.mem_filter, List.mem_filter, mem_badList_iff, decide_eq_true_eq]
      have hsum_full : (μ.map (· + b) ++ [b]).sum = m := by
        simp only [List.sum_append, List.sum_singleton, hadd, hlen]
        have : (2 * u + 1) * b = 2 * u * b + b := by rw [Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨⟨⟨⟨List.pairwise_append.mpr ⟨by rw [List.pairwise_map]; exact hpw.imp (fun h => by omega), by simp,
                    fun x hx y hy => by rw [List.mem_map] at hx; simp at hy; rw [hy]; rcases hx with ⟨z, hz, rfl⟩; have := hpos z hz; omega⟩,
                  fun x hx => by
                    rw [List.mem_append, List.mem_map, List.mem_singleton] at hx
                    rcases hx with ⟨z, hz, rfl⟩ | rfl
                    · omega
                    · exact hb,
                  hsum_full⟩,
                by simp [hlen],
                fun hne x hx => by
                  have hdl : (μ.map (· + b) ++ [b]).dropLast = μ.map (· + b) := by simp [List.dropLast_append_of_ne_nil]
                  have hgl : (μ.map (· + b) ++ [b]).getLast hne = b := by simp
                  rw [hdl] at hx; rw [hgl]; rw [List.mem_map] at hx; rcases hx with ⟨z, hz, rfl⟩; have := hpos z hz; omega⟩,
               by simp [hlen]; omega⟩,
              ⟨by simp [hlen], by simp [List.getLast?_append]⟩⟩
    · intro l hl
      rw [List.mem_filter, List.mem_filter, mem_badList_iff, decide_eq_true_eq] at hl
      have hne : l ≠ [] := by intro h; subst h; simp at hl
      have hgl_eq : l.getLast hne = b := by
        have := List.getLast?_eq_some_getLast hne; rw [hl.2.2] at this; exact (Option.some.inj this).symm
      have hdl := dropLast_append_getLast' l hne; rw [hgl_eq] at hdl
      simp only [List.map_map]
      have hmap : l.dropLast.map ((· + b) ∘ (· - b)) = l.dropLast.map id :=
        List.map_congr_left (fun x hx => by have := hl.1.1.2.2 hne x hx; rw [hgl_eq] at this; dsimp only [Function.comp_def, id]; omega)
      rw [hmap, List.map_id, hdl]
    · intro μ _
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b []), List.dropLast_singleton, List.append_nil, List.map_map]
      have hmap : μ.map ((· - b) ∘ (· + b)) = μ.map id :=
        List.map_congr_left (fun x _ => by dsimp only [Function.comp_def, id]; omega)
      rw [hmap, List.map_id]
  let allB : List (List Nat) :=
    (List.range (m / 2 + 1)).flatMap (fun u =>
      if u == 0 then []
      else (List.range (m / (2 * u + 1))).flatMap (fun b' => bucket u (b' + 1)))
  have hall_nd : allB.Nodup := by
    dsimp only [allB]
    apply nodup_flatMap_disjoint' List.nodup_range
    · intro u _
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hbeq : (u == 0) = false := by cases h : (u == 0); rfl; exact absurd (beq_iff_eq.mp h) hu0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        apply nodup_flatMap_disjoint' List.nodup_range
        · intro b' _; exact ((nodup_badList m).filter _).filter _
        · intro b1 _ b2 _ hne l hl1 hl2
          dsimp only [bucket] at hl1 hl2; rw [List.mem_filter, decide_eq_true_eq] at hl1 hl2
          have := Option.some.inj (hl1.2.2.symm.trans hl2.2.2); omega
    · intro u1 _ u2 _ hne l hl1 hl2
      by_cases hu1 : (u1 == 0) = true
      · simp [hu1] at hl1
      · by_cases hu2 : (u2 == 0) = true
        · simp [hu2] at hl2
        · have hf1 : (u1 == 0) = false := by cases h : (u1 == 0); rfl; exact absurd h hu1
          have hf2 : (u2 == 0) = false := by cases h : (u2 == 0); rfl; exact absurd h hu2
          simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at hl1 hl2
          rcases hl1 with ⟨_, _, hl1⟩; rcases hl2 with ⟨_, _, hl2⟩
          dsimp only [bucket] at hl1 hl2; rw [List.mem_filter, decide_eq_true_eq] at hl1 hl2
          omega
  have hrem_eq : remBad.length = allB.length := by
    apply length_eq_of_bij_on_nodup' (fun l => l) (fun l => l) ((nodup_badList m).filter _) hall_nd
    · intro l hl
      rw [List.mem_filter, mem_badList_iff] at hl
      have hlen1 : l.length ≠ 1 := by intro h; simp [h] at hl
      have hne : l ≠ [] := by intro h; rw [h] at hl; have := hl.1.2.1; simp at this
      let u := l.length / 2
      let b := l.getLast hne
      have hu_pos : 1 ≤ u := by have := hl.1.2.1; dsimp only [u]; omega
      have hb_pos : 1 ≤ b := hl.1.1.2.1 _ (List.getLast_mem hne)
      have hdl := dropLast_append_getLast' l hne
      have hge_b : ∀ x ∈ l, b ≤ x := fun x hx => by
        rw [← hdl, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Nat.le_of_lt (hl.1.2.2 hne x hx)
        · exact Nat.le_refl _
      have hbm : (2 * u + 1) * b ≤ m := by
        have hsum_ge : ∀ xs : List Nat, (∀ x ∈ xs, b ≤ x) → xs.length * b ≤ xs.sum := by
          intro xs h; induction xs with
          | nil => simp
          | cons a tl ih =>
            have ha := h a (by simp)
            have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
            simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]; omega
        have := hsum_ge l hge_b
        rw [hl.1.1.2.2, show l.length = 2 * u + 1 by have := hl.1.2.1; dsimp only [u]; omega] at this
        exact this
      have hdiv : b ≤ m / (2 * u + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hbm)
      have hu_le : u ≤ m / 2 := by
        have : 2 * u + 1 ≤ m := by
          have := Nat.mul_le_mul_left (2 * u + 1) hb_pos; omega
        omega
      dsimp only [allB]; rw [List.mem_flatMap]
      refine ⟨u, List.mem_range.mpr (by omega), ?_⟩
      have hnz : (u == 0) = false := by cases h : (u == 0); rfl; have := beq_iff_eq.mp h; omega
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      refine ⟨b - 1, List.mem_range.mpr (by omega), ?_⟩
      dsimp only [bucket, remBad]
      rw [List.mem_filter, List.mem_filter, mem_badList_iff, decide_eq_true_eq]
      refine ⟨⟨hl.1, hl.2⟩, by have := hl.1.2.1; dsimp only [u]; omega, ?_⟩
      rw [List.getLast?_eq_some_getLast hne, show b - 1 + 1 = b by omega]
    · intro l hl
      dsimp only [allB] at hl; rw [List.mem_flatMap] at hl
      rcases hl with ⟨u, _, hl⟩
      by_cases hu0 : (u == 0) = true
      · simp [hu0] at hl
      · have hf0 : (u == 0) = false := by cases h : (u == 0); rfl; exact absurd h hu0
        simp only [hf0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at hl
        rcases hl with ⟨_, _, hl⟩
        exact (List.mem_filter.mp hl).1
    · intro _ _; rfl
    · intro _ _; rfl
  have hall_len : allB.length =
      ((List.range (m / 2 + 1)).map (fun u =>
        if u == 0 then 0
        else
          let step := 2 * u + 1
          ((List.range (m / step)).map (fun b' =>
            let b := b' + 1
            pExactCert (2 * u) (m - step * b))).sum)).sum := by
    dsimp only [allB]
    rw [length_flatMap_eq_sum']
    apply congrArg List.sum; apply List.map_congr_left; intro u hu
    by_cases hu0 : (u == 0) = true
    · simp [hu0]
    · have hu_pos : 1 ≤ u := by cases u with | zero => simp at hu0 | succ _ => omega
      have hf0 : (u == 0) = false := by cases h : (u == 0); rfl; exact absurd h hu0
      simp only [hf0, Bool.false_eq_true, ↓reduceIte]
      rw [length_flatMap_eq_sum']
      apply congrArg List.sum; apply List.map_congr_left; intro b' hb'
      rw [List.mem_range] at hb'
      have hbm : (2 * u + 1) * (b' + 1) ≤ m := by
        have hle : b' + 1 ≤ m / (2 * u + 1) := by omega
        have := Nat.mul_le_mul_left (2 * u + 1) hle
        have hdm := Nat.mul_div_le m (2 * u + 1)
        omega
      rw [hbucket_len u (b' + 1) hu_pos (by omega) hbm]
      have hs_le : m - (2 * u + 1) * (b' + 1) ≤ 186 := by
        have : 3 * 1 ≤ (2 * u + 1) * (b' + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hbd : 2 * u ≤ 74 ∨ m - (2 * u + 1) * (b' + 1) - 2 * u ≤ 74 := by
        by_cases h74 : 2 * u ≤ 74
        · exact Or.inl h74
        · right
          have : (2 * u + 1) * 1 ≤ (2 * u + 1) * (b' + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      exact (pExactCert_eq (2 * u) (m - (2 * u + 1) * (b' + 1)) hs_le hbd).symm
  unfold badCert
  rw [← hsplit, hu0]
  change 1 + remBad.length = _
  rw [hrem_eq, hall_len]

theorem uDCert_eq (m : Nat) (hm : m ≤ 187) (d : List Nat)
    (hdne : d ≠ []) (hstr : d.Pairwise (· > ·)) (hpos : ∀ x ∈ d, 1 ≤ x) :
    ((unusedList m).filter (fun p => p.2 == d)).length = uDCert m d := by
  let S := (unusedList m).filter (fun p => p.2 == d)
  have hS_nd : S.Nodup := (nodup_unusedList m).filter _
  have hd_max_ge : ∀ y ∈ d, y ≤ d.headD 0 := fun y hy => by
    cases hd : d with
    | nil => exact absurd hd hdne
    | cons d0 dtl =>
      rw [hd] at hy hstr; simp only [List.headD_cons, List.mem_cons] at hy ⊢
      rcases hy with rfl | hy'; exact Nat.le_refl _; exact Nat.le_of_lt ((List.pairwise_cons.mp hstr).1 y hy')
  have hd_max_pos : 1 ≤ d.headD 0 := by
    cases hd : d with | nil => exact absurd hd hdne | cons d0 _ => simp only [List.headD_cons]; exact hpos d0 (by rw [hd]; simp)
  have hd_max_mem : d.headD 0 ∈ d := by
    cases hd : d with | nil => exact absurd hd hdne | cons d0 _ => simp
  have hsplit := length_filter_add_not' S (fun p => decide (p.1.length = 1))
  -- v = 0 part
  have hv0 : (S.filter (fun p => decide (p.1.length = 1))).length =
      if (decide (d.sum + d.headD 0 ≤ m) && decide (m - d.sum - d.headD 0 ≤ d.length / 2)) = true then 1 else 0 := by
    by_cases hc : d.sum + d.headD 0 ≤ m ∧ m - d.sum - d.headD 0 ≤ d.length / 2
    · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte]
      have hbij : (S.filter (fun p => decide (p.1.length = 1))).length = ([([m - d.sum], d)] : List (List Nat × List Nat)).length := by
        apply length_eq_of_bij_on_nodup' (fun _ => ([m - d.sum], d)) (fun p => p) (hS_nd.filter _) (by simp)
        · intro _ _; simp
        · intro p hp; simp at hp; subst hp
          dsimp only [S]
          rw [List.mem_filter, List.mem_filter, mem_unusedList_iff, decide_eq_true_eq, beq_self_eq_true]
          refine ⟨⟨⟨⟨by simp, fun x hx => by simp at hx; subst hx; omega, by simp,
                     hstr, hpos, hdne, fun x hx y hy => by simp at hx; subst hx; have := hd_max_ge y hy; omega,
                     by simp; omega⟩, ?_⟩, rfl⟩, rfl⟩
          unfold isUnusedPair; dsimp only
          simp only [List.length_singleton, show (1 : Nat) / 2 = 0 by decide, ↓reduceIte, List.headD_cons]
          exact decide_eq_true hc.2
        · intro p hp
          dsimp only [S] at hp
          rw [List.mem_filter, List.mem_filter, mem_unusedList_iff, decide_eq_true_eq, beq_iff_eq] at hp
          rcases p with ⟨c, d'⟩; dsimp only at hp
          have hd' : d' = d := hp.1.2; subst hd'
          cases c with
          | nil => simp at hp
          | cons c0 ctl =>
            cases ctl with
            | cons _ _ => simp at hp
            | nil =>
              have hsum := hp.1.1.1.2.2.2.2.2.2.2
              simp only [List.sum_cons, List.sum_nil, Nat.add_zero, List.length_singleton, show (1 : Nat) / 2 = 0 by decide] at hsum
              apply Prod.ext
              · dsimp only; congr 1; omega
              · rfl
        · intro p hp; simp at hp; subst hp; rfl
      simpa using hbij
    · have hbf : (decide (d.sum + d.headD 0 ≤ m) && decide (m - d.sum - d.headD 0 ≤ d.length / 2)) = false := by
        by_cases h1 : d.sum + d.headD 0 ≤ m
        · have h2 : ¬ m - d.sum - d.headD 0 ≤ d.length / 2 := fun h => hc ⟨h1, h⟩
          simp only [h1, h2, decide_true, decide_false, Bool.and_false]
        · simp only [h1, decide_false, Bool.false_and]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hnil : S.filter (fun p => decide (p.1.length = 1)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p hp; dsimp only [S] at hp
        rw [List.mem_filter, List.mem_filter, mem_unusedList_iff, decide_eq_true_eq, beq_iff_eq] at hp
        rcases p with ⟨c, d'⟩; dsimp only at hp
        have hd' : d' = d := hp.1.2; subst hd'
        cases c with
        | nil => simp at hp
        | cons c0 ctl =>
          cases ctl with
          | cons _ _ => simp at hp
          | nil =>
            have hsum := hp.1.1.1.2.2.2.2.2.2.2
            have hsep := hp.1.1.1.2.2.2.2.2.2.1 c0 (by simp) _ hd_max_mem
            have hun := hp.1.1.2
            unfold isUnusedPair at hun; dsimp only at hun
            simp only [List.length_singleton, show (1 : Nat) / 2 = 0 by decide, ↓reduceIte, List.headD_cons] at hun
            have hun' := decide_eq_true_eq.mp hun
            simp only [List.sum_cons, List.sum_nil, Nat.add_zero, List.length_singleton, show (1 : Nat) / 2 = 0 by decide] at hsum
            exact hc ⟨by omega, by omega⟩
      simp [hnil]
  -- v >= 1 part
  let remS := S.filter (fun p => !decide (p.1.length = 1))
  let bucketV (v : Nat) : List (List Nat × List Nat) :=
    remS.filter (fun p => decide (p.1.length = 2 * v + 1))
  have hbv_len : ∀ v, 1 ≤ v →
      (bucketV v).length =
        let sub := d.sum + v + (d.headD 0 - 1) * (2 * v + 1)
        if sub ≤ m then
          let s1 := m - sub
          let drop := v + (d.length - 1) / 2 + 1
          pExact (2 * v + 1) s1 - (if drop ≤ s1 then pExact (2 * v + 1) (s1 - drop) else 0)
        else 0 := by
    intro v hv
    dsimp only
    by_cases hsub : d.sum + v + (d.headD 0 - 1) * (2 * v + 1) ≤ m
    · simp only [hsub, ↓reduceIte]
      let s1 := m - (d.sum + v + (d.headD 0 - 1) * (2 * v + 1))
      let drop := v + (d.length - 1) / 2 + 1
      let P := partExactList (2 * v + 1) s1
      have hP_split := length_filter_add_not' P (fun l => decide (l[0]! - l[1]! ≤ v + (d.length - 1) / 2))
      have hsmall : (bucketV v).length = (P.filter (fun l => decide (l[0]! - l[1]! ≤ v + (d.length - 1) / 2))).length := by
        apply length_eq_of_bij_on_nodup' (fun p => p.1.map (· - (d.headD 0 - 1))) (fun l => (l.map (· + (d.headD 0 - 1)), d))
          ((hS_nd.filter _).filter _) ((nodup_partExactList _ _).filter _)
        · intro p hp
          dsimp only [bucketV, remS, S] at hp
          rw [List.mem_filter, List.mem_filter, List.mem_filter, mem_unusedList_iff, decide_eq_true_eq, beq_iff_eq] at hp
          rcases p with ⟨c, d'⟩; dsimp only at hp
          have hd' : d' = d := hp.1.1.2; subst hd'
          rcases hp.1.1.1.1 with ⟨hpw_c, hpos_c, _, _, _, _, hsep, hsum⟩
          have hun := hp.1.1.1.2
          have hclen := hp.2
          have hge_dmax : ∀ x ∈ c, d'.headD 0 ≤ x := fun x hx => hsep x hx _ hd_max_mem
          have hsub_s := sum_map_sub_const' (c := d'.headD 0 - 1) (fun x hx => by have := hge_dmax x hx; omega)
          rw [List.mem_filter, mem_partExactList_iff, decide_eq_true_eq]
          refine ⟨⟨⟨by rw [List.pairwise_map]; exact hpw_c.imp (fun h => by omega),
                    fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hge_dmax y hy; omega,
                    by rw [hclen] at hsub_s hsum; have : (2 * v + 1) / 2 = v := by omega
                       have hmul : (2 * v + 1) * (d'.headD 0 - 1) = (d'.headD 0 - 1) * (2 * v + 1) := Nat.mul_comm _ _
                       dsimp only [s1]; omega⟩,
                   by simp [hclen]⟩, ?_⟩
          unfold isUnusedPair at hun; dsimp only at hun
          rw [hclen] at hun
          have hv_pos : (2 * v + 1) / 2 ≠ 0 := by omega
          simp only [hv_pos, ↓reduceIte, decide_eq_true_eq] at hun
          cases hc : c with
          | nil => rw [hc] at hclen; simp at hclen
          | cons c0 ctl =>
            cases ctl with
            | nil => rw [hc] at hclen; simp at hclen; omega
            | cons c1 ctl' =>
              rw [hc] at hun hge_dmax
              have hc0 := hge_dmax c0 (by simp)
              have hc1 := hge_dmax c1 (by simp)
              simp only [List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ] at hun ⊢
              omega
        · intro l hl
          rw [List.mem_filter, mem_partExactList_iff, decide_eq_true_eq] at hl
          rcases hl with ⟨⟨⟨hpw, hpos_l, hsum⟩, hlen⟩, hgap⟩
          have hadd := sum_map_add_const' l (d.headD 0 - 1)
          dsimp only [bucketV, remS, S]
          rw [List.mem_filter, List.mem_filter, List.mem_filter, mem_unusedList_iff, decide_eq_true_eq, beq_self_eq_true]
          refine ⟨⟨⟨⟨⟨by rw [List.pairwise_map]; exact hpw.imp (fun h => by omega),
                      fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hpos_l y hy; omega,
                      by simp [hlen],
                      hstr, hpos, hdne,
                      fun x hx y hy => by rw [List.mem_map] at hx; rcases hx with ⟨z, hz, rfl⟩; have := hpos_l z hz; have := hd_max_ge y hy; omega,
                      by dsimp only; rw [hadd, List.length_map, hlen]
                         have : (2 * v + 1) / 2 = v := by omega
                         have hmul : (2 * v + 1) * (d.headD 0 - 1) = (d.headD 0 - 1) * (2 * v + 1) := Nat.mul_comm _ _
                         dsimp only [s1] at hsum; omega⟩, ?_⟩, rfl⟩,
                   by simp [hlen]; omega⟩,
                  by simp [hlen]⟩
          unfold isUnusedPair; dsimp only
          rw [List.length_map, hlen]
          have hv_pos : (2 * v + 1) / 2 ≠ 0 := by omega
          simp only [hv_pos, ↓reduceIte, decide_eq_true_eq]
          cases hl_c : l with
          | nil => rw [hl_c] at hlen; simp at hlen
          | cons a0 atl =>
            cases atl with
            | nil => rw [hl_c] at hlen; simp at hlen; omega
            | cons a1 atl' =>
              rw [hl_c] at hgap
              simp only [List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ] at hgap ⊢
              omega
        · intro p hp
          dsimp only [bucketV, remS, S] at hp
          rw [List.mem_filter, List.mem_filter, List.mem_filter, mem_unusedList_iff, decide_eq_true_eq, beq_iff_eq] at hp
          rcases p with ⟨c, d'⟩; dsimp only at hp
          have hd' : d' = d := hp.1.1.2; subst hd'
          apply Prod.ext
          · dsimp only; simp only [List.map_map]
            have hmap : c.map ((· + (d'.headD 0 - 1)) ∘ (· - (d'.headD 0 - 1))) = c.map id :=
              List.map_congr_left (fun x hx => by have := hp.1.1.1.1.2.2.2.2.2.2.1 x hx _ hd_max_mem; dsimp only [Function.comp_def, id]; omega)
            rw [hmap, List.map_id]
          · rfl
        · intro l _
          simp only [List.map_map]
          have hmap : l.map ((· - (d.headD 0 - 1)) ∘ (· + (d.headD 0 - 1))) = l.map id :=
            List.map_congr_left (fun x _ => by dsimp only [Function.comp_def, id]; omega)
          rw [hmap, List.map_id]
      have hbig : (P.filter (fun l => !decide (l[0]! - l[1]! ≤ v + (d.length - 1) / 2))).length =
          if drop ≤ s1 then pExact (2 * v + 1) (s1 - drop) else 0 := by
        by_cases hdle : drop ≤ s1
        · simp only [hdle, ↓reduceIte]; unfold pExact
          let subDrop : List Nat → List Nat | [] => [] | a :: tl => (a - drop) :: tl
          let addDrop : List Nat → List Nat | [] => [] | a :: tl => (a + drop) :: tl
          apply length_eq_of_bij_on_nodup' subDrop addDrop ((nodup_partExactList _ _).filter _) (nodup_partExactList _ _)
          · intro l hl
            rw [List.mem_filter, mem_partExactList_iff] at hl
            rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hlen⟩, hgt⟩
            cases l with
            | nil => simp at hlen
            | cons a0 atl =>
              cases atl with
              | nil => simp at hlen; omega
              | cons a1 atl' =>
                simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hgt
                have hgap : a0 - a1 ≥ drop := by
                  have : ¬ a0 - a1 ≤ v + (d.length - 1) / 2 := by intro h; simp [h] at hgt
                  dsimp only [drop]; omega
                have hpw_c := List.pairwise_cons.mp hpw
                have hpw_c1 := List.pairwise_cons.mp hpw_c.2
                rw [mem_partExactList_iff]
                dsimp only [subDrop]
                refine ⟨⟨List.pairwise_cons.mpr ⟨fun y hy => by
                          simp only [List.mem_cons] at hy
                          rcases hy with rfl | hy'; omega; have := hpw_c1.1 y hy'; omega, hpw_c.2⟩,
                         fun x hx => by
                          simp only [List.mem_cons] at hx
                          rcases hx with heq | heq | hx'
                          · rw [heq]; have := hpos a1 (by simp); omega
                          · rw [heq]; exact hpos a1 (by simp)
                          · exact hpos x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')),
                         by simp only [List.sum_cons] at hsum ⊢; omega⟩,
                        by simp only [List.length_cons] at hlen ⊢; exact hlen⟩
          · intro l hl
            rw [mem_partExactList_iff] at hl
            rcases hl with ⟨⟨hpw, hpos, hsum⟩, hlen⟩
            cases l with
            | nil => simp at hlen
            | cons a0 atl =>
              cases atl with
              | nil => simp at hlen; omega
              | cons a1 atl' =>
                have hpw_c := List.pairwise_cons.mp hpw
                rw [List.mem_filter, mem_partExactList_iff]
                dsimp only [addDrop]
                refine ⟨⟨⟨List.pairwise_cons.mpr ⟨fun y hy => by have := hpw_c.1 y hy; omega, hpw_c.2⟩,
                          fun x hx => by
                            simp only [List.mem_cons] at hx
                            rcases hx with heq | heq | hx'
                            · rw [heq]; have := hpos a0 (by simp); omega
                            · rw [heq]; exact hpos a1 (by simp)
                            · exact hpos x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')),
                          by simp only [List.sum_cons] at hsum ⊢; omega⟩,
                         by simp only [List.length_cons] at hlen ⊢; exact hlen⟩, ?_⟩
                simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
                have ha01 : a0 ≥ a1 := hpw_c.1 a1 (by simp)
                have hnot : ¬ a0 + drop - a1 ≤ v + (d.length - 1) / 2 := by dsimp only [drop]; omega
                simp [hnot]
          · intro l hl
            rw [List.mem_filter, mem_partExactList_iff] at hl
            cases l with
            | nil => simp at hl
            | cons a0 atl =>
              cases atl with
              | nil => have := hl.1.2; simp at this; omega
              | cons a1 atl' =>
                simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hl
                have hnot : ¬ a0 - a1 ≤ v + (d.length - 1) / 2 := by intro h; simp [h] at hl
                dsimp only [subDrop, addDrop]; congr 1; dsimp only [drop]; omega
          · intro l hl
            rw [mem_partExactList_iff] at hl
            cases l with | nil => simp at hl | cons a0 atl => dsimp only [subDrop, addDrop]; congr 1; omega
        · simp only [hdle, ↓reduceIte]
          have hnil : P.filter (fun l => !decide (l[0]! - l[1]! ≤ v + (d.length - 1) / 2)) = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro l hl; rw [List.mem_filter, mem_partExactList_iff] at hl
            cases l with
            | nil => have := hl.1.2; simp at this
            | cons a0 atl =>
              cases atl with
              | nil => have := hl.1.2; simp at this; omega
              | cons a1 atl' =>
                simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hl
                have hnot : ¬ a0 - a1 ≤ v + (d.length - 1) / 2 := by intro h; simp [h] at hl
                have hsum := hl.1.1.2.2; simp only [List.sum_cons] at hsum
                dsimp only [drop] at hdle; omega
          rw [hnil]; rfl
      unfold pExact at hbig ⊢
      dsimp only [s1, drop] at hbig ⊢
      change (bucketV v).length = P.length - _
      omega
    · simp only [hsub, ↓reduceIte]
      have hnil : bucketV v = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p hp; dsimp only [bucketV, remS, S] at hp
        rw [List.mem_filter, List.mem_filter, List.mem_filter, mem_unusedList_iff, decide_eq_true_eq, beq_iff_eq] at hp
        rcases p with ⟨c, d'⟩; dsimp only at hp
        have hd' : d' = d := hp.1.1.2; subst hd'
        have hge_dmax : ∀ x ∈ c, d'.headD 0 ≤ x := fun x hx => hp.1.1.1.1.2.2.2.2.2.2.1 x hx _ hd_max_mem
        have hsum_ge : ∀ xs : List Nat, (∀ x ∈ xs, d'.headD 0 ≤ x) → xs.length * d'.headD 0 ≤ xs.sum := by
          intro xs h; induction xs with
          | nil => simp
          | cons a tl ih =>
            have ha := h a (by simp); have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
            simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]; omega
        have h1 := hsum_ge c hge_dmax
        have hsum := hp.1.1.1.1.2.2.2.2.2.2.2
        rw [hp.2] at h1 hsum
        have : (2 * v + 1) / 2 = v := by omega
        have hmul : (d'.headD 0 - 1) * (2 * v + 1) ≤ (2 * v + 1) * d'.headD 0 := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      simp [hnil]
  let allV : List (List Nat × List Nat) :=
    (List.range (m / 3 + 1)).flatMap (fun v' => bucketV (v' + 1))
  have hallV_nd : allV.Nodup := by
    dsimp only [allV]
    apply nodup_flatMap_disjoint' List.nodup_range
    · intro v' _; exact (hS_nd.filter _).filter _
    · intro v1 _ v2 _ hne p hp1 hp2
      dsimp only [bucketV] at hp1 hp2; rw [List.mem_filter, decide_eq_true_eq] at hp1 hp2
      omega
  have hremS_eq : remS.length = allV.length := by
    apply length_eq_of_bij_on_nodup' (fun p => p) (fun p => p) (hS_nd.filter _) hallV_nd
    · intro p hp
      dsimp only [remS, S] at hp
      rw [List.mem_filter, List.mem_filter, mem_unusedList_iff, beq_iff_eq] at hp
      rcases p with ⟨c, d'⟩; dsimp only at hp
      have hd' : d' = d := hp.1.2; subst hd'
      have hlen_odd := hp.1.1.1.2.2.1
      have hlen1 : c.length ≠ 1 := by intro h; simp [h] at hp
      let v := c.length / 2
      have hv_pos : 1 ≤ v := by dsimp only [v]; omega
      have hcsum := sum_ge_length hp.1.1.1.2.1
      have hsum := hp.1.1.1.2.2.2.2.2.2.2
      have hdsum : 1 ≤ d'.sum := by
        cases hd : d' with | nil => exact absurd hd hdne | cons d0 _ => have := hpos d0 (by rw [hd]; simp); simp; omega
      have hv_le : v ≤ m / 3 := by dsimp only [v] at hsum ⊢; omega
      dsimp only [allV]; rw [List.mem_flatMap]
      refine ⟨v - 1, List.mem_range.mpr (by omega), ?_⟩
      dsimp only [bucketV, remS, S]
      rw [List.mem_filter, List.mem_filter, List.mem_filter, mem_unusedList_iff, decide_eq_true_eq, beq_self_eq_true]
      exact ⟨⟨⟨hp.1.1, rfl⟩, hp.2⟩, by dsimp only [v]; omega⟩
    · intro p hp
      dsimp only [allV] at hp; rw [List.mem_flatMap] at hp
      rcases hp with ⟨_, _, hp⟩; exact (List.mem_filter.mp hp).1
    · intro _ _; rfl
    · intro _ _; rfl
  have hallV_len : allV.length =
      ((List.range (m / 3 + 1)).map (fun v' =>
        let v := v' + 1
        let sub := d.sum + v + (d.headD 0 - 1) * (2 * v + 1)
        if sub ≤ m then
          let s1 := m - sub
          let drop := v + (d.length - 1) / 2 + 1
          pExactCert (2 * v + 1) s1 - (if drop ≤ s1 then pExactCert (2 * v + 1) (s1 - drop) else 0)
        else 0)).sum := by
    dsimp only [allV]
    rw [length_flatMap_eq_sum']
    apply congrArg List.sum; apply List.map_congr_left; intro v' _
    rw [hbv_len (v' + 1) (by omega)]
    dsimp only
    split
    · next hsub =>
      have hdsum : 1 ≤ d.sum := by
        cases hd : d with | nil => exact absurd hd hdne | cons d0 _ => have := hpos d0 (by rw [hd]; simp); simp; omega
      have hs1_le : m - (d.sum + (v' + 1) + (d.headD 0 - 1) * (2 * (v' + 1) + 1)) ≤ 186 := by omega
      have hbd1 : 2 * (v' + 1) + 1 ≤ 74 ∨ m - (d.sum + (v' + 1) + (d.headD 0 - 1) * (2 * (v' + 1) + 1)) - (2 * (v' + 1) + 1) ≤ 74 := by
        by_cases h74 : 2 * (v' + 1) + 1 ≤ 74; exact Or.inl h74; right; omega
      rw [pExactCert_eq _ _ hs1_le hbd1]
      congr 1
      split
      · next hdle =>
        have hs2_le : m - (d.sum + (v' + 1) + (d.headD 0 - 1) * (2 * (v' + 1) + 1)) - (v' + 1 + (d.length - 1) / 2 + 1) ≤ 186 := by omega
        have hbd2 : 2 * (v' + 1) + 1 ≤ 74 ∨
            m - (d.sum + (v' + 1) + (d.headD 0 - 1) * (2 * (v' + 1) + 1)) - (v' + 1 + (d.length - 1) / 2 + 1) - (2 * (v' + 1) + 1) ≤ 74 := by
          by_cases h74 : 2 * (v' + 1) + 1 ≤ 74; exact Or.inl h74; right; omega
        rw [pExactCert_eq _ _ hs2_le hbd2]
      · rfl
    · rfl
  unfold uDCert
  rw [← hsplit, hv0]
  change _ + remS.length = _
  rw [hremS_eq, hallV_len]

theorem sum_uDCert_le (m : Nat) (hm : m ≤ 187) (ds : List (List Nat))
    (hnd : ds.Nodup) (hvalid : ∀ d ∈ ds, d ≠ [] ∧ d.Pairwise (· > ·) ∧ ∀ x ∈ d, 1 ≤ x) :
    (ds.map (uDCert m)).sum ≤ (unusedList m).length := by
  let sub : List (List Nat × List Nat) := ds.flatMap (fun d => (unusedList m).filter (fun p => p.2 == d))
  have hsub_len : sub.length = (ds.map (uDCert m)).sum := by
    dsimp only [sub]
    rw [length_flatMap_eq_sum']
    apply congrArg List.sum; apply List.map_congr_left; intro d hd
    have hv := hvalid d hd
    exact uDCert_eq m hm d hv.1 hv.2.1 hv.2.2
  have hsub_nd : sub.Nodup := by
    dsimp only [sub]
    apply nodup_flatMap_disjoint' hnd
    · intro d _; exact (nodup_unusedList m).filter _
    · intro d1 _ d2 _ hne p hp1 hp2
      rw [List.mem_filter, beq_iff_eq] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
  rw [← hsub_len]
  apply length_le_of_inj_on_nodup (fun p => p) hsub_nd (nodup_unusedList m)
  · intro p hp; dsimp only [sub] at hp; rw [List.mem_flatMap] at hp
    rcases hp with ⟨_, _, hp⟩; exact (List.mem_filter.mp hp).1
  · intro _ _ _ _ h; exact h

theorem smallDs24_valid : smallDs24.Nodup ∧ smallDs24.all (fun d => !d.isEmpty && decide (d.Pairwise (· > ·)) && d.all (fun x => decide (1 ≤ x))) = true := by decide
theorem smallDs3_valid : smallDs3.Nodup ∧ smallDs3.all (fun d => !d.isEmpty && decide (d.Pairwise (· > ·)) && d.all (fun x => decide (1 ≤ x))) = true := by decide
theorem smallDs1_valid : smallDs1.Nodup ∧ smallDs1.all (fun d => !d.isEmpty && decide (d.Pairwise (· > ·)) && d.all (fun x => decide (1 ≤ x))) = true := by decide

private theorem valid_of_all_check (ds : List (List Nat))
    (h : ds.all (fun d => !d.isEmpty && decide (d.Pairwise (· > ·)) && d.all (fun x => decide (1 ≤ x))) = true) :
    ∀ d ∈ ds, d ≠ [] ∧ d.Pairwise (· > ·) ∧ ∀ x ∈ d, 1 ≤ x := by
  intro d hd
  have h1 := List.all_eq_true.mp h d hd
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq, List.all_eq_true] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

theorem conjecture_10_1_part2_small (m : Nat) (h1 : 8 ≤ m) (h2 : m ≤ 187) :
    q_ed_ou_A (2 * m + 1) > q_od_eu_A (2 * m + 1) := by
  have hchk := checkSmall10_1_2_all m h1 h2
  unfold checkSmall10_1_2 at hchk
  have hcond : (decide (m < 8) || decide (m > 187)) = false := by
    have ha : ¬ m < 8 := by omega
    have hb : ¬ m > 187 := by omega
    simp [ha, hb]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk
  have hbad := badList_length_eq m (by omega) h2
  have hgap := main_gap_ineq m
  by_cases h19 : m ≤ 19
  · simp only [h19, ↓reduceIte, decide_eq_true_eq] at hchk
    have hle := sum_uDCert_le m h2 smallDs24 smallDs24_valid.1 (valid_of_all_check _ smallDs24_valid.2)
    omega
  · simp only [h19, ↓reduceIte] at hchk
    by_cases h39 : m ≤ 39
    · simp only [h39, ↓reduceIte, decide_eq_true_eq] at hchk
      have hle := sum_uDCert_le m h2 smallDs3 smallDs3_valid.1 (valid_of_all_check _ smallDs3_valid.2)
      omega
    · simp only [h39, ↓reduceIte, decide_eq_true_eq] at hchk
      have hle := sum_uDCert_le m h2 smallDs1 smallDs1_valid.1 (valid_of_all_check _ smallDs1_valid.2)
      omega

/-! ### Section 4: Asymptotic strict injection for all `m ≥ 188` -/

/-! #### 4A: Reusable tiling block helper -/

def tilingCore (aRest : List Nat) (b1 p delta addHi addLo addB : Nat) : List Nat :=
  (aRest.headD 0 + addHi + delta) ::
    ((aRest.take p).map (· + addHi) ++ (aRest.drop p).map (· + addLo) ++ [b1 + addB])

def tilingUnCore (c : List Nat) (p addHi addLo addB D : Nat) : List Nat :=
  let body := c.tail.dropLast
  let aRest := (body.take p).map (· - addHi) ++ (body.drop p).map (· - addLo)
  (aRest.headD 0 + D) :: aRest ++ [c.getLastD 0 - addB]

private theorem pairwise_ge_take' {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) (p : Nat) :
    (l.take p).Pairwise (· ≥ ·) := by
  induction p generalizing l with
  | zero => simp
  | succ p' ih =>
    cases l with
    | nil => simp
    | cons a tl =>
      have hpc := List.pairwise_cons.mp hpw
      exact List.pairwise_cons.mpr ⟨fun y hy => hpc.1 y (List.mem_of_mem_take hy), ih hpc.2⟩

private theorem pairwise_ge_drop' {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) (p : Nat) :
    (l.drop p).Pairwise (· ≥ ·) := by
  induction p generalizing l with
  | zero => exact hpw
  | succ p' ih =>
    cases l with
    | nil => simp
    | cons _ tl => exact ih (List.pairwise_cons.mp hpw).2

private theorem pairwise_ge_take_drop {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) (p : Nat) :
    ∀ x ∈ l.take p, ∀ y ∈ l.drop p, x ≥ y := by
  have hpw' := hpw
  rw [← List.take_append_drop p l] at hpw'
  exact (List.pairwise_append.mp hpw').2.2

private theorem getLastD_append_singleton (u : List Nat) (x d : Nat) :
    (u ++ [x]).getLastD d = x := by
  induction u with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' => exact ih

private theorem sum_take_add_drop (l : List Nat) (p : Nat) :
    (l.take p).sum + (l.drop p).sum = l.sum := by
  have h := congrArg List.sum (List.take_append_drop p l)
  rw [List.sum_append] at h; exact h

theorem tilingCore_props {aRest : List Nat} {b1 p delta addHi addLo addB D : Nat}
    (hne : aRest ≠ []) (hpw : aRest.Pairwise (· ≥ ·))
    (hge : ∀ x ∈ aRest, b1 + 1 ≤ x) (_hb1 : 1 ≤ b1)
    (hp : p ≤ aRest.length) (hhi : addLo ≤ addHi) (hsepB : addB ≤ addLo + 1) :
    let c := tilingCore aRest b1 p delta addHi addLo addB
    c.Pairwise (· ≥ ·) ∧
    (∀ x ∈ c, b1 + addB ≤ x) ∧
    c.length = aRest.length + 2 ∧
    c.sum = (aRest.headD 0 + addHi + delta) + aRest.sum + p * addHi + (aRest.length - p) * addLo + (b1 + addB) ∧
    c[0]! - c[1]! = delta + (if p = 0 then addHi - addLo else 0) ∧
    tilingUnCore c p addHi addLo addB D = (aRest.headD 0 + D) :: aRest ++ [b1] := by
  cases aRest with
  | nil => exact absurd rfl hne
  | cons a2 tl =>
    have hpc := List.pairwise_cons.mp hpw
    have ha2_ge : ∀ x ∈ a2 :: tl, x ≤ a2 := fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'; exact Nat.le_refl _; exact hpc.1 x hx'
    dsimp only [tilingCore]
    have htake_pw := pairwise_ge_take' hpw p
    have hdrop_pw := pairwise_ge_drop' hpw p
    have htd := pairwise_ge_take_drop hpw p
    have hsum_td := sum_take_add_drop (a2 :: tl) p
    have hlen_take : ((a2 :: tl).take p).length = p := List.length_take_of_le hp
    have hlen_drop : ((a2 :: tl).drop p).length = (a2 :: tl).length - p := List.length_drop
    have hbody_pw : (((a2 :: tl).take p).map (· + addHi) ++ ((a2 :: tl).drop p).map (· + addLo)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨by rw [List.pairwise_map]; exact htake_pw.imp (fun h => by omega),
              by rw [List.pairwise_map]; exact hdrop_pw.imp (fun h => by omega), ?_⟩
      intro x hx y hy; rw [List.mem_map] at hx hy
      rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
      have := htd u hu v hv; omega
    have hbody_ge : ∀ x ∈ ((a2 :: tl).take p).map (· + addHi) ++ ((a2 :: tl).drop p).map (· + addLo), b1 + addB ≤ x := by
      intro x hx; rw [List.mem_append, List.mem_map, List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · have := hge u (List.mem_of_mem_take hu); omega
      · have := hge u (List.mem_of_mem_drop hu); omega
    have hbody_le : ∀ x ∈ ((a2 :: tl).take p).map (· + addHi) ++ ((a2 :: tl).drop p).map (· + addLo), x ≤ a2 + addHi := by
      intro x hx; rw [List.mem_append, List.mem_map, List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · have := ha2_ge u (List.mem_of_mem_take hu); omega
      · have := ha2_ge u (List.mem_of_mem_drop hu); omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro y hy; rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | heq
        · have := hbody_le y hy; simp only [List.headD_cons]; omega
        · rw [heq]; have := hge a2 (by simp); simp only [List.headD_cons]; omega
      · rw [List.pairwise_append]
        exact ⟨hbody_pw, by simp, fun x hx y hy => by simp at hy; rw [hy]; exact hbody_ge x hx⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with heq | hx
      · rw [heq]; have := hge a2 (by simp); simp only [List.headD_cons]; omega
      · rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | heq
        · exact hbody_ge x hx
        · rw [heq]; exact Nat.le_refl _
    · simp only [List.length_cons, List.length_append, List.length_map, hlen_take, hlen_drop, List.length_nil]
      simp only [List.length_cons] at hp ⊢; omega
    · simp only [List.sum_cons, List.sum_append, List.sum_nil, sum_map_add_const', hlen_take, hlen_drop, List.headD_cons]
      simp only [List.sum_cons] at hsum_td; omega
    · simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, List.headD_cons]
      cases p with
      | zero =>
        simp only [List.take_zero, List.map_nil, List.nil_append, List.drop_zero, List.map_cons,
          List.cons_append, List.getElem!_cons_zero, ↓reduceIte]; omega
      | succ p' =>
        simp only [List.take_succ_cons, List.map_cons, List.cons_append, List.getElem!_cons_zero,
          Nat.succ_ne_zero, ↓reduceIte]; omega
    · unfold tilingUnCore; dsimp only [List.tail_cons]
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil (b1 + addB) []), List.dropLast_singleton, List.append_nil]
      have hlen_m : (((a2 :: tl).take p).map (· + addHi)).length = p := by rw [List.length_map, hlen_take]
      have htk : (((a2 :: tl).take p).map (· + addHi) ++ ((a2 :: tl).drop p).map (· + addLo)).take p =
          ((a2 :: tl).take p).map (· + addHi) := by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdr : (((a2 :: tl).take p).map (· + addHi) ++ ((a2 :: tl).drop p).map (· + addLo)).drop p =
          ((a2 :: tl).drop p).map (· + addLo) := by rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
      rw [htk, hdr, List.map_map, List.map_map]
      have hm1 : ((a2 :: tl).take p).map ((· - addHi) ∘ (· + addHi)) = (a2 :: tl).take p := by
        have := List.map_congr_left (l := (a2 :: tl).take p) (f := (· - addHi) ∘ (· + addHi)) (g := id)
          (fun x _ => by dsimp only [Function.comp_def, id]; omega)
        rw [this, List.map_id]
      have hm2 : ((a2 :: tl).drop p).map ((· - addLo) ∘ (· + addLo)) = (a2 :: tl).drop p := by
        have := List.map_congr_left (l := (a2 :: tl).drop p) (f := (· - addLo) ∘ (· + addLo)) (g := id)
          (fun x _ => by dsimp only [Function.comp_def, id]; omega)
        rw [this, List.map_id]
      rw [hm1, hm2, List.take_append_drop]
      have hgl : (((a2 :: tl).headD 0 + addHi + delta) :: (((a2 :: tl).take p).map (· + addHi) ++ ((a2 :: tl).drop p).map (· + addLo) ++ [b1 + addB])).getLastD 0 = b1 + addB := by
        have : (((a2 :: tl).headD 0 + addHi + delta) :: (((a2 :: tl).take p).map (· + addHi) ++ ((a2 :: tl).drop p).map (· + addLo) ++ [b1 + addB])) =
            (((a2 :: tl).headD 0 + addHi + delta) :: (((a2 :: tl).take p).map (· + addHi) ++ ((a2 :: tl).drop p).map (· + addLo))) ++ [b1 + addB] := rfl
        rw [this, getLastD_append_singleton]
      rw [hgl]; simp only [List.headD_cons, Nat.add_sub_cancel]

/-! #### 4B: Reusable pigeonhole gap-subtraction helper -/

def subPref (a b q : Nat) : List Nat → List Nat
  | [] => []
  | x :: tl =>
    if a > 0 then (x - q) :: subPref (a - 1) b q tl
    else if b > 0 then (x - (q + 1)) :: subPref 0 (b - 1) q tl
    else x :: tl

def addPref (a b q : Nat) : List Nat → List Nat
  | [] => []
  | x :: tl =>
    if a > 0 then (x + q) :: addPref (a - 1) b q tl
    else if b > 0 then (x + (q + 1)) :: addPref 0 (b - 1) q tl
    else x :: tl

theorem subPref_length (a b q : Nat) (l : List Nat) : (subPref a b q l).length = l.length := by
  induction l generalizing a b with
  | nil => rfl
  | cons x tl ih =>
    unfold subPref
    split
    · simp [ih]
    · split
      · simp [ih]
      · rfl

theorem subPref_props (a b q minVal : Nat) (l : List Nat)
    (hmin_pos : 1 ≤ minVal)
    (hpw : l.Pairwise (· ≥ ·)) (hmin : ∀ x ∈ l, minVal ≤ x)
    (hab : a + b ≤ l.length)
    (hgap : if a + b < l.length then l[a + b - 1]! ≥ l[a + b]! + (if b > 0 then q + 1 else q)
            else if a + b = 0 then True
            else l[l.length - 1]! ≥ minVal + (if b > 0 then q + 1 else q)) :
    (subPref a b q l).Pairwise (· ≥ ·) ∧
    (∀ x ∈ subPref a b q l, minVal ≤ x) ∧
    (subPref a b q l).sum + (a + b) * q + b = l.sum ∧
    addPref a b q (subPref a b q l) = l := by
  induction l generalizing a b with
  | nil =>
    have ha0 : a = 0 := by simp at hab; omega
    have hb0 : b = 0 := by simp at hab; omega
    subst ha0; subst hb0
    exact ⟨List.Pairwise.nil, by simp [subPref], by simp [subPref], rfl⟩
  | cons x tl ih =>
    have hpc := List.pairwise_cons.mp hpw
    have hmin_tl : ∀ y ∈ tl, minVal ≤ y := fun y hy => hmin y (List.mem_cons_of_mem _ hy)
    have hsub0 : ∀ u : List Nat, subPref 0 0 q u = u := fun u => by cases u <;> rfl
    have hadd0 : ∀ u : List Nat, addPref 0 0 q u = u := fun u => by cases u <;> rfl
    have hle_of_head : ∀ (u : List Nat) (M : Nat), u.Pairwise (· ≥ ·) → (u ≠ [] → u.headD 0 ≤ M) → ∀ y ∈ u, y ≤ M := by
      intro u M hup hh y hy
      cases u with
      | nil => simp at hy
      | cons h0 utl =>
        have hM := hh (List.cons_ne_nil h0 utl); simp only [List.headD_cons] at hM
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'; exact hM; have := (List.pairwise_cons.mp hup).1 y hy'; omega
    by_cases ha : a > 0
    · by_cases ha1b0 : a = 1 ∧ b = 0
      · rcases ha1b0 with ⟨rfl, rfl⟩
        unfold subPref; simp only [show (1 : Nat) > 0 by omega, ↓reduceIte, Nat.sub_self, hsub0]
        have hx_ge : ∀ y ∈ tl, x - q ≥ y := by
          intro y hy
          cases htl : tl with
          | nil => rw [htl] at hy; simp at hy
          | cons z tl' =>
            rw [htl] at hgap hpc hy
            have hlt : 1 + 0 < (x :: z :: tl').length := by simp
            simp only [hlt, ↓reduceIte, show ¬ (0 : Nat) > 0 by omega, Nat.add_zero, Nat.sub_self,
              List.getElem!_cons_zero, List.getElem!_cons_succ] at hgap
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy'; omega
            have := (List.pairwise_cons.mp hpc.2).1 y hy'; omega
        have hx_min : minVal ≤ x - q := by
          cases htl : tl with
          | nil => rw [htl] at hgap; simp at hgap; omega
          | cons z tl' => have h1 := hx_ge z (by rw [htl]; simp); have h2 := hmin_tl z (by rw [htl]; simp); omega
        refine ⟨List.pairwise_cons.mpr ⟨hx_ge, hpc.2⟩,
                fun y hy => by simp only [List.mem_cons] at hy; rcases hy with rfl | hy'; exact hx_min; exact hmin_tl y hy',
                by simp only [List.sum_cons, Nat.add_zero, Nat.one_mul]; omega,
                by unfold addPref; simp only [show (1 : Nat) > 0 by omega, ↓reduceIte, Nat.sub_self, hadd0]; congr 1; omega⟩
      · have hpos_next : a - 1 + b > 0 := by omega
        have htl_ne : tl ≠ [] := by intro h; rw [h] at hab; simp at hab; omega
        have hgap_tl : if a - 1 + b < tl.length then tl[a - 1 + b - 1]! ≥ tl[a - 1 + b]! + (if b > 0 then q + 1 else q)
            else if a - 1 + b = 0 then True
            else tl[tl.length - 1]! ≥ minVal + (if b > 0 then q + 1 else q) := by
          by_cases hlt : a - 1 + b < tl.length
          · have hlt' : a + b < (x :: tl).length := by simp; omega
            simp only [hlt, ↓reduceIte]; simp only [hlt', ↓reduceIte] at hgap
            have e1 : a + b - 1 = (a - 1 + b - 1) + 1 := by omega
            have e2 : a + b = (a - 1 + b) + 1 := by omega
            rw [e1, e2, List.getElem!_cons_succ, List.getElem!_cons_succ] at hgap; exact hgap
          · have hlt' : ¬ a + b < (x :: tl).length := by simp; omega
            have hne0 : ¬ a + b = 0 := by omega
            have hne0' : ¬ a - 1 + b = 0 := by omega
            simp only [hlt, hne0', ↓reduceIte]; simp only [hlt', hne0, ↓reduceIte] at hgap
            have e1 : (x :: tl).length - 1 = (tl.length - 1) + 1 := by cases tl with | nil => exact absurd rfl htl_ne | cons _ _ => simp
            rw [e1, List.getElem!_cons_succ] at hgap; exact hgap
        have hrec := ih (a - 1) b hpc.2 hmin_tl (by simp at hab; omega) hgap_tl
        have hhd_le : (subPref (a - 1) b q tl ≠ [] → (subPref (a - 1) b q tl).headD 0 ≤ x - q) := by
          intro _
          cases htl : tl with
          | nil => exact absurd htl htl_ne
          | cons z tl' =>
            have hxz : x ≥ z := hpc.1 z (by rw [htl]; simp)
            unfold subPref; by_cases ha' : a - 1 > 0
            · simp only [ha', ↓reduceIte, List.headD_cons]; omega
            · have hb' : b > 0 := by omega
              simp only [ha', hb', ↓reduceIte, List.headD_cons]; omega
        have hx_ge : ∀ y ∈ subPref (a - 1) b q tl, x - q ≥ y := hle_of_head _ (x - q) hrec.1 hhd_le
        have hx_min : minVal ≤ x - q := by
          cases htl : tl with
          | nil => exact absurd htl htl_ne
          | cons z tl' =>
            have hne_sp : subPref (a - 1) b q (z :: tl') ≠ [] := by
              intro h; have := congrArg List.length h; rw [subPref_length] at this; simp at this
            cases hsp : subPref (a - 1) b q (z :: tl') with
            | nil => exact absurd hsp hne_sp
            | cons w _ =>
              have h1 := hx_ge w (by rw [htl, hsp]; simp)
              have h2 := hrec.2.1 w (by rw [htl, hsp]; simp); omega
        unfold subPref; simp only [ha, ↓reduceIte]
        refine ⟨List.pairwise_cons.mpr ⟨hx_ge, hrec.1⟩,
                fun y hy => by simp only [List.mem_cons] at hy; rcases hy with rfl | hy'; exact hx_min; exact hrec.2.1 y hy',
                by simp only [List.sum_cons]; have : (a + b) * q = (a - 1 + b) * q + q := by
                     rw [show a + b = (a - 1 + b) + 1 by omega, Nat.add_mul, Nat.one_mul]
                   omega,
                by unfold addPref; simp only [ha, ↓reduceIte, hrec.2.2.2]; congr 1; omega⟩
    · have ha0 : a = 0 := by omega
      subst ha0
      by_cases hb : b > 0
      · by_cases hb1 : b = 1
        · subst hb1
          unfold subPref; simp only [show ¬ (0 : Nat) > 0 by omega, show (1 : Nat) > 0 by omega, ↓reduceIte, Nat.sub_self, hsub0]
          have hx_ge : ∀ y ∈ tl, x - (q + 1) ≥ y := by
            intro y hy
            cases htl : tl with
            | nil => rw [htl] at hy; simp at hy
            | cons z tl' =>
              rw [htl] at hgap hpc hy
              have hlt : 0 + 1 < (x :: z :: tl').length := by simp
              simp only [hlt, ↓reduceIte, show (1 : Nat) > 0 by omega, Nat.zero_add, Nat.sub_self,
                List.getElem!_cons_zero, List.getElem!_cons_succ] at hgap
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hy'; omega
              have := (List.pairwise_cons.mp hpc.2).1 y hy'; omega
          have hx_min : minVal ≤ x - (q + 1) := by
            cases htl : tl with
            | nil => rw [htl] at hgap; simp at hgap; omega
            | cons z tl' => have h1 := hx_ge z (by rw [htl]; simp); have h2 := hmin_tl z (by rw [htl]; simp); omega
          refine ⟨List.pairwise_cons.mpr ⟨hx_ge, hpc.2⟩,
                  fun y hy => by simp only [List.mem_cons] at hy; rcases hy with rfl | hy'; exact hx_min; exact hmin_tl y hy',
                  by simp only [List.sum_cons, Nat.zero_add, Nat.one_mul]; omega,
                  by unfold addPref; simp only [show ¬ (0 : Nat) > 0 by omega, show (1 : Nat) > 0 by omega, ↓reduceIte, Nat.sub_self, hadd0]; congr 1; omega⟩
        · have hb_next : b - 1 > 0 := by omega
          have htl_ne : tl ≠ [] := by intro h; rw [h] at hab; simp at hab; omega
          have hgap_tl : if 0 + (b - 1) < tl.length then tl[0 + (b - 1) - 1]! ≥ tl[0 + (b - 1)]! + (if b - 1 > 0 then q + 1 else q)
              else if 0 + (b - 1) = 0 then True
              else tl[tl.length - 1]! ≥ minVal + (if b - 1 > 0 then q + 1 else q) := by
            by_cases hlt : 0 + (b - 1) < tl.length
            · have hlt' : 0 + b < (x :: tl).length := by simp; omega
              simp only [hlt, hb_next, ↓reduceIte]; simp only [hlt', hb, ↓reduceIte] at hgap
              have e1 : 0 + b - 1 = (0 + (b - 1) - 1) + 1 := by omega
              have e2 : 0 + b = (0 + (b - 1)) + 1 := by omega
              rw [e1, e2, List.getElem!_cons_succ, List.getElem!_cons_succ] at hgap; exact hgap
            · have hlt' : ¬ 0 + b < (x :: tl).length := by simp; omega
              have hne0 : ¬ 0 + b = 0 := by omega
              have hne0' : ¬ 0 + (b - 1) = 0 := by omega
              simp only [hlt, hne0', hb_next, ↓reduceIte]; simp only [hlt', hne0, hb, ↓reduceIte] at hgap
              have e1 : (x :: tl).length - 1 = (tl.length - 1) + 1 := by cases tl with | nil => exact absurd rfl htl_ne | cons _ _ => simp
              rw [e1, List.getElem!_cons_succ] at hgap; exact hgap
          have hrec := ih 0 (b - 1) hpc.2 hmin_tl (by simp at hab; omega) hgap_tl
          have hhd_le : (subPref 0 (b - 1) q tl ≠ [] → (subPref 0 (b - 1) q tl).headD 0 ≤ x - (q + 1)) := by
            intro _
            cases htl : tl with
            | nil => exact absurd htl htl_ne
            | cons z tl' =>
              have hxz : x ≥ z := hpc.1 z (by rw [htl]; simp)
              unfold subPref; simp only [show ¬ (0 : Nat) > 0 by omega, hb_next, ↓reduceIte, List.headD_cons]; omega
          have hx_ge : ∀ y ∈ subPref 0 (b - 1) q tl, x - (q + 1) ≥ y := hle_of_head _ (x - (q + 1)) hrec.1 hhd_le
          have hx_min : minVal ≤ x - (q + 1) := by
            cases htl : tl with
            | nil => exact absurd htl htl_ne
            | cons z tl' =>
              have hne_sp : subPref 0 (b - 1) q (z :: tl') ≠ [] := by
                intro h; have := congrArg List.length h; rw [subPref_length] at this; simp at this
              cases hsp : subPref 0 (b - 1) q (z :: tl') with
              | nil => exact absurd hsp hne_sp
              | cons w _ =>
                have h1 := hx_ge w (by rw [htl, hsp]; simp)
                have h2 := hrec.2.1 w (by rw [htl, hsp]; simp); omega
          unfold subPref; simp only [show ¬ (0 : Nat) > 0 by omega, hb, ↓reduceIte]
          refine ⟨List.pairwise_cons.mpr ⟨hx_ge, hrec.1⟩,
                  fun y hy => by simp only [List.mem_cons] at hy; rcases hy with rfl | hy'; exact hx_min; exact hrec.2.1 y hy',
                  by simp only [List.sum_cons, Nat.zero_add] at hrec ⊢
                     have hbq : b * q = (b - 1) * q + q := by
                       calc b * q = ((b - 1) + 1) * q := by rw [Nat.sub_add_cancel (by omega)]
                         _ = (b - 1) * q + q := by rw [Nat.add_mul, Nat.one_mul]
                     omega,
                  by unfold addPref; simp only [show ¬ (0 : Nat) > 0 by omega, hb, ↓reduceIte, hrec.2.2.2]; congr 1; omega⟩
      · have hb0 : b = 0 := by omega
        subst hb0
        rw [hsub0, hadd0]
        exact ⟨hpw, hmin, by simp, rfl⟩

theorem subPref_gap01 (a b q : Nat) (x0 x1 : Nat) (tl : List Nat)
    (ha1 : 1 ≤ a) (hab2 : 2 ≤ a + b) (hx1 : x1 ≥ q + (if a = 1 ∧ b > 0 then 1 else 0)) (hx01 : x0 ≥ x1) :
    (subPref a b q (x0 :: x1 :: tl))[0]! - (subPref a b q (x0 :: x1 :: tl))[1]! =
      x0 - x1 + (if a = 1 ∧ b > 0 then 1 else 0) := by
  have ha_pos : a > 0 := by omega
  unfold subPref; simp only [ha_pos, ↓reduceIte]
  by_cases ha2 : a - 1 > 0
  · have hnot : ¬ (a = 1 ∧ b > 0) := by omega
    unfold subPref; simp only [ha2, hnot, ↓reduceIte, List.getElem!_cons_zero, List.getElem!_cons_succ]; omega
  · have ha1_eq : a = 1 := by omega
    subst ha1_eq
    have hb_pos : b > 0 := by omega
    unfold subPref
    simp only [show ¬ (1 - 1 : Nat) > 0 by omega, hb_pos, true_and, ↓reduceIte,
      List.getElem!_cons_zero, List.getElem!_cons_succ] at hx1 ⊢
    omega

def gapAt (mu : List Nat) (minVal j : Nat) : Nat :=
  if j < mu.length then mu[j - 1]! - mu[j]!
  else mu[mu.length - 1]! - minVal

def findGapAux (mu : List Nat) (minVal : Nat) (S : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 2
  | fuel + 1, j =>
    let sj := S j
    let need := (sj + j - 1) / j
    if gapAt mu minVal j ≥ need then j
    else findGapAux mu minVal S fuel (j + 1)

def findGap (mu : List Nat) (minVal : Nat) (S : Nat → Nat) : Nat :=
  findGapAux mu minVal S (mu.length - 1) 2

theorem telescope_gaps (mu : List Nat) (minVal : Nat)
    (hge2 : 2 ≤ mu.length) (hpw : mu.Pairwise (· ≥ ·)) (hmin : ∀ x ∈ mu, minVal ≤ x) :
    ((List.range (mu.length - 1)).map (fun i => (i + 2) * gapAt mu minVal (i + 2))).sum +
      (mu[0]! - mu[1]!) + mu.length * minVal = mu.sum := by
  -- Prove for general prefix: sum_{j=2..L} j * gap_j = (sum_{i=1..L-1} mu[i]) + mu[1] - L * minVal
  have hgen : ∀ (k : Nat) (u : List Nat), 1 ≤ k → 1 ≤ u.length → u.Pairwise (· ≥ ·) → (∀ x ∈ u, minVal ≤ x) →
      ((List.range u.length).map (fun i => (k + i) * (if i + 1 < u.length then u[i]! - u[i + 1]! else u[u.length - 1]! - minVal))).sum +
        (k + u.length - 1) * minVal = (k - 1) * u[0]! + u.sum := by
    intro k u
    induction u generalizing k with
    | nil => intro _ h; simp at h
    | cons a tl ih =>
      intro hk1 _ hup humin
      cases tl with
      | nil =>
        have ha : minVal ≤ a := humin a (by simp)
        simp only [List.length_singleton, show List.range 1 = [0] by decide, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, Nat.sub_self, show ¬ 0 + 1 < 1 by omega, ↓reduceIte,
          List.getElem!_cons_zero]
        have h1 : k * (a - minVal) + k * minVal = k * a := by
          rw [← Nat.mul_add, Nat.sub_add_cancel ha]
        cases k with
        | zero => omega
        | succ k' =>
          have hsub : k' + 1 + 1 - 1 = k' + 1 := by omega
          rw [hsub]
          simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul] at h1 ⊢; omega
      | cons b tl' =>
        have hpc := List.pairwise_cons.mp hup
        have hab : a ≥ b := hpc.1 b (by simp)
        have hrec := ih (k + 1) (by omega) (by simp) hpc.2 (fun x hx => humin x (List.mem_cons_of_mem _ hx))
        have hr_split : List.range (a :: b :: tl').length = 0 :: (List.range (b :: tl').length).map (· + 1) := by
          simp only [List.length_cons, List.range_succ_eq_map]
        rw [hr_split, List.map_cons, List.sum_cons, List.map_map]
        have htail_eq : ((List.range (b :: tl').length).map ((fun i => (k + i) * (if i + 1 < (a :: b :: tl').length then (a :: b :: tl')[i]! - (a :: b :: tl')[i + 1]! else (a :: b :: tl')[(a :: b :: tl').length - 1]! - minVal)) ∘ (· + 1))).sum =
            ((List.range (b :: tl').length).map (fun i => (k + 1 + i) * (if i + 1 < (b :: tl').length then (b :: tl')[i]! - (b :: tl')[i + 1]! else (b :: tl')[(b :: tl').length - 1]! - minVal))).sum := by
          apply congrArg List.sum; apply List.map_congr_left; intro i _
          dsimp only [Function.comp_def]
          have e1 : k + (i + 1) = k + 1 + i := by omega
          have e2 : (i + 1 + 1 < (a :: b :: tl').length) ↔ (i + 1 < (b :: tl').length) := by simp
          rw [e1]
          by_cases hlt : i + 1 < (b :: tl').length
          · have hlt' : i + 1 + 1 < (a :: b :: tl').length := e2.mpr hlt
            simp only [hlt, hlt', ↓reduceIte, List.getElem!_cons_succ]
          · have hlt' : ¬ i + 1 + 1 < (a :: b :: tl').length := fun h => hlt (e2.mp h)
            simp only [hlt, hlt', ↓reduceIte]
            have e3 : (a :: b :: tl').length - 1 = ((b :: tl').length - 1) + 1 := by simp
            rw [e3, List.getElem!_cons_succ]
        have h0_eq : (k + 0) * (if 0 + 1 < (a :: b :: tl').length then (a :: b :: tl')[0]! - (a :: b :: tl')[0 + 1]! else (a :: b :: tl')[(a :: b :: tl').length - 1]! - minVal) = k * (a - b) := by
          simp
        rw [h0_eq, htail_eq]
        have hmul_sub : k * (a - b) + k * b = k * a := by rw [← Nat.mul_add, Nat.sub_add_cancel hab]
        rw [List.sum_cons]
        have ha0 : (a :: b :: tl')[0]! = a := rfl
        have hb0 : (b :: tl')[0]! = b := rfl
        rw [ha0]; rw [hb0] at hrec
        have hlen_eq : k + 1 + (b :: tl').length - 1 = k + (a :: b :: tl').length - 1 := by simp; omega
        rw [hlen_eq] at hrec
        cases k with
        | zero => omega
        | succ k' =>
          have hk0 : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
          have hk1' : k' + 1 + 1 - 1 = k' + 1 := Nat.add_sub_cancel (k' + 1) 1
          rw [hk1'] at hrec
          rw [hk0]
          have hk1 : (k' + 1) * a = k' * a + a := by rw [Nat.add_mul, Nat.one_mul]
          have hk2 : (k' + 1) * b = k' * b + b := by rw [Nat.add_mul, Nat.one_mul]
          omega
  cases mu with
  | nil => simp at hge2
  | cons a0 tl =>
    cases tl with
    | nil => simp at hge2
    | cons a1 tl' =>
      have hpc := List.pairwise_cons.mp hpw
      have ha01 : a0 ≥ a1 := hpc.1 a1 (by simp)
      have h := hgen 2 (a1 :: tl') (by omega) (by simp) hpc.2 (fun x hx => hmin x (List.mem_cons_of_mem _ hx))
      have hmap_eq : ((List.range ((a0 :: a1 :: tl').length - 1)).map (fun i => (i + 2) * gapAt (a0 :: a1 :: tl') minVal (i + 2))).sum =
          ((List.range (a1 :: tl').length).map (fun i => (2 + i) * (if i + 1 < (a1 :: tl').length then (a1 :: tl')[i]! - (a1 :: tl')[i + 1]! else (a1 :: tl')[(a1 :: tl').length - 1]! - minVal))).sum := by
        have hrl : (a0 :: a1 :: tl').length - 1 = (a1 :: tl').length := by simp
        rw [hrl]
        apply congrArg List.sum; apply List.map_congr_left; intro i _
        unfold gapAt
        have e1 : i + 2 = 2 + i := by omega
        rw [e1]
        by_cases hlt : i + 1 < (a1 :: tl').length
        · have hlt' : 2 + i < (a0 :: a1 :: tl').length := by simp at hlt ⊢; omega
          simp only [hlt, hlt', ↓reduceIte]
          have e2 : 2 + i - 1 = i + 1 := by omega
          have e3 : 2 + i = (i + 1) + 1 := by omega
          rw [e2, e3, List.getElem!_cons_succ, List.getElem!_cons_succ]
        · have hlt' : ¬ 2 + i < (a0 :: a1 :: tl').length := by simp at hlt ⊢; omega
          simp only [hlt, hlt', ↓reduceIte]
          have e4 : (a0 :: a1 :: tl').length - 1 = ((a1 :: tl').length - 1) + 1 := by simp
          rw [e4, List.getElem!_cons_succ]
      rw [hmap_eq]
      simp only [List.length_cons, List.sum_cons, List.getElem!_cons_zero, List.getElem!_cons_succ,
        Nat.add_sub_cancel] at h ⊢
      have heq_len : 2 + (tl'.length + 1) - 1 = tl'.length + 1 + 1 := by omega
      rw [heq_len] at h
      omega

theorem findGap_spec (mu : List Nat) (minVal : Nat) (S : Nat → Nat)
    (hge2 : 2 ≤ mu.length) (hpw : mu.Pairwise (· ≥ ·)) (hmin : ∀ x ∈ mu, minVal ≤ x)
    (hSpos : ∀ j, 2 ≤ j → j ≤ mu.length → 1 ≤ S j)
    (hsum_gt : mu.sum > ((List.range (mu.length - 1)).map (fun i => let j := i + 2; j * ((S j - 1) / j))).sum +
        (mu[0]! - mu[1]!) + mu.length * minVal) :
    let j := findGap mu minVal S
    2 ≤ j ∧ j ≤ mu.length ∧ gapAt mu minVal j ≥ (S j + j - 1) / j := by
  have hex : ∃ j, 2 ≤ j ∧ j ≤ mu.length ∧ gapAt mu minVal j ≥ (S j + j - 1) / j := by
    have htel := telescope_gaps mu minVal hge2 hpw hmin
    have hfail : (∀ i ∈ List.range (mu.length - 1), (i + 2) * gapAt mu minVal (i + 2) ≤ (i + 2) * ((S (i + 2) - 1) / (i + 2))) →
        ((List.range (mu.length - 1)).map (fun i => (i + 2) * gapAt mu minVal (i + 2))).sum ≤
        ((List.range (mu.length - 1)).map (fun i => (i + 2) * ((S (i + 2) - 1) / (i + 2)))).sum := by
      intro h
      generalize List.range (mu.length - 1) = xs at h ⊢
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := h a (by simp)
        have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        omega
    -- By classical / decidable search over List.range (mu.length - 1)
    by_cases hall : (List.range (mu.length - 1)).all (fun i => decide (gapAt mu minVal (i + 2) < (S (i + 2) + (i + 2) - 1) / (i + 2))) = true
    · exfalso
      have hle : ∀ i ∈ List.range (mu.length - 1), (i + 2) * gapAt mu minVal (i + 2) ≤ (i + 2) * ((S (i + 2) - 1) / (i + 2)) := by
        intro i hi
        have hlt := decide_eq_true_eq.mp (List.all_eq_true.mp hall i hi)
        rw [List.mem_range] at hi
        have hs1 := hSpos (i + 2) (by omega) (by omega)
        have hdiv_eq : (S (i + 2) + (i + 2) - 1) / (i + 2) = (S (i + 2) - 1) / (i + 2) + 1 := by
          have : S (i + 2) + (i + 2) - 1 = (S (i + 2) - 1) + (i + 2) := by omega
          rw [this, Nat.add_div_right _ (by omega)]
        exact Nat.mul_le_mul_left (i + 2) (by omega)
      have := hfail hle
      dsimp only at hsum_gt
      omega
    · have hex_i : ∃ i ∈ List.range (mu.length - 1), ¬ gapAt mu minVal (i + 2) < (S (i + 2) + (i + 2) - 1) / (i + 2) := by
        have hnot : ¬ ∀ i ∈ List.range (mu.length - 1), decide (gapAt mu minVal (i + 2) < (S (i + 2) + (i + 2) - 1) / (i + 2)) = true :=
          fun h => hall (List.all_eq_true.mpr h)
        -- Constructive extraction from List.find?
        cases hf : (List.range (mu.length - 1)).find? (fun i => decide (gapAt mu minVal (i + 2) ≥ (S (i + 2) + (i + 2) - 1) / (i + 2))) with
        | none =>
          exfalso; apply hnot; intro i hi
          have hfn := List.find?_eq_none.mp hf i hi
          simp only [decide_eq_true_eq] at hfn ⊢; omega
        | some i =>
          have hmem := List.mem_of_find?_eq_some hf
          have hsat_b : decide (gapAt mu minVal (i + 2) ≥ (S (i + 2) + (i + 2) - 1) / (i + 2)) = true :=
            List.find?_some (p := fun i => decide (gapAt mu minVal (i + 2) ≥ (S (i + 2) + (i + 2) - 1) / (i + 2))) hf
          have hsat := decide_eq_true_eq.mp hsat_b
          exact ⟨i, hmem, by omega⟩
      rcases hex_i with ⟨i, hi, hsat⟩
      rw [List.mem_range] at hi
      exact ⟨i + 2, by omega, by omega, by omega⟩
  -- Prove findGapAux returns a valid j whenever one exists in [j0, j0 + fuel - 1]
  have haux : ∀ (fuel j0 : Nat),
      (∃ j, j0 ≤ j ∧ j < j0 + fuel ∧ gapAt mu minVal j ≥ (S j + j - 1) / j) →
      let j := findGapAux mu minVal S fuel j0
      j0 ≤ j ∧ j < j0 + fuel ∧ gapAt mu minVal j ≥ (S j + j - 1) / j := by
    intro fuel
    induction fuel with
    | zero => rintro j0 ⟨j, h1, h2, _⟩; omega
    | succ f' ih =>
      intro j0 ⟨j, hj1, hj2, hjsat⟩
      unfold findGapAux; dsimp only
      split
      · next hok => exact ⟨Nat.le_refl _, by omega, hok⟩
      · next hno =>
        have hne : j ≠ j0 := fun h => hno (h ▸ hjsat)
        have hrec := ih (j0 + 1) ⟨j, by omega, by omega, hjsat⟩
        exact ⟨by omega, by omega, hrec.2.2⟩
  rcases hex with ⟨j, hj1, hj2, hjsat⟩
  have hres := haux (mu.length - 1) 2 ⟨j, hj1, by omega, hjsat⟩
  unfold findGap
  exact ⟨hres.1, by omega, hres.2.2⟩

def pigeonS (d : List Nat) (u kBase minVal j : Nat) : Nat :=
  let d1 := d.headD 0
  let k := kBase + j
  (2 * d1 + 1) * k + d.sum + u + 2 * u * (minVal - 2) + (minVal - 1)

def pigeonMap (l : List Nat) (d : List Nat) (kBase : Nat) : List Nat × List Nat :=
  let u := l.length / 2
  let d1 := d.headD 0
  let minVal := d1 + 1
  let shiftA := minVal - 2
  let shiftB := minVal - 1
  let mu := l.dropLast.map (· + shiftA) ++ [l.getLastD 0 + shiftB]
  let j := findGap mu minVal (pigeonS d u kBase minVal)
  let k := kBase + j
  let S := pigeonS d u kBase minVal j
  let q := S / j
  let r := S % j
  (subPref (j - r) r q mu ++ List.replicate (2 * k) d1, d)

def pigeonInv (c d : List Nat) (kBase : Nat) : List Nat :=
  let d1 := d.headD 0
  let k := c.count d1 / 2
  let v := c.length / 2
  let u := v - k
  let L := 2 * u + 1
  let j := k - kBase
  let minVal := d1 + 1
  let shiftA := minVal - 2
  let shiftB := minVal - 1
  let S := pigeonS d u kBase minVal j
  let q := S / j
  let r := S % j
  let mu := addPref (j - r) r q (c.take L)
  mu.dropLast.map (· - shiftA) ++ [mu.getLastD 0 - shiftB]

private theorem getLastD_eq_getLast {l : List Nat} (h : l ≠ []) :
    l.getLastD 0 = l.getLast h := by
  induction l with
  | nil => exact absurd rfl h
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' => exact ih (List.cons_ne_nil b tl')

private theorem pairwise_ge_dropLast' {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) :
    l.dropLast.Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      have hpc := List.pairwise_cons.mp hpw
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b tl')]
      refine List.pairwise_cons.mpr ⟨fun y hy => hpc.1 y (by
        rw [← dropLast_append_getLast' (b :: tl') (List.cons_ne_nil b tl')]
        exact List.mem_append_left _ hy), ih hpc.2⟩

private theorem getElem!_append_left' {l1 l2 : List Nat} {i : Nat} (hi : i < l1.length) :
    (l1 ++ l2)[i]! = l1[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getElem!_append_right' {l1 l2 : List Nat} {i : Nat} (hi : l1.length ≤ i) :
    (l1 ++ l2)[i]! = l2[i - l1.length]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getElem!_replicate' {n x i : Nat} (hi : i < n) :
    (List.replicate n x)[i]! = x := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  simp [hi]

private theorem sum_replicate_nat (n x : Nat) : (List.replicate n x).sum = n * x := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, List.sum_cons, ih, Nat.add_mul, Nat.one_mul]; omega

private theorem pairwise_ge_getElem! {l : List Nat} (hpw : l.Pairwise (· ≥ ·))
    {i j : Nat} (hij : i < j) (hj : j < l.length) : l[i]! ≥ l[j]! := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a tl ih =>
    have hpc := List.pairwise_cons.mp hpw
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
        have hj' : j' < tl.length := by simp at hj; omega
        have hmem : tl[j']! ∈ tl := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj']
          exact List.getElem_mem hj'
        exact hpc.1 _ hmem
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem!_cons_succ]
        exact ih hpc.2 (by omega) (by simp at hj; omega)

theorem pigeonMap_props {m u D kBase : Nat} {l d : List Nat}
    (hl : IsBad m l) (hu : 1 ≤ u) (hlen : l.length = 2 * u + 1)
    (hD : l[0]! - l[1]! = D)
    (hd_strict : d.Pairwise (· > ·)) (hd_pos : ∀ x ∈ d, 1 ≤ x) (hd_ne : d ≠ [])
    (hunused : D + 1 ≤ u + kBase + 2 + (d.length - 1) / 2)
    (hm_gt :
      let d1 := d.headD 0
      let minVal := d1 + 1
      let shiftA := minVal - 2
      let shiftB := minVal - 1
      m + 2 * u * shiftA + shiftB >
        ((List.range (2 * u)).map (fun i => let j := i + 2; j * ((pigeonS d u kBase minVal j - 1) / j))).sum +
          D + (2 * u + 1) * minVal) :
    let p := pigeonMap l d kBase
    let c := p.1
    let d1 := d.headD 0
    IsE m c d ∧ isUnusedPair p = true ∧
    p.2 = d ∧
    (∃ j, 2 ≤ j ∧ j ≤ 2 * u + 1 ∧
      c.count d1 = 2 * (kBase + j) ∧
      c.length = 2 * (u + kBase + j) + 1) ∧
    (c[0]! - c[1]! = D ∨ c[0]! - c[1]! = D + 1) ∧
    (u + 3 ≤ kBase + 2 → c[c.length / 2 - 2]! = c[c.length / 2 - 1]!) ∧
    pigeonInv c d kBase = l := by
  rcases hl with ⟨⟨hpw_l, hpos_l, hsum_l⟩, _, hlast_lt⟩
  have hl_ne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hu_eq : l.length / 2 = u := by omega
  have hd1_ge1 : 1 ≤ d.headD 0 := by
    cases d with
    | nil => exact absurd rfl hd_ne
    | cons d0 _ => exact hd_pos d0 (by simp)
  have hd_le_d1 : ∀ y ∈ d, y ≤ d.headD 0 := by
    cases d with
    | nil => exact absurd rfl hd_ne
    | cons d0 tl =>
      intro y hy; simp only [List.headD_cons, List.mem_cons] at hy ⊢
      rcases hy with rfl | hy'
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp hd_strict).1 y hy')
  let d1 := d.headD 0
  let minVal := d1 + 1
  let shiftA := minVal - 2
  let shiftB := minVal - 1
  let b1 := l.getLastD 0
  have hb1_eq : b1 = l.getLast hl_ne := getLastD_eq_getLast hl_ne
  have hb1_pos : 1 ≤ b1 := by rw [hb1_eq]; exact hpos_l _ (List.getLast_mem hl_ne)
  have hdl_len : l.dropLast.length = 2 * u := by rw [List.length_dropLast, hlen]; omega
  have hdl_sum : l.dropLast.sum + b1 = m := by
    have h := congrArg List.sum (dropLast_append_getLast' l hl_ne)
    rw [List.sum_append, List.sum_singleton, ← hb1_eq, hsum_l] at h; exact h
  have hdl_gt : ∀ x ∈ l.dropLast, b1 + 1 ≤ x := fun x hx => by
    have := hlast_lt hl_ne x hx; rw [← hb1_eq] at this; omega
  let mu := l.dropLast.map (· + shiftA) ++ [b1 + shiftB]
  have hmu_len : mu.length = 2 * u + 1 := by
    simp only [mu, List.length_append, List.length_map, List.length_singleton, hdl_len]
  have hmu_pw : mu.Pairwise (· ≥ ·) := by
    simp only [mu]; rw [List.pairwise_append]
    refine ⟨by rw [List.pairwise_map]; exact (pairwise_ge_dropLast' hpw_l).imp (fun h => by omega),
            by simp, fun x hx y hy => by
              rw [List.mem_map] at hx; simp at hy; rcases hx with ⟨z, hz, rfl⟩
              have := hdl_gt z hz; subst hy; omega⟩
  have hmu_min : ∀ x ∈ mu, minVal ≤ x := by
    intro x hx; simp only [mu, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨z, hz, rfl⟩ | rfl
    · have := hdl_gt z hz; omega
    · omega
  have hmu_sum : mu.sum = m + 2 * u * shiftA + shiftB := by
    simp only [mu, List.sum_append, sum_map_add_const', List.sum_singleton, hdl_len]; omega
  have hmu_gap01 : mu[0]! - mu[1]! = D := by
    cases l with
    | nil => simp at hlen
    | cons a0 tl =>
      cases tl with
      | nil => simp at hlen; omega
      | cons a1 tl' =>
        cases tl' with
        | nil => simp at hlen; omega
        | cons a2 tl'' =>
          have ha01 : a0 ≥ a1 := (List.pairwise_cons.mp hpw_l).1 a1 (by simp)
          simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hD
          have hdl_cons : (a0 :: a1 :: a2 :: tl'').dropLast = a0 :: a1 :: (a2 :: tl'').dropLast := by
            simp [List.dropLast_cons_of_ne_nil]
          simp only [mu, hdl_cons, List.map_cons, List.cons_append, List.getElem!_cons_zero, List.getElem!_cons_succ]
          omega
  have hSpos : ∀ j, 2 ≤ j → j ≤ mu.length → 1 ≤ pigeonS d u kBase minVal j := by
    intro j hj _
    unfold pigeonS; dsimp only
    have : 1 ≤ (2 * d1 + 1) * (kBase + j) := Nat.mul_pos (by omega) (by omega)
    omega
  have hsum_gt_mu : mu.sum > ((List.range (mu.length - 1)).map (fun i => let j := i + 2; j * ((pigeonS d u kBase minVal j - 1) / j))).sum +
      (mu[0]! - mu[1]!) + mu.length * minVal := by
    rw [hmu_sum, hmu_len, hmu_gap01, show 2 * u + 1 - 1 = 2 * u by omega]
    exact hm_gt
  have hfg := findGap_spec mu minVal (pigeonS d u kBase minVal) (by omega) hmu_pw hmu_min hSpos hsum_gt_mu
  dsimp only at hfg
  let j := findGap mu minVal (pigeonS d u kBase minVal)
  have hj2 : 2 ≤ j := hfg.1
  have hjL : j ≤ 2 * u + 1 := by omega
  let k := kBase + j
  let S := pigeonS d u kBase minVal j
  let q := S / j
  let r := S % j
  have hqr : j * q + r = S := Nat.div_add_mod S j
  have hr_lt : r < j := Nat.mod_lt S (by omega)
  have hneed_eq : (S + j - 1) / j = if r > 0 then q + 1 else q := by
    by_cases hr0 : r > 0
    · simp only [hr0, ↓reduceIte]
      have heq : S + j - 1 = (r - 1) + (q + 1) * j := by
        rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm q j]; omega
      rw [heq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · simp only [hr0, ↓reduceIte]
      have hr_zero : r = 0 := by omega
      have heq : S + j - 1 = (j - 1) + q * j := by rw [Nat.mul_comm q j]; omega
      rw [heq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hgap_sub : if j - r + r < mu.length then mu[j - r + r - 1]! ≥ mu[j - r + r]! + (if r > 0 then q + 1 else q)
      else if j - r + r = 0 then True
      else mu[mu.length - 1]! ≥ minVal + (if r > 0 then q + 1 else q) := by
    have hjr : j - r + r = j := by omega
    rw [hjr]
    have hge_need : gapAt mu minVal j ≥ (if r > 0 then q + 1 else q) := by rw [← hneed_eq]; exact hfg.2.2
    unfold gapAt at hge_need
    by_cases hlt : j < mu.length
    · simp only [hlt, ↓reduceIte] at hge_need ⊢
      have hmono : mu[j - 1]! ≥ mu[j]! := pairwise_ge_getElem! hmu_pw (by omega) hlt
      omega
    · have hne0 : j ≠ 0 := by omega
      simp only [hlt, hne0, ↓reduceIte] at hge_need ⊢
      have hlast_mem : mu[mu.length - 1]! ∈ mu := by
        have hlt1 : mu.length - 1 < mu.length := by omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]
        exact List.getElem_mem hlt1
      have hmin_last : minVal ≤ mu[mu.length - 1]! := hmu_min _ hlast_mem
      omega
  have hsp := subPref_props (j - r) r q minVal mu (by omega) hmu_pw hmu_min (by omega) hgap_sub
  let cCore := subPref (j - r) r q mu
  have hcCore_len : cCore.length = 2 * u + 1 := by rw [subPref_length, hmu_len]
  have hcCore_sum : cCore.sum + S = mu.sum := by
    have h1 := hsp.2.2.1
    rw [show j - r + r = j by omega] at h1
    dsimp only [cCore]; omega
  let c := cCore ++ List.replicate (2 * k) d1
  have hp_eq : pigeonMap l d kBase = (c, d) := by
    unfold pigeonMap; dsimp only; rw [hu_eq]
  have hc_len : c.length = 2 * (u + k) + 1 := by
    simp only [c, List.length_append, hcCore_len, List.length_replicate]; omega
  have hc_pw : c.Pairwise (· ≥ ·) := by
    simp only [c]; rw [List.pairwise_append]
    refine ⟨hsp.1, List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _)),
      fun x hx y hy => by
        rw [List.mem_replicate] at hy; have hx' := hsp.2.1 x hx; rw [hy.2]; omega⟩
  have hc_ge_d1 : ∀ x ∈ c, d1 ≤ x := by
    intro x hx; simp only [c, List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · have := hsp.2.1 x hx; omega
    · exact Nat.le_refl _
  have hc_sum : c.sum + d.sum + c.length / 2 = m := by
    have hc_s : c.sum = cCore.sum + 2 * k * d1 := by
      simp only [c, List.sum_append, sum_replicate_nat]
    have hS_def : S = (2 * d1 + 1) * k + d.sum + u + 2 * u * shiftA + shiftB := rfl
    have hmul : (2 * d1 + 1) * k = 2 * k * d1 + k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm d1 k, ← Nat.mul_assoc]
    have hdiv : c.length / 2 = u + k := by omega
    omega
  have hc_gap01 : c[0]! - c[1]! = D + (if j - r = 1 ∧ r > 0 then 1 else 0) := by
    have hc0 : c[0]! = cCore[0]! := getElem!_append_left' (by omega)
    have hc1 : c[1]! = cCore[1]! := getElem!_append_left' (by omega)
    rw [hc0, hc1]
    have hmu_cons : ∃ x0 x1 tl1, mu = x0 :: x1 :: tl1 := by
      generalize mu = mu' at hmu_len
      cases mu' with
      | nil => simp at hmu_len
      | cons x0 tl0 =>
        cases tl0 with
        | nil => simp at hmu_len; omega
        | cons x1 tl1 => exact ⟨x0, x1, tl1, rfl⟩
    rcases hmu_cons with ⟨x0, x1, tl1, hmu_c⟩
    have hx01 : x0 ≥ x1 := (List.pairwise_cons.mp (hmu_c ▸ hmu_pw)).1 x1 (by simp)
    have hgap_x : x0 - x1 = D := by
      rw [hmu_c] at hmu_gap01
      simpa only [List.getElem!_cons_zero, List.getElem!_cons_succ] using hmu_gap01
    have hx1_ge : x1 ≥ q + (if j - r = 1 ∧ r > 0 then 1 else 0) := by
      have hc1_mem : cCore[1]! ∈ cCore := by
        have h1lt : 1 < cCore.length := by omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1lt]
        exact List.getElem_mem h1lt
      have hc1_min : minVal ≤ cCore[1]! := hsp.2.1 _ hc1_mem
      have hc1_val : cCore[1]! = x1 - (q + (if j - r = 1 ∧ r > 0 then 1 else 0)) := by
        show (subPref (j - r) r q mu)[1]! = _
        rw [hmu_c]
        have ha_pos : j - r > 0 := by omega
        unfold subPref; simp only [ha_pos, ↓reduceIte]
        by_cases ha2 : j - r - 1 > 0
        · have hnot : ¬ (j - r = 1 ∧ r > 0) := by omega
          unfold subPref; simp only [ha2, hnot, ↓reduceIte, List.getElem!_cons_succ, List.getElem!_cons_zero]; omega
        · have ha1 : j - r = 1 := by omega
          have hr_pos : r > 0 := by omega
          rw [ha1]
          unfold subPref
          simp only [show ¬ (1 - 1 : Nat) > 0 by omega, hr_pos, true_and, ↓reduceIte,
            List.getElem!_cons_succ, List.getElem!_cons_zero]
      omega
    have hsg := subPref_gap01 (j - r) r q x0 x1 tl1 (by omega) (by omega) hx1_ge hx01
    rw [hgap_x] at hsg
    show (subPref (j - r) r q mu)[0]! - (subPref (j - r) r q mu)[1]! = _
    rw [hmu_c]; exact hsg
  have hcount_c : c.count d1 = 2 * k := by
    simp only [c, List.count_append, List.count_replicate_self]
    have h0 : cCore.count d1 = 0 := List.count_eq_zero.mpr (fun hm => by have := hsp.2.1 d1 hm; omega)
    omega
  have hIsE : IsE m c d :=
    ⟨hc_pw, fun x hx => by have := hc_ge_d1 x hx; omega, by omega,
     hd_strict, hd_pos, hd_ne,
     fun x hx y hy => by have := hc_ge_d1 x hx; have := hd_le_d1 y hy; omega,
     hc_sum⟩
  have hUnused : isUnusedPair (c, d) = true := by
    unfold isUnusedPair; dsimp only
    have hv : c.length / 2 = u + k := by omega
    have hv_ne : ¬ u + k = 0 := by omega
    rw [hv]; simp only [hv_ne, ↓reduceIte, decide_eq_true_eq]
    split at hc_gap01 <;> omega
  have hgap_or : c[0]! - c[1]! = D ∨ c[0]! - c[1]! = D + 1 := by
    split at hc_gap01
    · right; exact hc_gap01
    · left; omega
  have hmid_eq : u + 3 ≤ kBase + 2 → c[c.length / 2 - 2]! = c[c.length / 2 - 1]! := by
    intro hkb
    have hv : c.length / 2 = u + k := by omega
    rw [hv]
    have h1 : c[u + k - 2]! = d1 := by
      rw [getElem!_append_right' (by omega), getElem!_replicate' (by omega)]
    have h2 : c[u + k - 1]! = d1 := by
      rw [getElem!_append_right' (by omega), getElem!_replicate' (by omega)]
    rw [h1, h2]
  have hinv : pigeonInv c d kBase = l := by
    unfold pigeonInv; dsimp only
    rw [hcount_c, hc_len]
    have hk_eq : 2 * k / 2 = k := by omega
    have hv_eq : (2 * (u + k) + 1) / 2 = u + k := by omega
    have hu'_eq : u + k - k = u := by omega
    have hj'_eq : k - kBase = j := by omega
    rw [hk_eq, hv_eq, hu'_eq, hj'_eq]
    have htk : c.take (2 * u + 1) = cCore := by
      simp only [c]; rw [← hcCore_len, List.take_left]
    rw [htk, hsp.2.2.2]
    have hmu_dl : mu.dropLast = l.dropLast.map (· + shiftA) := by
      simp only [mu]; rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ []), List.dropLast_singleton, List.append_nil]
    have hmu_gl : mu.getLastD 0 = b1 + shiftB := getLastD_append_singleton _ _ 0
    rw [hmu_dl, hmu_gl, List.map_map]
    have hmap_id : l.dropLast.map ((· - shiftA) ∘ (· + shiftA)) = l.dropLast := by
      have := List.map_congr_left (l := l.dropLast) (f := (· - shiftA) ∘ (· + shiftA)) (g := id)
        (fun x _ => by dsimp only [Function.comp_def, id]; omega)
      rw [this, List.map_id]
    rw [hmap_id, Nat.add_sub_cancel, hb1_eq]
    exact dropLast_append_getLast' l hl_ne
  rw [hp_eq]
  exact ⟨hIsE, hUnused, rfl, ⟨j, hj2, hjL, hcount_c, by dsimp only; omega⟩, hgap_or, hmid_eq, hinv⟩

/-! #### 4C: Complete injection `mapAll : Bad(m) ↪ Unused(m)` and strict witness for `m ≥ 188` -/

private theorem dropLast_append_singleton (xs : List Nat) (x : Nat) :
    (xs ++ [x]).dropLast = xs := by
  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil x []), List.dropLast_singleton, List.append_nil]

private theorem decomp_bad {m u : Nat} {l : List Nat}
    (hl : IsBad m l) (hu : 1 ≤ u) (hlen : l.length = 2 * u + 1) :
    ∃ a2 tl b1,
      l = ((a2 + (l[0]! - l[1]!)) :: a2 :: tl) ++ [b1] ∧
      (a2 :: tl).length = 2 * u - 1 ∧
      (a2 :: tl).Pairwise (· ≥ ·) ∧
      (∀ x ∈ a2 :: tl, b1 + 1 ≤ x) ∧
      1 ≤ b1 ∧
      (a2 + (l[0]! - l[1]!)) + (a2 :: tl).sum + b1 = m := by
  rcases hl with ⟨⟨hpw, hpos, hsum⟩, _, hlast_lt⟩
  have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hdl := dropLast_append_getLast' l hne
  let b1 := l.getLast hne
  have hb1_pos : 1 ≤ b1 := hpos b1 (List.getLast_mem hne)
  have hdl_len : l.dropLast.length = 2 * u := by rw [List.length_dropLast, hlen]; omega
  cases hdl_eq : l.dropLast with
  | nil => rw [hdl_eq] at hdl_len; simp at hdl_len; omega
  | cons a0 rest =>
    cases rest with
    | nil => rw [hdl_eq] at hdl_len; simp at hdl_len; omega
    | cons a2 tl =>
      have hl_eq : l = (a0 :: a2 :: tl) ++ [b1] := by rw [← hdl, hdl_eq]
      have hpw_dl : (a0 :: a2 :: tl).Pairwise (· ≥ ·) := hdl_eq ▸ pairwise_ge_dropLast' hpw
      have hpc := List.pairwise_cons.mp hpw_dl
      have ha02 : a0 ≥ a2 := hpc.1 a2 (by simp)
      have hl01 : l[0]! - l[1]! = a0 - a2 := by
        rw [hl_eq]; simp only [List.cons_append, List.getElem!_cons_zero, List.getElem!_cons_succ]
      have ha0_eq : a2 + (l[0]! - l[1]!) = a0 := by omega
      have hsum' : a0 + (a2 :: tl).sum + b1 = m := by
        have h := congrArg List.sum hl_eq
        rw [List.sum_append, List.sum_cons, List.sum_singleton] at h
        omega
      refine ⟨a2, tl, b1, ?_, by rw [hdl_eq] at hdl_len; simp at hdl_len ⊢; omega, hpc.2, ?_, hb1_pos, by omega⟩
      · rw [ha0_eq]; exact hl_eq
      · intro x hx
        have hx' : x ∈ l.dropLast := by rw [hdl_eq]; exact List.mem_cons_of_mem a0 hx
        have := hlast_lt hne x hx'; omega

private theorem tilingCore_to_unused {m u D p delta addHi addLo addB : Nat}
    {aRest d : List Nat} {b1 : Nat}
    (hu : 1 ≤ u) (haRest_len : aRest.length = 2 * u - 1)
    (hpw : aRest.Pairwise (· ≥ ·)) (hge : ∀ x ∈ aRest, b1 + 1 ≤ x) (hb1 : 1 ≤ b1)
    (hsum : (aRest.headD 0 + D) + aRest.sum + b1 = m)
    (hp : p ≤ aRest.length) (hhi : addLo ≤ addHi) (hsepB : addB ≤ addLo + 1)
    (hd_strict : d.Pairwise (· > ·)) (hd_pos : ∀ x ∈ d, 1 ≤ x) (hd_ne : d ≠ [])
    (hd_head : d.headD 0 ≤ 1 + addB)
    (hD_eq : D = delta + (p + 1) * addHi + (aRest.length - p) * addLo + addB + d.sum + u)
    (hgap_ok : delta + (if p = 0 then addHi - addLo else 0) ≤ u + (d.length - 1) / 2) :
    let c := tilingCore aRest b1 p delta addHi addLo addB
    IsE m c d ∧ isUnusedPair (c, d) = true ∧
    c.length = 2 * u + 1 ∧
    c[0]! - c[1]! = delta + (if p = 0 then addHi - addLo else 0) ∧
    tilingUnCore c p addHi addLo addB D = (aRest.headD 0 + D) :: aRest ++ [b1] := by
  have hne : aRest ≠ [] := by intro h; rw [h] at haRest_len; simp at haRest_len; omega
  have htc := tilingCore_props (delta := delta) (D := D) hne hpw hge hb1 hp hhi hsepB
  dsimp only at htc ⊢
  rcases htc with ⟨hc_pw, hc_ge, hc_len, hc_sum, hc_gap, hc_inv⟩
  have hc_len' : (tilingCore aRest b1 p delta addHi addLo addB).length = 2 * u + 1 := by omega
  have hd_le : ∀ y ∈ d, y ≤ d.headD 0 := by
    cases d with
    | nil => exact absurd rfl hd_ne
    | cons d0 tl =>
      intro y hy; simp only [List.headD_cons, List.mem_cons] at hy ⊢
      rcases hy with rfl | hy'; exact Nat.le_refl _; exact Nat.le_of_lt ((List.pairwise_cons.mp hd_strict).1 y hy')
  have hmul : (p + 1) * addHi = p * addHi + addHi := by rw [Nat.add_mul, Nat.one_mul]
  have hIsE : IsE m (tilingCore aRest b1 p delta addHi addLo addB) d :=
    ⟨hc_pw, fun x hx => by have := hc_ge x hx; omega, by omega,
     hd_strict, hd_pos, hd_ne,
     fun x hx y hy => by have := hc_ge x hx; have := hd_le y hy; omega,
     by omega⟩
  have hUnused : isUnusedPair (tilingCore aRest b1 p delta addHi addLo addB, d) = true := by
    unfold isUnusedPair; dsimp only
    rw [hc_len', show (2 * u + 1) / 2 = u by omega]
    simp only [show ¬ u = 0 by omega, ↓reduceIte, decide_eq_true_eq]
    omega
  exact ⟨hIsE, hUnused, hc_len', hc_gap, hc_inv⟩

def mapAllTilingU4 (aRest : List Nat) (b1 u D s off : Nat) : List Nat × List Nat :=
  if off ≤ 1 then (tilingCore aRest b1 (u - 1) off (s - 1) (s - 2) (s - 1), [s, 1])
  else if off ≤ u - 2 then (tilingCore aRest b1 (u - 3) (off + 2) (s - 1) (s - 2) (s - 1), [s, 1])
  else if s = 2 then
    let delta := D - (3 * u + 1)
    ((aRest.headD 0 + 1 + delta) :: aRest.dropLast.map (· + 1), [aRest.getLastD 0 + 1, b1 + 1, 1])
  else if 5 ≤ u then
    (tilingCore aRest b1 (u - 3) off (s - 1) (s - 2) (s - 1), [s, 2, 1])
  else if off = 4 then
    (tilingCore aRest b1 1 4 (s - 1) (s - 2) (s - 1), [s, 2, 1])
  else
    (tilingCore aRest b1 0 5 (s - 2) (s - 2) (s - 1), [s, 2, 1])

def mapAllTilingCore (aRest : List Nat) (b1 u D s base0 off : Nat) : List Nat × List Nat :=
  if D ≤ base0 + u then
    (tilingCore aRest b1 0 (D - base0) (s - 2) (s - 2) (s - 1), [s])
  else
    if u = 1 then
      if off = 0 then (tilingCore aRest b1 0 0 (s - 1) (s - 2) (s - 1), [s, 1])
      else (tilingCore aRest b1 0 0 (s - 2) (s - 2) (s - 1), [s, 2, 1])
    else if u = 2 then
      if off ≤ 1 then (tilingCore aRest b1 1 off (s - 1) (s - 2) (s - 1), [s, 1])
      else (tilingCore aRest b1 0 0 (s - 2) (s - 2) (s - 1), [s, 3, 2])
    else if u = 3 then
      if off ≤ 1 then (tilingCore aRest b1 2 off (s - 1) (s - 2) (s - 1), [s, 1])
      else if s = 2 then
        let delta := D - (3 * u + 1)
        ((aRest.headD 0 + 1 + delta) :: aRest.dropLast.map (· + 1), [aRest.getLastD 0 + 1, b1 + 1, 1])
      else (tilingCore aRest b1 0 (off - 2) (s - 2) (s - 2) (s - 1), [s, 3, 2, 1])
    else
      mapAllTilingU4 aRest b1 u D s off

def mapAllTiling (aRest : List Nat) (b1 u D : Nat) : List Nat × List Nat :=
  let s := (D + 3 * u + 1) / (2 * u + 2)
  let base0 := (2 * s - 3) * u + (2 * s - 1)
  let base1 := (2 * s - 2) * u + 2 * s
  mapAllTilingCore aRest b1 u D s base0 (D - base1)

def mapAllPigeon (l : List Nat) (u D : Nat) : List Nat × List Nat :=
  if u = 1 then
    if D = 2 then pigeonMap l [1] 2
    else if D = 7 then pigeonMap l [1] 5
    else if D = 3 then pigeonMap l [4, 3, 2] 0
    else mapAllTiling l.dropLast.tail (l.getLastD 0) u D
  else if u = 2 then
    if D = 2 then pigeonMap l [1] 3
    else if D = 4 then pigeonMap l [1] 3
    else if D = 10 then pigeonMap l [1] 7
    else if D = 3 then pigeonMap l [1] 8
    else mapAllTiling l.dropLast.tail (l.getLastD 0) u D
  else if u = 3 ∧ D = 5 then pigeonMap l [1] 4
  else mapAllTiling l.dropLast.tail (l.getLastD 0) u D

def mapAll (m : Nat) (l : List Nat) : List Nat × List Nat :=
  let u := l.length / 2
  if u = 0 then
    let q := (m - 11) / 4
    let r := (m - 11) % 4
    (if r ≤ 2 then [q + r, q, q] else [q + 2, q + 1, q], [q, 4, 3, 2, 1])
  else
    let a := l.dropLast
    let aRest := a.tail
    let b1 := l.getLastD 0
    let D := l[0]! - l[1]!
    if (u ≠ 2 ∧ D ≤ u) ∨ (u = 2 ∧ D ≤ 1) then
      (a.take (u - 1) ++ (a.drop (u - 1)).map (· - 1) ++ [b1], [1])
    else if (u = 3 ∧ D = 4) ∨ (4 ≤ u ∧ (D = u + 1 ∨ D = u + 2)) then
      let delta := D - (u - 1)
      ((aRest.headD 0 + delta) :: aRest.dropLast, [aRest.getLastD 0, b1])
    else if u = 2 ∧ D = 16 then
      (tilingCore aRest b1 1 0 2 1 2, [3, 2, 1])
    else if u = 3 ∧ (D = 20 ∨ D = 21) then
      (tilingCore aRest b1 2 (D - 20) 2 1 2, [3, 2, 1])
    else
      mapAllPigeon l u D

def invAll (p : List Nat × List Nat) : List Nat :=
  let c := p.1
  let d := p.2
  let v := c.length / 2
  let t := d.length
  let delta := c[0]! - c[1]!
  if t = 5 then [c.sum + d.sum + v]
  else if d = [1] then
    if 2 ≤ v ∧ c[v - 2]! = c[v - 1]! then
      let k := c.count 1 / 2
      let u := v - k
      if u = 3 then pigeonInv c [1] 4
      else if u = 2 then
        if k ≤ 8 then pigeonInv c [1] 3
        else if 10 ≤ delta then pigeonInv c [1] 7
        else pigeonInv c [1] 8
      else
        if k ≤ 5 then pigeonInv c [1] 2
        else pigeonInv c [1] 5
    else
      c.take (v - 1) ++ ((c.drop (v - 1)).take (v + 1)).map (· + 1) ++ [c[2 * v]!]
  else if t = 1 then
    let s := d.headD 0
    let D := (2 * s - 3) * v + (2 * s - 1) + delta
    tilingUnCore c 0 (s - 2) (s - 2) (s - 1) D
  else if t = 2 then
    if delta = 2 ∨ delta = 3 then
      let u := v + 1
      let D := (u - 1) + delta
      (c[1]! + D) :: c.tail ++ d
    else
      let s := d.headD 0
      if v = 1 then
        tilingUnCore c 0 (s - 1) (s - 2) (s - 1) (4 * s - 2)
      else if delta ≤ 1 then
        let D := (2 * s - 2) * v + 2 * s + delta
        tilingUnCore c (v - 1) (s - 1) (s - 2) (s - 1) D
      else
        let D := (2 * s - 2) * v + 2 * s + (delta - 2)
        tilingUnCore c (v - 3) (s - 1) (s - 2) (s - 1) D
  else if t = 3 then
    if d = [4, 3, 2] ∧ 3 ≤ v then pigeonInv c [4, 3, 2] 0
    else if d[1]! = 3 ∧ d[2]! = 2 then
      let s := d.headD 0
      tilingUnCore c 0 (s - 2) (s - 2) (s - 1) (6 * s - 2)
    else if delta = 2 ∨ delta = 3 then
      let u := v + 1
      let D := 3 * u + 1 + delta
      let aMid := c.tail.map (· - 1)
      (aMid.headD 0 + D) :: aMid ++ [d[0]! - 1, d[1]! - 1]
    else
      let s := d.headD 0
      if v = 1 then tilingUnCore c 0 (s - 2) (s - 2) (s - 1) (4 * s - 1)
      else if v = 2 then tilingUnCore c 1 2 1 2 16
      else if v = 3 then tilingUnCore c 2 2 1 2 (20 + delta)
      else if 5 ≤ v then
        let D := (2 * s - 2) * v + 2 * s + delta
        tilingUnCore c (v - 3) (s - 1) (s - 2) (s - 1) D
      else if delta = 4 then
        tilingUnCore c 1 (s - 1) (s - 2) (s - 1) (10 * s - 4)
      else
        tilingUnCore c 0 (s - 2) (s - 2) (s - 1) (10 * s - 5)
  else
    let s := d.headD 0
    tilingUnCore c 0 (s - 2) (s - 2) (s - 1) (8 * s - 4 + delta)

private theorem pair_mem_unused {m : Nat} {c d : List Nat}
    (hE : IsE m c d) (hU : isUnusedPair (c, d) = true) : (c, d) ∈ unusedList m :=
  (mem_unusedList_iff m (c, d)).mpr ⟨hE, hU⟩

private theorem branch1_props {m u D : Nat} {l : List Nat}
    (hl : IsBad m l) (hu : 1 ≤ u) (hlen : l.length = 2 * u + 1) (hD : l[0]! - l[1]! = D)
    (hcond : (u ≠ 2 ∧ D ≤ u) ∨ (u = 2 ∧ D ≤ 1)) :
    let a := l.dropLast
    let b1 := l.getLastD 0
    let c := a.take (u - 1) ++ (a.drop (u - 1)).map (· - 1) ++ [b1]
    (c, [1]) ∈ unusedList m ∧ invAll (c, [1]) = l := by
  rcases hl with ⟨⟨hpw, hpos, hsum⟩, _, hlast_lt⟩
  have hl_ne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  let a := l.dropLast
  let b1 := l.getLastD 0
  have hb1_eq : b1 = l.getLast hl_ne := getLastD_eq_getLast hl_ne
  have hb1_pos : 1 ≤ b1 := by rw [hb1_eq]; exact hpos _ (List.getLast_mem hl_ne)
  have ha_len : a.length = 2 * u := by simp only [a, List.length_dropLast, hlen]; omega
  have ha_pw : a.Pairwise (· ≥ ·) := pairwise_ge_dropLast' hpw
  have ha_gt : ∀ x ∈ a, b1 + 1 ≤ x := fun x hx => by
    have := hlast_lt hl_ne x hx; rw [← hb1_eq] at this; omega
  have ha_sum : a.sum + b1 = m := by
    have h := congrArg List.sum (dropLast_append_getLast' l hl_ne)
    rw [List.sum_append, List.sum_singleton, ← hb1_eq, hsum] at h; exact h
  have htake_len : (a.take (u - 1)).length = u - 1 := List.length_take_of_le (by omega)
  have hdrop_len : (a.drop (u - 1)).length = u + 1 := by rw [List.length_drop, ha_len]; omega
  have hdrop_ge1 : ∀ x ∈ a.drop (u - 1), 1 ≤ x := fun x hx => by
    have := ha_gt x (List.mem_of_mem_drop hx); omega
  let body := a.take (u - 1) ++ (a.drop (u - 1)).map (· - 1)
  let c := body ++ [b1]
  have hbody_len : body.length = 2 * u := by simp only [body, List.length_append, List.length_map, htake_len, hdrop_len]; omega
  have hc_len : c.length = 2 * u + 1 := by simp only [c, List.length_append, List.length_singleton, hbody_len]
  have hbody_pw : body.Pairwise (· ≥ ·) := by
    simp only [body]; rw [List.pairwise_append]
    refine ⟨pairwise_ge_take' ha_pw _,
            by rw [List.pairwise_map]; exact (pairwise_ge_drop' ha_pw _).imp (fun h => by omega),
            fun x hx y hy => by
              rw [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩
              have := pairwise_ge_take_drop ha_pw (u - 1) x hx z hz; omega⟩
  have hbody_ge : ∀ x ∈ body, b1 ≤ x := by
    intro x hx; simp only [body, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨z, hz, rfl⟩
    · have := ha_gt x (List.mem_of_mem_take hx); omega
    · have := ha_gt z (List.mem_of_mem_drop hz); omega
  have hc_pw : c.Pairwise (· ≥ ·) := by
    simp only [c]; rw [List.pairwise_append]
    exact ⟨hbody_pw, by simp, fun x hx y hy => by simp at hy; rw [hy]; exact hbody_ge x hx⟩
  have hc_ge1 : ∀ x ∈ c, 1 ≤ x := by
    intro x hx
    have hx' : x ∈ body ∨ x = b1 := by simpa only [c, List.mem_append, List.mem_singleton] using hx
    rcases hx' with hx' | heq
    · have := hbody_ge x hx'; omega
    · rw [heq]; exact hb1_pos
  have hc_sum : c.sum + 1 + u = m := by
    have hsub := sum_map_sub_const' hdrop_ge1
    have htd := sum_take_add_drop a (u - 1)
    simp only [c, body, List.sum_append, List.sum_singleton]
    rw [hdrop_len] at hsub; omega
  have hIsE : IsE m c [1] :=
    ⟨hc_pw, hc_ge1, by omega, by simp, fun x hx => by simp at hx; omega, List.cons_ne_nil 1 [],
     fun x hx y hy => by simp at hy; rw [hy]; exact hc_ge1 x hx, by simp only [List.sum_singleton]; omega⟩
  have ha01_eq : a[0]! = l[0]! ∧ a[1]! = l[1]! := by
    have heq : a ++ [b1] = l := by rw [hb1_eq]; exact dropLast_append_getLast' l hl_ne
    rw [← heq]
    exact ⟨(getElem!_append_left' (by omega)).symm, (getElem!_append_left' (by omega)).symm⟩
  have ha0_ge_a1 : a[0]! ≥ a[1]! := pairwise_ge_getElem! ha_pw (by omega) (by omega)
  have ha1_ge2 : 2 ≤ a[1]! := by
    have hlt1 : 1 < a.length := by omega
    have hmem : a[1]! ∈ a := by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]; exact List.getElem_mem hlt1
    have := ha_gt _ hmem; omega
  have hc_gap : c[0]! - c[1]! ≤ u := by
    have h0 : c[0]! = body[0]! := getElem!_append_left' (by omega)
    have h1 : c[1]! = body[1]! := getElem!_append_left' (by omega)
    rw [h0, h1]
    by_cases hu1 : u = 1
    · subst hu1
      simp only [body, Nat.sub_self, List.take_zero, List.nil_append, List.drop_zero]
      have hm0 : (a.map (· - 1))[0]! = a[0]! - 1 := by
        cases ha : a with | nil => rw [ha] at ha_len; simp at ha_len | cons x _ => simp
      have hm1 : (a.map (· - 1))[1]! = a[1]! - 1 := by
        cases ha : a with
        | nil => rw [ha] at ha_len; simp at ha_len
        | cons x tl => cases tl with | nil => rw [ha] at ha_len; simp at ha_len | cons y _ => simp
      rw [hm0, hm1]; omega
    · by_cases hu2 : u = 2
      · subst hu2
        have htk1 : a.take 1 = [a[0]!] := by
          cases ha : a with | nil => rw [ha] at ha_len; simp at ha_len | cons x _ => simp
        have hm0 : ((a.drop 1).map (· - 1))[0]! = a[1]! - 1 := by
          cases ha : a with
          | nil => rw [ha] at ha_len; simp at ha_len
          | cons x tl => cases tl with | nil => rw [ha] at ha_len; simp at ha_len | cons y _ => simp
        simp only [body]
        rw [show (2 - 1 : Nat) = 1 by rfl, htk1]
        simp only [List.singleton_append, List.getElem!_cons_zero, List.getElem!_cons_succ, hm0]
        omega
      · have hu3 : 3 ≤ u := by omega
        simp only [body]
        rw [getElem!_append_left' (by omega), getElem!_append_left' (by omega)]
        have htk0 : (a.take (u - 1))[0]! = a[0]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
        have htk1 : (a.take (u - 1))[1]! = a[1]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
        rw [htk0, htk1]; omega
  have hUnused : isUnusedPair (c, [1]) = true := by
    unfold isUnusedPair; dsimp only
    rw [hc_len, show (2 * u + 1) / 2 = u by omega]
    simp only [show ¬ u = 0 by omega, ↓reduceIte, decide_eq_true_eq, List.length_singleton]; omega
  have hnot_pigeon : ¬ (2 ≤ u ∧ c[u - 2]! = c[u - 1]!) := by
    rintro ⟨hu2, heq⟩
    have hc_u2 : c[u - 2]! = a[u - 2]! := by
      have h1 : c[u - 2]! = body[u - 2]! := getElem!_append_left' (by omega)
      rw [h1]; simp only [body]
      rw [getElem!_append_left' (by omega),
          List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
    have hc_u1 : c[u - 1]! = a[u - 1]! - 1 := by
      have h1 : c[u - 1]! = body[u - 1]! := getElem!_append_left' (by omega)
      rw [h1]; simp only [body]
      rw [getElem!_append_right' (by omega), show u - 1 - (a.take (u - 1)).length = 0 by omega]
      have hlt_dr : 0 < (a.drop (u - 1)).length := by omega
      have hdr0 : (a.drop (u - 1))[0]! = a[u - 1]! := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
      have hm0 : ((a.drop (u - 1)).map (· - 1))[0]! = (a.drop (u - 1))[0]! - 1 := by
        cases h : a.drop (u - 1) with | nil => rw [h] at hlt_dr; simp at hlt_dr | cons x _ => simp
      rw [hm0, hdr0]
    have hmono : a[u - 2]! ≥ a[u - 1]! := pairwise_ge_getElem! ha_pw (by omega) (by omega)
    have ha_u1_pos : 1 ≤ a[u - 1]! := by
      have hlt : u - 1 < a.length := by omega
      have hmem : a[u - 1]! ∈ a := by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      have := ha_gt _ hmem; omega
    omega
  have hinv : invAll (c, [1]) = l := by
    unfold invAll; dsimp only
    rw [hc_len, show (2 * u + 1) / 2 = u by omega]
    simp only [List.length_singleton, show ¬ (1 : Nat) = 5 by omega, ↓reduceIte, hnot_pigeon]
    have htk : c.take (u - 1) = a.take (u - 1) := by
      simp only [c, body, List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdr : (c.drop (u - 1)).take (u + 1) = (a.drop (u - 1)).map (· - 1) := by
      simp only [c, body, List.append_assoc]
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
          List.take_append_of_le_length (by rw [List.length_map, hdrop_len]; exact Nat.le_refl _),
          List.take_of_length_le (by rw [List.length_map, hdrop_len]; exact Nat.le_refl _)]
    have hlast_c : c[2 * u]! = b1 := by
      simp only [c]
      rw [getElem!_append_right' (by omega), show 2 * u - body.length = 0 by omega]; rfl
    rw [htk, hdr, hlast_c, List.map_map]
    have hm_id : (a.drop (u - 1)).map ((· + 1) ∘ (· - 1)) = a.drop (u - 1) := by
      have := List.map_congr_left (l := a.drop (u - 1)) (f := (· + 1) ∘ (· - 1)) (g := id)
        (fun x hx => by have := hdrop_ge1 x hx; dsimp only [Function.comp_def, id]; omega)
      rw [this, List.map_id]
    rw [hm_id, List.take_append_drop, hb1_eq]
    exact dropLast_append_getLast' l hl_ne
  exact ⟨pair_mem_unused hIsE hUnused, hinv⟩

private theorem branch2_props {m u D : Nat} {l : List Nat}
    (hl : IsBad m l) (hlen : l.length = 2 * u + 1) (hD : l[0]! - l[1]! = D)
    (hcond : (u = 3 ∧ D = 4) ∨ (4 ≤ u ∧ (D = u + 1 ∨ D = u + 2))) :
    let aRest := l.dropLast.tail
    let b1 := l.getLastD 0
    let delta := D - (u - 1)
    let p := ((aRest.headD 0 + delta) :: aRest.dropLast, [aRest.getLastD 0, b1])
    p ∈ unusedList m ∧ invAll p = l := by
  have hu3 : 3 ≤ u := by omega
  rcases decomp_bad hl (by omega) hlen with ⟨a2, tl, b1, hl_eq, har_len, har_pw, har_gt, hb1_pos, hsum_eq⟩
  have har_ne : (a2 :: tl) ≠ [] := List.cons_ne_nil a2 tl
  have hdl_l : l.dropLast = (a2 + D) :: (a2 :: tl) := by
    rw [hl_eq, hD, dropLast_append_singleton]
  have hgl_l : l.getLastD 0 = b1 := by
    rw [hl_eq]; exact getLastD_append_singleton _ _ 0
  have htail_eq : l.dropLast.tail = a2 :: tl := by rw [hdl_l]; rfl
  let aMid := (a2 :: tl).dropLast
  let aLast := (a2 :: tl).getLastD 0
  have haLast_eq : aLast = (a2 :: tl).getLast har_ne := getLastD_eq_getLast har_ne
  have haMid_app : aMid ++ [aLast] = a2 :: tl := by rw [haLast_eq]; exact dropLast_append_getLast' (a2 :: tl) har_ne
  have haMid_len : aMid.length = 2 * u - 2 := by simp only [aMid, List.length_dropLast, har_len]; omega
  have haMid_ne : aMid ≠ [] := by intro h; rw [h] at haMid_len; simp at haMid_len; omega
  have haMid_head : aMid.headD 0 = a2 := by
    cases h : aMid with
    | nil => exact absurd h haMid_ne
    | cons x _ =>
      have := congrArg (·.headD 0) haMid_app
      rw [h] at this; simpa using this
  have haMid_pw : aMid.Pairwise (· ≥ ·) := pairwise_ge_dropLast' har_pw
  have haMid_ge_last : ∀ x ∈ aMid, aLast ≤ x := fun x hx =>
    (List.pairwise_append.mp (haMid_app ▸ har_pw)).2.2 x hx aLast (by simp)
  have haMid_le_a2 : ∀ x ∈ aMid, x ≤ a2 := fun x hx => by
    have hx' : x ∈ a2 :: tl := by rw [← haMid_app]; exact List.mem_append_left _ hx
    simp only [List.mem_cons] at hx'
    rcases hx' with rfl | hx''; exact Nat.le_refl _; exact (List.pairwise_cons.mp har_pw).1 x hx''
  have haLast_gt_b1 : b1 + 1 ≤ aLast := by
    apply har_gt; rw [haLast_eq]; exact List.getLast_mem har_ne
  have haMid_sum : aMid.sum + aLast = (a2 :: tl).sum := by
    have h := congrArg List.sum haMid_app; simp at h; exact h
  let delta := D - (u - 1)
  have hdelta_in : delta = 2 ∨ delta = 3 := by omega
  let c := (a2 + delta) :: aMid
  let d := [aLast, b1]
  have hc_len : c.length = 2 * (u - 1) + 1 := by simp only [c, List.length_cons, haMid_len]; omega
  have hd_len : d.length = 2 := rfl
  have hc_pw : c.Pairwise (· ≥ ·) :=
    List.pairwise_cons.mpr ⟨fun x hx => by have := haMid_le_a2 x hx; omega, haMid_pw⟩
  have ha2_ge_last : aLast ≤ a2 := by
    cases h : aMid with
    | nil => exact absurd h haMid_ne
    | cons y _ =>
      rw [h] at haMid_head; simp only [List.headD_cons] at haMid_head
      have hy := haMid_ge_last y (by rw [h]; simp); omega
  have hc_ge_last : ∀ x ∈ c, aLast ≤ x := by
    intro x hx; simp only [c, List.mem_cons] at hx
    rcases hx with heq | hx'; rw [heq]; omega; exact haMid_ge_last x hx'
  have hc_gap : c[0]! - c[1]! = delta := by
    cases h : aMid with
    | nil => exact absurd h haMid_ne
    | cons x _ =>
      rw [h] at haMid_head; simp only [List.headD_cons] at haMid_head
      simp only [c, h, List.getElem!_cons_zero, List.getElem!_cons_succ, haMid_head]; omega
  have hIsE : IsE m c d :=
    ⟨hc_pw, fun x hx => by have := hc_ge_last x hx; omega, by omega,
     by simp [d]; omega,
     fun x hx => by simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with heq | heq <;> (rw [heq]; omega),
     List.cons_ne_nil _ _,
     fun x hx y hy => by
       have hx' := hc_ge_last x hx
       simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hy
       rcases hy with heq | heq <;> (rw [heq]; omega),
     by simp only [c, d, List.sum_cons, List.sum_nil, hc_len]; omega⟩
  have hUnused : isUnusedPair (c, d) = true := by
    unfold isUnusedPair; dsimp only
    rw [hc_len, hd_len, show (2 * (u - 1) + 1) / 2 = u - 1 by omega, hc_gap]
    simp only [show ¬ u - 1 = 0 by omega, ↓reduceIte, decide_eq_true_eq]; omega
  have hinv : invAll (c, d) = l := by
    unfold invAll; dsimp only
    rw [hc_len, hd_len, show (2 * (u - 1) + 1) / 2 = u - 1 by omega, hc_gap]
    have hd_ne1 : ¬ d = [1] := by intro h; have := congrArg List.length h; rw [hd_len] at this; simp at this
    simp only [show ¬ (2 : Nat) = 5 by omega, hd_ne1, show ¬ (2 : Nat) = 1 by omega, ↓reduceIte, hdelta_in]
    have hc1 : c[1]! = a2 := by
      cases h : aMid with
      | nil => exact absurd h haMid_ne
      | cons x _ => rw [h] at haMid_head; simp only [List.headD_cons] at haMid_head; simp [c, h, haMid_head]
    rw [hc1, show u - 1 + 1 - 1 + delta = D by omega]
    simp only [c, d, List.tail_cons, List.cons_append]
    rw [hl_eq, hD]; simp only [List.cons_append]
    have heq : aMid ++ [aLast, b1] = (a2 :: tl) ++ [b1] := by rw [← haMid_app, List.append_assoc]; rfl
    rw [heq]; rfl
  dsimp only
  rw [htail_eq, hgl_l]; simp only [List.headD_cons]
  exact ⟨pair_mem_unused hIsE hUnused, hinv⟩

private theorem branch5_props {m u D : Nat} {l : List Nat}
    (hl : IsBad m l) (hu : 3 ≤ u) (hlen : l.length = 2 * u + 1) (hD : l[0]! - l[1]! = D)
    (hD_in : D = 3 * u + 3 ∨ D = 3 * u + 4) :
    let aRest := l.dropLast.tail
    let b1 := l.getLastD 0
    let delta := D - (3 * u + 1)
    let p := ((aRest.headD 0 + 1 + delta) :: aRest.dropLast.map (· + 1), [aRest.getLastD 0 + 1, b1 + 1, 1])
    p ∈ unusedList m ∧ invAll p = l := by
  rcases decomp_bad hl (by omega) hlen with ⟨a2, tl, b1, hl_eq, har_len, har_pw, har_gt, hb1_pos, hsum_eq⟩
  have har_ne : (a2 :: tl) ≠ [] := List.cons_ne_nil a2 tl
  have hdl_l : l.dropLast = (a2 + D) :: (a2 :: tl) := by
    rw [hl_eq, hD, dropLast_append_singleton]
  have hgl_l : l.getLastD 0 = b1 := by rw [hl_eq]; exact getLastD_append_singleton _ _ 0
  have htail_eq : l.dropLast.tail = a2 :: tl := by rw [hdl_l]; rfl
  let aMid := (a2 :: tl).dropLast
  let aLast := (a2 :: tl).getLastD 0
  have haLast_eq : aLast = (a2 :: tl).getLast har_ne := getLastD_eq_getLast har_ne
  have haMid_app : aMid ++ [aLast] = a2 :: tl := by rw [haLast_eq]; exact dropLast_append_getLast' (a2 :: tl) har_ne
  have haMid_len : aMid.length = 2 * u - 2 := by simp only [aMid, List.length_dropLast, har_len]; omega
  have haMid_ne : aMid ≠ [] := by intro h; rw [h] at haMid_len; simp at haMid_len; omega
  have haMid_head : aMid.headD 0 = a2 := by
    cases h : aMid with
    | nil => exact absurd h haMid_ne
    | cons x _ =>
      have := congrArg (·.headD 0) haMid_app
      rw [h] at this; simpa using this
  have haMid_pw : aMid.Pairwise (· ≥ ·) := pairwise_ge_dropLast' har_pw
  have haMid_ge_last : ∀ x ∈ aMid, aLast ≤ x := fun x hx =>
    (List.pairwise_append.mp (haMid_app ▸ har_pw)).2.2 x hx aLast (by simp)
  have haMid_le_a2 : ∀ x ∈ aMid, x ≤ a2 := fun x hx => by
    have hx' : x ∈ a2 :: tl := by rw [← haMid_app]; exact List.mem_append_left _ hx
    simp only [List.mem_cons] at hx'
    rcases hx' with rfl | hx''; exact Nat.le_refl _; exact (List.pairwise_cons.mp har_pw).1 x hx''
  have haLast_gt_b1 : b1 + 1 ≤ aLast := by
    apply har_gt; rw [haLast_eq]; exact List.getLast_mem har_ne
  have haMid_sum : aMid.sum + aLast = (a2 :: tl).sum := by
    have h := congrArg List.sum haMid_app; simp at h; exact h
  let delta := D - (3 * u + 1)
  have hdelta_in : delta = 2 ∨ delta = 3 := by omega
  let c := (a2 + 1 + delta) :: aMid.map (· + 1)
  let d := [aLast + 1, b1 + 1, 1]
  have hc_len : c.length = 2 * (u - 1) + 1 := by simp only [c, List.length_cons, List.length_map, haMid_len]; omega
  have hd_len : d.length = 3 := rfl
  have hc_pw : c.Pairwise (· ≥ ·) :=
    List.pairwise_cons.mpr ⟨fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨z, hz, rfl⟩; have := haMid_le_a2 z hz; omega,
      by rw [List.pairwise_map]; exact haMid_pw.imp (fun h => by omega)⟩
  have ha2_ge_last : aLast ≤ a2 := by
    cases h : aMid with
    | nil => exact absurd h haMid_ne
    | cons y _ =>
      rw [h] at haMid_head; simp only [List.headD_cons] at haMid_head
      have hy := haMid_ge_last y (by rw [h]; simp); omega
  have hc_ge_last : ∀ x ∈ c, aLast + 1 ≤ x := by
    intro x hx; simp only [c, List.mem_cons, List.mem_map] at hx
    rcases hx with heq | ⟨z, hz, rfl⟩; rw [heq]; omega; have := haMid_ge_last z hz; omega
  have hc_gap : c[0]! - c[1]! = delta := by
    cases h : aMid with
    | nil => exact absurd h haMid_ne
    | cons x _ =>
      rw [h] at haMid_head; simp only [List.headD_cons] at haMid_head
      simp only [c, h, List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ, haMid_head]; omega
  have hIsE : IsE m c d :=
    ⟨hc_pw, fun x hx => by have := hc_ge_last x hx; omega, by omega,
     by simp [d]; omega,
     fun x hx => by simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with heq | heq | heq <;> (rw [heq]; omega),
     List.cons_ne_nil _ _,
     fun x hx y hy => by
       have hx' := hc_ge_last x hx
       simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hy
       rcases hy with heq | heq | heq <;> (rw [heq]; omega),
     by simp only [c, d, List.sum_cons, List.sum_nil, sum_map_add_const', haMid_len, hc_len]; omega⟩
  have hUnused : isUnusedPair (c, d) = true := by
    unfold isUnusedPair; dsimp only
    rw [hc_len, hd_len, show (2 * (u - 1) + 1) / 2 = u - 1 by omega, hc_gap]
    simp only [show ¬ u - 1 = 0 by omega, ↓reduceIte, decide_eq_true_eq]; omega
  have hinv : invAll (c, d) = l := by
    unfold invAll; dsimp only
    rw [hc_len, hd_len, show (2 * (u - 1) + 1) / 2 = u - 1 by omega, hc_gap]
    have hd_ne1 : ¬ d = [1] := by intro h; have := congrArg List.length h; rw [hd_len] at this; simp at this
    have hd_ne_432 : ¬ (d = [4, 3, 2] ∧ 3 ≤ u - 1) := by intro h; have := congrArg (·[2]!) h.1; simp [d] at this
    have hd_ne_32 : ¬ (d[1]! = 3 ∧ d[2]! = 2) := by simp [d]
    simp only [show ¬ (3 : Nat) = 5 by omega, hd_ne1, show ¬ (3 : Nat) = 1 by omega,
      show ¬ (3 : Nat) = 2 by omega, hd_ne_432, hd_ne_32, hdelta_in, ↓reduceIte]
    simp only [c, d, List.tail_cons, List.map_map, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.add_sub_cancel]
    have hm_id : aMid.map ((· - 1) ∘ (· + 1)) = aMid := by
      have := List.map_congr_left (l := aMid) (f := (· - 1) ∘ (· + 1)) (g := id)
        (fun x _ => by dsimp only [Function.comp_def, id]; omega)
      rw [this, List.map_id]
    rw [hm_id, haMid_head, show 3 * (u - 1 + 1) + 1 + delta = D by omega]
    rw [hl_eq, hD]; simp only [List.cons_append]
    have heq : aMid ++ [aLast, b1] = (a2 :: tl) ++ [b1] := by rw [← haMid_app, List.append_assoc]; rfl
    rw [heq]; rfl
  dsimp only
  rw [htail_eq, hgl_l]; simp only [List.headD_cons]
  exact ⟨pair_mem_unused hIsE hUnused, hinv⟩

private theorem mapAllTilingU4_props {m u D s base1 off a2 b1 : Nat} {l tl : List Nat}
    (hl : IsBad m l) (hu4 : 4 ≤ u) (hlen : l.length = 2 * u + 1) (hD : l[0]! - l[1]! = D)
    (hs2 : 2 ≤ s) (hbase1_def : base1 = (2 * s - 2) * u + 2 * s)
    (hD_base1 : D = base1 + off) (hoff_le : off ≤ u)
    (hl_eq : l = ((a2 + (l[0]! - l[1]!)) :: a2 :: tl) ++ [b1])
    (har_len : (a2 :: tl).length = 2 * u - 1) (har_pw : (a2 :: tl).Pairwise (· ≥ ·))
    (har_gt : ∀ x ∈ a2 :: tl, b1 + 1 ≤ x) (hb1_pos : 1 ≤ b1)
    (hsum_eq : (a2 + (l[0]! - l[1]!)) + (a2 :: tl).sum + b1 = m)
    (htail_eq : l.dropLast.tail = a2 :: tl) (hgl_l : l.getLastD 0 = b1)
    (hmul_b1 : ∀ p, p ≤ 2 * u - 1 →
      (p + 1) * (s - 1) + (2 * u - 1 - p) * (s - 2) + (s - 1) + 2 * u + s = base1 + p) :
    let p := mapAllTilingU4 (a2 :: tl) b1 u D s off
    p ∈ unusedList m ∧ p.2.length ≤ 5 ∧ invAll p = l := by
  dsimp only
  unfold mapAllTilingU4
  by_cases hoff1 : off ≤ 1
  · simp only [hoff1, ↓reduceIte]
    have hD_alg : D = off + (u - 1 + 1) * (s - 1) + ((a2 :: tl).length - (u - 1)) * (s - 2) + (s - 1) + [s, 1].sum + u := by
      have hmb := hmul_b1 (u - 1) (by omega); rw [har_len]; simp only [List.sum_cons, List.sum_nil]; omega
    have htc := tilingCore_to_unused (m := m) (u := u) (D := D) (p := u - 1) (delta := off) (addHi := s - 1) (addLo := s - 2) (addB := s - 1)
      (aRest := a2 :: tl) (d := [s, 1]) (b1 := b1)
      (by omega) har_len har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
      (by omega) (by omega) (by omega) (by simp; omega)
      (fun x hx => by simp at hx; rcases hx with heq | heq <;> (rw [heq]; omega)) (List.cons_ne_nil _ _)
      (by simp; omega) hD_alg (by simp [show ¬ u - 1 = 0 by omega]; omega)
    dsimp only at htc
    refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
    unfold invAll; dsimp only
    rw [htc.2.2.1, htc.2.2.2.1, show (2 * u + 1) / 2 = u by omega]
    have hd_len : ([s, 1] : List Nat).length = 2 := rfl
    have hd_ne1 : ¬ ([s, 1] : List Nat) = [1] := by intro h; have := congrArg List.length h; simp at this
    rw [hd_len]
    simp only [List.headD_cons, show ¬ (2 : Nat) = 5 by omega, hd_ne1, show ¬ (2 : Nat) = 1 by omega,
      show ¬ u - 1 = 0 by omega, show ¬ (u = 1) by omega, ↓reduceIte]
    simp only [show ¬ (off + 0 = 2 ∨ off + 0 = 3) by omega, show off + 0 ≤ 1 by omega, ↓reduceIte]
    rw [show (2 * s - 2) * u + 2 * s + (off + 0) = D by omega]
    rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]
  · simp only [hoff1, ↓reduceIte]
    by_cases hoff_mid : off ≤ u - 2
    · simp only [hoff_mid, ↓reduceIte]
      have hD_alg : D = (off + 2) + (u - 3 + 1) * (s - 1) + ((a2 :: tl).length - (u - 3)) * (s - 2) + (s - 1) + [s, 1].sum + u := by
        have hmb := hmul_b1 (u - 3) (by omega); rw [har_len]; simp only [List.sum_cons, List.sum_nil]; omega
      have htc := tilingCore_to_unused (m := m) (u := u) (D := D) (p := u - 3) (delta := off + 2) (addHi := s - 1) (addLo := s - 2) (addB := s - 1)
        (aRest := a2 :: tl) (d := [s, 1]) (b1 := b1)
        (by omega) har_len har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
        (by omega) (by omega) (by omega) (by simp; omega)
        (fun x hx => by simp at hx; rcases hx with heq | heq <;> (rw [heq]; omega)) (List.cons_ne_nil _ _)
        (by simp; omega) hD_alg (by simp [show ¬ u - 3 = 0 by omega]; omega)
      dsimp only at htc
      refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
      unfold invAll; dsimp only
      rw [htc.2.2.1, htc.2.2.2.1, show (2 * u + 1) / 2 = u by omega]
      have hd_len : ([s, 1] : List Nat).length = 2 := rfl
      have hd_ne1 : ¬ ([s, 1] : List Nat) = [1] := by intro h; have := congrArg List.length h; simp at this
      rw [hd_len]
      simp only [List.headD_cons, show ¬ (2 : Nat) = 5 by omega, hd_ne1, show ¬ (2 : Nat) = 1 by omega,
        show ¬ u - 3 = 0 by omega, show ¬ (u = 1) by omega, ↓reduceIte]
      simp only [show ¬ (off + 2 + 0 = 2 ∨ off + 2 + 0 = 3) by omega, show ¬ (off + 2 + 0 ≤ 1) by omega, ↓reduceIte]
      rw [show (2 * s - 2) * u + 2 * s + (off + 2 + 0 - 2) = D by omega]
      rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]
    · simp only [hoff_mid, ↓reduceIte]
      by_cases hs2_eq : s = 2
      · simp only [hs2_eq, ↓reduceIte]
        have hb1_val : base1 = 2 * u + 4 := by rw [hbase1_def, hs2_eq]
        have hD_in : D = 3 * u + 3 ∨ D = 3 * u + 4 := by omega
        have hb5 := branch5_props hl (by omega) hlen hD hD_in
        dsimp only at hb5
        rw [htail_eq, hgl_l] at hb5
        exact ⟨hb5.1, by simp, hb5.2⟩
      · simp only [hs2_eq, ↓reduceIte]
        have hs3 : 3 ≤ s := by omega
        by_cases hu5 : 5 ≤ u
        · simp only [hu5, ↓reduceIte]
          have hD_alg : D = off + (u - 3 + 1) * (s - 1) + ((a2 :: tl).length - (u - 3)) * (s - 2) + (s - 1) + [s, 2, 1].sum + u := by
            have hmb := hmul_b1 (u - 3) (by omega); rw [har_len]; simp only [List.sum_cons, List.sum_nil]; omega
          have htc := tilingCore_to_unused (m := m) (u := u) (D := D) (p := u - 3) (delta := off) (addHi := s - 1) (addLo := s - 2) (addB := s - 1)
            (aRest := a2 :: tl) (d := [s, 2, 1]) (b1 := b1)
            (by omega) har_len har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
            (by omega) (by omega) (by omega) (by simp; omega)
            (fun x hx => by simp at hx; rcases hx with heq | heq | heq <;> (rw [heq]; omega)) (List.cons_ne_nil _ _)
            (by simp; omega) hD_alg (by simp [show ¬ u - 3 = 0 by omega]; omega)
          dsimp only at htc
          refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
          unfold invAll; dsimp only
          rw [htc.2.2.1, htc.2.2.2.1, show (2 * u + 1) / 2 = u by omega]
          have hd_len : ([s, 2, 1] : List Nat).length = 3 := rfl
          have hd_ne1 : ¬ ([s, 2, 1] : List Nat) = [1] := by intro h; have := congrArg List.length h; simp at this
          have hd_ne_432 : ¬ ([s, 2, 1] = [4, 3, 2] ∧ 3 ≤ u) := by intro h; have := congrArg (·[2]!) h.1; simp at this
          rw [hd_len]
          simp only [List.headD_cons, List.getElem!_cons_zero, List.getElem!_cons_succ,
            show ¬ (3 : Nat) = 5 by omega, hd_ne1, show ¬ (3 : Nat) = 1 by omega, show ¬ (3 : Nat) = 2 by omega,
            hd_ne_432, show ¬ (2 = 3 ∧ 1 = 2) by omega, show ¬ u - 3 = 0 by omega,
            show ¬ u = 1 by omega, show ¬ u = 2 by omega, show ¬ u = 3 by omega, hu5, ↓reduceIte]
          simp only [show ¬ (off + 0 = 2 ∨ off + 0 = 3) by omega, ↓reduceIte]
          rw [show (2 * s - 2) * u + 2 * s + (off + 0) = D by omega]
          rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]
        · simp only [hu5, ↓reduceIte]
          have hu4_eq : u = 4 := by omega
          have hb1_val : base1 = 10 * s - 8 := by rw [hbase1_def, hu4_eq]; omega
          by_cases hoff4 : off = 4
          · simp only [hoff4, ↓reduceIte]
            have hD_alg : D = 4 + (1 + 1) * (s - 1) + ((a2 :: tl).length - 1) * (s - 2) + (s - 1) + [s, 2, 1].sum + 4 := by
              rw [har_len, hu4_eq]; simp; omega
            have htc := tilingCore_to_unused (m := m) (u := 4) (D := D) (p := 1) (delta := 4) (addHi := s - 1) (addLo := s - 2) (addB := s - 1)
              (aRest := a2 :: tl) (d := [s, 2, 1]) (b1 := b1)
              (by omega) (by omega) har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
              (by omega) (by omega) (by omega) (by simp; omega)
              (fun x hx => by simp at hx; rcases hx with heq | heq | heq <;> (rw [heq]; omega)) (List.cons_ne_nil _ _)
              (by simp; omega) hD_alg (by simp)
            dsimp only at htc
            refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
            unfold invAll; dsimp only
            rw [htc.2.2.1, htc.2.2.2.1]
            have hd_len : ([s, 2, 1] : List Nat).length = 3 := rfl
            have hd_ne1 : ¬ ([s, 2, 1] : List Nat) = [1] := by intro h; have := congrArg List.length h; simp at this
            have hd_ne_432 : ¬ ([s, 2, 1] = [4, 3, 2] ∧ 3 ≤ 4) := by intro h; have := congrArg (·[2]!) h.1; simp at this
            rw [hd_len, show (2 * 4 + 1) / 2 = 4 by rfl]
            simp only [List.headD_cons, List.getElem!_cons_zero, List.getElem!_cons_succ,
              show ¬ (3 : Nat) = 5 by omega, hd_ne1, show ¬ (3 : Nat) = 1 by omega, show ¬ (3 : Nat) = 2 by omega,
              hd_ne_432, show ¬ (2 = 3 ∧ 1 = 2) by omega, show ¬ (1 : Nat) = 0 by omega, ↓reduceIte]
            simp only [show ¬ (4 : Nat) = 1 by omega,
              show ¬ (4 : Nat) = 2 by omega, show ¬ (4 : Nat) = 3 by omega, show ¬ (5 : Nat) ≤ 4 by omega,
              show 4 + 0 = 4 by omega, or_self, ↓reduceIte]
            rw [show 10 * s - 4 = D by omega]
            rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]
          · simp only [hoff4, ↓reduceIte]
            have hoff3 : off = 3 := by omega
            have hD_alg : D = 5 + (0 + 1) * (s - 2) + ((a2 :: tl).length - 0) * (s - 2) + (s - 1) + [s, 2, 1].sum + 4 := by
              rw [har_len, hu4_eq]; simp; omega
            have htc := tilingCore_to_unused (m := m) (u := 4) (D := D) (p := 0) (delta := 5) (addHi := s - 2) (addLo := s - 2) (addB := s - 1)
              (aRest := a2 :: tl) (d := [s, 2, 1]) (b1 := b1)
              (by omega) (by omega) har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
              (by omega) (by omega) (by omega) (by simp; omega)
              (fun x hx => by simp at hx; rcases hx with heq | heq | heq <;> (rw [heq]; omega)) (List.cons_ne_nil _ _)
              (by simp; omega) hD_alg (by simp)
            dsimp only at htc
            refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
            unfold invAll; dsimp only
            rw [htc.2.2.1, htc.2.2.2.1]
            have hd_len : ([s, 2, 1] : List Nat).length = 3 := rfl
            have hd_ne1 : ¬ ([s, 2, 1] : List Nat) = [1] := by intro h; have := congrArg List.length h; simp at this
            have hd_ne_432 : ¬ ([s, 2, 1] = [4, 3, 2] ∧ 3 ≤ 4) := by intro h; have := congrArg (·[2]!) h.1; simp at this
            rw [hd_len, show (2 * 4 + 1) / 2 = 4 by rfl]
            simp only [List.headD_cons, List.getElem!_cons_zero, List.getElem!_cons_succ,
              show ¬ (3 : Nat) = 5 by omega, hd_ne1, show ¬ (3 : Nat) = 1 by omega, show ¬ (3 : Nat) = 2 by omega,
              hd_ne_432, show ¬ (2 = 3 ∧ 1 = 2) by omega,
              show ¬ (5 + (s - 2 - (s - 2)) = 2 ∨ 5 + (s - 2 - (s - 2)) = 3) by omega,
              show ¬ (4 : Nat) = 1 by omega, show ¬ (4 : Nat) = 2 by omega, show ¬ (4 : Nat) = 3 by omega,
              show ¬ (5 : Nat) ≤ 4 by omega,
              show ¬ (5 + (s - 2 - (s - 2)) = 4) by omega, ↓reduceIte]
            rw [show 10 * s - 5 = D by omega]
            rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]

private theorem mapAllTiling_props {m u D : Nat} {l : List Nat}
    (hl : IsBad m l) (hu1 : 1 ≤ u) (hlen : l.length = 2 * u + 1) (hD : l[0]! - l[1]! = D)
    (hD_ge : u + 3 ≤ D)
    (hno_u1_7 : ¬ (u = 1 ∧ D = 7))
    (hno_u2_10 : ¬ (u = 2 ∧ D = 10))
    (hno_u2_16 : ¬ (u = 2 ∧ D = 16))
    (hno_u3_2021 : ¬ (u = 3 ∧ (D = 20 ∨ D = 21))) :
    let p := mapAllTiling l.dropLast.tail (l.getLastD 0) u D
    p ∈ unusedList m ∧ p.2.length ≤ 5 ∧ invAll p = l := by
  rcases decomp_bad hl hu1 hlen with ⟨a2, tl, b1, hl_eq, har_len, har_pw, har_gt, hb1_pos, hsum_eq⟩
  have hdl_l : l.dropLast = (a2 + D) :: (a2 :: tl) := by rw [hl_eq, hD, dropLast_append_singleton]
  have hgl_l : l.getLastD 0 = b1 := by rw [hl_eq]; exact getLastD_append_singleton _ _ 0
  have htail_eq : l.dropLast.tail = a2 :: tl := by rw [hdl_l]; rfl
  let s := (D + 3 * u + 1) / (2 * u + 2)
  let rem := (D + 3 * u + 1) % (2 * u + 2)
  have hdiv : (2 * u + 2) * s + rem = D + 3 * u + 1 := Nat.div_add_mod (D + 3 * u + 1) (2 * u + 2)
  have hrem_lt : rem < 2 * u + 2 := Nat.mod_lt (D + 3 * u + 1) (by omega)
  have hs2 : 2 ≤ s := by
    have hge2 : 2 * (2 * u + 2) ≤ D + 3 * u + 1 := by omega
    have := Nat.div_le_div_right (c := 2 * u + 2) hge2
    rw [Nat.mul_div_cancel _ (by omega)] at this; exact this
  let base0 := (2 * s - 3) * u + (2 * s - 1)
  let base1 := (2 * s - 2) * u + 2 * s
  have hmul_s : (2 * u + 2) * s = 2 * s * u + 2 * s := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm u s, ← Nat.mul_assoc]
  have hbase0_eq : base0 + (3 * u + 1) = (2 * u + 2) * s := by
    dsimp only [base0]
    have h1 : (2 * s - 3) * u + 3 * u = 2 * s * u := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hbase1_eq : base1 = base0 + u + 1 := by
    dsimp only [base0, base1]
    have h1 : (2 * s - 2) * u = (2 * s - 3) * u + u := by
      calc (2 * s - 2) * u = ((2 * s - 3) + 1) * u := by congr 1; omega
        _ = (2 * s - 3) * u + u := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hD_ge_base0 : base0 ≤ D := by omega
  have hD_le_base1 : D ≤ base1 + u := by omega
  let off := D - base1
  dsimp only
  rw [htail_eq, hgl_l]
  have hmt : mapAllTiling (a2 :: tl) b1 u D = mapAllTilingCore (a2 :: tl) b1 u D s base0 off := rfl
  rw [hmt]
  unfold mapAllTilingCore
  -- Block (s, 0): D ≤ base0 + u
  by_cases hblk0 : D ≤ base0 + u
  · simp only [hblk0, ↓reduceIte]
    have hD_alg : D = (D - base0) + (0 + 1) * (s - 2) + ((a2 :: tl).length - 0) * (s - 2) + (s - 1) + [s].sum + u := by
      rw [har_len, Nat.sub_zero, List.sum_singleton]
      have h1 : (2 * u - 1) * (s - 2) + (s - 2) = 2 * u * (s - 2) := by
        calc (2 * u - 1) * (s - 2) + (s - 2) = ((2 * u - 1) + 1) * (s - 2) := by rw [Nat.add_mul, Nat.one_mul]
          _ = 2 * u * (s - 2) := by congr 1; omega
      have h2 : 2 * u * (s - 2) + u = (2 * s - 3) * u := by
        have h2a : 2 * u * (s - 2) = (2 * s - 4) * u := by
          rw [Nat.mul_comm (2 * u), ← Nat.mul_assoc, Nat.mul_comm (s - 2) 2, Nat.mul_sub_left_distrib]
        rw [h2a, show (2 * s - 4) * u + u = ((2 * s - 4) + 1) * u by rw [Nat.add_mul, Nat.one_mul]]
        congr 1; omega
      simp only [Nat.zero_add, Nat.one_mul]; dsimp only [base0] at hD_ge_base0 ⊢; omega
    have htc := tilingCore_to_unused (m := m) (u := u) (D := D) (p := 0) (delta := D - base0) (addHi := s - 2) (addLo := s - 2) (addB := s - 1)
      (aRest := a2 :: tl) (d := [s]) (b1 := b1)
      hu1 har_len har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
      (by omega) (by omega) (by omega) (by simp) (fun x hx => by simp at hx; rw [hx]; omega) (List.cons_ne_nil _ _)
      (by simp; omega) hD_alg (by simp; omega)
    dsimp only at htc
    refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
    unfold invAll; dsimp only
    rw [htc.2.2.1, htc.2.2.2.1, show (2 * u + 1) / 2 = u by omega]
    have hd_len : ([s] : List Nat).length = 1 := rfl
    have hd_ne1 : ¬ ([s] : List Nat) = [1] := by intro h; have := congrArg (·.headD 0) h; simp at this; omega
    rw [hd_len]
    simp only [List.headD_cons, show ¬ (1 : Nat) = 5 by omega, hd_ne1, ↓reduceIte]
    rw [show (2 * s - 3) * u + (2 * s - 1) + (D - base0 + (s - 2 - (s - 2))) = D by dsimp only [base0]; omega]
    rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]
  -- Block (s, 1): base1 ≤ D ≤ base1 + u
  · simp only [hblk0, ↓reduceIte]
    have hoff_le : off ≤ u := by omega
    have hD_base1 : D = base1 + off := by omega
    have hmul_b1 : ∀ p, p ≤ 2 * u - 1 →
        (p + 1) * (s - 1) + (2 * u - 1 - p) * (s - 2) + (s - 1) + 2 * u + s = base1 + p := by
      intro p hp
      have h1 : (p + 1) * (s - 1) = (p + 1) * (s - 2) + (p + 1) := by
        calc (p + 1) * (s - 1) = (p + 1) * ((s - 2) + 1) := by congr 1; omega
          _ = (p + 1) * (s - 2) + (p + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have h2 : (p + 1) * (s - 2) + (2 * u - 1 - p) * (s - 2) = 2 * u * (s - 2) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : 2 * u * (s - 2) + 2 * u = (2 * s - 2) * u := by
        have h3a : 2 * u * (s - 2) = (2 * s - 4) * u := by
          rw [Nat.mul_comm (2 * u), ← Nat.mul_assoc, Nat.mul_comm (s - 2) 2, Nat.mul_sub_left_distrib]
        rw [h3a, show (2 * s - 4) * u + 2 * u = ((2 * s - 4) + 2) * u by rw [Nat.add_mul]]
        congr 1; omega
      dsimp only [base1]; omega
    by_cases hu1_eq : u = 1
    · simp only [hu1_eq, ↓reduceIte]
      have hb1_val : base1 = 4 * s - 2 := by dsimp only [base1]; rw [hu1_eq]; omega
      by_cases hoff0 : off = 0
      · simp only [hoff0, ↓reduceIte]
        have hD_alg : D = 0 + (0 + 1) * (s - 1) + ((a2 :: tl).length - 0) * (s - 2) + (s - 1) + [s, 1].sum + 1 := by
          rw [har_len, hu1_eq]; simp; omega
        have htc := tilingCore_to_unused (m := m) (u := 1) (D := D) (p := 0) (delta := 0) (addHi := s - 1) (addLo := s - 2) (addB := s - 1)
          (aRest := a2 :: tl) (d := [s, 1]) (b1 := b1)
          (by omega) (by omega) har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
          (by omega) (by omega) (by omega) (by simp; omega)
          (fun x hx => by simp at hx; rcases hx with heq | heq <;> (rw [heq]; omega)) (List.cons_ne_nil _ _)
          (by simp; omega) hD_alg (by simp; omega)
        dsimp only at htc
        refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
        unfold invAll; dsimp only
        rw [htc.2.2.1, htc.2.2.2.1]
        have hd_len : ([s, 1] : List Nat).length = 2 := rfl
        have hd_ne1 : ¬ ([s, 1] : List Nat) = [1] := by intro h; have := congrArg List.length h; simp at this
        rw [hd_len, show (2 * 1 + 1) / 2 = 1 by rfl]
        simp only [List.headD_cons, show ¬ (2 : Nat) = 5 by omega, hd_ne1, show ¬ (2 : Nat) = 1 by omega,
          show ¬ (0 + (s - 1 - (s - 2)) = 2 ∨ 0 + (s - 1 - (s - 2)) = 3) by omega, ↓reduceIte]
        rw [show 4 * s - 2 = D by omega]
        rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]
      · simp only [hoff0, ↓reduceIte]
        have hoff1 : off = 1 := by omega
        have hs3 : 3 ≤ s := by
          by_cases hs2_eq : s = 2
          · exfalso; exact hno_u1_7 ⟨hu1_eq, by omega⟩
          · omega
        have hD_alg : D = 0 + (0 + 1) * (s - 2) + ((a2 :: tl).length - 0) * (s - 2) + (s - 1) + [s, 2, 1].sum + 1 := by
          rw [har_len, hu1_eq]; simp; omega
        have htc := tilingCore_to_unused (m := m) (u := 1) (D := D) (p := 0) (delta := 0) (addHi := s - 2) (addLo := s - 2) (addB := s - 1)
          (aRest := a2 :: tl) (d := [s, 2, 1]) (b1 := b1)
          (by omega) (by omega) har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
          (by omega) (by omega) (by omega) (by simp; omega)
          (fun x hx => by simp at hx; rcases hx with heq | heq | heq <;> (rw [heq]; omega)) (List.cons_ne_nil _ _)
          (by simp; omega) hD_alg (by simp)
        dsimp only at htc
        refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
        unfold invAll; dsimp only
        rw [htc.2.2.1, htc.2.2.2.1]
        have hd_len : ([s, 2, 1] : List Nat).length = 3 := rfl
        have hd_ne1 : ¬ ([s, 2, 1] : List Nat) = [1] := by intro h; have := congrArg List.length h; simp at this
        have hd_ne_432 : ¬ ([s, 2, 1] = [4, 3, 2] ∧ 3 ≤ 1) := by omega
        rw [hd_len, show (2 * 1 + 1) / 2 = 1 by rfl]
        simp only [List.headD_cons, List.getElem!_cons_zero, List.getElem!_cons_succ,
          show ¬ (3 : Nat) = 5 by omega, hd_ne1, show ¬ (3 : Nat) = 1 by omega, show ¬ (3 : Nat) = 2 by omega,
          hd_ne_432, show ¬ (2 = 3 ∧ 1 = 2) by omega,
          show ¬ (0 + (s - 2 - (s - 2)) = 2 ∨ 0 + (s - 2 - (s - 2)) = 3) by omega, ↓reduceIte]
        rw [show 4 * s - 1 = D by omega]
        rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]
    · simp only [hu1_eq, ↓reduceIte]
      by_cases hu2_eq : u = 2
      · simp only [hu2_eq, ↓reduceIte]
        have hb1_val : base1 = 6 * s - 4 := by dsimp only [base1]; rw [hu2_eq]; omega
        by_cases hoff1 : off ≤ 1
        · simp only [hoff1, ↓reduceIte]
          have hD_alg : D = off + (1 + 1) * (s - 1) + ((a2 :: tl).length - 1) * (s - 2) + (s - 1) + [s, 1].sum + 2 := by
            rw [har_len, hu2_eq]; simp; omega
          have htc := tilingCore_to_unused (m := m) (u := 2) (D := D) (p := 1) (delta := off) (addHi := s - 1) (addLo := s - 2) (addB := s - 1)
            (aRest := a2 :: tl) (d := [s, 1]) (b1 := b1)
            (by omega) (by omega) har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
            (by omega) (by omega) (by omega) (by simp; omega)
            (fun x hx => by simp at hx; rcases hx with heq | heq <;> (rw [heq]; omega)) (List.cons_ne_nil _ _)
            (by simp; omega) hD_alg (by simp; omega)
          dsimp only at htc
          refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
          unfold invAll; dsimp only
          rw [htc.2.2.1, htc.2.2.2.1]
          have hd_len : ([s, 1] : List Nat).length = 2 := rfl
          have hd_ne1 : ¬ ([s, 1] : List Nat) = [1] := by intro h; have := congrArg List.length h; simp at this
          rw [hd_len, show (2 * 2 + 1) / 2 = 2 by rfl]
          simp only [List.headD_cons, show ¬ (2 : Nat) = 5 by omega, hd_ne1, show ¬ (2 : Nat) = 1 by omega,
            show ¬ (1 : Nat) = 0 by omega, ↓reduceIte]
          simp only [show ¬ (off + 0 = 2 ∨ off + 0 = 3) by omega, show off + 0 ≤ 1 by omega, ↓reduceIte]
          rw [show (2 * s - 2) * 2 + 2 * s + (off + 0) = D by omega]
          rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]
        · simp only [hoff1, ↓reduceIte]
          have hoff2 : off = 2 := by omega
          have hs4 : 4 ≤ s := by
            by_cases hs2_eq : s = 2
            · exfalso; exact hno_u2_10 ⟨hu2_eq, by omega⟩
            · by_cases hs3_eq : s = 3
              · exfalso; exact hno_u2_16 ⟨hu2_eq, by omega⟩
              · omega
          have hD_alg : D = 0 + (0 + 1) * (s - 2) + ((a2 :: tl).length - 0) * (s - 2) + (s - 1) + [s, 3, 2].sum + 2 := by
            rw [har_len, hu2_eq]; simp; omega
          have htc := tilingCore_to_unused (m := m) (u := 2) (D := D) (p := 0) (delta := 0) (addHi := s - 2) (addLo := s - 2) (addB := s - 1)
            (aRest := a2 :: tl) (d := [s, 3, 2]) (b1 := b1)
            (by omega) (by omega) har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
            (by omega) (by omega) (by omega) (by simp; omega)
            (fun x hx => by simp at hx; rcases hx with heq | heq | heq <;> (rw [heq]; omega)) (List.cons_ne_nil _ _)
            (by simp; omega) hD_alg (by simp)
          dsimp only at htc
          refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
          unfold invAll; dsimp only
          rw [htc.2.2.1]
          have hd_len : ([s, 3, 2] : List Nat).length = 3 := rfl
          have hd_ne1 : ¬ ([s, 3, 2] : List Nat) = [1] := by intro h; have := congrArg List.length h; simp at this
          have hd_ne_432 : ¬ ([s, 3, 2] = [4, 3, 2] ∧ 3 ≤ 2) := by omega
          rw [hd_len, show (2 * 2 + 1) / 2 = 2 by rfl]
          simp only [List.headD_cons, List.getElem!_cons_zero, List.getElem!_cons_succ,
            show ¬ (3 : Nat) = 5 by omega, hd_ne1, show ¬ (3 : Nat) = 1 by omega, show ¬ (3 : Nat) = 2 by omega,
            hd_ne_432, and_self, ↓reduceIte]
          rw [show 6 * s - 2 = D by omega]
          rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]
      · simp only [hu2_eq, ↓reduceIte]
        by_cases hu3_eq : u = 3
        · simp only [hu3_eq, ↓reduceIte]
          have hb1_val : base1 = 8 * s - 6 := by dsimp only [base1]; rw [hu3_eq]; omega
          by_cases hoff1 : off ≤ 1
          · simp only [hoff1, ↓reduceIte]
            have hD_alg : D = off + (2 + 1) * (s - 1) + ((a2 :: tl).length - 2) * (s - 2) + (s - 1) + [s, 1].sum + 3 := by
              rw [har_len, hu3_eq]; simp; omega
            have htc := tilingCore_to_unused (m := m) (u := 3) (D := D) (p := 2) (delta := off) (addHi := s - 1) (addLo := s - 2) (addB := s - 1)
              (aRest := a2 :: tl) (d := [s, 1]) (b1 := b1)
              (by omega) (by omega) har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
              (by omega) (by omega) (by omega) (by simp; omega)
              (fun x hx => by simp at hx; rcases hx with heq | heq <;> (rw [heq]; omega)) (List.cons_ne_nil _ _)
              (by simp; omega) hD_alg (by simp; omega)
            dsimp only at htc
            refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
            unfold invAll; dsimp only
            rw [htc.2.2.1, htc.2.2.2.1]
            have hd_len : ([s, 1] : List Nat).length = 2 := rfl
            have hd_ne1 : ¬ ([s, 1] : List Nat) = [1] := by intro h; have := congrArg List.length h; simp at this
            rw [hd_len, show (2 * 3 + 1) / 2 = 3 by rfl]
            simp only [List.headD_cons, show ¬ (2 : Nat) = 5 by omega, hd_ne1, show ¬ (2 : Nat) = 1 by omega,
              show ¬ (3 : Nat) = 1 by omega, show ¬ (2 : Nat) = 0 by omega, ↓reduceIte]
            simp only [show ¬ (off + 0 = 2 ∨ off + 0 = 3) by omega, show off + 0 ≤ 1 by omega, ↓reduceIte]
            rw [show (2 * s - 2) * 3 + 2 * s + (off + 0) = D by omega]
            rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]
          · simp only [hoff1, ↓reduceIte]
            by_cases hs2_eq : s = 2
            · simp only [hs2_eq, ↓reduceIte]
              have hD_in : D = 3 * u + 3 ∨ D = 3 * u + 4 := by omega
              have hb5 := branch5_props hl (by omega) hlen hD hD_in
              dsimp only at hb5
              rw [htail_eq, hgl_l, hu3_eq] at hb5
              exact ⟨hb5.1, by simp, hb5.2⟩
            · simp only [hs2_eq, ↓reduceIte]
              have hs4 : 4 ≤ s := by
                by_cases hs3_eq : s = 3
                · exfalso; exact hno_u3_2021 ⟨hu3_eq, by omega⟩
                · omega
              have hD_alg : D = (off - 2) + (0 + 1) * (s - 2) + ((a2 :: tl).length - 0) * (s - 2) + (s - 1) + [s, 3, 2, 1].sum + 3 := by
                rw [har_len, hu3_eq]; simp; omega
              have htc := tilingCore_to_unused (m := m) (u := 3) (D := D) (p := 0) (delta := off - 2) (addHi := s - 2) (addLo := s - 2) (addB := s - 1)
                (aRest := a2 :: tl) (d := [s, 3, 2, 1]) (b1 := b1)
                (by omega) (by omega) har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
                (by omega) (by omega) (by omega) (by simp; omega)
                (fun x hx => by simp at hx; rcases hx with heq | heq | heq | heq <;> (rw [heq]; omega)) (List.cons_ne_nil _ _)
                (by simp; omega) hD_alg (by simp; omega)
              dsimp only at htc
              refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
              unfold invAll; dsimp only
              rw [htc.2.2.1, htc.2.2.2.1]
              have hd_len : ([s, 3, 2, 1] : List Nat).length = 4 := rfl
              have hd_ne1 : ¬ ([s, 3, 2, 1] : List Nat) = [1] := by intro h; have := congrArg List.length h; simp at this
              rw [hd_len]
              simp only [List.headD_cons, show ¬ (4 : Nat) = 5 by omega, hd_ne1, show ¬ (4 : Nat) = 1 by omega,
                show ¬ (4 : Nat) = 2 by omega, show ¬ (4 : Nat) = 3 by omega, ↓reduceIte]
              rw [show 8 * s - 4 + (off - 2 + (s - 2 - (s - 2))) = D by omega]
              rw [htc.2.2.2.2, hl_eq, hD]; simp only [List.headD_cons, List.cons_append]
        · simp only [hu3_eq, ↓reduceIte]
          exact mapAllTilingU4_props hl (by omega) hlen hD hs2 rfl hD_base1 hoff_le hl_eq har_len har_pw har_gt hb1_pos hsum_eq htail_eq hgl_l hmul_b1

private theorem mapAllPigeon_props {m u D : Nat} {l : List Nat}
    (hm : 188 ≤ m) (hl : IsBad m l) (hu1 : 1 ≤ u) (hlen : l.length = 2 * u + 1) (hD : l[0]! - l[1]! = D)
    (hnotB1 : ¬ ((u ≠ 2 ∧ D ≤ u) ∨ (u = 2 ∧ D ≤ 1)))
    (hnotB2 : ¬ ((u = 3 ∧ D = 4) ∨ (4 ≤ u ∧ (D = u + 1 ∨ D = u + 2))))
    (hnotB3a : ¬ (u = 2 ∧ D = 16))
    (hnotB3b : ¬ (u = 3 ∧ (D = 20 ∨ D = 21))) :
    let p := mapAllPigeon l u D
    p ∈ unusedList m ∧ p.2.length ≤ 5 ∧ invAll p = l := by
  dsimp only
  unfold mapAllPigeon
  by_cases hu1_eq : u = 1
  · simp only [hu1_eq, ↓reduceIte]
    subst hu1_eq
    by_cases hD2 : D = 2
    · simp only [hD2, ↓reduceIte]; subst hD2
      have hnum : 188 + 2 * 1 * ([1].headD 0 + 1 - 2) + ([1].headD 0 + 1 - 1) >
          ((List.range (2 * 1)).map (fun i => let j := i + 2; j * ((pigeonS [1] 1 2 ([1].headD 0 + 1) j - 1) / j))).sum +
            2 + (2 * 1 + 1) * ([1].headD 0 + 1) := by decide
      have hp := pigeonMap_props hl hu1 hlen hD (d := [1]) (kBase := 2)
        (by decide) (by decide) (List.cons_ne_nil _ _) (by decide) (by dsimp only at hnum ⊢; omega)
      dsimp only at hp
      rcases hp with ⟨hE, hU, hd_eq, ⟨j, hj2, hjL, hcnt, hclen⟩, _, hmid, hinv_p⟩
      simp only [List.headD_cons] at hcnt
      have hpair : pigeonMap l [1] 2 = ((pigeonMap l [1] 2).1, [1]) := Prod.ext rfl hd_eq
      refine ⟨by rw [hpair]; exact pair_mem_unused hE hU, by rw [hd_eq]; simp, ?_⟩
      rw [hpair]; unfold invAll; dsimp only
      rw [hclen, hcnt]
      have hmid' := hmid (by omega); rw [hclen] at hmid'
      have hv_eq : (2 * (1 + 2 + j) + 1) / 2 = 1 + 2 + j := by omega
      rw [hv_eq] at hmid' ⊢
      simp only [List.length_singleton, show ¬ (1 : Nat) = 5 by omega, show 2 ≤ 1 + 2 + j by omega, hmid', true_and, ↓reduceIte,
        show ¬ (1 + 2 + j - 2 * (2 + j) / 2 = 3) by omega, show ¬ (1 + 2 + j - 2 * (2 + j) / 2 = 2) by omega,
        show 2 * (2 + j) / 2 ≤ 5 by omega]
      exact hinv_p
    · simp only [hD2, ↓reduceIte]
      by_cases hD7 : D = 7
      · simp only [hD7, ↓reduceIte]; subst hD7
        have hnum : 188 + 2 * 1 * ([1].headD 0 + 1 - 2) + ([1].headD 0 + 1 - 1) >
            ((List.range (2 * 1)).map (fun i => let j := i + 2; j * ((pigeonS [1] 1 5 ([1].headD 0 + 1) j - 1) / j))).sum +
              7 + (2 * 1 + 1) * ([1].headD 0 + 1) := by decide
        have hp := pigeonMap_props hl hu1 hlen hD (d := [1]) (kBase := 5)
          (by decide) (by decide) (List.cons_ne_nil _ _) (by decide) (by dsimp only at hnum ⊢; omega)
        dsimp only at hp
        rcases hp with ⟨hE, hU, hd_eq, ⟨j, hj2, hjL, hcnt, hclen⟩, _, hmid, hinv_p⟩
        simp only [List.headD_cons] at hcnt
        have hpair : pigeonMap l [1] 5 = ((pigeonMap l [1] 5).1, [1]) := Prod.ext rfl hd_eq
        refine ⟨by rw [hpair]; exact pair_mem_unused hE hU, by rw [hd_eq]; simp, ?_⟩
        rw [hpair]; unfold invAll; dsimp only
        rw [hclen, hcnt]
        have hmid' := hmid (by omega); rw [hclen] at hmid'
        have hv_eq : (2 * (1 + 5 + j) + 1) / 2 = 1 + 5 + j := by omega
        rw [hv_eq] at hmid' ⊢
        simp only [List.length_singleton, show ¬ (1 : Nat) = 5 by omega, show 2 ≤ 1 + 5 + j by omega, hmid', true_and, ↓reduceIte,
          show ¬ (1 + 5 + j - 2 * (5 + j) / 2 = 3) by omega, show ¬ (1 + 5 + j - 2 * (5 + j) / 2 = 2) by omega,
          show ¬ (2 * (5 + j) / 2 ≤ 5) by omega]
        exact hinv_p
      · simp only [hD7, ↓reduceIte]
        by_cases hD3 : D = 3
        · simp only [hD3, ↓reduceIte]; subst hD3
          have hnum : 188 + 2 * 1 * ([4, 3, 2].headD 0 + 1 - 2) + ([4, 3, 2].headD 0 + 1 - 1) >
              ((List.range (2 * 1)).map (fun i => let j := i + 2; j * ((pigeonS [4, 3, 2] 1 0 ([4, 3, 2].headD 0 + 1) j - 1) / j))).sum +
                3 + (2 * 1 + 1) * ([4, 3, 2].headD 0 + 1) := by decide
          have hp := pigeonMap_props hl hu1 hlen hD (d := [4, 3, 2]) (kBase := 0)
            (by decide) (by decide) (List.cons_ne_nil _ _) (by decide) (by dsimp only at hnum ⊢; omega)
          dsimp only at hp
          rcases hp with ⟨hE, hU, hd_eq, ⟨j, hj2, _, _, hclen⟩, _, _, hinv_p⟩
          have hpair : pigeonMap l [4, 3, 2] 0 = ((pigeonMap l [4, 3, 2] 0).1, [4, 3, 2]) := Prod.ext rfl hd_eq
          refine ⟨by rw [hpair]; exact pair_mem_unused hE hU, by rw [hd_eq]; simp, ?_⟩
          rw [hpair]; unfold invAll; dsimp only
          rw [hclen]
          have hd_len : ([4, 3, 2] : List Nat).length = 3 := rfl
          have hd_ne1 : ¬ ([4, 3, 2] : List Nat) = [1] := by decide
          rw [hd_len, show (2 * (1 + 0 + j) + 1) / 2 = 1 + j by omega]
          simp only [show ¬ (3 : Nat) = 5 by omega, hd_ne1, show ¬ (3 : Nat) = 1 by omega,
            show ¬ (3 : Nat) = 2 by omega, show 3 ≤ 1 + j by omega, true_and, ↓reduceIte]
          exact hinv_p
        · simp only [hD3, ↓reduceIte]
          exact mapAllTiling_props hl hu1 hlen hD (by omega) (by omega) (by omega) hnotB3a hnotB3b
  · simp only [hu1_eq, ↓reduceIte]
    by_cases hu2_eq : u = 2
    · simp only [hu2_eq, ↓reduceIte]
      subst hu2_eq
      by_cases hD2 : D = 2
      · simp only [hD2, ↓reduceIte]; subst hD2
        have hnum : 188 + 2 * 2 * ([1].headD 0 + 1 - 2) + ([1].headD 0 + 1 - 1) >
            ((List.range (2 * 2)).map (fun i => let j := i + 2; j * ((pigeonS [1] 2 3 ([1].headD 0 + 1) j - 1) / j))).sum +
              2 + (2 * 2 + 1) * ([1].headD 0 + 1) := by decide
        have hp := pigeonMap_props hl hu1 hlen hD (d := [1]) (kBase := 3)
          (by decide) (by decide) (List.cons_ne_nil _ _) (by decide) (by dsimp only at hnum ⊢; omega)
        dsimp only at hp
        rcases hp with ⟨hE, hU, hd_eq, ⟨j, hj2, hjL, hcnt, hclen⟩, _, hmid, hinv_p⟩
        simp only [List.headD_cons] at hcnt
        have hpair : pigeonMap l [1] 3 = ((pigeonMap l [1] 3).1, [1]) := Prod.ext rfl hd_eq
        refine ⟨by rw [hpair]; exact pair_mem_unused hE hU, by rw [hd_eq]; simp, ?_⟩
        rw [hpair]; unfold invAll; dsimp only
        rw [hclen, hcnt]
        have hmid' := hmid (by omega); rw [hclen] at hmid'
        have hv_eq : (2 * (2 + 3 + j) + 1) / 2 = 2 + 3 + j := by omega
        rw [hv_eq] at hmid' ⊢
        simp only [List.length_singleton, show ¬ (1 : Nat) = 5 by omega, show 2 ≤ 2 + 3 + j by omega, hmid', true_and, ↓reduceIte,
          show 2 + 3 + j - 2 * (3 + j) / 2 = 2 by omega, show 2 * (3 + j) / 2 ≤ 8 by omega]
        exact hinv_p
      · simp only [hD2, ↓reduceIte]
        by_cases hD4 : D = 4
        · simp only [hD4, ↓reduceIte]; subst hD4
          have hnum : 188 + 2 * 2 * ([1].headD 0 + 1 - 2) + ([1].headD 0 + 1 - 1) >
              ((List.range (2 * 2)).map (fun i => let j := i + 2; j * ((pigeonS [1] 2 3 ([1].headD 0 + 1) j - 1) / j))).sum +
                4 + (2 * 2 + 1) * ([1].headD 0 + 1) := by decide
          have hp := pigeonMap_props hl hu1 hlen hD (d := [1]) (kBase := 3)
            (by decide) (by decide) (List.cons_ne_nil _ _) (by decide) (by dsimp only at hnum ⊢; omega)
          dsimp only at hp
          rcases hp with ⟨hE, hU, hd_eq, ⟨j, hj2, hjL, hcnt, hclen⟩, _, hmid, hinv_p⟩
          simp only [List.headD_cons] at hcnt
          have hpair : pigeonMap l [1] 3 = ((pigeonMap l [1] 3).1, [1]) := Prod.ext rfl hd_eq
          refine ⟨by rw [hpair]; exact pair_mem_unused hE hU, by rw [hd_eq]; simp, ?_⟩
          rw [hpair]; unfold invAll; dsimp only
          rw [hclen, hcnt]
          have hmid' := hmid (by omega); rw [hclen] at hmid'
          have hv_eq : (2 * (2 + 3 + j) + 1) / 2 = 2 + 3 + j := by omega
          rw [hv_eq] at hmid' ⊢
          simp only [List.length_singleton, show ¬ (1 : Nat) = 5 by omega, show 2 ≤ 2 + 3 + j by omega, hmid', true_and, ↓reduceIte,
            show 2 + 3 + j - 2 * (3 + j) / 2 = 2 by omega, show 2 * (3 + j) / 2 ≤ 8 by omega]
          exact hinv_p
        · simp only [hD4, ↓reduceIte]
          by_cases hD10 : D = 10
          · simp only [hD10, ↓reduceIte]; subst hD10
            have hnum : 188 + 2 * 2 * ([1].headD 0 + 1 - 2) + ([1].headD 0 + 1 - 1) >
                ((List.range (2 * 2)).map (fun i => let j := i + 2; j * ((pigeonS [1] 2 7 ([1].headD 0 + 1) j - 1) / j))).sum +
                  10 + (2 * 2 + 1) * ([1].headD 0 + 1) := by decide
            have hp := pigeonMap_props hl hu1 hlen hD (d := [1]) (kBase := 7)
              (by decide) (by decide) (List.cons_ne_nil _ _) (by decide) (by dsimp only at hnum ⊢; omega)
            dsimp only at hp
            rcases hp with ⟨hE, hU, hd_eq, ⟨j, hj2, hjL, hcnt, hclen⟩, hgap_or, hmid, hinv_p⟩
            simp only [List.headD_cons] at hcnt
            have hpair : pigeonMap l [1] 7 = ((pigeonMap l [1] 7).1, [1]) := Prod.ext rfl hd_eq
            refine ⟨by rw [hpair]; exact pair_mem_unused hE hU, by rw [hd_eq]; simp, ?_⟩
            rw [hpair]; unfold invAll; dsimp only
            rw [hclen, hcnt]
            have hmid' := hmid (by omega); rw [hclen] at hmid'
            have hv_eq : (2 * (2 + 7 + j) + 1) / 2 = 2 + 7 + j := by omega
            rw [hv_eq] at hmid' ⊢
            simp only [List.length_singleton, show ¬ (1 : Nat) = 5 by omega, show 2 ≤ 2 + 7 + j by omega, hmid', true_and, ↓reduceIte,
              show 2 + 7 + j - 2 * (7 + j) / 2 = 2 by omega,
              show ¬ (2 * (7 + j) / 2 ≤ 8) by omega, show 10 ≤ (pigeonMap l [1] 7).1[0]! - (pigeonMap l [1] 7).1[1]! by omega]
            exact hinv_p
          · simp only [hD10, ↓reduceIte]
            by_cases hD3 : D = 3
            · simp only [hD3, ↓reduceIte]; subst hD3
              have hnum : 188 + 2 * 2 * ([1].headD 0 + 1 - 2) + ([1].headD 0 + 1 - 1) >
                  ((List.range (2 * 2)).map (fun i => let j := i + 2; j * ((pigeonS [1] 2 8 ([1].headD 0 + 1) j - 1) / j))).sum +
                    3 + (2 * 2 + 1) * ([1].headD 0 + 1) := by decide
              have hp := pigeonMap_props hl hu1 hlen hD (d := [1]) (kBase := 8)
                (by decide) (by decide) (List.cons_ne_nil _ _) (by decide) (by dsimp only at hnum ⊢; omega)
              dsimp only at hp
              rcases hp with ⟨hE, hU, hd_eq, ⟨j, hj2, hjL, hcnt, hclen⟩, hgap_or, hmid, hinv_p⟩
              simp only [List.headD_cons] at hcnt
              have hpair : pigeonMap l [1] 8 = ((pigeonMap l [1] 8).1, [1]) := Prod.ext rfl hd_eq
              refine ⟨by rw [hpair]; exact pair_mem_unused hE hU, by rw [hd_eq]; simp, ?_⟩
              rw [hpair]; unfold invAll; dsimp only
              rw [hclen, hcnt]
              have hmid' := hmid (by omega); rw [hclen] at hmid'
              have hv_eq : (2 * (2 + 8 + j) + 1) / 2 = 2 + 8 + j := by omega
              rw [hv_eq] at hmid' ⊢
              simp only [List.length_singleton, show ¬ (1 : Nat) = 5 by omega, show 2 ≤ 2 + 8 + j by omega, hmid', true_and, ↓reduceIte,
                show 2 + 8 + j - 2 * (8 + j) / 2 = 2 by omega,
                show ¬ (2 * (8 + j) / 2 ≤ 8) by omega, show ¬ (10 ≤ (pigeonMap l [1] 8).1[0]! - (pigeonMap l [1] 8).1[1]!) by omega]
              exact hinv_p
            · simp only [hD3, ↓reduceIte]
              exact mapAllTiling_props hl hu1 hlen hD (by omega) (by omega) (by omega) hnotB3a hnotB3b
    · simp only [hu2_eq, ↓reduceIte]
      by_cases hP1 : u = 3 ∧ D = 5
      · simp only [hP1.1, hP1.2, and_self, ↓reduceIte]
        rcases hP1 with ⟨rfl, rfl⟩
        have hnum : 188 + 2 * 3 * ([1].headD 0 + 1 - 2) + ([1].headD 0 + 1 - 1) >
            ((List.range (2 * 3)).map (fun i => let j := i + 2; j * ((pigeonS [1] 3 4 ([1].headD 0 + 1) j - 1) / j))).sum +
              5 + (2 * 3 + 1) * ([1].headD 0 + 1) := by decide
        have hp := pigeonMap_props hl hu1 hlen hD (d := [1]) (kBase := 4)
          (by decide) (by decide) (List.cons_ne_nil _ _) (by decide) (by dsimp only at hnum ⊢; omega)
        dsimp only at hp
        rcases hp with ⟨hE, hU, hd_eq, ⟨j, hj2, hjL, hcnt, hclen⟩, _, hmid, hinv_p⟩
        simp only [List.headD_cons] at hcnt
        have hpair : pigeonMap l [1] 4 = ((pigeonMap l [1] 4).1, [1]) := Prod.ext rfl hd_eq
        refine ⟨by rw [hpair]; exact pair_mem_unused hE hU, by rw [hd_eq]; simp, ?_⟩
        rw [hpair]; unfold invAll; dsimp only
        rw [hclen, hcnt]
        have hmid' := hmid (by omega); rw [hclen] at hmid'
        have hv_eq : (2 * (3 + 4 + j) + 1) / 2 = 3 + 4 + j := by omega
        rw [hv_eq] at hmid' ⊢
        simp only [List.length_singleton, show ¬ (1 : Nat) = 5 by omega, show 2 ≤ 3 + 4 + j by omega, hmid', true_and, ↓reduceIte,
          show 3 + 4 + j - 2 * (4 + j) / 2 = 3 by omega]
        exact hinv_p
      · simp only [hP1, ↓reduceIte]
        exact mapAllTiling_props hl hu1 hlen hD (by omega) (by omega) (by omega) hnotB3a hnotB3b

theorem mapAll_props (m : Nat) (hm : 188 ≤ m) (l : List Nat) (hl : l ∈ badList m) :
    mapAll m l ∈ unusedList m ∧ (mapAll m l).2.length ≤ 5 ∧ invAll (mapAll m l) = l := by
  have hbad : IsBad m l := (mem_badList_iff m l).mp hl
  have hodd : l.length % 2 = 1 := hbad.2.1
  let u := l.length / 2
  have hlen : l.length = 2 * u + 1 := by omega
  unfold mapAll; dsimp only
  by_cases hu0 : u = 0
  · simp only [show l.length / 2 = 0 by omega, ↓reduceIte]
    have hl_eq : l = [m] := by
      cases l with
      | nil => simp at hlen
      | cons x tl =>
        cases tl with
        | cons _ _ => simp at hlen; omega
        | nil => have := hbad.1.2.2; simp at this; subst this; rfl
    let q := (m - 11) / 4
    let r := (m - 11) % 4
    have hqr : 4 * q + r = m - 11 := Nat.div_add_mod (m - 11) 4
    have hr_lt : r < 4 := Nat.mod_lt (m - 11) (by omega)
    have hq_ge : 5 ≤ q := by omega
    let c := if r ≤ 2 then [q + r, q, q] else [q + 2, q + 1, q]
    let d := [q, 4, 3, 2, 1]
    have hc_len : c.length = 3 := by dsimp only [c]; split <;> rfl
    have hd_len : d.length = 5 := rfl
    have hc_sum : c.sum = 3 * q + r := by dsimp only [c]; split <;> simp <;> omega
    have hc_pw : c.Pairwise (· ≥ ·) := by dsimp only [c]; split <;> simp <;> omega
    have hc_ge_q : ∀ x ∈ c, q ≤ x := by
      intro x hx; dsimp only [c] at hx
      split at hx
      · simp at hx; rcases hx with heq | heq <;> (rw [heq]; omega)
      · simp at hx; rcases hx with heq | heq | heq <;> (rw [heq]; omega)
    have hc_gap : c[0]! - c[1]! ≤ 2 := by dsimp only [c]; split <;> simp <;> omega
    have hIsE : IsE m c d :=
      ⟨hc_pw, fun x hx => by have := hc_ge_q x hx; omega, by omega,
       by simp [d]; omega,
       fun x hx => by simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with heq | heq | heq | heq | heq <;> (rw [heq]; omega),
       List.cons_ne_nil _ _,
       fun x hx y hy => by
         have hx' := hc_ge_q x hx
         simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hy
         rcases hy with heq | heq | heq | heq | heq <;> (rw [heq]; omega),
       by simp only [d, List.sum_cons, List.sum_nil, hc_sum, hc_len]; omega⟩
    have hUnused : isUnusedPair (c, d) = true := by
      unfold isUnusedPair; dsimp only
      rw [hc_len, hd_len]; simp only [show (3 : Nat) / 2 = 1 by rfl, show ¬ (1 : Nat) = 0 by omega, ↓reduceIte, decide_eq_true_eq]; omega
    have hinv : invAll (c, d) = l := by
      unfold invAll; dsimp only
      rw [hc_len, hd_len, hc_sum, hl_eq]
      simp only [d, List.sum_cons, List.sum_nil, ↓reduceIte]
      congr 1; omega
    exact ⟨pair_mem_unused hIsE hUnused, by simp, hinv⟩
  · simp only [show ¬ l.length / 2 = 0 by omega, ↓reduceIte]
    have hu1 : 1 ≤ u := by omega
    let D := l[0]! - l[1]!
    by_cases hB1 : (u ≠ 2 ∧ D ≤ u) ∨ (u = 2 ∧ D ≤ 1)
    · simp only [show (l.length / 2 ≠ 2 ∧ l[0]! - l[1]! ≤ l.length / 2) ∨ (l.length / 2 = 2 ∧ l[0]! - l[1]! ≤ 1) from hB1, ↓reduceIte]
      have hb1 := branch1_props hbad hu1 hlen rfl hB1
      exact ⟨hb1.1, by simp, hb1.2⟩
    · simp only [show ¬ ((l.length / 2 ≠ 2 ∧ l[0]! - l[1]! ≤ l.length / 2) ∨ (l.length / 2 = 2 ∧ l[0]! - l[1]! ≤ 1)) from hB1, ↓reduceIte]
      by_cases hB2 : (u = 3 ∧ D = 4) ∨ (4 ≤ u ∧ (D = u + 1 ∨ D = u + 2))
      · simp only [show (l.length / 2 = 3 ∧ l[0]! - l[1]! = 4) ∨ (4 ≤ l.length / 2 ∧ (l[0]! - l[1]! = l.length / 2 + 1 ∨ l[0]! - l[1]! = l.length / 2 + 2)) from hB2, ↓reduceIte]
        have hb2 := branch2_props hbad hlen rfl hB2
        exact ⟨hb2.1, by simp, hb2.2⟩
      · simp only [show ¬ ((l.length / 2 = 3 ∧ l[0]! - l[1]! = 4) ∨ (4 ≤ l.length / 2 ∧ (l[0]! - l[1]! = l.length / 2 + 1 ∨ l[0]! - l[1]! = l.length / 2 + 2))) from hB2, ↓reduceIte]
        by_cases hB3a : u = 2 ∧ D = 16
        · simp only [show l.length / 2 = 2 from hB3a.1, show l[0]! - l[1]! = 16 from hB3a.2, and_self, ↓reduceIte]
          rcases decomp_bad hbad hu1 hlen with ⟨a2, tl, b1, hl_eq, har_len, har_pw, har_gt, hb1_pos, hsum_eq⟩
          have hdl_l : l.dropLast = (a2 + D) :: (a2 :: tl) := by rw [hl_eq, dropLast_append_singleton]
          have hgl_l : l.getLastD 0 = b1 := by rw [hl_eq]; exact getLastD_append_singleton _ _ 0
          rw [hdl_l, hgl_l]; simp only [List.tail_cons]
          have htc := tilingCore_to_unused (m := m) (u := 2) (D := 16) (p := 1) (delta := 0) (addHi := 2) (addLo := 1) (addB := 2)
            (aRest := a2 :: tl) (d := [3, 2, 1]) (b1 := b1)
            (by omega) (by omega) har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
            (by omega) (by omega) (by omega) (by decide) (by decide) (List.cons_ne_nil _ _) (by decide)
            (by rw [har_len]; simp; omega) (by decide)
          dsimp only at htc
          refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
          unfold invAll; dsimp only
          rw [htc.2.2.1, htc.2.2.2.1]
          have hd_len : ([3, 2, 1] : List Nat).length = 3 := rfl
          have hd_ne1 : ¬ ([3, 2, 1] : List Nat) = [1] := by decide
          rw [hd_len, show (2 * 2 + 1) / 2 = 2 by rfl]
          simp only [List.getElem!_cons_zero, List.getElem!_cons_succ,
            show ¬ (3 : Nat) = 5 by omega, hd_ne1, show ¬ (3 : Nat) = 1 by omega, show ¬ (3 : Nat) = 2 by omega,
            show ¬ ([3, 2, 1] = [4, 3, 2] ∧ 3 ≤ 2) by omega, show ¬ (2 = 3 ∧ 1 = 2) by omega,
            show ¬ (1 : Nat) = 0 by omega, show ¬ (0 + 0 = 2 ∨ 0 + 0 = 3) by omega,
            show ¬ (2 : Nat) = 1 by omega, ↓reduceIte]
          rw [htc.2.2.2.2, hl_eq]; simp only [List.headD_cons, List.cons_append]
          rw [show l[0]! - l[1]! = 16 from hB3a.2]
        · simp only [show ¬ (l.length / 2 = 2 ∧ l[0]! - l[1]! = 16) from hB3a, ↓reduceIte]
          by_cases hB3b : u = 3 ∧ (D = 20 ∨ D = 21)
          · simp only [show l.length / 2 = 3 from hB3b.1, show l[0]! - l[1]! = 20 ∨ l[0]! - l[1]! = 21 from hB3b.2, and_self, ↓reduceIte]
            rcases decomp_bad hbad hu1 hlen with ⟨a2, tl, b1, hl_eq, har_len, har_pw, har_gt, hb1_pos, hsum_eq⟩
            have hdl_l : l.dropLast = (a2 + D) :: (a2 :: tl) := by rw [hl_eq, dropLast_append_singleton]
            have hgl_l : l.getLastD 0 = b1 := by rw [hl_eq]; exact getLastD_append_singleton _ _ 0
            rw [hdl_l, hgl_l]; simp only [List.tail_cons]
            have htc := tilingCore_to_unused (m := m) (u := 3) (D := D) (p := 2) (delta := D - 20) (addHi := 2) (addLo := 1) (addB := 2)
              (aRest := a2 :: tl) (d := [3, 2, 1]) (b1 := b1)
              (by omega) (by omega) har_pw har_gt hb1_pos (by simp only [List.headD_cons]; omega)
              (by omega) (by omega) (by omega) (by decide) (by decide) (List.cons_ne_nil _ _) (by decide)
              (by rw [har_len]; simp; omega) (by simp; omega)
            dsimp only at htc
            refine ⟨pair_mem_unused htc.1 htc.2.1, by simp, ?_⟩
            unfold invAll; dsimp only
            rw [htc.2.2.1, htc.2.2.2.1]
            have hd_len : ([3, 2, 1] : List Nat).length = 3 := rfl
            have hd_ne1 : ¬ ([3, 2, 1] : List Nat) = [1] := by decide
            have hd_ne_432 : ¬ ([3, 2, 1] = [4, 3, 2] ∧ 3 ≤ 3) := by decide
            rw [hd_len, show (2 * 3 + 1) / 2 = 3 by rfl]
            simp only [List.getElem!_cons_zero, List.getElem!_cons_succ,
              show ¬ (3 : Nat) = 5 by omega, hd_ne1, show ¬ (3 : Nat) = 1 by omega, show ¬ (3 : Nat) = 2 by omega,
              hd_ne_432, show ¬ (2 = 3 ∧ 1 = 2) by omega, show ¬ (2 : Nat) = 0 by omega, ↓reduceIte]
            simp only [show ¬ (D - 20 + 0 = 2 ∨ D - 20 + 0 = 3) by omega, ↓reduceIte]
            rw [show 20 + (D - 20 + 0) = D by omega, htc.2.2.2.2, hl_eq]; simp only [List.headD_cons, List.cons_append]; rfl
          · simp only [show ¬ (l.length / 2 = 3 ∧ (l[0]! - l[1]! = 20 ∨ l[0]! - l[1]! = 21)) from hB3b, ↓reduceIte]
            exact mapAllPigeon_props hm hbad hu1 hlen rfl hB1 hB2 hB3a hB3b

/-- Strict witness in `unusedList m` with `d.length = 6`, never hit by `mapAll m` (which always has `d.length ≤ 5`). -/
def wit188 (m : Nat) : List Nat × List Nat :=
  let q := (m - 16) / 4
  let r := (m - 16) % 4
  ([q + r, q, q], [q, 5, 4, 3, 2, 1])

theorem wit188_mem (m : Nat) (hm : 188 ≤ m) : wit188 m ∈ unusedList m := by
  unfold wit188
  let q := (m - 16) / 4
  let r := (m - 16) % 4
  have hqr : 4 * q + r = m - 16 := Nat.div_add_mod (m - 16) 4
  have hr_lt : r < 4 := Nat.mod_lt (m - 16) (by omega)
  have hq_ge : 6 ≤ q := by omega
  apply pair_mem_unused
  · refine ⟨by simp, fun x hx => by simp at hx; rcases hx with heq | heq <;> (rw [heq]; omega), by simp,
      by simp; omega, fun x hx => by simp at hx; rcases hx with heq | heq | heq | heq | heq | heq <;> (rw [heq]; omega),
      List.cons_ne_nil _ _,
      fun x hx y hy => by
        simp at hx hy
        rcases hx with heq1 | heq1 <;> rcases hy with heq2 | heq2 | heq2 | heq2 | heq2 | heq2 <;> (rw [heq1, heq2]; omega),
      by simp; omega⟩
  · unfold isUnusedPair; simp; omega

theorem conjecture_10_1_part2_ge188 (m : Nat) (hm : 188 ≤ m) :
    q_ed_ou_A (2 * m + 1) > q_od_eu_A (2 * m + 1) := by
  have hlt : (badList m).length < (unusedList m).length := by
    apply length_lt_of_inj_with_witness (mapAll m) (wit188 m) (nodup_badList m) (nodup_unusedList m)
    · intro l hl; exact (mapAll_props m hm l hl).1
    · intro l1 hl1 l2 hl2 heq
      have h1 := (mapAll_props m hm l1 hl1).2.2
      have h2 := (mapAll_props m hm l2 hl2).2.2
      rw [← h1, ← h2, heq]
    · exact wit188_mem m hm
    · intro l hl heq
      have hle := (mapAll_props m hm l hl).2.1
      rw [heq] at hle
      simp [wit188] at hle
  have hgap := main_gap_ineq m
  omega

/-! ### Section 5: Main Theorem (Conjecture 10.1 Part 2) -/

/-- **Conjecture 10.1 (Part 2)** of Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934):
under Convention (A), for every odd integer `n > 15`, `q_{ed}^{ou}(n) > q_{od}^{eu}(n)`. -/
theorem conjecture_10_1_part2 (n : Nat) (hn : 15 < n) (hodd : n % 2 = 1) :
    q_ed_ou_A n > q_od_eu_A n := by
  let m := n / 2
  have hn_eq : n = 2 * m + 1 := by omega
  rw [hn_eq]
  by_cases hm : m ≤ 187
  · exact conjecture_10_1_part2_small m (by omega) hm
  · exact conjecture_10_1_part2_ge188 m (by omega)

end ParityBias
