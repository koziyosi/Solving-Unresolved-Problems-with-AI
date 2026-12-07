import ParityBias.Partitions
import ParityBias.Conjecture10_3_2_Cert

namespace ParityBias

/-!
# Resolution of Conjecture 10.3 (Part 2) of Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934)

We prove that in Convention (BW), for `n = 23` and every integer `n ≥ 25`,
  `p_{ou}^{ed}(n) > 2 * p_{ed}^{ou}(n)`.

## Proof outline
1. **Exact staircase bijections (ID1 and ID2)**:
   - `p_{ou}^{ed,(BW)}(n) = ∑_{s ≥ 0} p_o^{(≥ s)}(n - s²)`
   - `p_{ed}^{ou,(BW)}(n) = p_o(n) + ∑_{s ≥ 1} q_o^{(≥ s)}(n - s²) + ∑_{s ≥ 0} q_o^{(≥ s)}(n - 2 - s²)`
   where `p_o^{(≥ s)}(m)` counts odd partitions of `m` of length `≥ s` and `q_o^{(≥ s)}(m)` counts
   odd partitions of `m` with all parts `≥ 3` and length `≥ s`.
2. **Three-line tree-expansion lemma**:
   For every `r ≥ 0` and `x ≥ 1`, `q_o^{(≥ r)}(x) ≤ q_o^{(≥ r)}(x - 2) + q_o^{(≥ r - 1)}(x - 3)`.
   Combined with `p_o^{(≥ s)}(m) = ∑_{j=0}^{m} q_o^{(≥ s - j)}(m - j)`, this cancels
   `2 q_o^{(≥ s)}(m) + 2 q_o^{(≥ s)}(m - 2)` inside `p_o^{(≥ s)}(m)` for EVERY `s ≥ 2, m ≥ 0`
   using only indices `j ∈ {0, 2, 3, 4, 5, 6, 7, 8, 9, 10}`, leaving at least `p_o(m - max 11 s)`.
3. **3-to-1 shift injection `theta` + pigeonhole small-length injection (`n ≥ 820`)**:
   The leftover debt from `s = 0, 1` is `R(n) = q_o(n) + 2 q_o(n-1) + 2 q_o(n-2) + 2 q_o(n-3)`.
   - Parts of length `k ≥ k₀` are absorbed 3-to-1 into `P_o(n - 15), P_o(n - 20), P_o(n - 27)`
     by subtracting `2` from every part and appending `2k + a - c` ones (separated by length mod 3,
     with an explicit witness of length `≤ 2` in `P_o(n - 27)` giving strict inequality `<`).
   - Parts of small length `1 ≤ k ≤ K` are absorbed 1-to-1 into `P_o(n - c)` for
     `c ∈ {36, 47, 60, 75, 92, 111, 132}` via a pigeonhole gap-subtraction injection.
4. **Verified DP for `n < 820`**:
   - For `88 ≤ n ≤ 819`: verified 1D DP for `p_o` proves `∑_{s=2}^{11} p_o(n - c_s) > R(n)`.
   - For `n ∈ {23, 25..87}`: verified length-indexed DP for `p_o^{(l)}` proves ID1 > 2 * ID2.
-/

/-! ### Section 1: Definitions and basic partition families -/

/-- Convention (BW) `P_{ou}^{ed}(n)`: even parts distinct, odd parts unrestricted,
    every even part strictly larger than every odd part. Single-parity partitions allowed. -/
def IsPOuEdBW (n : Nat) (l : List Nat) : Prop :=
  IsPartition n l ∧
  (l.filter (fun x => x % 2 == 0)).Pairwise (· > ·) ∧
  ∀ e ∈ l, e % 2 = 0 → ∀ o ∈ l, o % 2 = 1 → e > o

/-- Convention (BW) `P_{ed}^{ou}(n)`: even parts distinct, odd parts unrestricted,
    every odd part strictly larger than every even part. Single-parity partitions allowed. -/
def IsPEdOuBW (n : Nat) (l : List Nat) : Prop :=
  IsPartition n l ∧
  (l.filter (fun x => x % 2 == 0)).Pairwise (· > ·) ∧
  ∀ o ∈ l, o % 2 = 1 → ∀ e ∈ l, e % 2 = 0 → o > e

def isPOuEdBWB (l : List Nat) : Bool :=
  let evens := l.filter (fun x => x % 2 == 0)
  let odds := l.filter (fun x => x % 2 == 1)
  evens.Pairwise (· > ·) && evens.all (fun e => odds.all (fun o => decide (e > o)))

def isPEdOuBWB (l : List Nat) : Bool :=
  let evens := l.filter (fun x => x % 2 == 0)
  let odds := l.filter (fun x => x % 2 == 1)
  evens.Pairwise (· > ·) && odds.all (fun o => evens.all (fun e => decide (o > e)))

def pOuEdBWList (n : Nat) : List (List Nat) := (partitions n).filter isPOuEdBWB
def pEdOuBWList (n : Nat) : List (List Nat) := (partitions n).filter isPEdOuBWB

def p_ou_ed_BW (n : Nat) : Nat := (pOuEdBWList n).length
def p_ed_ou_BW (n : Nat) : Nat := (pEdOuBWList n).length

theorem isPOuEdBWB_iff {n : Nat} {l : List Nat} (hp : IsPartition n l) :
    isPOuEdBWB l = true ↔ IsPOuEdBW n l := by
  unfold isPOuEdBWB IsPOuEdBW
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hp, h1, ?_⟩
    intro e he hev o ho hod
    exact h2 e ⟨he, hev⟩ o ⟨ho, hod⟩
  · rintro ⟨_, h1, h2⟩
    refine ⟨h1, ?_⟩
    intro e ⟨he, hev⟩ o ⟨ho, hod⟩
    exact h2 e he hev o ho hod

theorem isPEdOuBWB_iff {n : Nat} {l : List Nat} (hp : IsPartition n l) :
    isPEdOuBWB l = true ↔ IsPEdOuBW n l := by
  unfold isPEdOuBWB IsPEdOuBW
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hp, h1, ?_⟩
    intro o ho hod e he hev
    exact h2 o ⟨ho, hod⟩ e ⟨he, hev⟩
  · rintro ⟨_, h1, h2⟩
    refine ⟨h1, ?_⟩
    intro o ⟨ho, hod⟩ e ⟨he, hev⟩
    exact h2 o ho hod e he hev

theorem mem_pOuEdBWList_iff (n : Nat) (l : List Nat) :
    l ∈ pOuEdBWList n ↔ IsPOuEdBW n l := by
  unfold pOuEdBWList
  rw [List.mem_filter, mem_partitions_iff]
  constructor
  · rintro ⟨hp, hb⟩; exact (isPOuEdBWB_iff hp).mp hb
  · intro h; exact ⟨h.1, (isPOuEdBWB_iff h.1).mpr h⟩

theorem mem_pEdOuBWList_iff (n : Nat) (l : List Nat) :
    l ∈ pEdOuBWList n ↔ IsPEdOuBW n l := by
  unfold pEdOuBWList
  rw [List.mem_filter, mem_partitions_iff]
  constructor
  · rintro ⟨hp, hb⟩; exact (isPEdOuBWB_iff hp).mp hb
  · intro h; exact ⟨h.1, (isPEdOuBWB_iff h.1).mpr h⟩

theorem nodup_pOuEdBWList (n : Nat) : (pOuEdBWList n).Nodup :=
  (nodup_partitions n).filter _

theorem nodup_pEdOuBWList (n : Nat) : (pEdOuBWList n).Nodup :=
  (nodup_partitions n).filter _

/-! #### Odd partitions `P_o(n)` and non-unitary odd partitions `Q_o(n)` -/

def IsOddPart (n : Nat) (l : List Nat) : Prop :=
  IsPartition n l ∧ ∀ x ∈ l, x % 2 = 1

def IsOddPart3 (n : Nat) (l : List Nat) : Prop :=
  IsOddPart n l ∧ ∀ x ∈ l, 3 ≤ x

def oddPartList (n : Nat) : List (List Nat) :=
  (partitions n).filter (fun l => l.all (fun x => x % 2 == 1))

def oddPartGeList (s n : Nat) : List (List Nat) :=
  (oddPartList n).filter (fun l => decide (s ≤ l.length))

def oddPartExactList (k n : Nat) : List (List Nat) :=
  (oddPartList n).filter (fun l => decide (l.length = k))

def oddPart3List (n : Nat) : List (List Nat) :=
  (oddPartList n).filter (fun l => l.all (fun x => decide (3 ≤ x)))

def oddPart3GeList (s n : Nat) : List (List Nat) :=
  (oddPart3List n).filter (fun l => decide (s ≤ l.length))

def oddPart3ExactList (k n : Nat) : List (List Nat) :=
  (oddPart3List n).filter (fun l => decide (l.length = k))

def oddPart3LeKList (K n : Nat) : List (List Nat) :=
  (oddPart3List n).filter (fun l => decide (l.length ≤ K))

def po (n : Nat) : Nat := (oddPartList n).length
def poGe (s n : Nat) : Nat := (oddPartGeList s n).length
def poExact (k n : Nat) : Nat := (oddPartExactList k n).length
def qo (n : Nat) : Nat := (oddPart3List n).length
def qoGe (s n : Nat) : Nat := (oddPart3GeList s n).length
def qoExact (k n : Nat) : Nat := (oddPart3ExactList k n).length
def qoLeK (K n : Nat) : Nat := (oddPart3LeKList K n).length

theorem mem_oddPartList_iff (n : Nat) (l : List Nat) :
    l ∈ oddPartList n ↔ IsOddPart n l := by
  unfold oddPartList IsOddPart
  rw [List.mem_filter, mem_partitions_iff]
  simp [List.all_eq_true]

theorem mem_oddPartGeList_iff (s n : Nat) (l : List Nat) :
    l ∈ oddPartGeList s n ↔ IsOddPart n l ∧ s ≤ l.length := by
  unfold oddPartGeList
  rw [List.mem_filter, mem_oddPartList_iff, decide_eq_true_eq]

theorem mem_oddPartExactList_iff (k n : Nat) (l : List Nat) :
    l ∈ oddPartExactList k n ↔ IsOddPart n l ∧ l.length = k := by
  unfold oddPartExactList
  rw [List.mem_filter, mem_oddPartList_iff, decide_eq_true_eq]

theorem mem_oddPart3List_iff (n : Nat) (l : List Nat) :
    l ∈ oddPart3List n ↔ IsOddPart3 n l := by
  unfold oddPart3List IsOddPart3
  rw [List.mem_filter, mem_oddPartList_iff]
  simp [List.all_eq_true]

theorem mem_oddPart3GeList_iff (s n : Nat) (l : List Nat) :
    l ∈ oddPart3GeList s n ↔ IsOddPart3 n l ∧ s ≤ l.length := by
  unfold oddPart3GeList
  rw [List.mem_filter, mem_oddPart3List_iff, decide_eq_true_eq]

theorem mem_oddPart3ExactList_iff (k n : Nat) (l : List Nat) :
    l ∈ oddPart3ExactList k n ↔ IsOddPart3 n l ∧ l.length = k := by
  unfold oddPart3ExactList
  rw [List.mem_filter, mem_oddPart3List_iff, decide_eq_true_eq]

theorem mem_oddPart3LeKList_iff (K n : Nat) (l : List Nat) :
    l ∈ oddPart3LeKList K n ↔ IsOddPart3 n l ∧ l.length ≤ K := by
  unfold oddPart3LeKList
  rw [List.mem_filter, mem_oddPart3List_iff, decide_eq_true_eq]

theorem nodup_oddPartList (n : Nat) : (oddPartList n).Nodup := (nodup_partitions n).filter _
theorem nodup_oddPartGeList (s n : Nat) : (oddPartGeList s n).Nodup := (nodup_oddPartList n).filter _
theorem nodup_oddPartExactList (k n : Nat) : (oddPartExactList k n).Nodup := (nodup_oddPartList n).filter _
theorem nodup_oddPart3List (n : Nat) : (oddPart3List n).Nodup := (nodup_oddPartList n).filter _
theorem nodup_oddPart3GeList (s n : Nat) : (oddPart3GeList s n).Nodup := (nodup_oddPart3List n).filter _
theorem nodup_oddPart3ExactList (k n : Nat) : (oddPart3ExactList k n).Nodup := (nodup_oddPart3List n).filter _
theorem nodup_oddPart3LeKList (K n : Nat) : (oddPart3LeKList K n).Nodup := (nodup_oddPart3List n).filter _

theorem poGe_zero (n : Nat) : poGe 0 n = po n := by
  unfold poGe po oddPartGeList
  have : (oddPartList n).filter (fun l => decide (0 ≤ l.length)) = oddPartList n := by
    apply List.filter_eq_self.mpr; intro l _; simp
  rw [this]

theorem qoGe_zero (n : Nat) : qoGe 0 n = qo n := by
  unfold qoGe qo oddPart3GeList
  have : (oddPart3List n).filter (fun l => decide (0 ≤ l.length)) = oddPart3List n := by
    apply List.filter_eq_self.mpr; intro l _; simp
  rw [this]

theorem poGe_one (n : Nat) (hn : 1 ≤ n) : poGe 1 n = po n := by
  unfold poGe po oddPartGeList
  have : (oddPartList n).filter (fun l => decide (1 ≤ l.length)) = oddPartList n := by
    apply List.filter_eq_self.mpr
    intro l hl
    rw [mem_oddPartList_iff] at hl
    cases l with
    | nil => have := hl.1.2.2; simp at this; omega
    | cons _ _ => simp
  rw [this]

theorem qoGe_one (n : Nat) (hn : 1 ≤ n) : qoGe 1 n = qo n := by
  unfold qoGe qo oddPart3GeList
  have : (oddPart3List n).filter (fun l => decide (1 ≤ l.length)) = oddPart3List n := by
    apply List.filter_eq_self.mpr
    intro l hl
    rw [mem_oddPart3List_iff] at hl
    cases l with
    | nil => have := hl.1.1.2.2; simp at this; omega
    | cons _ _ => simp
  rw [this]

theorem qoGe_mono {r1 r2 n : Nat} (h : r1 ≤ r2) : qoGe r2 n ≤ qoGe r1 n := by
  apply length_le_of_inj_on_nodup id (nodup_oddPart3GeList r2 n) (nodup_oddPart3GeList r1 n)
  · intro l hl
    rw [mem_oddPart3GeList_iff] at hl ⊢
    exact ⟨hl.1, Nat.le_trans h hl.2⟩
  · intro _ _ _ _ heq; exact heq

theorem sum_ge_mul_length {c : Nat} {l : List Nat} (h : ∀ x ∈ l, c ≤ x) :
    c * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : c ≤ a := h a (by simp)
    have htl : c * tl.length ≤ tl.sum := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons, Nat.mul_add]
    omega

theorem qoGe_zero_of_lt {s n : Nat} (h : n < 3 * s) : qoGe s n = 0 := by
  unfold qoGe
  cases hlist : oddPart3GeList s n with
  | nil => rfl
  | cons l _ =>
    have hl : l ∈ oddPart3GeList s n := by rw [hlist]; simp
    rw [mem_oddPart3GeList_iff] at hl
    have hsum := sum_ge_mul_length hl.1.2
    rw [hl.1.1.1.2.2] at hsum
    have : 3 * s ≤ 3 * l.length := Nat.mul_le_mul_left 3 hl.2
    omega

theorem length_eq_of_bij_on_nodup {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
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

theorem nodup_flatMap_disjoint {α β : Type} {xs : List α} {f : α → List β}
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
      subst hyz
      rw [List.mem_flatMap] at hz2
      rcases hz2 with ⟨b, hb, hyb⟩
      have hab : a ≠ b := fun h => hnd.1 (h ▸ hb)
      exact hdisj a (by simp) b (List.mem_cons_of_mem _ hb) hab y hy1 hyb

theorem length_flatMap_eq_sum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun a => (f a).length)).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, ih]

theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> simp [hp] <;> omega

theorem dropLast_append_getLast {α : Type} :
    ∀ (l : List α) (h : l ≠ []), l.dropLast ++ [l.getLast h] = l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: tl, _ => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b tl),
      List.getLast_cons (List.cons_ne_nil b tl), List.cons_append]
    exact congrArg (a :: ·) (dropLast_append_getLast (b :: tl) (List.cons_ne_nil b tl))

theorem getLast?_eq_some_getLast {α : Type} :
    ∀ (l : List α) (h : l ≠ []), l.getLast? = some (l.getLast h)
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: b :: tl, _ => by
    simp only [List.getLast?_cons_cons, List.getLast_cons (List.cons_ne_nil b tl)]
    exact getLast?_eq_some_getLast (b :: tl) (List.cons_ne_nil b tl)

theorem qo_add_po_pred (n : Nat) (hn : 1 ≤ n) : qo n + po (n - 1) = po n := by
  unfold qo po
  have hsplit := length_filter_add_not (oddPartList n) (fun l => l.all (fun x => decide (3 ≤ x)))
  have h1 : (oddPartList n).filter (fun l => l.all (fun x => decide (3 ≤ x))) = oddPart3List n := rfl
  rw [h1] at hsplit
  have h2 : ((oddPartList n).filter (fun l => !(l.all (fun x => decide (3 ≤ x))))).length =
      (oddPartList (n - 1)).length := by
    apply length_eq_of_bij_on_nodup
      (fun l => l.dropLast) (fun l => l ++ [1])
      ((nodup_oddPartList n).filter _) (nodup_oddPartList (n - 1))
    · intro l hl
      rw [List.mem_filter, mem_oddPartList_iff] at hl
      rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hnot⟩
      have hne : l ≠ [] := by
        intro heq; subst heq; simp at hnot
      have hlast1 : l.getLast hne = 1 := by
        have hmem1 : 1 ∈ l := by
          simp only [Bool.not_eq_true', List.all_eq_false, decide_eq_true_eq] at hnot
          rcases hnot with ⟨x, hx, hxlt⟩
          have hxodd := hodd x hx
          have hxpos := hpos x hx
          have : x = 1 := by omega
          exact this ▸ hx
        have hle : l.getLast hne ≤ 1 := by
          have hrev := dropLast_append_getLast l hne
          rw [← hrev] at hpw hmem1
          rw [List.mem_append, List.mem_singleton] at hmem1
          rcases hmem1 with h1 | h1
          · exact (List.pairwise_append.mp hpw).2.2 _ h1 _ (by simp)
          · omega
        have hge : 1 ≤ l.getLast hne := hpos _ (List.getLast_mem hne)
        omega
      have hdl := dropLast_append_getLast l hne
      rw [hlast1] at hdl
      rw [mem_oddPartList_iff]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [← hdl] at hpw; exact (List.pairwise_append.mp hpw).1
      · intro x hx; exact hpos x (by rw [← hdl]; exact List.mem_append_left _ hx)
      · have hsum' := congrArg List.sum hdl
        simp only [List.sum_append, List.sum_cons, List.sum_nil, hsum] at hsum'
        omega
      · intro x hx; exact hodd x (by rw [← hdl]; exact List.mem_append_left _ hx)
    · intro l hl
      rw [mem_oddPartList_iff] at hl
      rcases hl with ⟨⟨hpw, hpos, hsum⟩, hodd⟩
      rw [List.mem_filter, mem_oddPartList_iff]
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hpw, by simp, fun x hx y hy => by simp at hy; subst hy; exact hpos x hx⟩
      · intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hpos x hx; omega
      · simp [hsum]; omega
      · intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hodd x hx; rfl
      · simp only [Bool.not_eq_true', List.all_eq_false, decide_eq_true_eq]
        exact ⟨1, by simp, by omega⟩
    · intro l hl
      rw [List.mem_filter, mem_oddPartList_iff] at hl
      rcases hl with ⟨⟨⟨hpw, hpos, _⟩, hodd⟩, hnot⟩
      have hne : l ≠ [] := by intro heq; subst heq; simp at hnot
      have hlast1 : l.getLast hne = 1 := by
        simp only [Bool.not_eq_true', List.all_eq_false, decide_eq_true_eq] at hnot
        rcases hnot with ⟨x, hx, hxlt⟩
        have : x = 1 := by have := hodd x hx; have := hpos x hx; omega
        subst this
        have hdl := dropLast_append_getLast l hne
        rw [← hdl] at hpw hx
        rw [List.mem_append, List.mem_singleton] at hx
        have hle : l.getLast hne ≤ 1 := by
          rcases hx with h1 | h1
          · exact (List.pairwise_append.mp hpw).2.2 _ h1 _ (by simp)
          · omega
        have hge := hpos _ (List.getLast_mem hne)
        omega
      have hdl := dropLast_append_getLast l hne
      rw [hlast1] at hdl
      exact hdl
    · intro l _; simp [List.dropLast_append_of_ne_nil]
  omega

theorem qoGe_add_qoLeK (k0 n : Nat) (hk : 1 ≤ k0) : qoGe k0 n + qoLeK (k0 - 1) n = qo n := by
  unfold qoGe qoLeK qo oddPart3GeList oddPart3LeKList
  have hsplit := length_filter_add_not (oddPart3List n) (fun l => decide (k0 ≤ l.length))
  have heq : (oddPart3List n).filter (fun l => !decide (k0 ≤ l.length)) =
      (oddPart3List n).filter (fun l => decide (l.length ≤ k0 - 1)) := by
    apply List.filter_congr
    intro l _
    cases h : decide (k0 ≤ l.length) <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h <;> simp <;> omega
  rw [heq] at hsplit
  exact hsplit

/-! ### Section 2: Exact Staircase Bijections (ID1 and ID2) -/

def subOddStair2 : List Nat → List Nat
  | [] => []
  | x :: tl => (x - (2 * tl.length + 1)) :: subOddStair2 tl

def addOddStair2 : List Nat → List Nat
  | [] => []
  | x :: tl => (x + (2 * tl.length + 1)) :: addOddStair2 tl

theorem subOddStair2_length (l : List Nat) : (subOddStair2 l).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp [subOddStair2, ih]

theorem addOddStair2_length (l : List Nat) : (addOddStair2 l).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp [addOddStair2, ih]

theorem even_gt_ge_add_two {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) (h : a > b) :
    a ≥ b + 2 := by omega

theorem head_ge_of_strict_even {a : Nat} {tl : List Nat}
    (hpw : (a :: tl).Pairwise (· > ·)) (hev : ∀ x ∈ a :: tl, x % 2 = 0)
    (hmin : ∀ x ∈ a :: tl, c ≤ x) :
    c + 2 * tl.length ≤ a := by
  induction tl generalizing a with
  | nil => have := hmin a (by simp); omega
  | cons b tl' ih =>
    have hpw' := List.pairwise_cons.mp hpw
    have hab : a > b := hpw'.1 b (by simp)
    have hae : a % 2 = 0 := hev a (by simp)
    have hbe : b % 2 = 0 := hev b (by simp)
    have hrec : c + 2 * tl'.length ≤ b :=
      ih hpw'.2 (fun x hx => hev x (List.mem_cons_of_mem _ hx))
        (fun x hx => hmin x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons]
    omega

theorem subOddStair_props {c : Nat} (hc : c % 2 = 0) (hc2 : 2 ≤ c) {l : List Nat}
    (hpw : l.Pairwise (· > ·)) (hev : ∀ x ∈ l, x % 2 = 0) (hmin : ∀ x ∈ l, c ≤ x) :
    (subOddStair2 l).Pairwise (· ≥ ·) ∧
    (∀ y ∈ subOddStair2 l, y % 2 = 1) ∧
    (∀ y ∈ subOddStair2 l, c - 1 ≤ y) ∧
    (subOddStair2 l).sum + l.length * l.length = l.sum ∧
    addOddStair2 (subOddStair2 l) = l := by
  induction l with
  | nil => simp [subOddStair2, addOddStair2]
  | cons a tl ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    have ha_ge : c + 2 * tl.length ≤ a := head_ge_of_strict_even hpw hev hmin
    have hrec := ih hpw_c.2
      (fun x hx => hev x (List.mem_cons_of_mem _ hx))
      (fun x hx => hmin x (List.mem_cons_of_mem _ hx))
    rcases hrec with ⟨hpw_tl, hodd_tl, hmin_tl, hsum_tl, hinv_tl⟩
    have hae : a % 2 = 0 := hev a (by simp)
    have hhead_ge_all : ∀ y ∈ subOddStair2 tl, a - (2 * tl.length + 1) ≥ y := by
      cases tl with
      | nil => simp [subOddStair2]
      | cons b tl' =>
        intro y hy
        have hab : a > b := hpw_c.1 b (by simp)
        have hbe : b % 2 = 0 := hev b (by simp)
        have hfirst : b - (2 * tl'.length + 1) ≥ y := by
          simp only [subOddStair2, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact Nat.le_refl _
          · simp only [subOddStair2] at hpw_tl
            exact (List.pairwise_cons.mp hpw_tl).1 y hy'
        simp only [List.length_cons]
        omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [subOddStair2, List.pairwise_cons]
      exact ⟨hhead_ge_all, hpw_tl⟩
    · intro y hy
      simp only [subOddStair2, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · omega
      · exact hodd_tl y hy'
    · intro y hy
      simp only [subOddStair2, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · omega
      · exact hmin_tl y hy'
    · simp only [subOddStair2, List.sum_cons, List.length_cons]
      have hsq : (tl.length + 1) * (tl.length + 1) = tl.length * tl.length + 2 * tl.length + 1 := by
        rw [Nat.mul_add, Nat.add_mul]; omega
      omega
    · simp only [subOddStair2, addOddStair2, subOddStair2_length, hinv_tl]
      congr 1; omega

theorem subOddStair2_mem_lt {a : Nat} {tl : List Nat}
    (hpw : (a :: tl).Pairwise (· > ·)) (hev : ∀ x ∈ a :: tl, x % 2 = 0)
    (hmin : ∀ x ∈ a :: tl, 2 ≤ x) :
    ∀ y ∈ subOddStair2 (a :: tl), y < a := by
  have hprops := subOddStair_props (c := 2) (by decide) (by omega) hpw hev hmin
  intro y hy
  simp only [subOddStair2, List.mem_cons] at hy
  have ha_ge : 2 + 2 * tl.length ≤ a := head_ge_of_strict_even hpw hev hmin
  rcases hy with rfl | hy'
  · omega
  · have hle : a - (2 * tl.length + 1) ≥ y :=
      (List.pairwise_cons.mp hprops.1).1 y hy'
    omega

theorem addOddStair_props {c : Nat} {l : List Nat}
    (hpw : l.Pairwise (· ≥ ·)) (hodd : ∀ x ∈ l, x % 2 = 1) (hmin : ∀ x ∈ l, c ≤ x) :
    (addOddStair2 l).Pairwise (· > ·) ∧
    (∀ y ∈ addOddStair2 l, y % 2 = 0) ∧
    (∀ y ∈ addOddStair2 l, c + 1 ≤ y) ∧
    (addOddStair2 l).sum = l.sum + l.length * l.length ∧
    subOddStair2 (addOddStair2 l) = l := by
  induction l with
  | nil => simp [addOddStair2, subOddStair2]
  | cons a tl ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    have hrec := ih hpw_c.2
      (fun x hx => hodd x (List.mem_cons_of_mem _ hx))
      (fun x hx => hmin x (List.mem_cons_of_mem _ hx))
    rcases hrec with ⟨hpw_tl, hev_tl, hmin_tl, hsum_tl, hinv_tl⟩
    have hao : a % 2 = 1 := hodd a (by simp)
    have hhead_gt_all : ∀ y ∈ addOddStair2 tl, a + (2 * tl.length + 1) > y := by
      cases tl with
      | nil => simp [addOddStair2]
      | cons b tl' =>
        intro y hy
        have hab : a ≥ b := hpw_c.1 b (by simp)
        have hfirst : b + (2 * tl'.length + 1) ≥ y := by
          simp only [addOddStair2, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact Nat.le_refl _
          · simp only [addOddStair2] at hpw_tl
            exact Nat.le_of_lt ((List.pairwise_cons.mp hpw_tl).1 y hy')
        simp only [List.length_cons]
        omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [addOddStair2, List.pairwise_cons]
      exact ⟨hhead_gt_all, hpw_tl⟩
    · intro y hy
      simp only [addOddStair2, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · omega
      · exact hev_tl y hy'
    · intro y hy
      simp only [addOddStair2, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · have := hmin a (by simp); omega
      · exact hmin_tl y hy'
    · simp only [addOddStair2, List.sum_cons, List.length_cons]
      have hsq : (tl.length + 1) * (tl.length + 1) = tl.length * tl.length + 2 * tl.length + 1 := by
        rw [Nat.mul_add, Nat.add_mul]; omega
      omega
    · simp only [addOddStair2, subOddStair2, addOddStair2_length, hinv_tl]
      congr 1; omega

theorem addOddStair2_mem_gt {l : List Nat} {x : Nat}
    (hge : ∀ y ∈ l, y ≥ x) : ∀ z ∈ addOddStair2 l, z > x := by
  induction l with
  | nil => simp [addOddStair2]
  | cons a tl ih =>
    intro z hz
    simp only [addOddStair2, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · have := hge a (by simp); omega
    · exact ih (fun y hy => hge y (List.mem_cons_of_mem _ hy)) z hz'

theorem subOddStair_ge_of_gt {l : List Nat} {x : Nat}
    (hpw : l.Pairwise (· > ·)) (hev : ∀ y ∈ l, y % 2 = 0)
    (hx : x % 2 = 1) (hgt : ∀ y ∈ l, y > x) :
    ∀ z ∈ subOddStair2 l, z ≥ x := by
  induction l with
  | nil => simp [subOddStair2]
  | cons a tl ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    have ha_ge : (x + 1) + 2 * tl.length ≤ a := by
      apply head_ge_of_strict_even hpw hev
      intro y hy
      have := hgt y hy; have := hev y hy; omega
    intro z hz
    simp only [subOddStair2, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · omega
    · exact ih hpw_c.2 (fun y hy => hev y (List.mem_cons_of_mem _ hy))
        (fun y hy => hgt y (List.mem_cons_of_mem _ hy)) z hz'

/-! #### Splitting a separated partition into even prefix / odd suffix (and vice versa) -/

theorem split_evens_odds_aux {l : List Nat}
    (hpw : l.Pairwise (· ≥ ·))
    (hsep : ∀ e ∈ l, e % 2 = 0 → ∀ o ∈ l, o % 2 = 1 → e > o) :
    l = l.filter (fun x => x % 2 == 0) ++ l.filter (fun x => x % 2 == 1) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    by_cases ha : a % 2 = 0
    · have ha0 : (a % 2 == 0) = true := by simp [ha]
      have ha1 : (a % 2 == 1) = false := by simp [ha]
      simp only [List.filter_cons, ha0, ha1, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      congr 1
      apply ih hpw_c.2
      intro e he hev o ho hod
      exact hsep e (List.mem_cons_of_mem _ he) hev o (List.mem_cons_of_mem _ ho) hod
    · have ha_odd : a % 2 = 1 := by omega
      have ha0 : (a % 2 == 0) = false := by simp [ha_odd]
      have ha1 : (a % 2 == 1) = true := by simp [ha_odd]
      have htl_no_even : tl.filter (fun x => x % 2 == 0) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp only [beq_iff_eq]
        intro hxe
        have hax : a ≥ x := hpw_c.1 x hx
        have hxa : x > a := hsep x (List.mem_cons_of_mem _ hx) hxe a (by simp) ha_odd
        omega
      have htl_all_odd : tl.filter (fun x => x % 2 == 1) = tl := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [beq_iff_eq]
        by_cases hxe : x % 2 = 0
        · have hax : a ≥ x := hpw_c.1 x hx
          have hxa : x > a := hsep x (List.mem_cons_of_mem _ hx) hxe a (by simp) ha_odd
          omega
        · omega
      simp [ha0, ha1, htl_no_even, htl_all_odd]

theorem split_evens_odds_of_pOuEd {n : Nat} {l : List Nat} (hl : IsPOuEdBW n l) :
    l = l.filter (fun x => x % 2 == 0) ++ l.filter (fun x => x % 2 == 1) :=
  split_evens_odds_aux hl.1.1 hl.2.2

theorem split_odds_evens_aux {l : List Nat}
    (hpw : l.Pairwise (· ≥ ·))
    (hsep : ∀ o ∈ l, o % 2 = 1 → ∀ e ∈ l, e % 2 = 0 → o > e) :
    l = l.filter (fun x => x % 2 == 1) ++ l.filter (fun x => x % 2 == 0) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    by_cases ha : a % 2 = 1
    · have ha1 : (a % 2 == 1) = true := by simp [ha]
      have ha0 : (a % 2 == 0) = false := by simp [ha]
      simp only [List.filter_cons, ha1, ha0, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      congr 1
      apply ih hpw_c.2
      intro o ho hod e he hev
      exact hsep o (List.mem_cons_of_mem _ ho) hod e (List.mem_cons_of_mem _ he) hev
    · have ha_ev : a % 2 = 0 := by omega
      have ha1 : (a % 2 == 1) = false := by simp [ha_ev]
      have ha0 : (a % 2 == 0) = true := by simp [ha_ev]
      have htl_no_odd : tl.filter (fun x => x % 2 == 1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp only [beq_iff_eq]
        intro hxo
        have hax : a ≥ x := hpw_c.1 x hx
        have hxa : x > a := hsep x (List.mem_cons_of_mem _ hx) hxo a (by simp) ha_ev
        omega
      have htl_all_ev : tl.filter (fun x => x % 2 == 0) = tl := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [beq_iff_eq]
        by_cases hxo : x % 2 = 1
        · have hax : a ≥ x := hpw_c.1 x hx
          have hxa : x > a := hsep x (List.mem_cons_of_mem _ hx) hxo a (by simp) ha_ev
          omega
        · omega
      simp [ha1, ha0, htl_no_odd, htl_all_ev]

theorem split_odds_evens_of_pEdOu {n : Nat} {l : List Nat} (hl : IsPEdOuBW n l) :
    l = l.filter (fun x => x % 2 == 1) ++ l.filter (fun x => x % 2 == 0) :=
  split_odds_evens_aux hl.1.1 hl.2.2

/-! #### ID1: Exact bijection `p_ou_ed_BW n = ∑_{s=0}^{n} (if s*s ≤ n then poGe s (n - s*s) else 0)` -/

def id1Fwd (l : List Nat) : Nat × List Nat :=
  let evens := l.filter (fun x => x % 2 == 0)
  let odds := l.filter (fun x => x % 2 == 1)
  (evens.length, subOddStair2 evens ++ odds)

def id1Bwd (p : Nat × List Nat) : List Nat :=
  addOddStair2 (p.2.take p.1) ++ p.2.drop p.1

def id1Target (n : Nat) : List (Nat × List Nat) :=
  (List.range (n + 1)).flatMap (fun s =>
    if s * s ≤ n then (oddPartGeList s (n - s * s)).map (fun u => (s, u)) else [])

theorem id1_exact (n : Nat) :
    p_ou_ed_BW n =
      ((List.range (n + 1)).map (fun s => if s * s ≤ n then poGe s (n - s * s) else 0)).sum := by
  have ht_len : (id1Target n).length =
      ((List.range (n + 1)).map (fun s => if s * s ≤ n then poGe s (n - s * s) else 0)).sum := by
    unfold id1Target
    rw [length_flatMap_eq_sum]
    congr 1; apply List.map_congr_left; intro s _
    split <;> simp [poGe]
  rw [← ht_len]
  unfold p_ou_ed_BW
  have ht_nd : (id1Target n).Nodup := by
    unfold id1Target
    apply nodup_flatMap_disjoint List.nodup_range
    · intro s _
      split
      · rw [List.Nodup, List.pairwise_map]
        exact (nodup_oddPartGeList s (n - s * s)).imp (fun hne heq => hne (Prod.mk.inj heq).2)
      · simp
    · intro s1 _ s2 _ hne y hy1 hy2
      split at hy1
      · split at hy2
        · rw [List.mem_map] at hy1 hy2
          rcases hy1 with ⟨u1, _, rfl⟩
          rcases hy2 with ⟨u2, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
        · simp at hy2
      · simp at hy1
  apply length_eq_of_bij_on_nodup id1Fwd id1Bwd (nodup_pOuEdBWList n) ht_nd
  · intro l hl
    rw [mem_pOuEdBWList_iff] at hl
    have hsplit := split_evens_odds_of_pOuEd hl
    rcases hl with ⟨⟨hpw, hpos, hsum⟩, hev_pw, hsep⟩
    let ev := l.filter (fun x => x % 2 == 0)
    let od := l.filter (fun x => x % 2 == 1)
    have hev_all : ∀ x ∈ ev, x % 2 = 0 := fun x hx => by
      have := (List.mem_filter.mp hx).2; simpa using this
    have hod_all : ∀ x ∈ od, x % 2 = 1 := fun x hx => by
      have := (List.mem_filter.mp hx).2; simpa using this
    have hev_ge2 : ∀ x ∈ ev, 2 ≤ x := fun x hx => by
      have h1 := hpos x (List.mem_filter.mp hx).1
      have h2 := hev_all x hx; omega
    have hprops := subOddStair_props (c := 2) (by decide) (by omega) hev_pw hev_all hev_ge2
    have hsum_ev : (subOddStair2 ev).sum + ev.length * ev.length = ev.sum := hprops.2.2.2.1
    have hsum_split : ev.sum + od.sum = n := by
      have := congrArg List.sum hsplit
      rw [List.sum_append, hsum] at this; exact this.symm
    have hsq_le : ev.length * ev.length ≤ n := by omega
    have hlen_le : ev.length ≤ n := by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le ev.length) with h0 | hpos_len
      · omega
      · have : ev.length * 1 ≤ ev.length * ev.length := Nat.mul_le_mul_left _ hpos_len
        omega
    unfold id1Target id1Fwd
    rw [List.mem_flatMap]
    refine ⟨ev.length, List.mem_range.mpr (by omega), ?_⟩
    simp only [hsq_le, ↓reduceIte, List.mem_map]
    refine ⟨subOddStair2 ev ++ od, ?_, rfl⟩
    rw [mem_oddPartGeList_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hprops.1, ?_, ?_⟩
      · rw [hsplit] at hpw; exact (List.pairwise_append.mp hpw).2.1
      · intro x hx y hy
        exact subOddStair_ge_of_gt hev_pw hev_all (hod_all y hy)
          (fun e he => hsep e (List.mem_filter.mp he).1 (hev_all e he) y (List.mem_filter.mp hy).1 (hod_all y hy)) x hx
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · have := hprops.2.2.1 x hx; omega
      · exact hpos x (List.mem_filter.mp hx).1
    · rw [List.sum_append]; omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hprops.2.1 x hx
      · exact hod_all x hx
    · simp [subOddStair2_length]
  · intro p hp
    unfold id1Target at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨s, hs_rng, hp⟩
    split at hp
    · next hsq =>
      rw [List.mem_map] at hp
      rcases hp with ⟨u, hu, rfl⟩
      rw [mem_oddPartGeList_iff] at hu
      rcases hu with ⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hs_le⟩
      let u1 := u.take s
      let u2 := u.drop s
      have hu_eq : u1 ++ u2 = u := List.take_append_drop s u
      have hu1_len : u1.length = s := by simp [u1, Nat.min_eq_left hs_le]
      have hpw_app : u1.Pairwise (· ≥ ·) ∧ u2.Pairwise (· ≥ ·) ∧ ∀ x ∈ u1, ∀ y ∈ u2, x ≥ y :=
        List.pairwise_append.mp (hu_eq ▸ hpw)
      have hprops := addOddStair_props (c := 1) hpw_app.1
        (fun x hx => hodd x (hu_eq ▸ List.mem_append_left _ hx))
        (fun x hx => hpos x (hu_eq ▸ List.mem_append_left _ hx))
      rw [mem_pOuEdBWList_iff]
      unfold id1Bwd; dsimp only
      have hsum_u : u1.sum + u2.sum = n - s * s := by
        have := congrArg List.sum hu_eq
        rw [List.sum_append, hsum] at this; exact this
      have hgt : ∀ e ∈ addOddStair2 u1, ∀ o ∈ u2, e > o := fun e he o ho =>
        addOddStair2_mem_gt (fun y hy => hpw_app.2.2 y hy o ho) e he
      have hfilt_ev : (addOddStair2 u1 ++ u2).filter (fun x => x % 2 == 0) = addOddStair2 u1 := by
        rw [List.filter_append]
        have h1 : (addOddStair2 u1).filter (fun x => x % 2 == 0) = addOddStair2 u1 :=
          List.filter_eq_self.mpr (fun x hx => by simp [hprops.2.1 x hx])
        have h2 : u2.filter (fun x => x % 2 == 0) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by
            have := hodd x (hu_eq ▸ List.mem_append_right _ hx); simp [this])
        rw [h1, h2, List.append_nil]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hprops.1.imp (fun h => Nat.le_of_lt h), hpw_app.2.1,
          fun e he o ho => Nat.le_of_lt (hgt e he o ho)⟩
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · have := hprops.2.2.1 x hx; omega
        · exact hpos x (hu_eq ▸ List.mem_append_right _ hx)
      · rw [List.sum_append, hprops.2.2.2.1, hu1_len]; dsimp only [u2] at hsum_u; omega
      · rw [hfilt_ev]; exact hprops.1
      · intro e he hev o ho hod
        rw [List.mem_append] at he ho
        rcases he with he | he
        · rcases ho with ho | ho
          · have := hprops.2.1 o ho; omega
          · exact hgt e he o ho
        · have := hodd e (hu_eq ▸ List.mem_append_right _ he); omega
    · simp at hp
  · intro l hl
    rw [mem_pOuEdBWList_iff] at hl
    have hsplit := split_evens_odds_of_pOuEd hl
    rcases hl with ⟨⟨_, hpos, _⟩, hev_pw, _⟩
    let ev := l.filter (fun x => x % 2 == 0)
    let od := l.filter (fun x => x % 2 == 1)
    have hev_all : ∀ x ∈ ev, x % 2 = 0 := fun x hx => by simpa using (List.mem_filter.mp hx).2
    have hev_ge2 : ∀ x ∈ ev, 2 ≤ x := fun x hx => by
      have := hpos x (List.mem_filter.mp hx).1; have := hev_all x hx; omega
    have hprops := subOddStair_props (c := 2) (by decide) (by omega) hev_pw hev_all hev_ge2
    unfold id1Bwd id1Fwd; dsimp only
    have htake : (subOddStair2 ev ++ od).take ev.length = subOddStair2 ev := by
      rw [List.take_left' (subOddStair2_length ev)]
    have hdrop : (subOddStair2 ev ++ od).drop ev.length = od := by
      rw [List.drop_left' (subOddStair2_length ev)]
    rw [htake, hdrop, hprops.2.2.2.2, ← hsplit]
  · intro p hp
    unfold id1Target at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨s, _, hp⟩
    split at hp
    · rw [List.mem_map] at hp
      rcases hp with ⟨u, hu, rfl⟩
      rw [mem_oddPartGeList_iff] at hu
      rcases hu with ⟨⟨⟨hpw, hpos, _⟩, hodd⟩, hs_le⟩
      let u1 := u.take s
      let u2 := u.drop s
      have hu_eq : u1 ++ u2 = u := List.take_append_drop s u
      have hu1_len : u1.length = s := by simp [u1, Nat.min_eq_left hs_le]
      have hpw_app := List.pairwise_append.mp (hu_eq ▸ hpw)
      have hprops := addOddStair_props (c := 1) hpw_app.1
        (fun x hx => hodd x (hu_eq ▸ List.mem_append_left _ hx))
        (fun x hx => hpos x (hu_eq ▸ List.mem_append_left _ hx))
      have hfilt_ev : (addOddStair2 u1 ++ u2).filter (fun x => x % 2 == 0) = addOddStair2 u1 := by
        rw [List.filter_append]
        have h1 : (addOddStair2 u1).filter (fun x => x % 2 == 0) = addOddStair2 u1 :=
          List.filter_eq_self.mpr (fun x hx => by simp [hprops.2.1 x hx])
        have h2 : u2.filter (fun x => x % 2 == 0) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by
            have := hodd x (hu_eq ▸ List.mem_append_right _ hx); simp [this])
        rw [h1, h2, List.append_nil]
      have hfilt_od : (addOddStair2 u1 ++ u2).filter (fun x => x % 2 == 1) = u2 := by
        rw [List.filter_append]
        have h1 : (addOddStair2 u1).filter (fun x => x % 2 == 1) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by have := hprops.2.1 x hx; simp [this])
        have h2 : u2.filter (fun x => x % 2 == 1) = u2 :=
          List.filter_eq_self.mpr (fun x hx => by
            have := hodd x (hu_eq ▸ List.mem_append_right _ hx); simp [this])
        rw [h1, h2, List.nil_append]
      unfold id1Fwd id1Bwd; dsimp only
      rw [hfilt_ev, hfilt_od, addOddStair2_length, hu1_len, hprops.2.2.2.2, hu_eq]
    · simp at hp

/-! #### ID2: Staircase injection upper bound for `p_ed_ou_BW` -/

def id2Fwd (l : List Nat) : Nat × Nat × List Nat :=
  let od := l.filter (fun x => x % 2 == 1)
  let ev := l.filter (fun x => x % 2 == 0)
  if h : ev = [] then
    (0, 0, od)
  else if ev.getLast h == 2 then
    let ev' := ev.dropLast
    (2, ev'.length, od ++ subOddStair2 ev')
  else
    (1, ev.length, od ++ subOddStair2 ev)

def id2Inv (p : Nat × Nat × List Nat) : List Nat :=
  match p with
  | (0, _, u) => u
  | (1, s, u) =>
    let k := u.length - s
    u.take k ++ addOddStair2 (u.drop k)
  | (_, s, u) =>
    let k := u.length - s
    u.take k ++ addOddStair2 (u.drop k) ++ [2]

def id2Target (n : Nat) : List (Nat × Nat × List Nat) :=
  (oddPartList n).map (fun u => (0, 0, u)) ++
  (List.range (n + 1)).flatMap (fun s =>
    if 1 ≤ s ∧ s * s ≤ n then (oddPart3GeList s (n - s * s)).map (fun u => (1, s, u)) else []) ++
  (List.range (n + 1)).flatMap (fun s =>
    if s * s + 2 ≤ n then (oddPart3GeList s (n - 2 - s * s)).map (fun u => (2, s, u)) else [])

theorem id2_upper (n : Nat) :
    p_ed_ou_BW n ≤
      po n +
      ((List.range (n + 1)).map (fun s => if 1 ≤ s ∧ s * s ≤ n then qoGe s (n - s * s) else 0)).sum +
      ((List.range (n + 1)).map (fun s => if s * s + 2 ≤ n then qoGe s (n - 2 - s * s) else 0)).sum := by
  have ht_len : (id2Target n).length =
      po n +
      ((List.range (n + 1)).map (fun s => if 1 ≤ s ∧ s * s ≤ n then qoGe s (n - s * s) else 0)).sum +
      ((List.range (n + 1)).map (fun s => if s * s + 2 ≤ n then qoGe s (n - 2 - s * s) else 0)).sum := by
    unfold id2Target po
    rw [List.length_append, List.length_append, List.length_map,
        length_flatMap_eq_sum, length_flatMap_eq_sum]
    congr 1
    · congr 1
      congr 1; apply List.map_congr_left; intro s _
      split <;> simp [qoGe]
    · congr 1; apply List.map_congr_left; intro s _
      split <;> simp [qoGe]
  rw [← ht_len]
  unfold p_ed_ou_BW
  have ht_nd : (id2Target n).Nodup := by
    unfold id2Target
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact (nodup_oddPartList n).imp (fun hne heq => hne (Prod.mk.inj (Prod.mk.inj heq).2).2)
    · apply nodup_flatMap_disjoint List.nodup_range
      · intro s _
        split
        · rw [List.Nodup, List.pairwise_map]
          exact (nodup_oddPart3GeList s (n - s * s)).imp (fun hne heq =>
            hne (Prod.mk.inj (Prod.mk.inj heq).2).2)
        · simp
      · intro s1 _ s2 _ hne y hy1 hy2
        split at hy1
        · split at hy2
          · rw [List.mem_map] at hy1 hy2
            rcases hy1 with ⟨u1, _, rfl⟩
            rcases hy2 with ⟨u2, _, heq⟩
            exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
          · simp at hy2
        · simp at hy1
    · intro x hx y hy hxy; subst hxy
      rw [List.mem_map] at hx; rw [List.mem_flatMap] at hy
      rcases hx with ⟨u, _, rfl⟩
      rcases hy with ⟨s, _, hy⟩
      split at hy
      · rw [List.mem_map] at hy; rcases hy with ⟨v, _, heq⟩; cases heq
      · simp at hy
    · apply nodup_flatMap_disjoint List.nodup_range
      · intro s _
        split
        · rw [List.Nodup, List.pairwise_map]
          exact (nodup_oddPart3GeList s (n - 2 - s * s)).imp (fun hne heq =>
            hne (Prod.mk.inj (Prod.mk.inj heq).2).2)
        · simp
      · intro s1 _ s2 _ hne y hy1 hy2
        split at hy1
        · split at hy2
          · rw [List.mem_map] at hy1 hy2
            rcases hy1 with ⟨u1, _, rfl⟩
            rcases hy2 with ⟨u2, _, heq⟩
            exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
          · simp at hy2
        · simp at hy1
    · intro x hx y hy hxy; subst hxy
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨s, _, hy⟩
      split at hy
      · rw [List.mem_map] at hy; rcases hy with ⟨v, _, rfl⟩
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [List.mem_map] at hx; rcases hx with ⟨u, _, heq⟩; cases heq
        · rw [List.mem_flatMap] at hx; rcases hx with ⟨s', _, hx⟩
          split at hx
          · rw [List.mem_map] at hx; rcases hx with ⟨u, _, heq⟩; cases heq
          · simp at hx
      · simp at hy
  have hinv_ok : ∀ l ∈ pEdOuBWList n, id2Inv (id2Fwd l) = l := by
    intro l hl
    rw [mem_pEdOuBWList_iff] at hl
    have hsplit := split_odds_evens_of_pEdOu hl
    rcases hl with ⟨⟨_, hpos, _⟩, hev_pw, _⟩
    unfold id2Fwd; dsimp only
    generalize hod_eq : l.filter (fun x => x % 2 == 1) = od at hsplit ⊢
    generalize hev_eq : l.filter (fun x => x % 2 == 0) = ev at hsplit hev_pw ⊢
    have hev_all : ∀ x ∈ ev, x % 2 = 0 := fun x hx => by
      rw [← hev_eq] at hx; simpa using (List.mem_filter.mp hx).2
    have hev_ge2 : ∀ x ∈ ev, 2 ≤ x := fun x hx => by
      have hm : x ∈ l.filter (fun x => x % 2 == 0) := hev_eq.symm ▸ hx
      have := hpos x (List.mem_filter.mp hm).1; have := hev_all x hx; omega
    by_cases hev_nil : ev = []
    · simp only [hev_nil, ↓reduceDIte, id2Inv]
      rw [hsplit, hev_nil, List.append_nil]
    · simp only [hev_nil, ↓reduceDIte]
      by_cases hlast : (ev.getLast hev_nil == 2) = true
      · simp only [hlast, ↓reduceIte, id2Inv]
        have hlast_eq : ev.getLast hev_nil = 2 := beq_iff_eq.mp hlast
        have hdl := dropLast_append_getLast ev hev_nil
        rw [hlast_eq] at hdl
        let ev' := ev.dropLast
        have hev'_pw : ev'.Pairwise (· > ·) := (List.pairwise_append.mp (hdl ▸ hev_pw)).1
        have hev'_all : ∀ x ∈ ev', x % 2 = 0 := fun x hx =>
          hev_all x (hdl ▸ List.mem_append_left _ hx)
        have hev'_ge2 : ∀ x ∈ ev', 2 ≤ x := fun x hx =>
          hev_ge2 x (hdl ▸ List.mem_append_left _ hx)
        have hprops := subOddStair_props (c := 2) (by decide) (by omega) hev'_pw hev'_all hev'_ge2
        have hlen_sub : (od ++ subOddStair2 ev').length - ev'.length = od.length := by
          rw [List.length_append, subOddStair2_length]; omega
        change (od ++ subOddStair2 ev').take ((od ++ subOddStair2 ev').length - ev'.length) ++
          addOddStair2 ((od ++ subOddStair2 ev').drop ((od ++ subOddStair2 ev').length - ev'.length)) ++ [2] = l
        rw [hlen_sub, List.take_left, List.drop_left, hprops.2.2.2.2, List.append_assoc, hdl]
        exact hsplit.symm
      · simp only [hlast, ↓reduceIte, Bool.false_eq_true, id2Inv]
        have hprops := subOddStair_props (c := 2) (by decide) (by omega) hev_pw hev_all hev_ge2
        have hlen_sub : (od ++ subOddStair2 ev).length - ev.length = od.length := by
          rw [List.length_append, subOddStair2_length]; omega
        change (od ++ subOddStair2 ev).take ((od ++ subOddStair2 ev).length - ev.length) ++
          addOddStair2 ((od ++ subOddStair2 ev).drop ((od ++ subOddStair2 ev).length - ev.length)) = l
        rw [hlen_sub, List.take_left, List.drop_left, hprops.2.2.2.2]
        exact hsplit.symm
  apply length_le_of_inj_on_nodup id2Fwd (nodup_pEdOuBWList n) ht_nd
  · intro l hl
    rw [mem_pEdOuBWList_iff] at hl
    have hsplit := split_odds_evens_of_pEdOu hl
    rcases hl with ⟨⟨hpw, hpos, hsum⟩, hev_pw, hsep⟩
    unfold id2Fwd; dsimp only
    generalize hod_eq : l.filter (fun x => x % 2 == 1) = od at hsplit ⊢
    generalize hev_eq : l.filter (fun x => x % 2 == 0) = ev at hsplit hev_pw ⊢
    have hev_mem_l : ∀ x ∈ ev, x ∈ l := fun x hx =>
      (List.mem_filter.mp (hev_eq.symm ▸ hx)).1
    have hod_mem_l : ∀ x ∈ od, x ∈ l := fun x hx =>
      (List.mem_filter.mp (hod_eq.symm ▸ hx)).1
    have hev_all : ∀ x ∈ ev, x % 2 = 0 := fun x hx => by
      have := (List.mem_filter.mp (hev_eq.symm ▸ hx)).2; simpa using this
    have hod_all : ∀ x ∈ od, x % 2 = 1 := fun x hx => by
      have := (List.mem_filter.mp (hod_eq.symm ▸ hx)).2; simpa using this
    have hev_ge2 : ∀ x ∈ ev, 2 ≤ x := fun x hx => by
      have := hpos x (hev_mem_l x hx); have := hev_all x hx; omega
    have hsum_split : od.sum + ev.sum = n := by
      have := congrArg List.sum hsplit
      rw [List.sum_append, hsum] at this; exact this.symm
    have hod_pw : od.Pairwise (· ≥ ·) := (List.pairwise_append.mp (hsplit ▸ hpw)).1
    by_cases hev_nil : ev = []
    · simp only [hev_nil, ↓reduceDIte]
      unfold id2Target
      rw [List.mem_append, List.mem_append]
      left; left
      rw [List.mem_map]
      refine ⟨od, ?_, rfl⟩
      rw [mem_oddPartList_iff]
      refine ⟨⟨hod_pw, fun x hx => hpos x (hod_mem_l x hx), ?_⟩, hod_all⟩
      have : ev.sum = 0 := by rw [hev_nil]; rfl
      omega
    · simp only [hev_nil, ↓reduceDIte]
      have hod_ge3 : ∀ o ∈ od, 3 ≤ o := fun o ho => by
        have hmem_e := List.getLast_mem hev_nil
        have hgt := hsep o (hod_mem_l o ho) (hod_all o ho)
          (ev.getLast hev_nil) (hev_mem_l _ hmem_e) (hev_all _ hmem_e)
        have he2 := hev_ge2 _ hmem_e
        omega
      by_cases hlast : (ev.getLast hev_nil == 2) = true
      · simp only [hlast, ↓reduceIte]
        have hlast_eq : ev.getLast hev_nil = 2 := beq_iff_eq.mp hlast
        have hdl := dropLast_append_getLast ev hev_nil
        rw [hlast_eq] at hdl
        let ev' := ev.dropLast
        have hev'_pw : ev'.Pairwise (· > ·) := (List.pairwise_append.mp (hdl ▸ hev_pw)).1
        have hev'_all : ∀ x ∈ ev', x % 2 = 0 := fun x hx =>
          hev_all x (hdl ▸ List.mem_append_left _ hx)
        have hev'_ge4 : ∀ x ∈ ev', 4 ≤ x := fun x hx => by
          have hgt2 : x > 2 := (List.pairwise_append.mp (hdl ▸ hev_pw)).2.2 x hx 2 (by simp)
          have he := hev'_all x hx; omega
        have hprops := subOddStair_props (c := 4) (by decide) (by omega) hev'_pw hev'_all hev'_ge4
        have hsum_ev : ev'.sum + 2 = ev.sum := by
          have := congrArg List.sum hdl; simp at this; exact this
        have hsum_sub : (subOddStair2 ev').sum + ev'.length * ev'.length = ev'.sum := hprops.2.2.2.1
        have hsq2 : ev'.length * ev'.length + 2 ≤ n := by omega
        have hlen_le : ev'.length ≤ n := by
          cases hlen0 : ev'.length with
          | zero => omega
          | succ m =>
            rw [hlen0] at hsq2
            have : (m + 1) * 1 ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
            omega
        unfold id2Target
        rw [List.mem_append]
        right
        rw [List.mem_flatMap]
        refine ⟨ev'.length, List.mem_range.mpr (by omega), ?_⟩
        simp only [hsq2, ↓reduceIte, List.mem_map]
        refine ⟨od ++ subOddStair2 ev', ?_, rfl⟩
        rw [mem_oddPart3GeList_iff]
        refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨hod_pw, hprops.1, ?_⟩
          intro o ho y hy
          cases hev' : ev' with
          | nil => simp [hev', subOddStair2] at hy
          | cons e1 tl =>
            have hlt : y < e1 := subOddStair2_mem_lt (hev' ▸ hev'_pw)
              (fun x hx => hev'_all x (hev' ▸ hx))
              (fun x hx => by have := hev'_ge4 x (hev' ▸ hx); omega) y (hev' ▸ hy)
            have he1_ev' : e1 ∈ ev' := hev' ▸ List.mem_cons_self
            have hoe : o > e1 := hsep o (hod_mem_l o ho) (hod_all o ho)
              e1 (hev_mem_l e1 (hdl ▸ List.mem_append_left _ he1_ev'))
              (hev'_all e1 he1_ev')
            omega
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · have := hod_ge3 x hx; omega
          · have := hprops.2.2.1 x hx; omega
        · rw [List.sum_append]; omega
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hod_all x hx
          · exact hprops.2.1 x hx
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hod_ge3 x hx
          · exact hprops.2.2.1 x hx
        · simp [subOddStair2_length]
      · simp only [hlast, ↓reduceIte, Bool.false_eq_true]
        have hlast_ne2 : ev.getLast hev_nil ≠ 2 := fun h => hlast (beq_iff_eq.mpr h)
        have hev_ge4 : ∀ x ∈ ev, 4 ≤ x := fun x hx => by
          have he := hev_all x hx
          have hge2 := hev_ge2 x hx
          have hdl := dropLast_append_getLast ev hev_nil
          rw [← hdl, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · have hgt := (List.pairwise_append.mp (hdl ▸ hev_pw)).2.2 x hx (ev.getLast hev_nil) (by simp)
            have hlast_ge2 := hev_ge2 _ (List.getLast_mem hev_nil)
            omega
          · omega
        have hprops := subOddStair_props (c := 4) (by decide) (by omega) hev_pw hev_all hev_ge4
        have hsum_sub : (subOddStair2 ev).sum + ev.length * ev.length = ev.sum := hprops.2.2.2.1
        have hlen_pos : 1 ≤ ev.length := by
          cases ev with
          | nil => exact absurd rfl hev_nil
          | cons _ _ => simp
        have hsq : ev.length * ev.length ≤ n := by omega
        have hlen_le : ev.length ≤ n := by
          have : ev.length * 1 ≤ ev.length * ev.length := Nat.mul_le_mul_left _ hlen_pos
          omega
        unfold id2Target
        rw [List.mem_append, List.mem_append]
        left; right
        rw [List.mem_flatMap]
        refine ⟨ev.length, List.mem_range.mpr (by omega), ?_⟩
        simp only [hsq, hlen_pos, and_self, ↓reduceIte, List.mem_map]
        refine ⟨od ++ subOddStair2 ev, ?_, rfl⟩
        rw [mem_oddPart3GeList_iff]
        refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨hod_pw, hprops.1, ?_⟩
          intro o ho y hy
          cases hev_c : ev with
          | nil => exact absurd hev_c hev_nil
          | cons e1 tl =>
            have hlt : y < e1 := subOddStair2_mem_lt (hev_c ▸ hev_pw)
              (fun x hx => hev_all x (hev_c ▸ hx))
              (fun x hx => by have := hev_ge4 x (hev_c ▸ hx); omega) y (hev_c ▸ hy)
            have hoe : o > e1 := hsep o (hod_mem_l o ho) (hod_all o ho)
              e1 (hev_mem_l e1 (hev_c ▸ List.mem_cons_self))
              (hev_all e1 (hev_c ▸ List.mem_cons_self))
            omega
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · have := hod_ge3 x hx; omega
          · have := hprops.2.2.1 x hx; omega
        · rw [List.sum_append]; omega
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hod_all x hx
          · exact hprops.2.1 x hx
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hod_ge3 x hx
          · exact hprops.2.2.1 x hx
        · simp [subOddStair2_length]
  · intro x1 hx1 x2 hx2 heq
    have := congrArg id2Inv heq
    rw [hinv_ok x1 hx1, hinv_ok x2 hx2] at this
    exact this

/-! ### Section 3: Decomposition by ones, 3-line tree lemma, and term-by-term cancellation -/

theorem sum_replicate_one2 (k : Nat) : (List.replicate k 1).sum = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]; omega

theorem split_ge3_ones_aux {l : List Nat}
    (hpw : l.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ l, 1 ≤ x) (hodd : ∀ x ∈ l, x % 2 = 1) :
    l = l.filter (fun x => decide (3 ≤ x)) ++ List.replicate (l.count 1) 1 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    have ha_pos := hpos a (by simp)
    have ha_odd := hodd a (by simp)
    by_cases ha3 : 3 ≤ a
    · have ha1 : a ≠ 1 := by omega
      have htl := ih hpw_c.2 (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
        (fun x hx => hodd x (List.mem_cons_of_mem _ hx))
      have hcnt : (a :: tl).count 1 = tl.count 1 := by
        rw [List.count_cons]; simp [beq_iff_eq, ha1]
      rw [hcnt, List.filter_cons, decide_eq_true ha3]
      simp only [↓reduceIte, List.cons_append]
      exact congrArg (a :: ·) htl
    · have ha_eq1 : a = 1 := by omega
      subst ha_eq1
      have htl_all1 : ∀ x ∈ tl, x = 1 := fun x hx => by
        have hle := hpw_c.1 x hx
        have hp := hpos x (List.mem_cons_of_mem _ hx)
        omega
      have htl_filt : tl.filter (fun x => decide (3 ≤ x)) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by have := htl_all1 x hx; simp [this])
      have htl_eq : tl = List.replicate tl.length 1 :=
        List.eq_replicate_iff.mpr ⟨rfl, htl_all1⟩
      have hcnt : (1 :: tl).count 1 = tl.length + 1 := by
        rw [List.count_cons]; simp only [beq_self_eq_true, ↓reduceIte]
        have : tl.count 1 = tl.length := by rw [htl_eq]; simp
        omega
      rw [hcnt, List.filter_cons]
      simp [htl_filt, List.replicate_succ]
      exact htl_eq

theorem split_ge3_ones {n : Nat} {l : List Nat} (hl : IsOddPart n l) :
    l = l.filter (fun x => decide (3 ≤ x)) ++ List.replicate (l.count 1) 1 :=
  split_ge3_ones_aux hl.1.1 hl.1.2.1 hl.2

theorem poGe_eq_sum_qoGe (s m : Nat) :
    poGe s m = ((List.range (m + 1)).map (fun j => qoGe (s - j) (m - j))).sum := by
  let target : List (Nat × List Nat) :=
    (List.range (m + 1)).flatMap (fun j => (oddPart3GeList (s - j) (m - j)).map (fun u => (j, u)))
  have ht_len : target.length = ((List.range (m + 1)).map (fun j => qoGe (s - j) (m - j))).sum := by
    dsimp only [target]
    rw [length_flatMap_eq_sum]
    congr 1; apply List.map_congr_left; intro j _; simp [qoGe]
  rw [← ht_len]
  unfold poGe
  have ht_nd : target.Nodup := by
    dsimp only [target]
    apply nodup_flatMap_disjoint List.nodup_range
    · intro j _
      rw [List.Nodup, List.pairwise_map]
      exact (nodup_oddPart3GeList (s - j) (m - j)).imp (fun hne heq => hne (Prod.mk.inj heq).2)
    · intro j1 _ j2 _ hne y hy1 hy2
      rw [List.mem_map] at hy1 hy2
      rcases hy1 with ⟨u1, _, rfl⟩; rcases hy2 with ⟨u2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  apply length_eq_of_bij_on_nodup
    (fun l => (l.count 1, l.filter (fun x => decide (3 ≤ x))))
    (fun p => p.2 ++ List.replicate p.1 1)
    (nodup_oddPartGeList s m) ht_nd
  · intro l hl
    rw [mem_oddPartGeList_iff] at hl
    have hsplit := split_ge3_ones hl.1
    rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hs_le⟩
    let u := l.filter (fun x => decide (3 ≤ x))
    let j := l.count 1
    have hsum_j : u.sum + j = m := by
      have := congrArg List.sum hsplit
      rw [List.sum_append, sum_replicate_one2, hsum] at this
      exact this.symm
    have hlen_j : u.length + j = l.length := by
      have := congrArg List.length hsplit
      rw [List.length_append, List.length_replicate] at this
      exact this.symm
    dsimp only [target]
    rw [List.mem_flatMap]
    refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨u, ?_, rfl⟩
    rw [mem_oddPart3GeList_iff]
    refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact (List.pairwise_append.mp (hsplit ▸ hpw)).1
    · intro x hx; exact hpos x (List.mem_filter.mp hx).1
    · omega
    · intro x hx; exact hodd x (List.mem_filter.mp hx).1
    · intro x hx; exact decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    · omega
  · intro p hp
    dsimp only [target] at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨j, hj, hp⟩
    rw [List.mem_range] at hj
    rw [List.mem_map] at hp
    rcases hp with ⟨u, hu, rfl⟩
    rw [mem_oddPart3GeList_iff] at hu
    rcases hu with ⟨⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hge3⟩, hlen⟩
    rw [mem_oddPartGeList_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_replicate.mpr (Or.inr (Nat.le_refl 1)), ?_⟩
      intro x hx y hy
      have hy1 := (List.mem_replicate.mp hy).2
      have hx3 := hge3 x hx; omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hpos x hx
      · have := (List.mem_replicate.mp hx).2; omega
    · rw [List.sum_append, sum_replicate_one2, hsum]; omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hodd x hx
      · have := (List.mem_replicate.mp hx).2; omega
    · dsimp only; rw [List.length_append, List.length_replicate]; omega
  · intro l hl
    rw [mem_oddPartGeList_iff] at hl
    exact (split_ge3_ones hl.1).symm
  · intro p hp
    dsimp only [target] at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨j, _, hp⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨u, hu, rfl⟩
    rw [mem_oddPart3GeList_iff] at hu
    rcases hu with ⟨⟨_, hge3⟩, _⟩
    have hcnt_u : u.count 1 = 0 := List.count_eq_zero.mpr (fun h => by have := hge3 1 h; omega)
    have hfilt_u : u.filter (fun x => decide (3 ≤ x)) = u :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (hge3 x hx))
    have hfilt_rep : (List.replicate j 1).filter (fun x => decide (3 ≤ x)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by have := (List.mem_replicate.mp hx).2; simp [this])
    dsimp only
    rw [List.count_append, hcnt_u, List.count_replicate_self, Nat.zero_add,
        List.filter_append, hfilt_u, hfilt_rep, List.append_nil]

/-! #### Three-line tree-expansion lemma -/

theorem qoGe_tree (r x : Nat) (hx : 1 ≤ x) :
    qoGe r x ≤ qoGe r (x - 2) + qoGe (r - 1) (x - 3) := by
  by_cases hx3 : x < 3
  · have hzero : qoGe r x = 0 := by
      unfold qoGe
      cases hlist : oddPart3GeList r x with
      | nil => rfl
      | cons l _ =>
        have hl : l ∈ oddPart3GeList r x := by rw [hlist]; simp
        rw [mem_oddPart3GeList_iff] at hl
        cases l with
        | nil => have := hl.1.1.1.2.2; simp at this; omega
        | cons a tl =>
          have ha3 := hl.1.2 a (by simp)
          have hsum := hl.1.1.1.2.2
          simp at hsum; omega
    omega
  · unfold qoGe
    have hsplit := length_filter_add_not (oddPart3GeList r x) (fun l => decide (l.getLast? == some 3))
    have h1 : ((oddPart3GeList r x).filter (fun l => decide (l.getLast? == some 3))).length ≤
        (oddPart3GeList (r - 1) (x - 3)).length := by
      apply length_le_of_inj_on_nodup List.dropLast
        ((nodup_oddPart3GeList r x).filter _) (nodup_oddPart3GeList (r - 1) (x - 3))
      · intro l hl
        rw [List.mem_filter, mem_oddPart3GeList_iff] at hl
        rcases hl with ⟨⟨⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hge3⟩, hlen⟩, hlast⟩
        have hlast_eq : l.getLast? = some 3 := by simpa using hlast
        have hne : l ≠ [] := by intro heq; subst heq; simp at hlast_eq
        have hgl : l.getLast hne = 3 := by
          rw [getLast?_eq_some_getLast l hne] at hlast_eq
          exact Option.some.inj hlast_eq
        have hdl := dropLast_append_getLast l hne
        rw [hgl] at hdl
        rw [mem_oddPart3GeList_iff]
        refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · exact (List.pairwise_append.mp (hdl ▸ hpw)).1
        · intro y hy; exact hpos y (hdl ▸ List.mem_append_left _ hy)
        · have := congrArg List.sum hdl; simp [hsum] at this; omega
        · intro y hy; exact hodd y (hdl ▸ List.mem_append_left _ hy)
        · intro y hy; exact hge3 y (hdl ▸ List.mem_append_left _ hy)
        · rw [List.length_dropLast]; omega
      · intro l1 hl1 l2 hl2 heq
        rw [List.mem_filter] at hl1 hl2
        have h1 : l1.getLast? = some 3 := by simpa using hl1.2
        have h2 : l2.getLast? = some 3 := by simpa using hl2.2
        have hne1 : l1 ≠ [] := by intro h; subst h; simp at h1
        have hne2 : l2 ≠ [] := by intro h; subst h; simp at h2
        have hgl1 : l1.getLast hne1 = 3 := Option.some.inj ((getLast?_eq_some_getLast l1 hne1).symm.trans h1)
        have hgl2 : l2.getLast hne2 = 3 := Option.some.inj ((getLast?_eq_some_getLast l2 hne2).symm.trans h2)
        have hd1 := dropLast_append_getLast l1 hne1
        have hd2 := dropLast_append_getLast l2 hne2
        rw [hgl1] at hd1; rw [hgl2] at hd2
        rw [← hd1, ← hd2, heq]
    have h2 : ((oddPart3GeList r x).filter (fun l => !decide (l.getLast? == some 3))).length ≤
        (oddPart3GeList r (x - 2)).length := by
      let decLast : List Nat → List Nat := fun l =>
        if h : l = [] then [] else l.dropLast ++ [l.getLast h - 2]
      let incLast : List Nat → List Nat := fun l =>
        if h : l = [] then [] else l.dropLast ++ [l.getLast h + 2]
      apply length_le_of_inj_on_nodup decLast
        ((nodup_oddPart3GeList r x).filter _) (nodup_oddPart3GeList r (x - 2))
      · intro l hl
        rw [List.mem_filter, mem_oddPart3GeList_iff] at hl
        rcases hl with ⟨⟨⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hge3⟩, hlen⟩, hnot⟩
        have hne : l ≠ [] := by
          intro h; subst h; simp at hsum; omega
        have hgl_ne3 : l.getLast hne ≠ 3 := by
          intro h3
          have : l.getLast? = some 3 := by rw [getLast?_eq_some_getLast l hne, h3]
          simp [this] at hnot
        have hgl_odd : l.getLast hne % 2 = 1 := hodd _ (List.getLast_mem hne)
        have hgl_ge3 : 3 ≤ l.getLast hne := hge3 _ (List.getLast_mem hne)
        have hgl_ge5 : 5 ≤ l.getLast hne := by omega
        have hdl := dropLast_append_getLast l hne
        have hpw_dl := List.pairwise_append.mp (hdl ▸ hpw)
        dsimp only [decLast]
        simp only [hne, ↓reduceDIte]
        rw [mem_oddPart3GeList_iff]
        refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨hpw_dl.1, by simp, fun y hy z hz => by
            simp at hz; subst hz
            have := hpw_dl.2.2 y hy (l.getLast hne) (by simp)
            omega⟩
        · intro y hy
          rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hpos y (hdl ▸ List.mem_append_left _ hy)
          · omega
        · have := congrArg List.sum hdl
          simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, hsum] at this ⊢
          omega
        · intro y hy
          rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hodd y (hdl ▸ List.mem_append_left _ hy)
          · omega
        · intro y hy
          rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hge3 y (hdl ▸ List.mem_append_left _ hy)
          · omega
        · have := congrArg List.length hdl
          simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
          omega
      · intro l1 hl1 l2 hl2 heq
        rw [List.mem_filter, mem_oddPart3GeList_iff] at hl1 hl2
        have hne1 : l1 ≠ [] := by intro h; subst h; have := hl1.1.1.1.1.2.2; simp at this; omega
        have hne2 : l2 ≠ [] := by intro h; subst h; have := hl2.1.1.1.1.2.2; simp at this; omega
        dsimp only [decLast] at heq
        simp only [hne1, hne2, ↓reduceDIte] at heq
        have hge1 : 3 ≤ l1.getLast hne1 := hl1.1.1.2 _ (List.getLast_mem hne1)
        have hge2 : 3 ≤ l2.getLast hne2 := hl2.1.1.2 _ (List.getLast_mem hne2)
        have hdl1 := dropLast_append_getLast l1 hne1
        have hdl2 := dropLast_append_getLast l2 hne2
        have happ := List.append_inj_right' heq rfl
        have hdrop := List.append_inj_left' heq rfl
        have hlast_eq : l1.getLast hne1 = l2.getLast hne2 := by
          have := List.cons.inj happ; omega
        rw [← hdl1, ← hdl2, hdrop, hlast_eq]
    omega

/-! #### Term-by-term cancellation for all `s ≥ 2` and `m ≥ 0` -/

theorem sum_map_ge_subset (xs : List Nat) (f : Nat → Nat) :
    ∀ S : List Nat, S.Nodup → (∀ a ∈ S, a ∈ xs) →
      (S.map f).sum ≤ (xs.map f).sum := by
  intro S hnd hsub
  induction S generalizing xs with
  | nil => simp
  | cons a tl ih =>
    have hnd_c := List.nodup_cons.mp hnd
    have ha : a ∈ xs := hsub a (by simp)
    have herase : ((xs.erase a).map f).sum + f a = (xs.map f).sum := by
      clear ih hsub hnd hnd_c
      induction xs with
      | nil => simp at ha
      | cons b bs ihb =>
        rw [List.erase_cons]
        by_cases hba : (b == a) = true
        · simp only [hba, ↓reduceIte, List.map_cons, List.sum_cons]
          have : b = a := beq_iff_eq.mp hba
          subst this; omega
        · simp only [hba, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have hba' : a ≠ b := fun h => by subst h; simp at hba
          have habs : a ∈ bs := by
            simp only [List.mem_cons] at ha
            rcases ha with rfl | h; exact absurd rfl hba'; exact h
          have := ihb habs; omega
    have htl_le : (tl.map f).sum ≤ ((xs.erase a).map f).sum := by
      apply ih (xs.erase a) hnd_c.2
      intro b hb
      have hne : b ≠ a := fun h => hnd_c.1 (h ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_range_split_tail (m K : Nat) (f : Nat → Nat) (hK : K ≤ m + 1) :
    ((List.range (m + 1)).map f).sum =
      ((List.range K).map f).sum + ((List.range (m + 1 - K)).map (fun t => f (K + t))).sum := by
  have h1 : List.range (m + 1) = List.range K ++ (List.range (m + 1 - K)).map (K + ·) := by
    have heq : m + 1 = K + (m + 1 - K) := by omega
    rw [heq, List.range_add]
    have : K + (m + 1 - K) - K = m + 1 - K := by omega
    rw [this]
  rw [h1, List.map_append, List.sum_append, List.map_map]
  rfl

theorem termwise_cancel_ge2 (s m : Nat) (hs : 2 ≤ s) :
    2 * qoGe s m + (if 2 ≤ m then 2 * qoGe s (m - 2) else 0) +
      (if max 11 s ≤ m then po (m - max 11 s) else 0) ≤ poGe s m := by
  rw [poGe_eq_sum_qoGe]
  by_cases hm6 : m < 6
  · have h1 : qoGe s m = 0 := qoGe_zero_of_lt (by omega)
    have h2 : (if 2 ≤ m then 2 * qoGe s (m - 2) else 0) = 0 := by
      split
      · rw [qoGe_zero_of_lt (by omega)]
      · rfl
    have h3 : (if max 11 s ≤ m then po (m - max 11 s) else 0) = 0 := by
      split
      · omega
      · rfl
    omega
  · -- m ≥ 6
    have hm_ge6 : 6 ≤ m := by omega
    -- First, the tail j ≥ max 11 s sums to po (m - max 11 s) when max 11 s ≤ m
    let K := min (m + 1) (max 11 s)
    have hK_le : K ≤ m + 1 := Nat.min_le_left _ _
    rw [sum_range_split_tail m K (fun j => qoGe (s - j) (m - j)) hK_le]
    have htail : (if max 11 s ≤ m then po (m - max 11 s) else 0) ≤
        ((List.range (m + 1 - K)).map (fun t => qoGe (s - (K + t)) (m - (K + t)))).sum := by
      split
      · next hKm =>
        have hK_eq : K = max 11 s := Nat.min_eq_right (by omega)
        rw [hK_eq]
        rw [← poGe_zero, poGe_eq_sum_qoGe]
        have hlen : m + 1 - max 11 s = m - max 11 s + 1 := by omega
        rw [hlen]
        apply Nat.le_of_eq
        congr 1; apply List.map_congr_left; intro t _
        have hs0 : s - (max 11 s + t) = 0 := by omega
        have hsub : m - (max 11 s + t) = m - max 11 s - t := by omega
        rw [hs0, hsub, Nat.zero_sub]
      · omega
    -- Next, show 2 * qoGe s m + 2 * qoGe s (m - 2) ≤ sum_{j < K} qoGe (s - j) (m - j)
    -- Note that K = min (m + 1) (max 11 s) ≥ min 7 11 = 7.
    have hhead : 2 * qoGe s m + (if 2 ≤ m then 2 * qoGe s (m - 2) else 0) ≤
        ((List.range K).map (fun j => qoGe (s - j) (m - j))).sum := by
      have hm2 : 2 ≤ m := by omega
      simp only [hm2, ↓reduceIte]
      by_cases hm8 : m < 8
      · -- m ∈ {6, 7}: qoGe s (m - 2) = 0, qoGe (s - 1) (m - 5) = 0!
        have hz2 : qoGe s (m - 2) = 0 := qoGe_zero_of_lt (by omega)
        have hz4 : qoGe s (m - 4) = 0 := qoGe_zero_of_lt (by omega)
        have hz5 : qoGe (s - 1) (m - 5) = 0 := qoGe_zero_of_lt (by omega)
        have ht1 : qoGe s m ≤ qoGe s (m - 2) + qoGe (s - 1) (m - 3) := qoGe_tree s m (by omega)
        have hmono3 : qoGe (s - 1) (m - 3) ≤ qoGe (s - 3) (m - 3) := qoGe_mono (by omega)
        have hsub_le : (([0, 3]).map (fun j => qoGe (s - j) (m - j))).sum ≤
            ((List.range K).map (fun j => qoGe (s - j) (m - j))).sum := by
          apply sum_map_ge_subset
          · decide
          · intro a ha; simp at ha; rw [List.mem_range]; rcases ha with rfl | rfl <;> omega
        simp at hsub_le
        omega
      · -- m ≥ 8: K ≥ min 9 11 = 9; wait if m = 8 or 9, check m - 9 / m - 10!
        by_cases hm10 : m < 10
        · -- m ∈ {8, 9}: note qoGe (s - 1) (m - 7) = 0 because m - 7 ≤ 2 < 3*(s - 1)!
          have hz7 : qoGe (s - 1) (m - 7) = 0 := qoGe_zero_of_lt (by omega)
          have ht1 : qoGe s m ≤ qoGe s (m - 2) + qoGe (s - 1) (m - 3) := qoGe_tree s m (by omega)
          have ht2 : qoGe s (m - 2) ≤ qoGe s (m - 4) + qoGe (s - 1) (m - 5) := qoGe_tree s (m - 2) (by omega)
          have ht3 : qoGe s (m - 4) ≤ qoGe s (m - 6) + qoGe (s - 1) (m - 7) := qoGe_tree s (m - 4) (by omega)
          have ht4 : qoGe (s - 1) (m - 5) ≤ qoGe (s - 1) (m - 7) + qoGe (s - 2) (m - 8) := qoGe_tree (s - 1) (m - 5) (by omega)
          have hm0 : qoGe s m ≤ qoGe (s - 0) (m - 0) := by simp
          have hm2' : qoGe s (m - 2) ≤ qoGe (s - 2) (m - 2) := qoGe_mono (by omega)
          have hm3 : qoGe (s - 1) (m - 3) ≤ qoGe (s - 3) (m - 3) := qoGe_mono (by omega)
          have hm4 : qoGe s (m - 4) ≤ qoGe (s - 4) (m - 4) := qoGe_mono (by omega)
          have hm5 : qoGe (s - 1) (m - 5) ≤ qoGe (s - 5) (m - 5) := qoGe_mono (by omega)
          have hm6' : qoGe s (m - 6) ≤ qoGe (s - 6) (m - 6) := qoGe_mono (by omega)
          have hm8' : qoGe (s - 2) (m - 8) ≤ qoGe (s - 8) (m - 8) := qoGe_mono (by omega)
          have hsub_le : (([0, 2, 3, 4, 5, 6, 8]).map (fun j => qoGe (s - j) (m - j))).sum ≤
              ((List.range K).map (fun j => qoGe (s - j) (m - j))).sum := by
            apply sum_map_ge_subset
            · decide
            · intro a ha; simp at ha; rw [List.mem_range]
              rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          simp at hsub_le
          omega
        · -- m ≥ 10: K ≥ 11, all indices {0, 2, 3, 4, 5, 6, 7, 8, 9, 10} are < K!
          have ht1 : qoGe s m ≤ qoGe s (m - 2) + qoGe (s - 1) (m - 3) := qoGe_tree s m (by omega)
          have ht2 : qoGe s (m - 2) ≤ qoGe s (m - 4) + qoGe (s - 1) (m - 5) := qoGe_tree s (m - 2) (by omega)
          have ht3 : qoGe s (m - 4) ≤ qoGe s (m - 6) + qoGe (s - 1) (m - 7) := qoGe_tree s (m - 4) (by omega)
          have ht4 : qoGe (s - 1) (m - 5) ≤ qoGe (s - 1) (m - 7) + qoGe (s - 2) (m - 8) := qoGe_tree (s - 1) (m - 5) (by omega)
          have ht5 : qoGe (s - 1) (m - 7) ≤ qoGe (s - 1) (m - 9) + qoGe (s - 2) (m - 10) := qoGe_tree (s - 1) (m - 7) (by omega)
          have hm0 : qoGe s m ≤ qoGe (s - 0) (m - 0) := by simp
          have hm2' : qoGe s (m - 2) ≤ qoGe (s - 2) (m - 2) := qoGe_mono (by omega)
          have hm3 : qoGe (s - 1) (m - 3) ≤ qoGe (s - 3) (m - 3) := qoGe_mono (by omega)
          have hm4 : qoGe s (m - 4) ≤ qoGe (s - 4) (m - 4) := qoGe_mono (by omega)
          have hm5 : qoGe (s - 1) (m - 5) ≤ qoGe (s - 5) (m - 5) := qoGe_mono (by omega)
          have hm6' : qoGe s (m - 6) ≤ qoGe (s - 6) (m - 6) := qoGe_mono (by omega)
          have hm7 : qoGe (s - 1) (m - 7) ≤ qoGe (s - 7) (m - 7) := qoGe_mono (by omega)
          have hm8' : qoGe (s - 2) (m - 8) ≤ qoGe (s - 8) (m - 8) := qoGe_mono (by omega)
          have hm9 : qoGe (s - 1) (m - 9) ≤ qoGe (s - 9) (m - 9) := qoGe_mono (by omega)
          have hm10' : qoGe (s - 2) (m - 10) ≤ qoGe (s - 10) (m - 10) := qoGe_mono (by omega)
          have hsub_le : (([0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).map (fun j => qoGe (s - j) (m - j))).sum ≤
              ((List.range K).map (fun j => qoGe (s - j) (m - j))).sum := by
            apply sum_map_ge_subset
            · decide
            · intro a ha; simp at ha; rw [List.mem_range]
              rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          simp at hsub_le
          omega
    omega

/-! #### Main reduction inequality for all `n ≥ 4` -/

def debtR (n : Nat) : Nat :=
  qo n + 2 * qo (n - 1) + 2 * qo (n - 2) + 2 * qo (n - 3)

def surplusShifts : List Nat := [15, 20, 27, 36, 47, 60, 75, 92, 111, 132]

def surplusPo (n : Nat) : Nat :=
  (surplusShifts.map (fun c => if c ≤ n then po (n - c) else 0)).sum

theorem debtR_eq_po (n : Nat) (hn : 4 ≤ n) :
    debtR n + 2 * po (n - 4) = po n + po (n - 1) := by
  unfold debtR
  have h0 := qo_add_po_pred n (by omega)
  have h1 := qo_add_po_pred (n - 1) (by omega)
  have h2 := qo_add_po_pred (n - 2) (by omega)
  have h3 := qo_add_po_pred (n - 3) (by omega)
  have e1 : n - 1 - 1 = n - 2 := by omega
  have e2 : n - 2 - 1 = n - 3 := by omega
  have e3 : n - 3 - 1 = n - 4 := by omega
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  omega

theorem sum_map_le_of_pointwise {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul_left {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem main_reduction (n : Nat) (hn : 4 ≤ n) :
    2 * p_ed_ou_BW n + surplusPo n ≤ p_ou_ed_BW n + debtR n := by
  have hid1 := id1_exact n
  have hid2 := id2_upper n
  -- Split the sums at s = 0, 1 vs s ≥ 2
  have hrange : List.range (n + 1) = [0, 1] ++ (List.range (n - 1)).map (2 + ·) := by
    have heq : n + 1 = 2 + (n - 1) := by omega
    rw [heq, List.range_add]
    have h2 : List.range 2 = [0, 1] := by decide
    rw [h2]
  rw [hrange] at hid1 hid2
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, List.map_map] at hid1 hid2
  -- Simplify s = 0, 1 terms
  have hs0_1 : (if 0 * 0 ≤ n then poGe 0 (n - 0 * 0) else 0) = po n := by simp [poGe_zero]
  have hs1_1 : (if 1 * 1 ≤ n then poGe 1 (n - 1 * 1) else 0) = po (n - 1) := by
    have : 1 * 1 ≤ n := by omega
    simp [this, poGe_one (n - 1) (by omega)]
  have hs0_2a : (if 1 ≤ 0 ∧ 0 * 0 ≤ n then qoGe 0 (n - 0 * 0) else 0) = 0 := by simp
  have hs1_2a : (if 1 ≤ 1 ∧ 1 * 1 ≤ n then qoGe 1 (n - 1 * 1) else 0) = qo (n - 1) := by
    have : 1 * 1 ≤ n := by omega
    simp [this, qoGe_one (n - 1) (by omega)]
  have hs0_2b : (if 0 * 0 + 2 ≤ n then qoGe 0 (n - 2 - 0 * 0) else 0) = qo (n - 2) := by
    have : 0 * 0 + 2 ≤ n := by omega
    simp [this, qoGe_zero]
  have hs1_2b : (if 1 * 1 + 2 ≤ n then qoGe 1 (n - 2 - 1 * 1) else 0) = qo (n - 3) := by
    have hle : 1 * 1 + 2 ≤ n := by omega
    have hsub : n - 2 - 1 * 1 = n - 3 := by omega
    simp only [hle, ↓reduceIte, hsub]
    exact qoGe_one (n - 3) (by omega)
  rw [hs0_1, hs1_1] at hid1
  rw [hs0_2a, hs1_2a, hs0_2b, hs1_2b] at hid2
  -- Term-by-term inequality on s = 2 + t (t ∈ range (n - 1))
  let F1 (s : Nat) : Nat := if s * s ≤ n then poGe s (n - s * s) else 0
  let F2 (s : Nat) : Nat :=
    (if 1 ≤ s ∧ s * s ≤ n then 2 * qoGe s (n - s * s) else 0) +
    (if s * s + 2 ≤ n then 2 * qoGe s (n - 2 - s * s) else 0)
  let F3 (s : Nat) : Nat := if s * s + max 11 s ≤ n then po (n - (s * s + max 11 s)) else 0
  have hpoint : ∀ t ∈ List.range (n - 1), F2 (2 + t) + F3 (2 + t) ≤ F1 (2 + t) := by
    intro t _
    have hs2 : 2 ≤ 2 + t := by omega
    have hs1 : 1 ≤ 2 + t := by omega
    dsimp only [F1, F2, F3]
    by_cases hsq : (2 + t) * (2 + t) ≤ n
    · have h1 : (if 1 ≤ 2 + t ∧ (2 + t) * (2 + t) ≤ n then 2 * qoGe (2 + t) (n - (2 + t) * (2 + t)) else 0) =
          2 * qoGe (2 + t) (n - (2 + t) * (2 + t)) := by
        simp [hs1, hsq]
      have h2 : (if (2 + t) * (2 + t) + 2 ≤ n then 2 * qoGe (2 + t) (n - 2 - (2 + t) * (2 + t)) else 0) =
          (if 2 ≤ n - (2 + t) * (2 + t) then 2 * qoGe (2 + t) (n - (2 + t) * (2 + t) - 2) else 0) := by
        by_cases h : (2 + t) * (2 + t) + 2 ≤ n
        · have h' : 2 ≤ n - (2 + t) * (2 + t) := by omega
          have heq : n - 2 - (2 + t) * (2 + t) = n - (2 + t) * (2 + t) - 2 := by omega
          simp [h, h', heq]
        · have h' : ¬ 2 ≤ n - (2 + t) * (2 + t) := by omega
          simp [h, h']
      have h3 : (if (2 + t) * (2 + t) + max 11 (2 + t) ≤ n then po (n - ((2 + t) * (2 + t) + max 11 (2 + t))) else 0) =
          (if max 11 (2 + t) ≤ n - (2 + t) * (2 + t) then po (n - (2 + t) * (2 + t) - max 11 (2 + t)) else 0) := by
        by_cases h : (2 + t) * (2 + t) + max 11 (2 + t) ≤ n
        · have h' : max 11 (2 + t) ≤ n - (2 + t) * (2 + t) := by omega
          have heq : n - ((2 + t) * (2 + t) + max 11 (2 + t)) = n - (2 + t) * (2 + t) - max 11 (2 + t) := by omega
          simp [h, h', heq]
        · have h' : ¬ max 11 (2 + t) ≤ n - (2 + t) * (2 + t) := by omega
          simp [h, h']
      rw [h1, h2, h3]
      simp only [hsq, ↓reduceIte]
      exact termwise_cancel_ge2 (2 + t) (n - (2 + t) * (2 + t)) hs2
    · have h2 : ¬((2 + t) * (2 + t) + 2 ≤ n) := by omega
      have h3 : ¬((2 + t) * (2 + t) + max 11 (2 + t) ≤ n) := by omega
      simp [hsq, h2, h3]
  have hsum_tail := sum_map_le_of_pointwise (List.range (n - 1))
    (fun t => F2 (2 + t) + F3 (2 + t)) (fun t => F1 (2 + t)) hpoint
  rw [sum_map_add] at hsum_tail
  have hF2_split : ((List.range (n - 1)).map (fun t => F2 (2 + t))).sum =
      2 * ((List.range (n - 1)).map (fun t => if 1 ≤ 2 + t ∧ (2 + t) * (2 + t) ≤ n then qoGe (2 + t) (n - (2 + t) * (2 + t)) else 0)).sum +
      2 * ((List.range (n - 1)).map (fun t => if (2 + t) * (2 + t) + 2 ≤ n then qoGe (2 + t) (n - 2 - (2 + t) * (2 + t)) else 0)).sum := by
    dsimp only [F2]
    rw [sum_map_add, ← sum_map_mul_left, ← sum_map_mul_left]
    congr 1
    · congr 1; apply List.map_congr_left; intro t _; split <;> simp
    · congr 1; apply List.map_congr_left; intro t _; split <;> simp
  -- Show surplusPo n ≤ sum_{t ∈ range (n - 1)} F3 (2 + t)
  have hsurp : surplusPo n ≤ ((List.range (n - 1)).map (fun t => F3 (2 + t))).sum := by
    -- Each shift in surplusShifts = [15, 20, 27, 36, 47, 60, 75, 92, 111, 132] corresponds to t = 0..9
    by_cases hn15 : n < 15
    · have : surplusPo n = 0 := by
        unfold surplusPo surplusShifts
        have h1 : ¬ 15 ≤ n := by omega
        have h2 : ¬ 20 ≤ n := by omega
        have h3 : ¬ 27 ≤ n := by omega
        have h4 : ¬ 36 ≤ n := by omega
        have h5 : ¬ 47 ≤ n := by omega
        have h6 : ¬ 60 ≤ n := by omega
        have h7 : ¬ 75 ≤ n := by omega
        have h8 : ¬ 92 ≤ n := by omega
        have h9 : ¬ 111 ≤ n := by omega
        have h10 : ¬ 132 ≤ n := by omega
        simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      omega
    · have hsub : (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).map (fun t => F3 (2 + t))).sum ≤
          ((List.range (n - 1)).map (fun t => F3 (2 + t))).sum := by
        apply sum_map_ge_subset
        · decide
        · intro a ha; simp at ha; rw [List.mem_range]
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have heq_surp : surplusPo n = (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).map (fun t => F3 (2 + t))).sum := by
        unfold surplusPo surplusShifts; dsimp only [F3]; simp
      rw [heq_surp]; exact hsub
  have hq0 := qo_add_po_pred n (by omega)
  unfold debtR
  dsimp only [F1] at hsum_tail
  rw [hF2_split] at hsum_tail
  have hcomp1 : ((List.range (n - 1)).map ((fun s => if s * s ≤ n then poGe s (n - s * s) else 0) ∘ (2 + ·))).sum =
      ((List.range (n - 1)).map (fun t => if (2 + t) * (2 + t) ≤ n then poGe (2 + t) (n - (2 + t) * (2 + t)) else 0)).sum := rfl
  have hcomp2 : ((List.range (n - 1)).map ((fun s => if 1 ≤ s ∧ s * s ≤ n then qoGe s (n - s * s) else 0) ∘ (2 + ·))).sum =
      ((List.range (n - 1)).map (fun t => if 1 ≤ 2 + t ∧ (2 + t) * (2 + t) ≤ n then qoGe (2 + t) (n - (2 + t) * (2 + t)) else 0)).sum := rfl
  have hcomp3 : ((List.range (n - 1)).map ((fun s => if s * s + 2 ≤ n then qoGe s (n - 2 - s * s) else 0) ∘ (2 + ·))).sum =
      ((List.range (n - 1)).map (fun t => if (2 + t) * (2 + t) + 2 ≤ n then qoGe (2 + t) (n - 2 - (2 + t) * (2 + t)) else 0)).sum := rfl
  rw [hcomp1] at hid1
  rw [hcomp2, hcomp3] at hid2
  omega

/-! ### Section 4: Asymptotic proof (`n ≥ 820`) via 3-to-1 `theta` and pigeonhole injections -/

/-! #### 4A: The 3-to-1 all-parts `-2` shift injection `theta` -/

def thetaMap (a c : Nat) (l : List Nat) : List Nat :=
  l.map (· - 2) ++ List.replicate (2 * l.length + a - c) 1

def thetaInv (a c : Nat) (μ : List Nat) : List Nat :=
  (μ.take ((μ.length + c - a) / 3)).map (· + 2)

theorem sum_map_sub2 {l : List Nat} (h : ∀ x ∈ l, 2 ≤ x) :
    (l.map (· - 2)).sum + 2 * l.length = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : 2 ≤ a := h a (by simp)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem thetaMap_mem {n a c k0 : Nat} {l : List Nat}
    (hac : a ≤ c) (hcn : c ≤ n) (hk0 : c ≤ 2 * k0 + a)
    (hl : l ∈ oddPart3GeList k0 (n - a)) :
    thetaMap a c l ∈ oddPartList (n - c) ∧
    (thetaMap a c l).length = 3 * l.length + a - c ∧
    thetaInv a c (thetaMap a c l) = l := by
  rw [mem_oddPart3GeList_iff] at hl
  rcases hl with ⟨⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hge3⟩, hlen⟩
  have hge2 : ∀ x ∈ l, 2 ≤ x := fun x hx => by have := hge3 x hx; omega
  have hsub_sum := sum_map_sub2 hge2
  have hones_ge : c ≤ 2 * l.length + a := by omega
  have hlen_eq : (thetaMap a c l).length = 3 * l.length + a - c := by
    unfold thetaMap
    rw [List.length_append, List.length_map, List.length_replicate]
    omega
  refine ⟨?_, hlen_eq, ?_⟩
  · rw [mem_oddPartList_iff]
    unfold thetaMap
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨?_, List.pairwise_replicate.mpr (Or.inr (Nat.le_refl 1)), ?_⟩
      · rw [List.pairwise_map]
        exact hpw.imp (fun h => by omega)
      · intro x hx y hy
        rw [List.mem_map] at hx
        rcases hx with ⟨z, hz, rfl⟩
        have hz3 := hge3 z hz
        have hy1 := (List.mem_replicate.mp hy).2
        omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_map] at hx; rcases hx with ⟨z, hz, rfl⟩; have := hge3 z hz; omega
      · have := (List.mem_replicate.mp hx).2; omega
    · rw [List.sum_append, sum_replicate_one2]; omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_map] at hx; rcases hx with ⟨z, hz, rfl⟩
        have := hge3 z hz; have := hodd z hz; omega
      · have := (List.mem_replicate.mp hx).2; omega
  · unfold thetaInv
    rw [hlen_eq]
    have hk_rec : (3 * l.length + a - c + c - a) / 3 = l.length := by omega
    rw [hk_rec]
    unfold thetaMap
    have htake : (l.map (· - 2) ++ List.replicate (2 * l.length + a - c) 1).take l.length = l.map (· - 2) := by
      rw [List.take_left' (List.length_map (f := (· - 2)))]
    rw [htake, List.map_map]
    have hmap_id : l.map ((· + 2) ∘ (· - 2)) = l.map id := by
      apply List.map_congr_left
      intro x hx
      have := hge3 x hx; dsimp only [Function.comp_def, id]; omega
    rw [hmap_id, List.map_id]

theorem theta_three_colors (n c a0 a1 a2 k0 k1 k2 : Nat)
    (ha0 : a0 ≤ c) (ha1 : a1 ≤ c) (ha2 : a2 ≤ c) (hcn : c ≤ n)
    (hk0 : c ≤ 2 * k0 + a0) (hk1 : c ≤ 2 * k1 + a1) (hk2 : c ≤ 2 * k2 + a2)
    (h01 : a0 % 3 ≠ a1 % 3) (h02 : a0 % 3 ≠ a2 % 3) (h12 : a1 % 3 ≠ a2 % 3) :
    qoGe k0 (n - a0) + qoGe k1 (n - a1) + qoGe k2 (n - a2) ≤ po (n - c) := by
  let src : List (Nat × List Nat) :=
    (oddPart3GeList k0 (n - a0)).map (fun l => (0, l)) ++
    (oddPart3GeList k1 (n - a1)).map (fun l => (1, l)) ++
    (oddPart3GeList k2 (n - a2)).map (fun l => (2, l))
  have hsrc_len : src.length = qoGe k0 (n - a0) + qoGe k1 (n - a1) + qoGe k2 (n - a2) := by
    simp [src, qoGe]; omega
  rw [← hsrc_len]
  unfold po
  have hsrc_nd : src.Nodup := by
    dsimp only [src]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact (nodup_oddPart3GeList k0 (n - a0)).imp (fun hne heq => hne (Prod.mk.inj heq).2)
    · rw [List.Nodup, List.pairwise_map]
      exact (nodup_oddPart3GeList k1 (n - a1)).imp (fun hne heq => hne (Prod.mk.inj heq).2)
    · intro x hx y hy hxy; subst hxy
      rw [List.mem_map] at hx hy; rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, heq⟩; cases heq
    · rw [List.Nodup, List.pairwise_map]
      exact (nodup_oddPart3GeList k2 (n - a2)).imp (fun hne heq => hne (Prod.mk.inj heq).2)
    · intro x hx y hy hxy; subst hxy
      rw [List.mem_map] at hy; rcases hy with ⟨_, _, rfl⟩
      rw [List.mem_append] at hx
      rcases hx with hx | hx <;> (rw [List.mem_map] at hx; rcases hx with ⟨_, _, heq⟩; cases heq)
  let f : Nat × List Nat → List Nat := fun p =>
    match p.1 with
    | 0 => thetaMap a0 c p.2
    | 1 => thetaMap a1 c p.2
    | _ => thetaMap a2 c p.2
  apply length_le_of_inj_on_nodup f hsrc_nd (nodup_oddPartList (n - c))
  · intro p hp
    dsimp only [src] at hp
    rw [List.mem_append, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · rw [List.mem_map] at hp; rcases hp with ⟨l, hl, rfl⟩
      exact (thetaMap_mem ha0 hcn hk0 hl).1
    · rw [List.mem_map] at hp; rcases hp with ⟨l, hl, rfl⟩
      exact (thetaMap_mem ha1 hcn hk1 hl).1
    · rw [List.mem_map] at hp; rcases hp with ⟨l, hl, rfl⟩
      exact (thetaMap_mem ha2 hcn hk2 hl).1
  · intro p1 hp1 p2 hp2 heq
    dsimp only [src] at hp1 hp2
    rw [List.mem_append, List.mem_append] at hp1 hp2
    have hlen_eq : (f p1).length = (f p2).length := congrArg List.length heq
    rcases hp1 with (hp1 | hp1) | hp1 <;> rw [List.mem_map] at hp1 <;> rcases hp1 with ⟨l1, hl1, rfl⟩ <;>
    rcases hp2 with (hp2 | hp2) | hp2 <;> rw [List.mem_map] at hp2 <;> rcases hp2 with ⟨l2, hl2, rfl⟩
    · have m1 := thetaMap_mem ha0 hcn hk0 hl1
      have m2 := thetaMap_mem ha0 hcn hk0 hl2
      have : l1 = l2 := by have := congrArg (thetaInv a0 c) heq; simp only [f] at this; rw [m1.2.2, m2.2.2] at this; exact this
      subst this; rfl
    · have m1 := thetaMap_mem ha0 hcn hk0 hl1; have m2 := thetaMap_mem ha1 hcn hk1 hl2
      have hge1 : c ≤ 3 * l1.length + a0 := by have := (mem_oddPart3GeList_iff k0 (n - a0) l1).mp hl1; omega
      have hge2 : c ≤ 3 * l2.length + a1 := by have := (mem_oddPart3GeList_iff k1 (n - a1) l2).mp hl2; omega
      simp only [f] at hlen_eq; rw [m1.2.1, m2.2.1] at hlen_eq; omega
    · have m1 := thetaMap_mem ha0 hcn hk0 hl1; have m2 := thetaMap_mem ha2 hcn hk2 hl2
      have hge1 : c ≤ 3 * l1.length + a0 := by have := (mem_oddPart3GeList_iff k0 (n - a0) l1).mp hl1; omega
      have hge2 : c ≤ 3 * l2.length + a2 := by have := (mem_oddPart3GeList_iff k2 (n - a2) l2).mp hl2; omega
      simp only [f] at hlen_eq; rw [m1.2.1, m2.2.1] at hlen_eq; omega
    · have m1 := thetaMap_mem ha1 hcn hk1 hl1; have m2 := thetaMap_mem ha0 hcn hk0 hl2
      have hge1 : c ≤ 3 * l1.length + a1 := by have := (mem_oddPart3GeList_iff k1 (n - a1) l1).mp hl1; omega
      have hge2 : c ≤ 3 * l2.length + a0 := by have := (mem_oddPart3GeList_iff k0 (n - a0) l2).mp hl2; omega
      simp only [f] at hlen_eq; rw [m1.2.1, m2.2.1] at hlen_eq; omega
    · have m1 := thetaMap_mem ha1 hcn hk1 hl1
      have m2 := thetaMap_mem ha1 hcn hk1 hl2
      have : l1 = l2 := by have := congrArg (thetaInv a1 c) heq; simp only [f] at this; rw [m1.2.2, m2.2.2] at this; exact this
      subst this; rfl
    · have m1 := thetaMap_mem ha1 hcn hk1 hl1; have m2 := thetaMap_mem ha2 hcn hk2 hl2
      have hge1 : c ≤ 3 * l1.length + a1 := by have := (mem_oddPart3GeList_iff k1 (n - a1) l1).mp hl1; omega
      have hge2 : c ≤ 3 * l2.length + a2 := by have := (mem_oddPart3GeList_iff k2 (n - a2) l2).mp hl2; omega
      simp only [f] at hlen_eq; rw [m1.2.1, m2.2.1] at hlen_eq; omega
    · have m1 := thetaMap_mem ha2 hcn hk2 hl1; have m2 := thetaMap_mem ha0 hcn hk0 hl2
      have hge1 : c ≤ 3 * l1.length + a2 := by have := (mem_oddPart3GeList_iff k2 (n - a2) l1).mp hl1; omega
      have hge2 : c ≤ 3 * l2.length + a0 := by have := (mem_oddPart3GeList_iff k0 (n - a0) l2).mp hl2; omega
      simp only [f] at hlen_eq; rw [m1.2.1, m2.2.1] at hlen_eq; omega
    · have m1 := thetaMap_mem ha2 hcn hk2 hl1; have m2 := thetaMap_mem ha1 hcn hk1 hl2
      have hge1 : c ≤ 3 * l1.length + a2 := by have := (mem_oddPart3GeList_iff k2 (n - a2) l1).mp hl1; omega
      have hge2 : c ≤ 3 * l2.length + a1 := by have := (mem_oddPart3GeList_iff k1 (n - a1) l2).mp hl2; omega
      simp only [f] at hlen_eq; rw [m1.2.1, m2.2.1] at hlen_eq; omega
    · have m1 := thetaMap_mem ha2 hcn hk2 hl1
      have m2 := thetaMap_mem ha2 hcn hk2 hl2
      have : l1 = l2 := by have := congrArg (thetaInv a2 c) heq; simp only [f] at this; rw [m1.2.2, m2.2.2] at this; exact this
      subst this; rfl

theorem theta_one_color_lt (n c a k0 : Nat)
    (hac : a ≤ c) (hcn : c + 2 ≤ n) (hk0 : c ≤ 2 * k0 + a) (hlen_gt : c + 2 < 3 * k0 + a) :
    qoGe k0 (n - a) < po (n - c) := by
  let w : List Nat := if (n - c) % 2 = 1 then [n - c] else [n - c - 1, 1]
  unfold qoGe po
  apply length_lt_of_inj_on_nodup (thetaMap a c) w
    (nodup_oddPart3GeList k0 (n - a)) (nodup_oddPartList (n - c))
  · intro l hl; exact (thetaMap_mem hac (by omega) hk0 hl).1
  · intro l1 hl1 l2 hl2 heq
    have m1 := thetaMap_mem hac (by omega) hk0 hl1
    have m2 := thetaMap_mem hac (by omega) hk0 hl2
    have := congrArg (thetaInv a c) heq
    rw [m1.2.2, m2.2.2] at this; exact this
  · rw [mem_oddPartList_iff]
    dsimp only [w]
    split
    · next hodd =>
      refine ⟨⟨by simp, fun x hx => by simp at hx; omega, by simp⟩,
              fun x hx => by simp at hx; omega⟩
    · next hev =>
      refine ⟨⟨by simp; omega, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega, by simp; omega⟩,
              fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega⟩
  · intro l hl heq
    have m := thetaMap_mem hac (by omega) hk0 hl
    have hl_len : k0 ≤ l.length := ((mem_oddPart3GeList_iff k0 (n - a) l).mp hl).2
    have hw_len : w.length ≤ 2 := by dsimp only [w]; split <;> simp
    have hlen := congrArg List.length heq
    rw [m.2.1] at hlen
    omega

/-! #### 4B: Small-length pigeonhole gap-subtraction injection -/

def weightedGapSum : List Nat → Nat → Nat
  | [], _ => 0
  | [x], idx => idx * (x - 3)
  | x :: y :: tl, idx => idx * (x - y) + weightedGapSum (y :: tl) (idx + 1)

theorem weightedGapSum_eq (l : List Nat) (idx : Nat)
    (hpw : l.Pairwise (· ≥ ·)) (hge3 : ∀ x ∈ l, 3 ≤ x) :
    weightedGapSum l (idx + 1) + 3 * l.length =
      l.sum + idx * (match l with | [] => 0 | x :: _ => x - 3) := by
  induction l generalizing idx with
  | nil => simp [weightedGapSum]
  | cons a tl ih =>
    cases tl with
    | nil =>
      have ha3 : 3 ≤ a := hge3 a (by simp)
      simp only [weightedGapSum, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
        Nat.add_mul, Nat.one_mul]
      omega
    | cons b tl' =>
      have hpw_c := List.pairwise_cons.mp hpw
      have hab : a ≥ b := hpw_c.1 b (by simp)
      have hb3 : 3 ≤ b := hge3 b (by simp)
      have hrec := ih (idx + 1) hpw_c.2 (fun x hx => hge3 x (List.mem_cons_of_mem _ hx))
      simp only [weightedGapSum, List.length_cons, List.sum_cons] at hrec ⊢
      have hmul : (idx + 1) * (a - b) + (idx + 1) * (b - 3) = (idx + 1) * (a - 3) := by
        rw [← Nat.mul_add]; congr 1; omega
      have hmul2 : (idx + 1) * (a - 3) = idx * (a - 3) + (a - 3) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

def needGap (diff delta j : Nat) : Nat :=
  let D := (diff + delta) / 2 + (j - 1)
  2 * ((D + j - 1) / j)

def findGoodIdxAux (diff delta : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | [x], j => if needGap diff delta j ≤ x - 3 then some j else none
  | x :: y :: tl, j =>
    if needGap diff delta j ≤ x - y then some j
    else findGoodIdxAux diff delta (y :: tl) (j + 1)

theorem even_lt_needGap_bound {diff delta j gap : Nat}
    (hdiff : 1 ≤ diff) (heven_d : (diff + delta) % 2 = 0)
    (hj : 1 ≤ j) (hgap_even : gap % 2 = 0)
    (hlt : ¬ needGap diff delta j ≤ gap) :
    j * gap ≤ diff + delta + 2 * (j - 1) - 2 := by
  unfold needGap at hlt
  dsimp only at hlt
  generalize hD_def : (diff + delta) / 2 + (j - 1) = D at hlt
  have hD_pos : 1 ≤ D := by omega
  have hhalf : gap / 2 + 1 ≤ (D + j - 1) / j := by omega
  have hq : (D + j - 1) / j = (D - 1) / j + 1 := by
    have h1 : D + j - 1 = (D - 1) + j := by omega
    rw [h1, Nat.add_div_right _ (by omega)]
  have hdiv_le : gap / 2 ≤ (D - 1) / j := by omega
  have hmul : j * (gap / 2) ≤ D - 1 := by
    have := Nat.mul_le_mul_left j hdiv_le
    have hdm := Nat.mul_div_le (D - 1) j
    omega
  have hjgap : j * gap = 2 * (j * (gap / 2)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 j, Nat.mul_assoc]
    congr 1; omega
  have h2D : 2 * D = diff + delta + 2 * (j - 1) := by omega
  omega

theorem weightedGapSum_le_of_none (diff delta : Nat)
    (hdiff : 1 ≤ diff) (heven_d : (diff + delta) % 2 = 0)
    (l : List Nat) (idx : Nat) (hidx : 1 ≤ idx)
    (hodd : ∀ x ∈ l, x % 2 = 1) (hge3 : ∀ x ∈ l, 3 ≤ x)
    (hnone : findGoodIdxAux diff delta l idx = none) :
    weightedGapSum l idx ≤
      l.length * (diff + delta - 2) + 2 * (idx - 1) * l.length + l.length * (l.length - 1) := by
  induction l generalizing idx with
  | nil => simp [weightedGapSum]
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [findGoodIdxAux] at hnone
      split at hnone
      · cases hnone
      · next hlt =>
        have ha_odd := hodd a (by simp)
        have ha3 := hge3 a (by simp)
        have hgap_ev : (a - 3) % 2 = 0 := by omega
        have hb := even_lt_needGap_bound hdiff heven_d hidx hgap_ev hlt
        simp only [weightedGapSum, List.length_cons, List.length_nil]
        omega
    | cons b tl' =>
      simp only [findGoodIdxAux] at hnone
      split at hnone
      · cases hnone
      · next hlt =>
        have ha_odd := hodd a (by simp)
        have hb_odd := hodd b (by simp)
        have hgap_ev : (a - b) % 2 = 0 := by omega
        have hb := even_lt_needGap_bound hdiff heven_d hidx hgap_ev hlt
        have hrec := ih (idx + 1) (by omega)
          (fun x hx => hodd x (List.mem_cons_of_mem _ hx))
          (fun x hx => hge3 x (List.mem_cons_of_mem _ hx)) hnone
        simp only [weightedGapSum, List.length_cons] at hrec ⊢
        have hk1 : tl'.length + 1 + 1 - 1 = tl'.length + 1 := by omega
        have hk2 : tl'.length + 1 - 1 = tl'.length := by omega
        have hmul1 : (tl'.length + 1 + 1) * (diff + delta - 2) =
            (tl'.length + 1) * (diff + delta - 2) + (diff + delta - 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hmul2 : 2 * idx * (tl'.length + 1) =
            2 * (idx - 1) * (tl'.length + 1) + 2 * (tl'.length + 1) := by
          have : 2 * idx = 2 * (idx - 1) + 2 := by omega
          rw [this, Nat.add_mul]
        have hmul3 : 2 * (idx - 1) * (tl'.length + 1 + 1) =
            2 * (idx - 1) * (tl'.length + 1) + 2 * (idx - 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        have hmul4 : (tl'.length + 1 + 1) * (tl'.length + 1) =
            (tl'.length + 1) * tl'.length + 2 * (tl'.length + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (tl'.length + 1) tl'.length]
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hk1] at *
        rw [hk2] at hrec
        have hidx1 : idx + 1 - 1 = idx := by omega
        rw [hidx1] at hrec
        omega

theorem findGoodIdx_some_props {diff delta : Nat} {l : List Nat} {idx j : Nat}
    (h : findGoodIdxAux diff delta l idx = some j) :
    idx ≤ j ∧ j < idx + l.length ∧
    needGap diff delta j ≤
      l[j - idx]! - (if j - idx + 1 < l.length then l[j - idx + 1]! else 3) := by
  induction l generalizing idx with
  | nil => simp [findGoodIdxAux] at h
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [findGoodIdxAux] at h
      split at h
      · next hge =>
        have hj : idx = j := Option.some.inj h
        subst hj
        simp [hge]
      · cases h
    | cons b tl' =>
      simp only [findGoodIdxAux] at h
      split at h
      · next hge =>
        have hj : idx = j := Option.some.inj h
        subst hj
        simp [hge]
      · next hlt =>
        have hrec := ih h
        have hlt_j : idx < j := by omega
        have hsub1 : j - idx = (j - (idx + 1)) + 1 := by omega
        refine ⟨by omega, ?_, ?_⟩
        · simp only [List.length_cons] at hrec ⊢; omega
        · rw [hsub1]
          simp only [List.length_cons, List.getElem!_cons_succ]
          by_cases hlt2 : j - (idx + 1) + 1 < tl'.length + 1
          · have hlt3 : j - (idx + 1) + 1 + 1 < tl'.length + 1 + 1 := by omega
            simp only [hlt3, ↓reduceIte]
            have := hrec.2.2
            simp only [List.length_cons, hlt2, ↓reduceIte] at this
            exact this
          · have hlt3 : ¬ (j - (idx + 1) + 1 + 1 < tl'.length + 1 + 1) := by omega
            simp only [hlt3, ↓reduceIte]
            have := hrec.2.2
            simp only [List.length_cons, hlt2, ↓reduceIte] at this
            exact this

def subPrefix : Nat → Nat → Nat → List Nat → List Nat
  | 0, 0, _, l => l
  | 0, m2 + 1, q, x :: tl => (x - (2 * q + 2)) :: subPrefix 0 m2 q tl
  | m1 + 1, m2, q, x :: tl => (x - 2 * q) :: subPrefix m1 m2 q tl
  | _, _, _, [] => []

def addPrefix : Nat → Nat → Nat → List Nat → List Nat
  | 0, 0, _, l => l
  | 0, m2 + 1, q, x :: tl => (x + (2 * q + 2)) :: addPrefix 0 m2 q tl
  | m1 + 1, m2, q, x :: tl => (x + 2 * q) :: addPrefix m1 m2 q tl
  | _, _, _, [] => []

theorem subPrefix_props :
    ∀ (m1 m2 q : Nat) (l : List Nat),
      m1 + m2 ≤ l.length →
      l.Pairwise (· ≥ ·) →
      (∀ x ∈ l, x % 2 = 1) →
      (∀ x ∈ l, 3 ≤ x) →
      (if m1 + m2 = 0 then True
       else (if m2 = 0 then 2 * q else 2 * q + 2) ≤
         l[m1 + m2 - 1]! - (if m1 + m2 < l.length then l[m1 + m2]! else 3)) →
      (subPrefix m1 m2 q l).Pairwise (· ≥ ·) ∧
      (∀ y ∈ subPrefix m1 m2 q l, y % 2 = 1) ∧
      (∀ y ∈ subPrefix m1 m2 q l, 3 ≤ y) ∧
      (subPrefix m1 m2 q l).sum + 2 * (m1 * q + m2 * (q + 1)) = l.sum ∧
      (subPrefix m1 m2 q l).length = l.length ∧
      addPrefix m1 m2 q (subPrefix m1 m2 q l) = l
  | 0, 0, q, l, _, hpw, hodd, hge3, _ => by
    unfold subPrefix addPrefix
    exact ⟨hpw, hodd, hge3, by simp, rfl, rfl⟩
  | 0, m2 + 1, q, [], hlen, _, _, _, _ => by simp at hlen
  | 0, m2 + 1, q, a :: tl, hlen, hpw, hodd, hge3, hgap => by
    have hpw_c := List.pairwise_cons.mp hpw
    have ha_odd := hodd a (by simp)
    have ha3 := hge3 a (by simp)
    cases m2 with
    | zero =>
      simp only [Nat.zero_add, List.length_cons, Nat.one_ne_zero,
        ↓reduceIte, Nat.sub_self, List.getElem!_cons_zero] at hgap
      have ha_sub_ge_tl : ∀ y ∈ tl, a - (2 * q + 2) ≥ y := by
        cases tl with
        | nil => simp
        | cons b tl' =>
          intro y hy
          have hlt1 : 1 < (b :: tl').length + 1 := by simp
          simp only [hlt1, ↓reduceIte] at hgap
          have hget1 : (a :: b :: tl')[1]! = b := rfl
          rw [hget1] at hgap
          have hab : a ≥ b := hpw_c.1 b (by simp)
          have hby : b ≥ y := by
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy'; exact Nat.le_refl _; exact (List.pairwise_cons.mp hpw_c.2).1 y hy'
          omega
      have ha_sub_ge3 : 3 ≤ a - (2 * q + 2) := by
        cases tl with
        | nil => simp at hgap; omega
        | cons b tl' =>
          have hb3 : 3 ≤ b := hge3 b (by simp)
          have := ha_sub_ge_tl b (by simp)
          omega
      simp only [subPrefix, addPrefix, Nat.zero_mul, Nat.zero_add, Nat.one_mul,
        List.pairwise_cons, List.sum_cons, List.length_cons]
      refine ⟨⟨ha_sub_ge_tl, hpw_c.2⟩, ?_, ?_, ?_, trivial, ?_⟩
      · intro y hy; simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'; omega; exact hodd y (List.mem_cons_of_mem _ hy')
      · intro y hy; simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'; exact ha_sub_ge3; exact hge3 y (List.mem_cons_of_mem _ hy')
      · omega
      · congr 1; omega
    | succ m2' =>
      have hgap_tl : (if 0 + (m2' + 1) = 0 then True
          else (if m2' + 1 = 0 then 2 * q else 2 * q + 2) ≤
            tl[0 + (m2' + 1) - 1]! - (if 0 + (m2' + 1) < tl.length then tl[0 + (m2' + 1)]! else 3)) := by
        simp only [Nat.zero_add, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hgap ⊢
        have hidx1 : (a :: tl)[m2' + 1]! = tl[m2']! := List.getElem!_cons_succ
        have hidx2 : (a :: tl)[m2' + 1 + 1]! = tl[m2' + 1]! := List.getElem!_cons_succ
        have hcmp : (m2' + 1 + 1 < (a :: tl).length) ↔ (m2' + 1 < tl.length) := by simp
        by_cases hlt : m2' + 1 < tl.length
        · have hlt' : m2' + 1 + 1 < (a :: tl).length := hcmp.mpr hlt
          simp only [hlt', ↓reduceIte, hidx2] at hgap
          simp only [hlt, ↓reduceIte]; exact hgap
        · have hlt' : ¬ (m2' + 1 + 1 < (a :: tl).length) := fun h => hlt (hcmp.mp h)
          simp only [hlt', ↓reduceIte] at hgap
          simp only [hlt, ↓reduceIte]; exact hgap
      have hrec := subPrefix_props 0 (m2' + 1) q tl (by simp at hlen; omega) hpw_c.2
        (fun x hx => hodd x (List.mem_cons_of_mem _ hx))
        (fun x hx => hge3 x (List.mem_cons_of_mem _ hx)) hgap_tl
      cases tl with
      | nil => simp at hlen
      | cons b tl' =>
        have hab : a ≥ b := hpw_c.1 b (by simp)
        have hb_sub3 : 3 ≤ b - (2 * q + 2) := hrec.2.2.1 _ (by simp [subPrefix])
        have ha_ge_all : ∀ y ∈ subPrefix 0 (m2' + 1) q (b :: tl'), a - (2 * q + 2) ≥ y := by
          intro y hy
          simp only [subPrefix, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · omega
          · have hpw_rec := List.pairwise_cons.mp hrec.1
            have := hpw_rec.1 y hy'; omega
        have hrec_pw := hrec.1
        have hrec_odd := hrec.2.1
        have hrec_ge3 := hrec.2.2.1
        have hrec_sum := hrec.2.2.2.1
        have hrec_len := hrec.2.2.2.2.1
        have hrec_inv := hrec.2.2.2.2.2
        have hsp_eq : subPrefix 0 (m2' + 2) q (a :: b :: tl') =
            (a - (2 * q + 2)) :: subPrefix 0 (m2' + 1) q (b :: tl') := rfl
        have hap_eq : addPrefix 0 (m2' + 2) q ((a - (2 * q + 2)) :: subPrefix 0 (m2' + 1) q (b :: tl')) =
            (a - (2 * q + 2) + (2 * q + 2)) :: addPrefix 0 (m2' + 1) q (subPrefix 0 (m2' + 1) q (b :: tl')) := rfl
        rw [hsp_eq, hap_eq]
        refine ⟨List.pairwise_cons.mpr ⟨ha_ge_all, hrec_pw⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro y hy; simp only [List.mem_cons] at hy
          rcases hy with rfl | hy'; omega; exact hrec_odd y hy'
        · intro y hy; simp only [List.mem_cons] at hy
          rcases hy with rfl | hy'; omega; exact hrec_ge3 y hy'
        · simp only [List.sum_cons, Nat.zero_mul, Nat.zero_add] at hrec_sum ⊢
          have hmul : (m2' + 1 + 1) * (q + 1) = (m2' + 1) * (q + 1) + (q + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · simp only [List.length_cons]; rw [hrec_len]; rfl
        · rw [hrec_inv]; congr 1; omega
  | m1 + 1, m2, q, [], hlen, _, _, _, _ => by simp at hlen
  | m1 + 1, m2, q, a :: tl, hlen, hpw, hodd, hge3, hgap => by
    have hpw_c := List.pairwise_cons.mp hpw
    have ha_odd := hodd a (by simp)
    have ha3 := hge3 a (by simp)
    cases hm : m1 + m2 with
    | zero =>
      have hm1 : m1 = 0 := by omega
      have hm2 : m2 = 0 := by omega
      subst hm1; subst hm2
      simp only [Nat.add_zero, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, List.getElem!_cons_zero] at hgap
      have ha_sub_ge_tl : ∀ y ∈ tl, a - 2 * q ≥ y := by
        cases tl with
        | nil => simp
        | cons b tl' =>
          intro y hy
          have hlt1 : 1 < (a :: b :: tl').length := by simp
          simp only [hlt1, ↓reduceIte] at hgap
          have hget1 : (a :: b :: tl')[1]! = b := rfl
          rw [hget1] at hgap
          have hab : a ≥ b := hpw_c.1 b (by simp)
          have hby : b ≥ y := by
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy'; exact Nat.le_refl _; exact (List.pairwise_cons.mp hpw_c.2).1 y hy'
          omega
      have ha_sub_ge3 : 3 ≤ a - 2 * q := by
        cases tl with
        | nil => simp at hgap; omega
        | cons b tl' =>
          have hb3 : 3 ≤ b := hge3 b (by simp)
          have := ha_sub_ge_tl b (by simp); omega
      simp only [subPrefix, addPrefix, Nat.zero_mul, Nat.add_zero,
        List.pairwise_cons, List.sum_cons, List.length_cons]
      refine ⟨⟨ha_sub_ge_tl, hpw_c.2⟩, ?_, ?_, ?_, trivial, ?_⟩
      · intro y hy; simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'; omega; exact hodd y (List.mem_cons_of_mem _ hy')
      · intro y hy; simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'; exact ha_sub_ge3; exact hge3 y (List.mem_cons_of_mem _ hy')
      · omega
      · congr 1; omega
    | succ k =>
      have hgap_tl : (if m1 + m2 = 0 then True
          else (if m2 = 0 then 2 * q else 2 * q + 2) ≤
            tl[m1 + m2 - 1]! - (if m1 + m2 < tl.length then tl[m1 + m2]! else 3)) := by
        have hne1 : m1 + 1 + m2 ≠ 0 := by omega
        have hne2 : m1 + m2 ≠ 0 := by omega
        simp only [hne1, hne2, ↓reduceIte] at hgap ⊢
        have hidx1 : (a :: tl)[m1 + 1 + m2 - 1]! = tl[m1 + m2 - 1]! := by
          have : m1 + 1 + m2 - 1 = (m1 + m2 - 1) + 1 := by omega
          rw [this]; exact List.getElem!_cons_succ
        have hidx2 : (a :: tl)[m1 + 1 + m2]! = tl[m1 + m2]! := by
          have : m1 + 1 + m2 = (m1 + m2) + 1 := by omega
          rw [this]; exact List.getElem!_cons_succ
        have hcmp : (m1 + 1 + m2 < (a :: tl).length) ↔ (m1 + m2 < tl.length) := by
          simp only [List.length_cons]; omega
        by_cases hlt : m1 + m2 < tl.length
        · have hlt' : m1 + 1 + m2 < (a :: tl).length := hcmp.mpr hlt
          simp only [hlt', ↓reduceIte, hidx1, hidx2] at hgap
          simp only [hlt, ↓reduceIte]; exact hgap
        · have hlt' : ¬ (m1 + 1 + m2 < (a :: tl).length) := fun h => hlt (hcmp.mp h)
          simp only [hlt', ↓reduceIte, hidx1] at hgap
          simp only [hlt, ↓reduceIte]; exact hgap
      have hrec := subPrefix_props m1 m2 q tl (by simp at hlen; omega) hpw_c.2
        (fun x hx => hodd x (List.mem_cons_of_mem _ hx))
        (fun x hx => hge3 x (List.mem_cons_of_mem _ hx)) hgap_tl
      cases tl with
      | nil => simp at hlen; omega
      | cons b tl' =>
        have hab : a ≥ b := hpw_c.1 b (by simp)
        have hhead_le : ∀ y ∈ subPrefix m1 m2 q (b :: tl'), y ≤ b - 2 * q := by
          intro y hy
          cases hm1 : m1 with
          | zero =>
            cases hm2 : m2 with
            | zero => omega
            | succ m2' =>
              rw [hm1, hm2] at hy hrec
              simp only [subPrefix, List.mem_cons] at hy
              rcases hy with rfl | hy'
              · omega
              · have := (List.pairwise_cons.mp hrec.1).1 y hy'; omega
          | succ m1' =>
            rw [hm1] at hy hrec
            simp only [subPrefix, List.mem_cons] at hy
            rcases hy with rfl | hy'
            · exact Nat.le_refl _
            · have := (List.pairwise_cons.mp hrec.1).1 y hy'; omega
        have hb_sub3 : 3 ≤ b - 2 * q := by
          have hmem : (subPrefix m1 m2 q (b :: tl')).head? ≠ none := by
            have hl := hrec.2.2.2.2.1; cases hsp : subPrefix m1 m2 q (b :: tl') <;> simp [hsp] at hl ⊢
          cases hsp : subPrefix m1 m2 q (b :: tl') with
          | nil => exact absurd (by simp [hsp]) hmem
          | cons y0 _ =>
            have hy3 : 3 ≤ y0 := hrec.2.2.1 y0 (by rw [hsp]; simp)
            have hyle := hhead_le y0 (by rw [hsp]; simp)
            omega
        have ha_ge_all : ∀ y ∈ subPrefix m1 m2 q (b :: tl'), a - 2 * q ≥ y := fun y hy => by
          have := hhead_le y hy; omega
        simp only [subPrefix, addPrefix, List.pairwise_cons, List.sum_cons, List.length_cons] at hrec ⊢
        refine ⟨⟨ha_ge_all, hrec.1⟩, ?_, ?_, ?_, by omega, ?_⟩
        · intro y hy; simp only [List.mem_cons] at hy
          rcases hy with rfl | hy'; omega; exact hrec.2.1 y hy'
        · intro y hy; simp only [List.mem_cons] at hy
          rcases hy with rfl | hy'; omega; exact hrec.2.2.1 y hy'
        · have hmul : (m1 + 1) * q = m1 * q + q := by rw [Nat.add_mul, Nat.one_mul]
          have := hrec.2.2.2.1; omega
        · congr 1
          · omega
          · exact hrec.2.2.2.2.2

def pigeonholeFwd (a c : Nat) (l : List Nat) : List Nat :=
  let diff := c - a
  let delta := diff % 2
  match findGoodIdxAux diff delta l 1 with
  | none => []
  | some j =>
    let t := 2 * (j - 1) + delta
    let D := (diff + t) / 2
    let q := D / j
    let r := D % j
    subPrefix (j - r) r q l ++ List.replicate t 1

def pigeonholeInv (a c : Nat) (μ : List Nat) : List Nat :=
  let diff := c - a
  let delta := diff % 2
  let u := μ.filter (fun x => decide (3 ≤ x))
  let t := μ.count 1
  let j := (t - delta) / 2 + 1
  let D := (diff + t) / 2
  let q := D / j
  let r := D % j
  addPrefix (j - r) r q u

theorem card_qoLeK_le_po (a c K n : Nat) (hac : a < c) (hK : 1 ≤ K)
    (hn : a + K * (c - a + (c - a) % 2) + K * K < n) :
    qoLeK K (n - a) ≤ po (n - c) := by
  let diff := c - a
  let delta := diff % 2
  have hdiff : 1 ≤ diff := by omega
  have heven_d : (diff + delta) % 2 = 0 := by omega
  have hcn : c ≤ n := by
    have : 1 * diff ≤ K * (diff + delta) := Nat.mul_le_mul hK (by omega)
    dsimp only [diff, delta] at this
    omega
  unfold qoLeK po
  have hprops_each : ∀ l ∈ oddPart3LeKList K (n - a),
      pigeonholeFwd a c l ∈ oddPartList (n - c) ∧ pigeonholeInv a c (pigeonholeFwd a c l) = l := by
    intro l hl
    rw [mem_oddPart3LeKList_iff] at hl
    rcases hl with ⟨⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hge3⟩, hlenK⟩
    have hl_ne : l ≠ [] := by
      intro h; subst h; simp at hsum; omega
    have hgood : ∃ j, findGoodIdxAux diff delta l 1 = some j := by
      cases hfind : findGoodIdxAux diff delta l 1 with
      | some j => exact ⟨j, rfl⟩
      | none =>
        have hwg := weightedGapSum_eq l 0 hpw hge3
        have hle := weightedGapSum_le_of_none diff delta hdiff heven_d l 1 (by omega) hodd hge3 hfind
        simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.sub_self, Nat.mul_zero,
          Nat.zero_mul] at hwg hle
        rw [hsum] at hwg
        have hkl1 : l.length * (diff + delta) ≤ K * (diff + delta) := Nat.mul_le_mul_right _ hlenK
        have hkl2 : l.length * l.length ≤ K * K := Nat.mul_le_mul hlenK hlenK
        have hkl3 : l.length * (diff + delta - 2) + l.length * (l.length - 1) + 3 * l.length ≤
            l.length * (diff + delta) + l.length * l.length := by
          have : l.length * (diff + delta - 2) + 2 * l.length = l.length * (diff + delta) := by
            rw [Nat.mul_comm 2 l.length, ← Nat.mul_add]; congr 1; omega
          have : l.length * (l.length - 1) + l.length = l.length * l.length := by
            cases hl0 : l.length with
            | zero => simp
            | succ m => simp only [Nat.add_sub_cancel]; rw [Nat.mul_add, Nat.mul_one]
          omega
        dsimp only [diff, delta] at hkl1 hkl3 hle
        omega
    rcases hgood with ⟨j, hj_find⟩
    have hj_props := findGoodIdx_some_props hj_find
    have hj1 : 1 ≤ j := hj_props.1
    have hj_le : j ≤ l.length := by omega
    let t := 2 * (j - 1) + delta
    let D := (diff + t) / 2
    let q := D / j
    let r := D % j
    have hD_eq : D = (diff + delta) / 2 + (j - 1) := by dsimp only [D, t]; omega
    have h2D : 2 * D = diff + t := by dsimp only [D, t]; omega
    have hr_lt : r < j := Nat.mod_lt D (by omega)
    have hqr_sum : (j - r) * q + r * (q + 1) = D := by
      have hdm : q * j + r = D := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod D j
      have h1 : (j - r) * q + r * q = j * q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hr_lt)]
      rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, h1, Nat.mul_comm j q]
      exact hdm
    have hgap_cond : (if (j - r) + r = 0 then True
        else (if r = 0 then 2 * q else 2 * q + 2) ≤
          l[(j - r) + r - 1]! - (if (j - r) + r < l.length then l[(j - r) + r]! else 3)) := by
      have hjr : (j - r) + r = j := Nat.sub_add_cancel (Nat.le_of_lt hr_lt)
      have hj_ne : j ≠ 0 := by omega
      simp only [hjr, hj_ne, ↓reduceIte]
      have hng := hj_props.2.2
      have hsub_idx : j - 1 + 1 = j := by omega
      rw [hsub_idx] at hng
      unfold needGap at hng
      dsimp only at hng
      rw [← hD_eq] at hng
      have hceil_ge : (if r = 0 then 2 * q else 2 * q + 2) ≤ 2 * ((D + j - 1) / j) := by
        have hdm : D = j * q + r := (Nat.div_add_mod D j).symm
        split
        · next hr0 =>
          have : (D + j - 1) / j = q := by
            rw [hdm, hr0, Nat.add_zero]
            have h1 : j * q + j - 1 = j * q + (j - 1) := by omega
            rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
            omega
          omega
        · next hr_ne =>
          have hr1 : 1 ≤ r := by omega
          have : (D + j - 1) / j = q + 1 := by
            rw [hdm]
            have h1 : j * q + r + j - 1 = j * (q + 1) + (r - 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
          omega
      omega
    have hsp := subPrefix_props (j - r) r q l (by omega) hpw hodd hge3 hgap_cond
    have hfwd_eq : pigeonholeFwd a c l = subPrefix (j - r) r q l ++ List.replicate t 1 := by
      unfold pigeonholeFwd; dsimp only [diff, delta] at hj_find ⊢
      rw [hj_find]
    rw [hfwd_eq]
    refine ⟨?_, ?_⟩
    · rw [mem_oddPartList_iff]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hsp.1, List.pairwise_replicate.mpr (Or.inr (Nat.le_refl 1)), ?_⟩
        intro x hx y hy
        have hx3 := hsp.2.2.1 x hx
        have hy1 := (List.mem_replicate.mp hy).2
        omega
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · have := hsp.2.2.1 x hx; omega
        · have := (List.mem_replicate.mp hx).2; omega
      · rw [List.sum_append, sum_replicate_one2]
        have := hsp.2.2.2.1
        rw [hqr_sum] at this
        omega
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hsp.2.1 x hx
        · have := (List.mem_replicate.mp hx).2; omega
    · unfold pigeonholeInv; dsimp only
      have hfilt_u : (subPrefix (j - r) r q l ++ List.replicate t 1).filter (fun x => decide (3 ≤ x)) =
          subPrefix (j - r) r q l := by
        rw [List.filter_append]
        have h1 : (subPrefix (j - r) r q l).filter (fun x => decide (3 ≤ x)) = subPrefix (j - r) r q l :=
          List.filter_eq_self.mpr (fun x hx => decide_eq_true (hsp.2.2.1 x hx))
        have h2 : (List.replicate t 1).filter (fun x => decide (3 ≤ x)) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by have := (List.mem_replicate.mp hx).2; simp [this])
        rw [h1, h2, List.append_nil]
      have hcnt_1 : (subPrefix (j - r) r q l ++ List.replicate t 1).count 1 = t := by
        rw [List.count_append]
        have h1 : (subPrefix (j - r) r q l).count 1 = 0 :=
          List.count_eq_zero.mpr (fun h => by have := hsp.2.2.1 1 h; omega)
        rw [h1, List.count_replicate_self, Nat.zero_add]
      rw [hfilt_u, hcnt_1]
      have hj_rec : (t - delta) / 2 + 1 = j := by dsimp only [t, delta]; omega
      change addPrefix (((t - delta) / 2 + 1) - ((diff + t) / 2 % ((t - delta) / 2 + 1)))
        ((diff + t) / 2 % ((t - delta) / 2 + 1)) ((diff + t) / 2 / ((t - delta) / 2 + 1))
        (subPrefix (j - r) r q l) = l
      rw [hj_rec]
      exact hsp.2.2.2.2.2
  apply length_le_of_inj_on_nodup (pigeonholeFwd a c) (nodup_oddPart3LeKList K (n - a)) (nodup_oddPartList (n - c))
  · intro l hl; exact (hprops_each l hl).1
  · intro l1 hl1 l2 hl2 heq
    have := congrArg (pigeonholeInv a c) heq
    rw [(hprops_each l1 hl1).2, (hprops_each l2 hl2).2] at this
    exact this

/-! #### 4C: Putting Section 4 together for all `n ≥ 820` -/

theorem surplusPo_gt_debtR_ge820 (n : Nat) (hn : 820 ≤ n) :
    debtR n < surplusPo n := by
  -- 3-to-1 theta on c = 15, 20 and 1-color strict theta on c = 27
  have ht15 : qoGe 8 (n - 0) + qoGe 7 (n - 1) + qoGe 7 (n - 2) ≤ po (n - 15) :=
    theta_three_colors n 15 0 1 2 8 7 7 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
  have ht20 : qoGe 10 (n - 1) + qoGe 9 (n - 2) + qoGe 9 (n - 3) ≤ po (n - 20) :=
    theta_three_colors n 20 1 2 3 10 9 9 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
  have ht27 : qoGe 12 (n - 3) < po (n - 27) :=
    theta_one_color_lt n 27 3 12 (by omega) (by omega) (by omega) (by omega)
  -- 1-to-1 pigeonhole on c = 36, 47, 60, 75, 92, 111, 132
  have hp36 : qoLeK 11 (n - 3) ≤ po (n - 36) :=
    card_qoLeK_le_po 3 36 11 n (by omega) (by omega) (by omega)
  have hp47 : qoLeK 9 (n - 1) ≤ po (n - 47) :=
    card_qoLeK_le_po 1 47 9 n (by omega) (by omega) (by omega)
  have hp60 : qoLeK 8 (n - 2) ≤ po (n - 60) :=
    card_qoLeK_le_po 2 60 8 n (by omega) (by omega) (by omega)
  have hp75 : qoLeK 8 (n - 3) ≤ po (n - 75) :=
    card_qoLeK_le_po 3 75 8 n (by omega) (by omega) (by omega)
  have hp92 : qoLeK 7 (n - 0) ≤ po (n - 92) :=
    card_qoLeK_le_po 0 92 7 n (by omega) (by omega) (by omega)
  have hp111 : qoLeK 6 (n - 1) ≤ po (n - 111) :=
    card_qoLeK_le_po 1 111 6 n (by omega) (by omega) (by omega)
  have hp132 : qoLeK 6 (n - 2) ≤ po (n - 132) :=
    card_qoLeK_le_po 2 132 6 n (by omega) (by omega) (by omega)
  -- Combine qoGe + qoLeK = qo for each of the 7 debt terms
  have hs0 : qoGe 8 (n - 0) + qoLeK 7 (n - 0) = qo (n - 0) := qoGe_add_qoLeK 8 (n - 0) (by omega)
  have hs1a : qoGe 7 (n - 1) + qoLeK 6 (n - 1) = qo (n - 1) := qoGe_add_qoLeK 7 (n - 1) (by omega)
  have hs1b : qoGe 10 (n - 1) + qoLeK 9 (n - 1) = qo (n - 1) := qoGe_add_qoLeK 10 (n - 1) (by omega)
  have hs2a : qoGe 7 (n - 2) + qoLeK 6 (n - 2) = qo (n - 2) := qoGe_add_qoLeK 7 (n - 2) (by omega)
  have hs2b : qoGe 9 (n - 2) + qoLeK 8 (n - 2) = qo (n - 2) := qoGe_add_qoLeK 9 (n - 2) (by omega)
  have hs3a : qoGe 9 (n - 3) + qoLeK 8 (n - 3) = qo (n - 3) := qoGe_add_qoLeK 9 (n - 3) (by omega)
  have hs3b : qoGe 12 (n - 3) + qoLeK 11 (n - 3) = qo (n - 3) := qoGe_add_qoLeK 12 (n - 3) (by omega)
  have hsurp_eq : surplusPo n =
      po (n - 15) + po (n - 20) + po (n - 27) + po (n - 36) + po (n - 47) +
      po (n - 60) + po (n - 75) + po (n - 92) + po (n - 111) + po (n - 132) := by
    unfold surplusPo surplusShifts
    have h15 : 15 ≤ n := by omega
    have h20 : 20 ≤ n := by omega
    have h27 : 27 ≤ n := by omega
    have h36 : 36 ≤ n := by omega
    have h47 : 47 ≤ n := by omega
    have h60 : 60 ≤ n := by omega
    have h75 : 75 ≤ n := by omega
    have h92 : 92 ≤ n := by omega
    have h111 : 111 ≤ n := by omega
    have h132 : 132 ≤ n := by omega
    simp [h15, h20, h27, h36, h47, h60, h75, h92, h111, h132]; omega
  unfold debtR
  simp only [Nat.sub_zero] at hs0 ht15 hp92
  omega

theorem conjecture_10_3_part2_ge820 (n : Nat) (hn : 820 ≤ n) :
    p_ou_ed_BW n > 2 * p_ed_ou_BW n := by
  have hred := main_reduction n (by omega)
  have hgt := surplusPo_gt_debtR_ge820 n hn
  omega

/-! ### Section 5: Verification for `n ∈ {23, 25..819}` via Certified Binary Trees and Main Theorem -/

/-! #### 5A: Coin-filtered partition counts and exact decomposition for `p_ed_ou_BW` -/

def partsFrom (coins : List Nat) (m : Nat) : List (List Nat) :=
  (partitions m).filter (fun l => l.all (fun x => coins.contains x))

def distinctPartsFrom (coins : List Nat) (m : Nat) : List (List Nat) :=
  (partsFrom coins m).filter (fun l => decide (l.Pairwise (· > ·)))

theorem mem_partsFrom_iff (coins : List Nat) (m : Nat) (l : List Nat) :
    l ∈ partsFrom coins m ↔ IsPartition m l ∧ ∀ x ∈ l, x ∈ coins := by
  unfold partsFrom
  rw [List.mem_filter, mem_partitions_iff]
  simp [List.all_eq_true]

theorem mem_distinctPartsFrom_iff (coins : List Nat) (m : Nat) (l : List Nat) :
    l ∈ distinctPartsFrom coins m ↔ IsPartition m l ∧ (∀ x ∈ l, x ∈ coins) ∧ l.Pairwise (· > ·) := by
  unfold distinctPartsFrom
  rw [List.mem_filter, mem_partsFrom_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem nodup_partsFrom (coins : List Nat) (m : Nat) : (partsFrom coins m).Nodup :=
  (nodup_partitions m).filter _

theorem nodup_distinctPartsFrom (coins : List Nat) (m : Nat) : (distinctPartsFrom coins m).Nodup :=
  (nodup_partsFrom coins m).filter _

theorem partsFrom_nil_length (m : Nat) : (partsFrom [] m).length = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [partsFrom, partitions, partitionsAux]; rfl
  | succ m' =>
    have hnil : partsFrom [] (m' + 1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      rw [mem_partsFrom_iff] at hl
      cases l with
      | nil => have := hl.1.2.2; simp at this
      | cons a _ => exact List.not_mem_nil (hl.2 a (by simp))
    simp [hnil]

theorem distinctPartsFrom_nil_length (m : Nat) :
    (distinctPartsFrom [] m).length = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [distinctPartsFrom, partsFrom, partitions, partitionsAux]
  | succ m' =>
    have hnil : distinctPartsFrom [] (m' + 1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      rw [mem_distinctPartsFrom_iff] at hl
      cases l with
      | nil => have := hl.1.2.2; simp at this
      | cons a _ => exact List.not_mem_nil (hl.2.1 a (by simp))
    simp [hnil]

theorem partsFrom_cons_length (c : Nat) (coins : List Nat) (m : Nat)
    (hc : 1 ≤ c) (hgt : ∀ x ∈ coins, x < c) :
    (partsFrom (c :: coins) m).length =
      (partsFrom coins m).length +
      (if c ≤ m then (partsFrom (c :: coins) (m - c)).length else 0) := by
  have hsplit := length_filter_add_not (partsFrom (c :: coins) m) (fun l => decide (l.head? = some c))
  have hnot : ((partsFrom (c :: coins) m).filter (fun l => !decide (l.head? = some c))).length =
      (partsFrom coins m).length := by
    apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l) ((nodup_partsFrom (c :: coins) m).filter _) (nodup_partsFrom coins m)
    · intro l hl
      rw [List.mem_filter, mem_partsFrom_iff] at hl
      rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hmem⟩, hne_hd⟩
      rw [mem_partsFrom_iff]
      refine ⟨⟨hpw, hpos, hsum⟩, ?_⟩
      intro x hx
      have hx_in := hmem x hx
      simp only [List.mem_cons] at hx_in
      rcases hx_in with hxc | hx_c
      · subst hxc
        cases l with
        | nil => simp at hx
        | cons a tl =>
          have ha_ge : a ≥ x := by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact Nat.le_refl _
            · exact (List.pairwise_cons.mp hpw).1 x hx'
          have ha_in := hmem a (by simp)
          simp only [List.mem_cons] at ha_in
          have ha_eq : a = x := by
            rcases ha_in with rfl | ha_c; rfl; have := hgt a ha_c; omega
          subst ha_eq; simp at hne_hd
      · exact hx_c
    · intro l hl
      rw [mem_partsFrom_iff] at hl
      rw [List.mem_filter, mem_partsFrom_iff]
      refine ⟨⟨hl.1, fun x hx => List.mem_cons_of_mem c (hl.2 x hx)⟩, ?_⟩
      cases l with
      | nil => simp
      | cons a tl =>
        have := hgt a (hl.2 a (by simp))
        simp [show a ≠ c by omega]
    · intro _ _; rfl
    · intro _ _; rfl
  have hhas : ((partsFrom (c :: coins) m).filter (fun l => decide (l.head? = some c))).length =
      if c ≤ m then (partsFrom (c :: coins) (m - c)).length else 0 := by
    by_cases hcm : c ≤ m
    · simp only [hcm, ↓reduceIte]
      apply length_eq_of_bij_on_nodup List.tail (c :: ·)
        ((nodup_partsFrom (c :: coins) m).filter _) (nodup_partsFrom (c :: coins) (m - c))
      · intro l hl
        rw [List.mem_filter, mem_partsFrom_iff] at hl
        rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hmem⟩, hhd⟩
        cases l with
        | nil => simp at hhd
        | cons a tl =>
          have ha : a = c := by simpa using hhd
          subst ha
          dsimp only [List.tail]
          rw [mem_partsFrom_iff]
          refine ⟨⟨(List.pairwise_cons.mp hpw).2,
                   fun x hx => hpos x (List.mem_cons_of_mem _ hx),
                   by simp at hsum; omega⟩,
                  fun x hx => hmem x (List.mem_cons_of_mem _ hx)⟩
      · intro tl htl
        rw [mem_partsFrom_iff] at htl
        rcases htl with ⟨⟨hpw, hpos, hsum⟩, hmem⟩
        rw [List.mem_filter, mem_partsFrom_iff]
        refine ⟨⟨⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw⟩, ?_, by simp [hsum]; omega⟩, ?_⟩, by simp⟩
        · have hy_in := hmem y hy
          simp only [List.mem_cons] at hy_in
          rcases hy_in with rfl | hy_c; exact Nat.le_refl _; have := hgt y hy_c; omega
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'; omega; exact hpos x hx'
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'; exact List.mem_cons_self; exact hmem x hx'
      · intro l hl
        rw [List.mem_filter] at hl
        cases l with
        | nil => simp at hl
        | cons a tl =>
          have ha : a = c := by simpa using hl.2
          rw [ha]; rfl
      · intro _ _; rfl
    · simp only [hcm, ↓reduceIte]
      have hnil : (partsFrom (c :: coins) m).filter (fun l => decide (l.head? = some c)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl
        rw [List.mem_filter, mem_partsFrom_iff] at hl
        cases l with
        | nil => simp at hl
        | cons a tl =>
          have ha : a = c := by simpa using hl.2
          have hsum := hl.1.1.2.2
          simp [ha] at hsum; omega
      simp [hnil]
  omega

theorem distinctPartsFrom_cons_length (c : Nat) (coins : List Nat) (m : Nat)
    (hc : 1 ≤ c) (hgt : ∀ x ∈ coins, x < c) :
    (distinctPartsFrom (c :: coins) m).length =
      (distinctPartsFrom coins m).length +
      (if c ≤ m then (distinctPartsFrom coins (m - c)).length else 0) := by
  have hsplit := length_filter_add_not (distinctPartsFrom (c :: coins) m) (fun l => decide (l.head? = some c))
  have hnot : ((distinctPartsFrom (c :: coins) m).filter (fun l => !decide (l.head? = some c))).length =
      (distinctPartsFrom coins m).length := by
    apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l) ((nodup_distinctPartsFrom (c :: coins) m).filter _) (nodup_distinctPartsFrom coins m)
    · intro l hl
      rw [List.mem_filter, mem_distinctPartsFrom_iff] at hl
      rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hmem, hstr⟩, hne_hd⟩
      rw [mem_distinctPartsFrom_iff]
      refine ⟨⟨hpw, hpos, hsum⟩, ?_, hstr⟩
      intro x hx
      have hx_in := hmem x hx
      simp only [List.mem_cons] at hx_in
      rcases hx_in with hxc | hx_c
      · subst hxc
        cases l with
        | nil => simp at hx
        | cons a tl =>
          have ha_ge : a ≥ x := by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact Nat.le_refl _
            · exact (List.pairwise_cons.mp hpw).1 x hx'
          have ha_in := hmem a (by simp)
          simp only [List.mem_cons] at ha_in
          have ha_eq : a = x := by
            rcases ha_in with rfl | ha_c; rfl; have := hgt a ha_c; omega
          subst ha_eq; simp at hne_hd
      · exact hx_c
    · intro l hl
      rw [mem_distinctPartsFrom_iff] at hl
      rw [List.mem_filter, mem_distinctPartsFrom_iff]
      refine ⟨⟨hl.1, fun x hx => List.mem_cons_of_mem c (hl.2.1 x hx), hl.2.2⟩, ?_⟩
      cases l with
      | nil => simp
      | cons a tl =>
        have := hgt a (hl.2.1 a (by simp))
        simp [show a ≠ c by omega]
    · intro _ _; rfl
    · intro _ _; rfl
  have hhas : ((distinctPartsFrom (c :: coins) m).filter (fun l => decide (l.head? = some c))).length =
      if c ≤ m then (distinctPartsFrom coins (m - c)).length else 0 := by
    by_cases hcm : c ≤ m
    · simp only [hcm, ↓reduceIte]
      apply length_eq_of_bij_on_nodup List.tail (c :: ·)
        ((nodup_distinctPartsFrom (c :: coins) m).filter _) (nodup_distinctPartsFrom coins (m - c))
      · intro l hl
        rw [List.mem_filter, mem_distinctPartsFrom_iff] at hl
        rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hmem, hstr⟩, hhd⟩
        cases l with
        | nil => simp at hhd
        | cons a tl =>
          have ha : a = c := by simpa using hhd
          subst ha
          dsimp only [List.tail]
          have hstr_c := List.pairwise_cons.mp hstr
          rw [mem_distinctPartsFrom_iff]
          refine ⟨⟨(List.pairwise_cons.mp hpw).2,
                   fun x hx => hpos x (List.mem_cons_of_mem _ hx),
                   by simp at hsum; omega⟩, ?_, hstr_c.2⟩
          intro x hx
          have hx_in := hmem x (List.mem_cons_of_mem _ hx)
          simp only [List.mem_cons] at hx_in
          rcases hx_in with rfl | hx_c
          · have := hstr_c.1 x hx; omega
          · exact hx_c
      · intro tl htl
        rw [mem_distinctPartsFrom_iff] at htl
        rcases htl with ⟨⟨hpw, hpos, hsum⟩, hmem, hstr⟩
        rw [List.mem_filter, mem_distinctPartsFrom_iff]
        refine ⟨⟨⟨List.pairwise_cons.mpr ⟨fun y hy => Nat.le_of_lt (hgt y (hmem y hy)), hpw⟩,
                  ?_, by simp [hsum]; omega⟩, ?_,
                List.pairwise_cons.mpr ⟨fun y hy => hgt y (hmem y hy), hstr⟩⟩, by simp⟩
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'; omega; exact hpos x hx'
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'; exact List.mem_cons_self; exact List.mem_cons_of_mem c (hmem x hx')
      · intro l hl
        rw [List.mem_filter] at hl
        cases l with
        | nil => simp at hl
        | cons a tl =>
          have ha : a = c := by simpa using hl.2
          rw [ha]; rfl
      · intro _ _; rfl
    · simp only [hcm, ↓reduceIte]
      have hnil : (distinctPartsFrom (c :: coins) m).filter (fun l => decide (l.head? = some c)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl
        rw [List.mem_filter, mem_distinctPartsFrom_iff] at hl
        cases l with
        | nil => simp at hl
        | cons a tl =>
          have ha : a = c := by simpa using hl.2
          have hsum := hl.1.1.2.2
          simp [ha] at hsum; omega
      simp [hnil]
  omega

def descRangeGo (lo hi step : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 =>
    if lo ≤ m + 1 ∧ m + 1 ≤ hi ∧ (m + 1 - lo) % step = 0 then (m + 1) :: descRangeGo lo hi step m
    else descRangeGo lo hi step m

def descRange (lo hi step : Nat) : List Nat :=
  descRangeGo lo hi step hi

theorem descRange_go_props (lo hi step : Nat) (hlo : 1 ≤ lo) :
    ∀ k, (descRangeGo lo hi step k).Pairwise (· > ·) ∧
         (∀ x ∈ descRangeGo lo hi step k, 1 ≤ x ∧ x ≤ k) ∧
         (∀ x, x ∈ descRangeGo lo hi step k ↔ lo ≤ x ∧ x ≤ min hi k ∧ (x - lo) % step = 0) := by
  intro k
  induction k with
  | zero =>
    refine ⟨List.Pairwise.nil, by simp [descRangeGo], ?_⟩
    intro x; simp only [descRangeGo, List.not_mem_nil, false_iff]; omega
  | succ k' ih =>
    rcases ih with ⟨hpw, hbd, hmem⟩
    have hstep : descRangeGo lo hi step (k' + 1) =
        if lo ≤ k' + 1 ∧ k' + 1 ≤ hi ∧ (k' + 1 - lo) % step = 0 then (k' + 1) :: descRangeGo lo hi step k'
        else descRangeGo lo hi step k' := rfl
    rw [hstep]
    split
    · next hc =>
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => by have := (hbd y hy).2; omega, hpw⟩, ?_, ?_⟩
      · intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'; omega; have := hbd x hx'; omega
      · intro x; simp only [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨hc.1, by omega, hc.2.2⟩
          · exact ⟨h1, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          rcases Nat.eq_or_lt_of_le (show x ≤ k' + 1 by omega) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, by omega, h3⟩
    · next hc =>
      refine ⟨hpw, fun x hx => by have := hbd x hx; omega, ?_⟩
      intro x; rw [hmem]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases heq : x = k' + 1
        · subst heq; exact absurd ⟨h1, by omega, h3⟩ hc
        · exact ⟨h1, by omega, h3⟩

theorem descRange_props (lo hi step : Nat) (hlo : 1 ≤ lo) :
    (descRange lo hi step).Pairwise (· > ·) ∧
    (∀ x ∈ descRange lo hi step, 1 ≤ x) ∧
    (∀ x, x ∈ descRange lo hi step ↔ lo ≤ x ∧ x ≤ hi ∧ (x - lo) % step = 0) := by
  have h := descRange_go_props lo hi step hlo hi
  unfold descRange
  refine ⟨h.1, fun x hx => (h.2.1 x hx).1, fun x => by rw [h.2.2 x, Nat.min_self]⟩

theorem partsFrom_odds_eq_po (N m : Nat) (hm : m ≤ N) :
    (partsFrom (descRange 1 N 2) m).length = po m := by
  unfold po partsFrom oddPartList
  congr 1
  apply List.filter_congr
  intro l hl
  rw [mem_partitions_iff] at hl
  have hspec := (descRange_props 1 N 2 (by omega)).2.2
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.contains_iff_mem, beq_iff_eq]
  constructor
  · intro h x hx
    have h1 := (hspec x).mp (h x hx)
    omega
  · intro h x hx
    have hpos := hl.2.1 x hx
    have hle : x ≤ m := by have := le_sum_of_mem hx; rw [hl.2.2] at this; exact this
    have hodd := h x hx
    exact (hspec x).mpr ⟨by omega, by omega, by omega⟩

theorem split_prod_card {α β γ : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] [BEq γ] [LawfulBEq γ]
    (xs : List α) (ys : List β) (zs : List γ) (f : α → β → γ) (g : γ → α × β)
    (hxs : xs.Nodup) (hys : ys.Nodup) (hzs : zs.Nodup)
    (hf : ∀ x ∈ xs, ∀ y ∈ ys, f x y ∈ zs)
    (hg : ∀ z ∈ zs, (g z).1 ∈ xs ∧ (g z).2 ∈ ys)
    (hfg : ∀ x ∈ xs, ∀ y ∈ ys, g (f x y) = (x, y))
    (hgf : ∀ z ∈ zs, f (g z).1 (g z).2 = z) :
    zs.length = xs.length * ys.length := by
  let pairs : List (α × β) := xs.flatMap (fun x => ys.map (fun y => (x, y)))
  have hp_len : pairs.length = xs.length * ys.length := by
    dsimp only [pairs]
    rw [length_flatMap_eq_sum]
    have hmap : xs.map (fun x => (ys.map (fun y => (x, y))).length) = List.replicate xs.length ys.length := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp, fun a ha => by rw [List.mem_map] at ha; rcases ha with ⟨_, _, rfl⟩; simp⟩
    rw [hmap]
    clear hmap
    induction xs.length with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih, Nat.add_mul]; omega
  rw [← hp_len]
  have hp_nd : pairs.Nodup := by
    dsimp only [pairs]
    apply nodup_flatMap_disjoint hxs
    · intro x _
      rw [List.Nodup, List.pairwise_map]
      exact hys.imp (fun hne heq => hne (Prod.mk.inj heq).2)
    · intro x1 _ x2 _ hne p hp1 hp2
      rw [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  apply length_eq_of_bij_on_nodup g (fun p => f p.1 p.2) hzs hp_nd
  · intro z hz
    dsimp only [pairs]; rw [List.mem_flatMap]
    refine ⟨(g z).1, (hg z hz).1, ?_⟩
    rw [List.mem_map]; exact ⟨(g z).2, (hg z hz).2, rfl⟩
  · intro p hp
    dsimp only [pairs] at hp; rw [List.mem_flatMap] at hp
    rcases hp with ⟨x, hx, hp⟩; rw [List.mem_map] at hp; rcases hp with ⟨y, hy, rfl⟩
    exact hf x hx y hy
  · intro z hz; exact hgf z hz
  · intro p hp
    dsimp only [pairs] at hp; rw [List.mem_flatMap] at hp
    rcases hp with ⟨x, hx, hp⟩; rw [List.mem_map] at hp; rcases hp with ⟨y, hy, rfl⟩
    exact hfg x hx y hy

def convSum (a b : List Nat) (m : Nat) : Nat :=
  ((List.range (m + 1)).map (fun j => a[j]! * b[m - j]!)).sum

theorem p_ou_ed_BW_exact_decomp (N n : Nat) (hn : n ≤ N) :
    p_ou_ed_BW n =
      (distinctPartsFrom (descRange 2 N 2) n).length +
      (((List.range ((N + 1) / 2)).map (fun k => 2 * k + 1)).map (fun mo =>
        if mo ≤ n then
          ((List.range (n - mo + 1)).map (fun j =>
            (partsFrom (descRange 1 mo 2) j).length *
            (distinctPartsFrom (descRange (mo + 1) N 2) (n - mo - j)).length)).sum
        else 0)).sum := by
  have hsplit := length_filter_add_not (pOuEdBWList n) (fun l => decide (l.filter (fun x => x % 2 == 1) = []))
  -- Pure even partitions (no odd parts)
  have hpure : ((pOuEdBWList n).filter (fun l => decide (l.filter (fun x => x % 2 == 1) = []))).length =
      (distinctPartsFrom (descRange 2 N 2) n).length := by
    have hspec := (descRange_props 2 N 2 (by omega)).2.2
    apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l) ((nodup_pOuEdBWList n).filter _) (nodup_distinctPartsFrom (descRange 2 N 2) n)
    · intro l hl
      rw [List.mem_filter, mem_pOuEdBWList_iff, decide_eq_true_eq] at hl
      rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hev_pw, _⟩, hno_od⟩
      have hall_ev : ∀ x ∈ l, x % 2 = 0 := fun x hx => by
        by_cases h : x % 2 = 1
        · have : x ∈ l.filter (fun y => y % 2 == 1) := List.mem_filter.mpr ⟨hx, by simp [h]⟩
          rw [hno_od] at this; simp at this
        · omega
      have hfilt_ev : l.filter (fun x => x % 2 == 0) = l :=
        List.filter_eq_self.mpr (fun x hx => by simp [hall_ev x hx])
      rw [mem_distinctPartsFrom_iff]
      refine ⟨⟨hpw, hpos, hsum⟩, ?_, hfilt_ev ▸ hev_pw⟩
      intro x hx
      have hle : x ≤ n := by have := le_sum_of_mem hx; rw [hsum] at this; exact this
      have hp := hpos x hx; have he := hall_ev x hx
      exact (hspec x).mpr ⟨by omega, by omega, by omega⟩
    · intro l hl
      rw [mem_distinctPartsFrom_iff] at hl
      rcases hl with ⟨⟨hpw, hpos, hsum⟩, hmem, hstr⟩
      have hall_ev : ∀ x ∈ l, x % 2 = 0 := fun x hx => by
        have := (hspec x).mp (hmem x hx); omega
      have hfilt_ev : l.filter (fun x => x % 2 == 0) = l :=
        List.filter_eq_self.mpr (fun x hx => by simp [hall_ev x hx])
      have hfilt_od : l.filter (fun x => x % 2 == 1) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by have := hall_ev x hx; simp [this])
      rw [List.mem_filter, mem_pOuEdBWList_iff, decide_eq_true_eq]
      refine ⟨⟨⟨hpw, hpos, hsum⟩, ?_, fun e _ _ o ho hod => ?_⟩, hfilt_od⟩
      · rw [hfilt_ev]; exact hstr
      · have := hall_ev o ho; omega
    · intro _ _; rfl
    · intro _ _; rfl
  -- Partitions with at least one odd part: classify by max odd part `mo` and sum of remaining odds `j`
  let withOdd := (pOuEdBWList n).filter (fun l => !decide (l.filter (fun x => x % 2 == 1) = []))
  let mos := (List.range ((N + 1) / 2)).map (fun k => 2 * k + 1)
  have hmos_nd : mos.Nodup := by
    dsimp only [mos]; rw [List.Nodup, List.pairwise_map]
    exact List.nodup_range.imp (fun hne heq => hne (by omega))
  -- Partition `withOdd` by `mo` (first odd element) and `j` (sum of remaining odd elements)
  let bucket (mo j : Nat) : List (List Nat) :=
    withOdd.filter (fun l =>
      let od := l.filter (fun x => x % 2 == 1)
      decide (od.head? = some mo ∧ od.tail.sum = j))
  have hbucket_len : ∀ mo ≤ n, ∀ j ≤ n - mo, mo % 2 = 1 →
      (bucket mo j).length =
        (partsFrom (descRange 1 mo 2) j).length *
        (distinctPartsFrom (descRange (mo + 1) N 2) (n - mo - j)).length := by
    intro mo hmo j hj hmo_odd
    have hsp1 := (descRange_props 1 mo 2 (by omega)).2.2
    have hsp2 := (descRange_props (mo + 1) N 2 (by omega)).2.2
    apply split_prod_card
      (partsFrom (descRange 1 mo 2) j)
      (distinctPartsFrom (descRange (mo + 1) N 2) (n - mo - j))
      (bucket mo j)
      (fun od' ev => ev ++ mo :: od')
      (fun l => ((l.filter (fun x => x % 2 == 1)).tail, l.filter (fun x => x % 2 == 0)))
      (nodup_partsFrom _ _) (nodup_distinctPartsFrom _ _) ((nodup_pOuEdBWList n).filter _ |>.filter _)
    · intro od' hod' ev hev
      rw [mem_partsFrom_iff] at hod'
      rw [mem_distinctPartsFrom_iff] at hev
      rcases hod' with ⟨⟨hpw_o, hpos_o, hsum_o⟩, hmem_o⟩
      rcases hev with ⟨⟨hpw_e, hpos_e, hsum_e⟩, hmem_e, hstr_e⟩
      have hod_all : ∀ x ∈ od', x % 2 = 1 ∧ x ≤ mo := fun x hx => by
        have := (hsp1 x).mp (hmem_o x hx); omega
      have hev_all : ∀ x ∈ ev, x % 2 = 0 ∧ mo < x := fun x hx => by
        have := (hsp2 x).mp (hmem_e x hx); omega
      have hfilt_ev : (ev ++ mo :: od').filter (fun x => x % 2 == 0) = ev := by
        rw [List.filter_append]
        have h1 : ev.filter (fun x => x % 2 == 0) = ev :=
          List.filter_eq_self.mpr (fun x hx => by simp [(hev_all x hx).1])
        have h2 : (mo :: od').filter (fun x => x % 2 == 0) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'; simp [hmo_odd]; simp [(hod_all x hx').1])
        rw [h1, h2, List.append_nil]
      have hfilt_od : (ev ++ mo :: od').filter (fun x => x % 2 == 1) = mo :: od' := by
        rw [List.filter_append]
        have h1 : ev.filter (fun x => x % 2 == 1) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by simp [(hev_all x hx).1])
        have h2 : (mo :: od').filter (fun x => x % 2 == 1) = mo :: od' :=
          List.filter_eq_self.mpr (fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'; simp [hmo_odd]; simp [(hod_all x hx').1])
        rw [h1, h2, List.nil_append]
      dsimp only [bucket, withOdd]
      rw [List.mem_filter, List.mem_filter, mem_pOuEdBWList_iff]
      refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hpw_e, List.pairwise_cons.mpr ⟨fun y hy => (hod_all y hy).2, hpw_o⟩, ?_⟩
        intro e he y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'
        · have := (hev_all e he).2; omega
        · have := (hev_all e he).2; have := (hod_all y hy').2; omega
      · intro x hx
        rw [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx; exact hpos_e x hx; omega; exact hpos_o x hx
      · simp only [List.sum_append, List.sum_cons, hsum_e, hsum_o]; omega
      · rw [hfilt_ev]; exact hstr_e
      · intro e he hev_e o ho hod_o
        rw [List.mem_append, List.mem_cons] at he ho
        rcases he with he | rfl | he
        · rcases ho with ho | rfl | ho
          · have := (hev_all o ho).1; omega
          · exact (hev_all e he).2
          · have := (hev_all e he).2; have := (hod_all o ho).2; omega
        · omega
        · have := (hod_all e he).1; omega
      · simp [hfilt_od]
      · simp [hfilt_od, hsum_o]
    · intro l hl
      dsimp only [bucket, withOdd] at hl
      rw [List.mem_filter, List.mem_filter, mem_pOuEdBWList_iff] at hl
      rcases hl with ⟨⟨hl_p, _⟩, hcond⟩
      have hsplit_l := split_evens_odds_of_pOuEd hl_p
      rcases hl_p with ⟨⟨hpw, hpos, hsum⟩, hev_pw, hsep⟩
      simp only [decide_eq_true_eq] at hcond
      rcases hcond with ⟨hhd, htail_sum⟩
      generalize hev_eq : l.filter (fun x => x % 2 == 0) = ev at hsplit_l hev_pw ⊢
      generalize hod_eq : l.filter (fun x => x % 2 == 1) = od at hsplit_l hhd htail_sum ⊢
      cases od with
      | nil => simp at hhd
      | cons a od' =>
        have ha : a = mo := Option.some.inj hhd
        rw [ha] at hsplit_l hod_eq
        have hpw_app := List.pairwise_append.mp (hsplit_l ▸ hpw)
        have hpw_od := List.pairwise_cons.mp hpw_app.2.1
        have hsum_split : ev.sum + (mo + od'.sum) = n := by
          have := congrArg List.sum hsplit_l; simp [hsum] at this; exact this.symm
        dsimp only [List.tail] at htail_sum
        constructor
        · rw [mem_partsFrom_iff]
          refine ⟨⟨hpw_od.2, fun x hx => hpos x (hsplit_l ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)), htail_sum⟩, ?_⟩
          intro x hx
          have hx_in : x ∈ l.filter (fun y => y % 2 == 1) := hod_eq.symm ▸ List.mem_cons_of_mem _ hx
          have hx_odd : x % 2 = 1 := by simpa using (List.mem_filter.mp hx_in).2
          have hx_pos := hpos x (List.mem_filter.mp hx_in).1
          have hx_le : x ≤ mo := hpw_od.1 x hx
          exact (hsp1 x).mpr ⟨by omega, hx_le, by omega⟩
        · dsimp only; rw [mem_distinctPartsFrom_iff]
          refine ⟨⟨hpw_app.1, fun x hx => hpos x (hsplit_l ▸ List.mem_append_left _ hx), by omega⟩, ?_, hev_pw⟩
          intro x hx
          have hx_in : x ∈ l.filter (fun y => y % 2 == 0) := hev_eq.symm ▸ hx
          have hx_ev : x % 2 = 0 := by simpa using (List.mem_filter.mp hx_in).2
          have hx_le_n : x ≤ n := by have := le_sum_of_mem (List.mem_filter.mp hx_in).1; rw [hsum] at this; exact this
          have hmo_in : mo ∈ l := (List.mem_filter.mp (hod_eq.symm ▸ List.mem_cons_self)).1
          have hx_gt : x > mo := hsep x (List.mem_filter.mp hx_in).1 hx_ev mo hmo_in hmo_odd
          exact (hsp2 x).mpr ⟨by omega, by omega, by omega⟩
    · intro od' hod' ev hev
      rw [mem_partsFrom_iff] at hod'; rw [mem_distinctPartsFrom_iff] at hev
      have hod_all : ∀ x ∈ od', x % 2 = 1 := fun x hx => by have := (hsp1 x).mp (hod'.2 x hx); omega
      have hev_all : ∀ x ∈ ev, x % 2 = 0 := fun x hx => by have := (hsp2 x).mp (hev.2.1 x hx); omega
      have h1 : (ev ++ mo :: od').filter (fun x => x % 2 == 1) = mo :: od' := by
        rw [List.filter_append]
        have ha : ev.filter (fun x => x % 2 == 1) = [] := List.filter_eq_nil_iff.mpr (fun x hx => by simp [hev_all x hx])
        have hb : (mo :: od').filter (fun x => x % 2 == 1) = mo :: od' := List.filter_eq_self.mpr (fun x hx => by
          simp only [List.mem_cons] at hx; rcases hx with rfl | hx'; simp [hmo_odd]; simp [hod_all x hx'])
        rw [ha, hb, List.nil_append]
      have h2 : (ev ++ mo :: od').filter (fun x => x % 2 == 0) = ev := by
        rw [List.filter_append]
        have ha : ev.filter (fun x => x % 2 == 0) = ev := List.filter_eq_self.mpr (fun x hx => by simp [hev_all x hx])
        have hb : (mo :: od').filter (fun x => x % 2 == 0) = [] := List.filter_eq_nil_iff.mpr (fun x hx => by
          simp only [List.mem_cons] at hx; rcases hx with rfl | hx'; simp [hmo_odd]; simp [hod_all x hx'])
        rw [ha, hb, List.append_nil]
      simp [h1, h2]
    · intro l hl
      dsimp only [bucket, withOdd] at hl
      rw [List.mem_filter, List.mem_filter, mem_pOuEdBWList_iff] at hl
      have hsplit_l := split_evens_odds_of_pOuEd hl.1.1
      have hhd : (l.filter (fun x => x % 2 == 1)).head? = some mo := (decide_eq_true_eq.mp hl.2).1
      cases hod : l.filter (fun x => x % 2 == 1) with
      | nil => rw [hod] at hhd; simp at hhd
      | cons a od' =>
        rw [hod] at hhd; have ha : a = mo := Option.some.inj hhd
        dsimp only; rw [hod, ha] at hsplit_l
        exact hsplit_l.symm
  -- Sum of buckets equals withOdd.length
  let allBuckets : List (List Nat) :=
    mos.flatMap (fun mo => if mo ≤ n then (List.range (n - mo + 1)).flatMap (fun j => bucket mo j) else [])
  have hall_len : allBuckets.length =
      (mos.map (fun mo =>
        if mo ≤ n then
          ((List.range (n - mo + 1)).map (fun j =>
            (partsFrom (descRange 1 mo 2) j).length *
            (distinctPartsFrom (descRange (mo + 1) N 2) (n - mo - j)).length)).sum
        else 0)).sum := by
    dsimp only [allBuckets]
    rw [length_flatMap_eq_sum]
    congr 1; apply List.map_congr_left; intro mo hmo
    dsimp only [mos] at hmo; rw [List.mem_map] at hmo; rcases hmo with ⟨k, _, rfl⟩
    split
    · next hle =>
      rw [length_flatMap_eq_sum]
      congr 1; apply List.map_congr_left; intro j hj
      rw [List.mem_range] at hj
      exact hbucket_len (2 * k + 1) hle j (by omega) (by omega)
    · rfl
  have hall_nd : allBuckets.Nodup := by
    dsimp only [allBuckets]
    apply nodup_flatMap_disjoint hmos_nd
    · intro mo _
      split
      · apply nodup_flatMap_disjoint List.nodup_range
        · intro j _; exact ((nodup_pOuEdBWList n).filter _).filter _
        · intro j1 _ j2 _ hne l hl1 hl2
          dsimp only [bucket] at hl1 hl2
          rw [List.mem_filter, decide_eq_true_eq] at hl1 hl2
          exact hne (hl1.2.2.symm.trans hl2.2.2)
      · simp
    · intro mo1 _ mo2 _ hne l hl1 hl2
      split at hl1
      · split at hl2
        · rw [List.mem_flatMap] at hl1 hl2
          rcases hl1 with ⟨j1, _, hl1⟩; rcases hl2 with ⟨j2, _, hl2⟩
          dsimp only [bucket] at hl1 hl2
          rw [List.mem_filter, decide_eq_true_eq] at hl1 hl2
          exact hne (Option.some.inj (hl1.2.1.symm.trans hl2.2.1))
        · simp at hl2
      · simp at hl1
  have hwith_eq : withOdd.length = allBuckets.length := by
    apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l) ((nodup_pOuEdBWList n).filter _) hall_nd
    · intro l hl
      rw [List.mem_filter, mem_pOuEdBWList_iff] at hl
      have hne_od : l.filter (fun x => x % 2 == 1) ≠ [] := by
        intro h; have := hl.2; simp [h] at this
      cases hod : l.filter (fun x => x % 2 == 1) with
      | nil => exact absurd hod hne_od
      | cons mo od' =>
        have hmo_in : mo ∈ l.filter (fun x => x % 2 == 1) := by rw [hod]; simp
        have hmo_odd : mo % 2 = 1 := by simpa using (List.mem_filter.mp hmo_in).2
        have hsplit_l := split_evens_odds_of_pOuEd hl.1
        have hsum_l := hl.1.1.2.2
        have hsum_split : (l.filter (fun x => x % 2 == 0)).sum + (mo + od'.sum) = n := by
          have := congrArg List.sum hsplit_l; rw [hod] at this; simp [hsum_l] at this; exact this.symm
        have hmo_le : mo ≤ n := by omega
        dsimp only [allBuckets]; rw [List.mem_flatMap]
        refine ⟨mo, ?_, ?_⟩
        · dsimp only [mos]; rw [List.mem_map]
          exact ⟨mo / 2, List.mem_range.mpr (by omega), by omega⟩
        · simp only [hmo_le, ↓reduceIte, List.mem_flatMap]
          refine ⟨od'.sum, List.mem_range.mpr (by omega), ?_⟩
          rw [List.mem_filter, List.mem_filter, mem_pOuEdBWList_iff]
          exact ⟨⟨hl.1, hl.2⟩, by simp [hod]⟩
    · intro l hl
      dsimp only [allBuckets] at hl; rw [List.mem_flatMap] at hl
      rcases hl with ⟨mo, _, hl⟩
      split at hl
      · rw [List.mem_flatMap] at hl; rcases hl with ⟨j, _, hl⟩
        exact (List.mem_filter.mp hl).1
      · simp at hl
    · intro _ _; rfl
    · intro _ _; rfl
  unfold p_ou_ed_BW
  rw [← hsplit, hpure]
  change (distinctPartsFrom (descRange 2 N 2) n).length + withOdd.length = _
  rw [hwith_eq, hall_len]

theorem p_ed_ou_BW_exact_decomp (N n : Nat) (hn : n ≤ N) :
    p_ed_ou_BW n =
      (partsFrom (descRange 1 N 2) n).length +
      (((List.range (N / 2)).map (fun k => 2 * (k + 1))).map (fun me =>
        if me ≤ n then
          ((List.range (n - me + 1)).map (fun j =>
            (distinctPartsFrom (descRange 2 (me - 2) 2) j).length *
            (partsFrom (descRange (me + 1) N 2) (n - me - j)).length)).sum
        else 0)).sum := by
  have hsplit := length_filter_add_not (pEdOuBWList n) (fun l => decide (l.filter (fun x => x % 2 == 0) = []))
  -- Pure odd partitions (no even parts)
  have hpure : ((pEdOuBWList n).filter (fun l => decide (l.filter (fun x => x % 2 == 0) = []))).length =
      (partsFrom (descRange 1 N 2) n).length := by
    have hspec := (descRange_props 1 N 2 (by omega)).2.2
    apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l) ((nodup_pEdOuBWList n).filter _) (nodup_partsFrom (descRange 1 N 2) n)
    · intro l hl
      rw [List.mem_filter, mem_pEdOuBWList_iff, decide_eq_true_eq] at hl
      rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, _, _⟩, hno_ev⟩
      have hall_od : ∀ x ∈ l, x % 2 = 1 := fun x hx => by
        by_cases h : x % 2 = 0
        · have : x ∈ l.filter (fun y => y % 2 == 0) := List.mem_filter.mpr ⟨hx, by simp [h]⟩
          rw [hno_ev] at this; simp at this
        · omega
      rw [mem_partsFrom_iff]
      refine ⟨⟨hpw, hpos, hsum⟩, ?_⟩
      intro x hx
      have hle : x ≤ n := by have := le_sum_of_mem hx; rw [hsum] at this; exact this
      have hp := hpos x hx; have ho := hall_od x hx
      exact (hspec x).mpr ⟨by omega, by omega, by omega⟩
    · intro l hl
      rw [mem_partsFrom_iff] at hl
      rcases hl with ⟨⟨hpw, hpos, hsum⟩, hmem⟩
      have hall_od : ∀ x ∈ l, x % 2 = 1 := fun x hx => by
        have := (hspec x).mp (hmem x hx); omega
      have hfilt_ev : l.filter (fun x => x % 2 == 0) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by have := hall_od x hx; simp [this])
      rw [List.mem_filter, mem_pEdOuBWList_iff, decide_eq_true_eq]
      refine ⟨⟨⟨hpw, hpos, hsum⟩, by rw [hfilt_ev]; simp, fun o _ _ e he hev => ?_⟩, hfilt_ev⟩
      have := hall_od e he; omega
    · intro _ _; rfl
    · intro _ _; rfl
  let withEv := (pEdOuBWList n).filter (fun l => !decide (l.filter (fun x => x % 2 == 0) = []))
  let mes := (List.range (N / 2)).map (fun k => 2 * (k + 1))
  have hmes_nd : mes.Nodup := by
    dsimp only [mes]; rw [List.Nodup, List.pairwise_map]
    exact List.nodup_range.imp (fun hne heq => hne (by omega))
  let bucket (me j : Nat) : List (List Nat) :=
    withEv.filter (fun l =>
      let ev := l.filter (fun x => x % 2 == 0)
      decide (ev.head? = some me ∧ ev.tail.sum = j))
  have hbucket_len : ∀ me ≤ n, ∀ j ≤ n - me, 2 ≤ me → me % 2 = 0 →
      (bucket me j).length =
        (distinctPartsFrom (descRange 2 (me - 2) 2) j).length *
        (partsFrom (descRange (me + 1) N 2) (n - me - j)).length := by
    intro me hme j hj hme2 hme_ev
    have hsp1 := (descRange_props 2 (me - 2) 2 (by omega)).2.2
    have hsp2 := (descRange_props (me + 1) N 2 (by omega)).2.2
    apply split_prod_card
      (distinctPartsFrom (descRange 2 (me - 2) 2) j)
      (partsFrom (descRange (me + 1) N 2) (n - me - j))
      (bucket me j)
      (fun ev' od => od ++ me :: ev')
      (fun l => ((l.filter (fun x => x % 2 == 0)).tail, l.filter (fun x => x % 2 == 1)))
      (nodup_distinctPartsFrom _ _) (nodup_partsFrom _ _) (((nodup_pEdOuBWList n).filter _).filter _)
    · intro ev' hev' od hod
      rw [mem_distinctPartsFrom_iff] at hev'
      rw [mem_partsFrom_iff] at hod
      rcases hev' with ⟨⟨hpw_e, hpos_e, hsum_e⟩, hmem_e, hstr_e⟩
      rcases hod with ⟨⟨hpw_o, hpos_o, hsum_o⟩, hmem_o⟩
      have hev_all : ∀ x ∈ ev', x % 2 = 0 ∧ x < me := fun x hx => by
        have := (hsp1 x).mp (hmem_e x hx); omega
      have hod_all : ∀ x ∈ od, x % 2 = 1 ∧ me < x := fun x hx => by
        have := (hsp2 x).mp (hmem_o x hx); omega
      have hfilt_ev : (od ++ me :: ev').filter (fun x => x % 2 == 0) = me :: ev' := by
        rw [List.filter_append]
        have h1 : od.filter (fun x => x % 2 == 0) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by simp [(hod_all x hx).1])
        have h2 : (me :: ev').filter (fun x => x % 2 == 0) = me :: ev' :=
          List.filter_eq_self.mpr (fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'; simp [hme_ev]; simp [(hev_all x hx').1])
        rw [h1, h2, List.nil_append]
      have hfilt_od : (od ++ me :: ev').filter (fun x => x % 2 == 1) = od := by
        rw [List.filter_append]
        have h1 : od.filter (fun x => x % 2 == 1) = od :=
          List.filter_eq_self.mpr (fun x hx => by simp [(hod_all x hx).1])
        have h2 : (me :: ev').filter (fun x => x % 2 == 1) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'; simp [hme_ev]; simp [(hev_all x hx').1])
        rw [h1, h2, List.append_nil]
      dsimp only [bucket, withEv]
      rw [List.mem_filter, List.mem_filter, mem_pEdOuBWList_iff]
      refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hpw_o, List.pairwise_cons.mpr ⟨fun y hy => Nat.le_of_lt (hev_all y hy).2, hpw_e⟩, ?_⟩
        intro o ho y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'
        · have := (hod_all o ho).2; omega
        · have := (hod_all o ho).2; have := (hev_all y hy').2; omega
      · intro x hx
        rw [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx; exact hpos_o x hx; omega; exact hpos_e x hx
      · simp only [List.sum_append, List.sum_cons, hsum_o, hsum_e]; omega
      · rw [hfilt_ev]
        exact List.pairwise_cons.mpr ⟨fun y hy => (hev_all y hy).2, hstr_e⟩
      · intro o ho hod_o e he hev_e
        rw [List.mem_append, List.mem_cons] at ho he
        rcases ho with ho | rfl | ho
        · rcases he with he | rfl | he
          · have := (hod_all e he).1; omega
          · exact (hod_all o ho).2
          · have := (hod_all o ho).2; have := (hev_all e he).2; omega
        · omega
        · have := (hev_all o ho).1; omega
      · simp [hfilt_ev]
      · simp [hfilt_ev, hsum_e]
    · intro l hl
      dsimp only [bucket, withEv] at hl
      rw [List.mem_filter, List.mem_filter, mem_pEdOuBWList_iff] at hl
      rcases hl with ⟨⟨hl_p, _⟩, hcond⟩
      have hsplit_l := split_odds_evens_of_pEdOu hl_p
      rcases hl_p with ⟨⟨hpw, hpos, hsum⟩, hev_pw, hsep⟩
      simp only [decide_eq_true_eq] at hcond
      rcases hcond with ⟨hhd, htail_sum⟩
      generalize hod_eq : l.filter (fun x => x % 2 == 1) = od at hsplit_l ⊢
      generalize hev_eq : l.filter (fun x => x % 2 == 0) = ev at hsplit_l hev_pw hhd htail_sum ⊢
      cases ev with
      | nil => simp at hhd
      | cons a ev' =>
        have ha : a = me := Option.some.inj hhd
        rw [ha] at hsplit_l hev_eq hev_pw
        have hpw_app := List.pairwise_append.mp (hsplit_l ▸ hpw)
        have hpw_ev := List.pairwise_cons.mp hpw_app.2.1
        have hstr_ev := List.pairwise_cons.mp hev_pw
        have hsum_split : od.sum + (me + ev'.sum) = n := by
          have := congrArg List.sum hsplit_l; simp [hsum] at this; exact this.symm
        dsimp only [List.tail] at htail_sum
        constructor
        · rw [mem_distinctPartsFrom_iff]
          refine ⟨⟨hpw_ev.2, fun x hx => hpos x (hsplit_l ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)), htail_sum⟩, ?_, hstr_ev.2⟩
          intro x hx
          have hx_in : x ∈ l.filter (fun y => y % 2 == 0) := hev_eq.symm ▸ List.mem_cons_of_mem _ hx
          have hx_ev : x % 2 = 0 := by simpa using (List.mem_filter.mp hx_in).2
          have hx_pos := hpos x (List.mem_filter.mp hx_in).1
          have hx_lt : x < me := hstr_ev.1 x hx
          exact (hsp1 x).mpr ⟨by omega, by omega, by omega⟩
        · dsimp only; rw [mem_partsFrom_iff]
          refine ⟨⟨hpw_app.1, fun x hx => hpos x (hsplit_l ▸ List.mem_append_left _ hx), by omega⟩, ?_⟩
          intro x hx
          have hx_in : x ∈ l.filter (fun y => y % 2 == 1) := hod_eq.symm ▸ hx
          have hx_odd : x % 2 = 1 := by simpa using (List.mem_filter.mp hx_in).2
          have hx_le_n : x ≤ n := by have := le_sum_of_mem (List.mem_filter.mp hx_in).1; rw [hsum] at this; exact this
          have hme_in : me ∈ l := (List.mem_filter.mp (hev_eq.symm ▸ List.mem_cons_self)).1
          have hx_gt : x > me := hsep x (List.mem_filter.mp hx_in).1 hx_odd me hme_in hme_ev
          exact (hsp2 x).mpr ⟨by omega, by omega, by omega⟩
    · intro ev' hev' od hod
      rw [mem_distinctPartsFrom_iff] at hev'; rw [mem_partsFrom_iff] at hod
      have hev_all : ∀ x ∈ ev', x % 2 = 0 := fun x hx => by have := (hsp1 x).mp (hev'.2.1 x hx); omega
      have hod_all : ∀ x ∈ od, x % 2 = 1 := fun x hx => by have := (hsp2 x).mp (hod.2 x hx); omega
      have h1 : (od ++ me :: ev').filter (fun x => x % 2 == 0) = me :: ev' := by
        rw [List.filter_append]
        have ha : od.filter (fun x => x % 2 == 0) = [] := List.filter_eq_nil_iff.mpr (fun x hx => by simp [hod_all x hx])
        have hb : (me :: ev').filter (fun x => x % 2 == 0) = me :: ev' := List.filter_eq_self.mpr (fun x hx => by
          simp only [List.mem_cons] at hx; rcases hx with rfl | hx'; simp [hme_ev]; simp [hev_all x hx'])
        rw [ha, hb, List.nil_append]
      have h2 : (od ++ me :: ev').filter (fun x => x % 2 == 1) = od := by
        rw [List.filter_append]
        have ha : od.filter (fun x => x % 2 == 1) = od := List.filter_eq_self.mpr (fun x hx => by simp [hod_all x hx])
        have hb : (me :: ev').filter (fun x => x % 2 == 1) = [] := List.filter_eq_nil_iff.mpr (fun x hx => by
          simp only [List.mem_cons] at hx; rcases hx with rfl | hx'; simp [hme_ev]; simp [hev_all x hx'])
        rw [ha, hb, List.append_nil]
      simp [h1, h2]
    · intro l hl
      dsimp only [bucket, withEv] at hl
      rw [List.mem_filter, List.mem_filter, mem_pEdOuBWList_iff] at hl
      have hsplit_l := split_odds_evens_of_pEdOu hl.1.1
      have hhd : (l.filter (fun x => x % 2 == 0)).head? = some me := (decide_eq_true_eq.mp hl.2).1
      cases hev : l.filter (fun x => x % 2 == 0) with
      | nil => rw [hev] at hhd; simp at hhd
      | cons a ev' =>
        rw [hev] at hhd; have ha : a = me := Option.some.inj hhd
        dsimp only; rw [hev, ha] at hsplit_l
        exact hsplit_l.symm
  let allBuckets : List (List Nat) :=
    mes.flatMap (fun me => if me ≤ n then (List.range (n - me + 1)).flatMap (fun j => bucket me j) else [])
  have hall_len : allBuckets.length =
      (mes.map (fun me =>
        if me ≤ n then
          ((List.range (n - me + 1)).map (fun j =>
            (distinctPartsFrom (descRange 2 (me - 2) 2) j).length *
            (partsFrom (descRange (me + 1) N 2) (n - me - j)).length)).sum
        else 0)).sum := by
    dsimp only [allBuckets]
    rw [length_flatMap_eq_sum]
    congr 1; apply List.map_congr_left; intro me hme
    dsimp only [mes] at hme; rw [List.mem_map] at hme; rcases hme with ⟨k, _, rfl⟩
    split
    · next hle =>
      rw [length_flatMap_eq_sum]
      congr 1; apply List.map_congr_left; intro j hj
      rw [List.mem_range] at hj
      exact hbucket_len (2 * (k + 1)) hle j (by omega) (by omega) (by omega)
    · rfl
  have hall_nd : allBuckets.Nodup := by
    dsimp only [allBuckets]
    apply nodup_flatMap_disjoint hmes_nd
    · intro me _
      split
      · apply nodup_flatMap_disjoint List.nodup_range
        · intro j _; exact ((nodup_pEdOuBWList n).filter _).filter _
        · intro j1 _ j2 _ hne l hl1 hl2
          dsimp only [bucket] at hl1 hl2
          rw [List.mem_filter, decide_eq_true_eq] at hl1 hl2
          exact hne (hl1.2.2.symm.trans hl2.2.2)
      · simp
    · intro me1 _ me2 _ hne l hl1 hl2
      split at hl1
      · split at hl2
        · rw [List.mem_flatMap] at hl1 hl2
          rcases hl1 with ⟨j1, _, hl1⟩; rcases hl2 with ⟨j2, _, hl2⟩
          dsimp only [bucket] at hl1 hl2
          rw [List.mem_filter, decide_eq_true_eq] at hl1 hl2
          exact hne (Option.some.inj (hl1.2.1.symm.trans hl2.2.1))
        · simp at hl2
      · simp at hl1
  have hwith_eq : withEv.length = allBuckets.length := by
    apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l) ((nodup_pEdOuBWList n).filter _) hall_nd
    · intro l hl
      rw [List.mem_filter, mem_pEdOuBWList_iff] at hl
      have hne_ev : l.filter (fun x => x % 2 == 0) ≠ [] := by
        intro h; have := hl.2; simp [h] at this
      cases hev : l.filter (fun x => x % 2 == 0) with
      | nil => exact absurd hev hne_ev
      | cons me ev' =>
        have hme_in : me ∈ l.filter (fun x => x % 2 == 0) := by rw [hev]; simp
        have hme_ev : me % 2 = 0 := by simpa using (List.mem_filter.mp hme_in).2
        have hme_pos : 1 ≤ me := hl.1.1.2.1 me (List.mem_filter.mp hme_in).1
        have hsplit_l := split_odds_evens_of_pEdOu hl.1
        have hsum_l := hl.1.1.2.2
        have hsum_split : (l.filter (fun x => x % 2 == 1)).sum + (me + ev'.sum) = n := by
          have := congrArg List.sum hsplit_l; rw [hev] at this; simp [hsum_l] at this; exact this.symm
        have hme_le : me ≤ n := by omega
        dsimp only [allBuckets]; rw [List.mem_flatMap]
        refine ⟨me, ?_, ?_⟩
        · dsimp only [mes]; rw [List.mem_map]
          exact ⟨me / 2 - 1, List.mem_range.mpr (by omega), by omega⟩
        · simp only [hme_le, ↓reduceIte, List.mem_flatMap]
          refine ⟨ev'.sum, List.mem_range.mpr (by omega), ?_⟩
          rw [List.mem_filter, List.mem_filter, mem_pEdOuBWList_iff]
          exact ⟨⟨hl.1, hl.2⟩, by simp [hev]⟩
    · intro l hl
      dsimp only [allBuckets] at hl; rw [List.mem_flatMap] at hl
      rcases hl with ⟨me, _, hl⟩
      split at hl
      · rw [List.mem_flatMap] at hl; rcases hl with ⟨j, _, hl⟩
        exact (List.mem_filter.mp hl).1
      · simp at hl
    · intro _ _; rfl
    · intro _ _; rfl
  unfold p_ed_ou_BW
  rw [← hsplit, hpure]
  change (partsFrom (descRange 1 N 2) n).length + withEv.length = _
  rw [hwith_eq, hall_len]

/-! #### 5B: Euler's Pentagonal Number Theorem (Franklin's Involution) -/

def distPartList (n : Nat) : List (List Nat) :=
  (partitions n).filter (fun l => decide (l.Pairwise (· > ·)))

def distEvenList (n : Nat) : List (List Nat) :=
  (distPartList n).filter (fun l => l.length % 2 == 0)

def distOddList (n : Nat) : List (List Nat) :=
  (distPartList n).filter (fun l => l.length % 2 == 1)

def de_cnt (n : Nat) : Nat := (distEvenList n).length
def do_cnt (n : Nat) : Nat := (distOddList n).length

theorem mem_distPartList_iff (n : Nat) (l : List Nat) :
    l ∈ distPartList n ↔ IsPartition n l ∧ l.Pairwise (· > ·) := by
  unfold distPartList
  rw [List.mem_filter, mem_partitions_iff, decide_eq_true_eq]

theorem mem_distEvenList_iff (n : Nat) (l : List Nat) :
    l ∈ distEvenList n ↔ IsPartition n l ∧ l.Pairwise (· > ·) ∧ l.length % 2 = 0 := by
  unfold distEvenList
  rw [List.mem_filter, mem_distPartList_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem mem_distOddList_iff (n : Nat) (l : List Nat) :
    l ∈ distOddList n ↔ IsPartition n l ∧ l.Pairwise (· > ·) ∧ l.length % 2 = 1 := by
  unfold distOddList
  rw [List.mem_filter, mem_distPartList_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem nodup_distPartList (n : Nat) : (distPartList n).Nodup := (nodup_partitions n).filter _
theorem nodup_distEvenList (n : Nat) : (distEvenList n).Nodup := (nodup_distPartList n).filter _
theorem nodup_distOddList (n : Nat) : (distOddList n).Nodup := (nodup_distPartList n).filter _

/-- Descending consecutive run `[a, a - 1, ..., a - k + 1]`. -/
def descRun : Nat → Nat → List Nat
  | _, 0 => []
  | a, k + 1 => a :: descRun (a - 1) k

theorem descRun_length (a k : Nat) : (descRun a k).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k' ih => simp [descRun, ih]

theorem descRun_sum (a k : Nat) (h : k ≤ a + 1) :
    2 * (descRun a k).sum = k * (2 * a + 1 - k) := by
  induction k generalizing a with
  | zero => simp [descRun]
  | succ k' ih =>
    have hrec := ih (a - 1) (by omega)
    simp only [descRun, List.sum_cons]
    cases k' with
    | zero => simp [descRun]
    | succ k'' =>
      have ha1 : 1 ≤ a := by omega
      have h1 : 2 * (a - 1) + 1 - (k'' + 1) = 2 * a - 2 - k'' := by omega
      rw [h1] at hrec
      have h2 : (k'' + 1 + 1) * (2 * a + 1 - (k'' + 1 + 1)) =
          (k'' + 1) * (2 * a - 2 - k'') + 2 * a := by
        have hb : 2 * a + 1 - (k'' + 1 + 1) = (2 * a - 2 - k'') + 1 := by omega
        rw [hb, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      omega

/-- Length of the maximal consecutive decreasing prefix (`a, a-1, a-2, ...`). -/
def slope : List Nat → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: tl => if a = b + 1 then 1 + slope (b :: tl) else 1

theorem slope_pos {l : List Nat} (hne : l ≠ []) : 1 ≤ slope l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a tl =>
    cases tl with
    | nil => simp [slope]
    | cons b tl' => unfold slope; split <;> omega

theorem slope_le_length (l : List Nat) : slope l ≤ l.length := by
  induction l with
  | nil => simp [slope]
  | cons a tl ih =>
    cases tl with
    | nil => simp [slope]
    | cons b tl' =>
      unfold slope; split
      · simp only [List.length_cons] at ih ⊢; omega
      · simp

theorem slope_decomp : ∀ (l : List Nat), l.Pairwise (· > ·) →
    match l with
    | [] => True
    | a :: _ =>
      l.take (slope l) = descRun a (slope l) ∧
      (slope l < l.length →
        l[slope l - 1]! ≥ l[slope l]! + 2)
  | [], _ => trivial
  | [a], _ => by simp [slope, descRun]
  | a :: b :: tl, hpw => by
    have hpw_c := List.pairwise_cons.mp hpw
    have hab : a > b := hpw_c.1 b (by simp)
    have hrec := slope_decomp (b :: tl) hpw_c.2
    simp only [slope]
    by_cases h1 : a = b + 1
    · subst h1
      simp only [↓reduceIte]
      have hpos : 1 ≤ slope (b :: tl) := slope_pos (List.cons_ne_nil b tl)
      refine ⟨?_, ?_⟩
      · have htk : ((b + 1) :: b :: tl).take (1 + slope (b :: tl)) = (b + 1) :: (b :: tl).take (slope (b :: tl)) := by
          rw [Nat.add_comm]; rfl
        rw [htk, hrec.1]
        have hstep : descRun (b + 1) (1 + slope (b :: tl)) = (b + 1) :: descRun ((b + 1) - 1) (slope (b :: tl)) := by
          rw [Nat.add_comm 1 (slope (b :: tl))]; rfl
        rw [hstep, Nat.add_sub_cancel]
      · intro hlt
        simp only [List.length_cons] at hlt
        have hlt' : slope (b :: tl) < (b :: tl).length := by simp; omega
        have h1' : 1 + slope (b :: tl) - 1 = (slope (b :: tl) - 1) + 1 := by omega
        have h2' : 1 + slope (b :: tl) = slope (b :: tl) + 1 := by omega
        rw [h1', h2', List.getElem!_cons_succ, List.getElem!_cons_succ]
        exact hrec.2 hlt'
    · simp only [h1, ↓reduceIte]
      refine ⟨by simp [descRun], fun _ => by simp; omega⟩

def addOneFirst : Nat → List Nat → List Nat
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, x :: tl => (x + 1) :: addOneFirst k tl

def subOneFirst : Nat → List Nat → List Nat
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, x :: tl => (x - 1) :: subOneFirst k tl

theorem addOneFirst_length (k : Nat) (l : List Nat) : (addOneFirst k l).length = l.length := by
  induction k generalizing l with
  | zero => rfl
  | succ k' ih => cases l <;> simp [addOneFirst, ih]

theorem subOneFirst_length (k : Nat) (l : List Nat) : (subOneFirst k l).length = l.length := by
  induction k generalizing l with
  | zero => rfl
  | succ k' ih => cases l <;> simp [subOneFirst, ih]

theorem addOneFirst_sum (k : Nat) (l : List Nat) (h : k ≤ l.length) :
    (addOneFirst k l).sum = l.sum + k := by
  induction k generalizing l with
  | zero => simp [addOneFirst]
  | succ k' ih =>
    cases l with
    | nil => simp at h
    | cons a tl =>
      simp only [addOneFirst, List.sum_cons, List.length_cons] at h ⊢
      rw [ih tl (by omega)]; omega

theorem subOneFirst_sum (k : Nat) (l : List Nat) (h : k ≤ l.length) (hpos : ∀ x ∈ l, 1 ≤ x) :
    (subOneFirst k l).sum + k = l.sum := by
  induction k generalizing l with
  | zero => simp [subOneFirst]
  | succ k' ih =>
    cases l with
    | nil => simp at h
    | cons a tl =>
      have ha := hpos a (by simp)
      simp only [subOneFirst, List.sum_cons, List.length_cons] at h ⊢
      have := ih tl (by omega) (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      omega

theorem subOneFirst_addOneFirst (k : Nat) (l : List Nat) :
    subOneFirst k (addOneFirst k l) = l := by
  induction k generalizing l with
  | zero => rfl
  | succ k' ih => cases l <;> simp [addOneFirst, subOneFirst, ih]

theorem addOneFirst_subOneFirst (k : Nat) (l : List Nat) (hpos : ∀ x ∈ l, 1 ≤ x) :
    addOneFirst k (subOneFirst k l) = l := by
  induction k generalizing l with
  | zero => rfl
  | succ k' ih =>
    cases l with
    | nil => rfl
    | cons a tl =>
      have ha := hpos a (by simp)
      simp only [subOneFirst, addOneFirst]
      rw [ih tl (fun x hx => hpos x (List.mem_cons_of_mem _ hx))]
      congr 1; omega

theorem addOneFirst_strict (k : Nat) (l : List Nat) (hpw : l.Pairwise (· > ·)) :
    (addOneFirst k l).Pairwise (· > ·) ∧ (∀ x ∈ addOneFirst k l, 1 ≤ x → True) := by
  refine ⟨?_, fun _ _ _ => trivial⟩
  induction k generalizing l with
  | zero => exact hpw
  | succ k' ih =>
    cases l with
    | nil => exact List.Pairwise.nil
    | cons a tl =>
      have hpw_c := List.pairwise_cons.mp hpw
      simp only [addOneFirst, List.pairwise_cons]
      refine ⟨?_, ih tl hpw_c.2⟩
      intro y hy
      -- Every element y in addOneFirst k' tl is ≤ some x ∈ tl + 1, so < a + 1!
      have hle : ∃ x ∈ tl, y ≤ x + 1 := by
        clear hpw hpw_c ih
        induction k' generalizing tl y with
        | zero => exact ⟨y, hy, by omega⟩
        | succ m ihm =>
          cases tl with
          | nil => simp [addOneFirst] at hy
          | cons b tl' =>
            simp only [addOneFirst, List.mem_cons] at hy
            rcases hy with rfl | hy'
            · exact ⟨b, by simp, by omega⟩
            · rcases ihm tl' y hy' with ⟨x, hx, hle⟩
              exact ⟨x, List.mem_cons_of_mem _ hx, hle⟩
      rcases hle with ⟨x, hx, hle⟩
      have := hpw_c.1 x hx; omega

theorem addOneFirst_mem_ge (k : Nat) (l : List Nat) (c : Nat) (h : ∀ x ∈ l, c ≤ x) :
    ∀ x ∈ addOneFirst k l, c ≤ x := by
  induction k generalizing l with
  | zero => exact h
  | succ k' ih =>
    cases l with
    | nil => simp [addOneFirst]
    | cons a tl =>
      intro x hx; simp only [addOneFirst, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · have := h a (by simp); omega
      · exact ih tl (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx'

theorem addOneFirst_getLast (k : Nat) (l : List Nat) (hne : l ≠ []) (hk : k ≤ l.length) :
    (addOneFirst k l).getLast (by intro h; have := congrArg List.length h; rw [addOneFirst_length] at this; cases l <;> simp at this hne) =
      if k = l.length then l.getLast hne + 1 else l.getLast hne := by
  induction k generalizing l with
  | zero =>
    have hne0 : 0 ≠ l.length := by cases l <;> simp at hne ⊢
    simp [addOneFirst, hne0]
  | succ k' ih =>
    cases l with
    | nil => exact absurd rfl hne
    | cons a tl =>
      cases tl with
      | nil =>
        have hk0 : k' = 0 := by simp at hk; omega
        subst hk0; simp [addOneFirst]
      | cons b tl' =>
        have hne' : b :: tl' ≠ [] := List.cons_ne_nil b tl'
        have hne_add : addOneFirst k' (b :: tl') ≠ [] := by
          intro h; have := congrArg List.length h; rw [addOneFirst_length] at this; simp at this
        have hrec := ih (b :: tl') hne' (by simp at hk; omega)
        simp only [addOneFirst, List.getLast_cons hne_add, List.getLast_cons hne', List.length_cons]
        rw [hrec]
        by_cases heq : k' = tl'.length + 1
        · simp [heq]
        · simp [heq]

theorem addOneFirst_slope (k : Nat) (l : List Nat) (hpw : l.Pairwise (· > ·))
    (hk1 : 1 ≤ k) (hk_le : k ≤ slope l) :
    slope (addOneFirst k l) = k := by
  induction k generalizing l with
  | zero => omega
  | succ k' ih =>
    cases l with
    | nil => simp [slope] at hk_le
    | cons a tl =>
      cases k' with
      | zero =>
        cases tl with
        | nil => simp [addOneFirst, slope]
        | cons b tl' =>
          have hab : a > b := (List.pairwise_cons.mp hpw).1 b (by simp)
          have hne : ¬ (a + 1 = b + 1) := by omega
          simp only [addOneFirst, slope, hne, ↓reduceIte]
      | succ k'' =>
        cases tl with
        | nil => simp [slope] at hk_le
        | cons b tl' =>
          have hpw_c := List.pairwise_cons.mp hpw
          simp only [slope] at hk_le
          by_cases hab : a = b + 1
          · simp only [hab, ↓reduceIte] at hk_le
            have hrec := ih (b :: tl') hpw_c.2 (by omega) (by omega)
            simp only [addOneFirst, slope]
            rw [hab]
            simp only [↓reduceIte]
            change 1 + slope (addOneFirst (k'' + 1) (b :: tl')) = k'' + 1 + 1
            rw [hrec]; omega
          · simp only [hab, ↓reduceIte] at hk_le; omega

theorem subOneFirst_strict (k : Nat) (l : List Nat) (hpw : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 1 ≤ x) (hk_le : k ≤ l.length)
    (hgap : k < l.length → l[k - 1]! ≥ l[k]! + 2) :
    (subOneFirst k l).Pairwise (· > ·) := by
  induction k generalizing l with
  | zero => exact hpw
  | succ k' ih =>
    cases l with
    | nil => simp at hk_le
    | cons a tl =>
      have hpw_c := List.pairwise_cons.mp hpw
      cases k' with
      | zero =>
        simp only [subOneFirst, List.pairwise_cons]
        refine ⟨?_, hpw_c.2⟩
        cases tl with
        | nil => simp
        | cons b tl' =>
          have hlt : 1 < (a :: b :: tl').length := by simp
          have hg := hgap hlt
          simp only [Nat.sub_self, List.getElem!_cons_zero, List.getElem!_cons_succ] at hg
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy'
          · omega
          · have := (List.pairwise_cons.mp hpw_c.2).1 y hy'; omega
      | succ k'' =>
        have hgap_tl : k'' + 1 < tl.length → tl[k'' + 1 - 1]! ≥ tl[k'' + 1]! + 2 := by
          intro hlt
          have hlt' : k'' + 1 + 1 < (a :: tl).length := by simp; omega
          have hg := hgap hlt'
          have h1 : k'' + 1 + 1 - 1 = k'' + 1 := by omega
          have h2 : k'' + 1 - 1 = k'' := by omega
          rw [h1, List.getElem!_cons_succ, List.getElem!_cons_succ] at hg
          rw [h2]; exact hg
        have hrec := ih tl hpw_c.2 (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) (by simp at hk_le; omega) hgap_tl
        simp only [subOneFirst, List.pairwise_cons]
        refine ⟨?_, hrec⟩
        intro y hy
        cases tl with
        | nil => simp [subOneFirst] at hy
        | cons b tl' =>
          have hab : a > b := hpw_c.1 b (by simp)
          have hb1 : 1 ≤ b := hpos b (by simp)
          simp only [subOneFirst, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · omega
          · have hpw_rec := List.pairwise_cons.mp hrec
            have := hpw_rec.1 y hy'; omega

theorem subOneFirst_slope_ge (k : Nat) (l : List Nat) (hpw : l.Pairwise (· > ·))
    (hk1 : 1 ≤ k) (hk_le : k ≤ slope l) (hpos : ∀ x ∈ l, 2 ≤ x) :
    k ≤ slope (subOneFirst k l) := by
  induction k generalizing l with
  | zero => omega
  | succ k' ih =>
    cases l with
    | nil => simp [slope] at hk_le
    | cons a tl =>
      cases k' with
      | zero => exact slope_pos (by simp [subOneFirst])
      | succ k'' =>
        cases tl with
        | nil => simp [slope] at hk_le
        | cons b tl' =>
          have hpw_c := List.pairwise_cons.mp hpw
          simp only [slope] at hk_le
          by_cases hab : a = b + 1
          · simp only [hab, ↓reduceIte] at hk_le
            have hrec := ih (b :: tl') hpw_c.2 (by omega) (by omega)
              (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
            have hb2 : 2 ≤ b := hpos b (by simp)
            simp only [subOneFirst, slope]
            have hab1 : a - 1 = (b - 1) + 1 := by omega
            simp only [hab1, ↓reduceIte]
            change k'' + 1 + 1 ≤ 1 + slope (subOneFirst (k'' + 1) (b :: tl'))
            omega
          · simp only [hab, ↓reduceIte] at hk_le; omega

theorem slope_append_ge (l : List Nat) (x : Nat) : slope l ≤ slope (l ++ [x]) := by
  induction l with
  | nil => simp [slope]
  | cons a tl ih =>
    cases tl with
    | nil => simp only [List.singleton_append, slope]; split <;> omega
    | cons b tl' =>
      have h1 : (a :: b :: tl') ++ [x] = a :: ((b :: tl') ++ [x]) := rfl
      have h2 : (b :: tl') ++ [x] = b :: (tl' ++ [x]) := rfl
      rw [h1, h2]
      simp only [slope]
      split
      · rw [← h2]; omega
      · exact Nat.le_refl 1

def isPentFix (l : List Nat) : Bool :=
  if h : l = [] then true
  else
    let t := slope l
    let s := l.getLast h
    decide (t = l.length ∧ (s = t ∨ s = t + 1))

def franklin (l : List Nat) : List Nat :=
  if h : l = [] then []
  else
    let t := slope l
    let s := l.getLast h
    if s ≤ t then addOneFirst s l.dropLast
    else subOneFirst t l ++ [t]

theorem franklin_involution {n : Nat} {l : List Nat}
    (hp : IsPartition n l) (hstr : l.Pairwise (· > ·)) (hnotfix : isPentFix l = false) :
    IsPartition n (franklin l) ∧ (franklin l).Pairwise (· > ·) ∧
    isPentFix (franklin l) = false ∧
    (franklin l).length % 2 ≠ l.length % 2 ∧
    franklin (franklin l) = l := by
  rcases hp with ⟨hpw, hpos, hsum⟩
  have hne : l ≠ [] := by
    intro h; subst h; simp [isPentFix] at hnotfix
  have hfix_neg : ¬ (slope l = l.length ∧ (l.getLast hne = slope l ∨ l.getLast hne = slope l + 1)) := by
    unfold isPentFix at hnotfix
    simp only [hne, ↓reduceDIte, decide_eq_false_iff_not] at hnotfix
    exact hnotfix
  have hs_pos : 1 ≤ l.getLast hne := hpos _ (List.getLast_mem hne)
  have ht_pos : 1 ≤ slope l := slope_pos hne
  have ht_le : slope l ≤ l.length := slope_le_length l
  have hdl := dropLast_append_getLast l hne
  have hdl_len : l.dropLast.length + 1 = l.length := by
    rw [List.length_dropLast]; cases l <;> simp at hne ⊢
  unfold franklin; simp only [hne, ↓reduceDIte]
  by_cases hst : l.getLast hne ≤ slope l
  · -- Case 1: s ≤ t -> addOneFirst s l.dropLast
    simp only [hst, ↓reduceIte]
    let s := l.getLast hne
    let t := slope l
    have hs_le_dl : s ≤ l.dropLast.length := by
      by_cases hteq : t = l.length
      · have hs_ne_t : s ≠ t := fun h => hfix_neg ⟨hteq, Or.inl h⟩
        omega
      · omega
    have hdl_ne : l.dropLast ≠ [] := by
      intro h; rw [h] at hs_le_dl; simp at hs_le_dl; omega
    have hdl_str : l.dropLast.Pairwise (· > ·) := (List.pairwise_append.mp (hdl ▸ hstr)).1
    have hdl_gt_s : ∀ x ∈ l.dropLast, x ≥ s + 1 := fun x hx => by
      have := (List.pairwise_append.mp (hdl ▸ hstr)).2.2 x hx s (List.mem_singleton_self s); omega
    have hdl_slope : s ≤ slope l.dropLast := by
      have hdrop_slope : ∀ (u : List Nat) (x : Nat), slope (u ++ [x]) ≤ slope u + 1 := by
        intro u x
        induction u with
        | nil => simp [slope]
        | cons a tl ih =>
          cases tl with
          | nil => simp only [List.singleton_append, slope]; split <;> omega
          | cons b tl' =>
            have h1 : (a :: b :: tl') ++ [x] = a :: ((b :: tl') ++ [x]) := rfl
            have h2 : (b :: tl') ++ [x] = b :: (tl' ++ [x]) := rfl
            rw [h1, h2]; simp only [slope]; split
            · rw [← h2]; omega
            · omega
      have h1 : t ≤ slope l.dropLast + 1 := by
        have := hdrop_slope l.dropLast s; rw [hdl] at this; exact this
      by_cases hteq : t = l.length
      · have hs_ne_t : s ≠ t := fun h => hfix_neg ⟨hteq, Or.inl h⟩
        omega
      · have hdrop_eq : ∀ (u : List Nat) (x : Nat), slope (u ++ [x]) ≤ u.length → slope u ≥ slope (u ++ [x]) := by
          intro u x
          induction u with
          | nil => simp [slope]
          | cons a tl ih =>
            cases tl with
            | nil => simp only [List.singleton_append, slope, List.length_singleton]; split <;> omega
            | cons b tl' =>
              have h1 : (a :: b :: tl') ++ [x] = a :: ((b :: tl') ++ [x]) := rfl
              have h2 : (b :: tl') ++ [x] = b :: (tl' ++ [x]) := rfl
              rw [h1, h2]; simp only [slope, List.length_cons]
              split
              · intro hle; rw [← h2] at hle; have := ih (by simp only [List.length_cons]; omega); rw [← h2]; omega
              · intro _; omega
        have := hdrop_eq l.dropLast s (by rw [hdl]; omega)
        rw [hdl] at this; omega
    let out := addOneFirst s l.dropLast
    have hout_len : out.length = l.dropLast.length := addOneFirst_length s l.dropLast
    have hout_ne : out ≠ [] := by intro h; rw [h] at hout_len; cases hdl' : l.dropLast <;> simp [hdl'] at hout_len hdl_ne
    have hout_str : out.Pairwise (· > ·) := (addOneFirst_strict s l.dropLast hdl_str).1
    have hout_slope : slope out = s := addOneFirst_slope s l.dropLast hdl_str hs_pos hdl_slope
    have hout_last : out.getLast hout_ne = if s = l.dropLast.length then l.dropLast.getLast hdl_ne + 1 else l.dropLast.getLast hdl_ne :=
      addOneFirst_getLast s l.dropLast hdl_ne hs_le_dl
    have hdl_last_ge : l.dropLast.getLast hdl_ne ≥ s + 1 := hdl_gt_s _ (List.getLast_mem hdl_ne)
    have hout_last_gt : out.getLast hout_ne > slope out := by rw [hout_slope, hout_last]; split <;> omega
    have hout_notfix : isPentFix out = false := by
      unfold isPentFix; simp only [hout_ne, ↓reduceDIte, decide_eq_false_iff_not]
      rintro ⟨heq_len, hlast_c⟩
      have hs_eq_dl : s = l.dropLast.length := by rw [hout_slope, hout_len] at heq_len; exact heq_len
      rw [hout_last, hout_slope] at hlast_c
      simp only [hs_eq_dl, ↓reduceIte] at hlast_c
      omega
    have hout_sum : out.sum = n := by
      have h1 : out.sum = l.dropLast.sum + s := addOneFirst_sum s l.dropLast hs_le_dl
      have h2 := congrArg List.sum hdl
      simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, hsum] at h2
      dsimp only [s] at h1
      omega
    have hout_pos : ∀ x ∈ out, 1 ≤ x := addOneFirst_mem_ge s l.dropLast 1 (fun x hx => by have := hdl_gt_s x hx; omega)
    refine ⟨⟨hout_str.imp Nat.le_of_lt, hout_pos, hout_sum⟩, hout_str, hout_notfix, ?_, ?_⟩
    · change out.length % 2 ≠ l.length % 2; omega
    · change (if h : out = [] then [] else
        let t := slope out; let s := out.getLast h; if s ≤ t then addOneFirst s out.dropLast else subOneFirst t out ++ [t]) = l
      simp only [hout_ne, ↓reduceDIte]
      have hnotle : ¬ (out.getLast hout_ne ≤ slope out) := by omega
      dsimp only [out] at hnotle hout_slope
      split
      · exfalso; exact hnotle ‹_›
      · rw [hout_slope, subOneFirst_addOneFirst, hdl]
  · -- Case 2: s > t -> subOneFirst t l ++ [t]
    simp only [hst, ↓reduceIte]
    let s := l.getLast hne
    let t := slope l
    have hs_gt_t : s > t := by omega
    have hl_ge2 : ∀ x ∈ l, 2 ≤ x := fun x hx => by
      have hx_ge_s : x ≥ s := by
        rw [← hdl, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Nat.le_of_lt ((List.pairwise_append.mp (hdl ▸ hstr)).2.2 x hx s (List.mem_singleton_self s))
        · exact Nat.le_refl _
      omega
    have hgap : t < l.length → l[t - 1]! ≥ l[t]! + 2 := by
      dsimp only [t]
      have hd := slope_decomp l hstr
      cases hl_c : l with
      | nil => exact absurd hl_c hne
      | cons a tl =>
        rw [hl_c] at hd
        exact hd.2
    have hsub_str : (subOneFirst t l).Pairwise (· > ·) := subOneFirst_strict t l hstr hpos ht_le hgap
    have hsub_len : (subOneFirst t l).length = l.length := subOneFirst_length t l
    have hsub_gt_t : ∀ x ∈ subOneFirst t l, x > t := by
      by_cases hteq : t = l.length
      · have hs_ge : s ≥ t + 2 := by
          have : s ≠ t + 1 := fun h => hfix_neg ⟨hteq, Or.inr h⟩
          omega
        have hall_ge : ∀ y ∈ l, y ≥ t + 2 := fun y hy => by
          rw [← hdl, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · have := (List.pairwise_append.mp (hdl ▸ hstr)).2.2 y hy s (List.mem_singleton_self s); omega
          · exact hs_ge
        have hsub_ge : ∀ (k : Nat) (u : List Nat), (∀ y ∈ u, y ≥ t + 2) → ∀ x ∈ subOneFirst k u, x ≥ t + 1 := by
          intro k u
          induction k generalizing u with
          | zero => intro hu x hx; have := hu x hx; omega
          | succ k' ih =>
            cases u with
            | nil => intro _ x hx; simp [subOneFirst] at hx
            | cons a tl =>
              intro hu x hx; simp only [subOneFirst, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · have := hu a (by simp); omega
              · exact ih tl (fun y hy => hu y (List.mem_cons_of_mem _ hy)) x hx'
        intro x hx; have := hsub_ge t l hall_ge x hx; omega
      · have ht_le_dl : t ≤ l.dropLast.length := by omega
        have hsub_app : ∀ (k : Nat) (u v : List Nat), k ≤ u.length → subOneFirst k (u ++ v) = subOneFirst k u ++ v := by
          intro k u v
          induction k generalizing u with
          | zero => intro _; rfl
          | succ k' ih =>
            cases u with
            | nil => intro h; simp at h
            | cons a tl => intro h; simp only [List.cons_append, subOneFirst]; exact congrArg _ (ih tl (by simp at h; omega))
        have hsub_eq : subOneFirst t l = subOneFirst t l.dropLast ++ [s] := by
          have := hsub_app t l.dropLast [s] ht_le_dl
          rw [hdl] at this; exact this
        have hdl_ge : ∀ y ∈ l.dropLast, y ≥ t + 2 := fun y hy => by
          have := (List.pairwise_append.mp (hdl ▸ hstr)).2.2 y hy s (List.mem_singleton_self s); omega
        have hsub_ge : ∀ (k : Nat) (u : List Nat), (∀ y ∈ u, y ≥ t + 2) → ∀ x ∈ subOneFirst k u, x ≥ t + 1 := by
          intro k u
          induction k generalizing u with
          | zero => intro hu x hx; have := hu x hx; omega
          | succ k' ih =>
            cases u with
            | nil => intro _ x hx; simp [subOneFirst] at hx
            | cons a tl =>
              intro hu x hx; simp only [subOneFirst, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · have := hu a (by simp); omega
              · exact ih tl (fun y hy => hu y (List.mem_cons_of_mem _ hy)) x hx'
        intro x hx
        rw [hsub_eq, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have := hsub_ge t l.dropLast hdl_ge x hx; omega
        · omega
    let out := subOneFirst t l ++ [t]
    have hout_ne : out ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil t [])
    have hout_str : out.Pairwise (· > ·) := by
      rw [List.pairwise_append]
      exact ⟨hsub_str, by simp, fun x hx y hy => by simp at hy; subst hy; exact hsub_gt_t x hx⟩
    have hout_len : out.length = l.length + 1 := by simp [out, hsub_len]
    have hout_last : out.getLast hout_ne = t := by simp [out]
    have hout_slope_ge : t ≤ slope out := by
      have h1 := subOneFirst_slope_ge t l hstr ht_pos (Nat.le_refl t) hl_ge2
      have h2 := slope_append_ge (subOneFirst t l) t
      dsimp only [out]; omega
    have hout_notfix : isPentFix out = false := by
      unfold isPentFix; simp only [hout_ne, ↓reduceDIte, decide_eq_false_iff_not]
      rintro ⟨heq_len, hlast_c⟩
      rw [hout_last, heq_len, hout_len] at hlast_c
      omega
    have hout_sum : out.sum = n := by
      have h1 := subOneFirst_sum t l ht_le hpos
      simp only [out, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    have hout_pos : ∀ x ∈ out, 1 ≤ x := fun x hx => by
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; have := hsub_gt_t x hx; omega; omega
    refine ⟨⟨hout_str.imp Nat.le_of_lt, hout_pos, hout_sum⟩, hout_str, hout_notfix, ?_, ?_⟩
    · change out.length % 2 ≠ l.length % 2; omega
    · change (if h : out = [] then [] else
        let t := slope out; let s := out.getLast h; if s ≤ t then addOneFirst s out.dropLast else subOneFirst t out ++ [t]) = l
      simp only [hout_ne, ↓reduceDIte, hout_last]
      have hle : t ≤ slope out := hout_slope_ge
      simp only [hle, ↓reduceIte]
      have hdl_out : out.dropLast = subOneFirst t l := by
        simp [out, List.dropLast_append_of_ne_nil]
      rw [hdl_out]
      exact addOneFirst_subOneFirst t l hpos

def pentFixList : List (List Nat) :=
  [] :: (List.range 23).flatMap (fun k =>
    let t := k + 1
    [descRun (2 * t - 1) t, descRun (2 * t) t])

theorem checkPentFixEven_ok :
    binAll 10 (fun n =>
      if n > 819 then true
      else decide ((pentFixList.filter (fun μ => decide (μ.sum = n ∧ μ.length % 2 = 0))).length =
                   if pentEven.contains n then 1 else 0)) 0 = true := by decide

theorem checkPentFixOdd_ok :
    binAll 10 (fun n =>
      if n > 819 then true
      else decide ((pentFixList.filter (fun μ => decide (μ.sum = n ∧ μ.length % 2 = 1))).length =
                   if pentOdd.contains n then 1 else 0)) 0 = true := by decide

theorem checkPentFix_nodup : pentFixList.Nodup := by decide

theorem descRun_getLast (x k : Nat) (hk : 1 ≤ k) (hkx : k ≤ x) :
    (descRun x k).getLast (by cases k with | zero => omega | succ _ => simp [descRun]) = x - (k - 1) := by
  induction k generalizing x with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => simp [descRun]
    | succ k'' =>
      have hne' : descRun (x - 1) (k'' + 1) ≠ [] := by simp [descRun]
      change (x :: descRun (x - 1) (k'' + 1)).getLast _ = x - (k'' + 1 + 1 - 1)
      rw [List.getLast_cons hne', ih (x - 1) (by omega) (by omega)]; omega

theorem pentFix_mem_iff {n : Nat} (hn : n ≤ 819) {l : List Nat} :
    (IsPartition n l ∧ l.Pairwise (· > ·) ∧ isPentFix l = true) ↔
    (l ∈ pentFixList ∧ l.sum = n) := by
  constructor
  · rintro ⟨⟨_, hpos, hsum⟩, hstr, hfix⟩
    cases l with
    | nil => exact ⟨by simp [pentFixList], hsum⟩
    | cons a tl =>
      have hne : a :: tl ≠ [] := List.cons_ne_nil a tl
      unfold isPentFix at hfix
      simp only [hne, ↓reduceDIte, decide_eq_true_eq] at hfix
      rcases hfix with ⟨hsl_eq, hlast_c⟩
      have hdecomp := slope_decomp (a :: tl) hstr
      have htake_all : (a :: tl).take (slope (a :: tl)) = a :: tl := by
        rw [hsl_eq]; exact List.take_length
      have hrun : a :: tl = descRun a (a :: tl).length :=
        htake_all.symm.trans (by rw [hdecomp.1, hsl_eq])
      let t := (a :: tl).length
      have ht_pos : 1 ≤ t := by simp [t]
      have hta : t ≤ a := by
        have hge : ∀ (u : List Nat), u.Pairwise (· > ·) → (∀ x ∈ u, 1 ≤ x) → ∀ x tl', u = x :: tl' → u.length ≤ x := by
          intro u
          induction u with
          | nil => intro _ _ _ _ h; cases h
          | cons x tl' ih =>
            intro hp hpo y tl'' heq
            rcases List.cons.inj heq with ⟨rfl, rfl⟩
            cases tl' with
            | nil => have := hpo x (by simp); simp; omega
            | cons z tl''' =>
              have hpc := List.pairwise_cons.mp hp
              have hxz := hpc.1 z (by simp)
              have hrec := ih hpc.2 (fun w hw => hpo w (List.mem_cons_of_mem _ hw)) z tl''' rfl
              simp only [List.length_cons] at hrec ⊢; omega
        exact hge (a :: tl) hstr hpos a tl rfl
      have hlast_eq : (a :: tl).getLast hne = a - (t - 1) := by
        have h1 := descRun_getLast a t ht_pos hta
        have h2 : (a :: tl).getLast hne = (descRun a t).getLast (by cases ht : t with | zero => omega | succ _ => simp [descRun]) := by
          have : ∀ (u v : List Nat) (hu : u ≠ []) (hv : v ≠ []), u = v → u.getLast hu = v.getLast hv := by
            intro u v hu hv h; subst h; rfl
          exact this (a :: tl) (descRun a t) hne _ hrun
        rw [h2, h1]
      rw [hlast_eq, hsl_eq] at hlast_c
      have hsum2 : 2 * n = t * (2 * a + 1 - t) := by
        have := descRun_sum a t (by omega)
        rw [← hrun, hsum] at this; exact this
      have ht_le23 : t ≤ 23 := by
        rcases hlast_c with h1 | h1
        · have ha : a = 2 * t - 1 := by omega
          have : 2 * n = t * (3 * t - 1) := by rw [hsum2, ha]; congr 1; omega
          by_cases h24 : 24 ≤ t
          · have : 24 * 71 ≤ t * (3 * t - 1) := Nat.mul_le_mul h24 (by omega)
            omega
          · omega
        · have ha : a = 2 * t := by omega
          have : 2 * n = t * (3 * t + 1) := by rw [hsum2, ha]; congr 1; omega
          by_cases h24 : 24 ≤ t
          · have : 24 * 73 ≤ t * (3 * t + 1) := Nat.mul_le_mul h24 (by omega)
            omega
          · omega
      refine ⟨?_, hsum⟩
      unfold pentFixList; rw [List.mem_cons]; right; rw [List.mem_flatMap]
      refine ⟨t - 1, List.mem_range.mpr (by omega), ?_⟩
      have ht_rw : t - 1 + 1 = t := by omega
      simp only [ht_rw, List.mem_cons, List.not_mem_nil, or_false]
      rcases hlast_c with h1 | h1
      · left
        have ha : a = 2 * t - 1 := by omega
        exact hrun.trans (by rw [ha]; simp [t])
      · right
        have ha : a = 2 * t := by omega
        exact hrun.trans (by rw [ha]; simp [t])
  · rintro ⟨hmem, hsum⟩
    -- Every element of pentFixList satisfies IsPartition l.sum l ∧ l.Pairwise (· > ·) ∧ isPentFix l = true
    have hall : pentFixList.all (fun μ =>
        decide (μ.Pairwise (· > ·)) && μ.all (fun x => decide (1 ≤ x)) && isPentFix μ) = true := by decide
    have h1 := List.all_eq_true.mp hall l hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
    exact ⟨⟨h1.1.1.imp Nat.le_of_lt, h1.1.2, hsum⟩, h1.1.1, h1.2⟩

theorem pentagonal_theorem (n : Nat) (hn : n ≤ 819) :
    de_cnt n + (if pentOdd.contains n then 1 else 0) =
    do_cnt n + (if pentEven.contains n then 1 else 0) := by
  have hev_split := length_filter_add_not (distEvenList n) isPentFix
  have hod_split := length_filter_add_not (distOddList n) isPentFix
  -- Non-fixed elements are in bijection via franklin!
  have hnonfix : ((distEvenList n).filter (fun l => !isPentFix l)).length =
      ((distOddList n).filter (fun l => !isPentFix l)).length := by
    apply length_eq_of_bij_on_nodup franklin franklin
      ((nodup_distEvenList n).filter _) ((nodup_distOddList n).filter _)
    · intro l hl
      rw [List.mem_filter, mem_distEvenList_iff] at hl
      have hnf : isPentFix l = false := by cases h : isPentFix l <;> simp [h] at hl ⊢
      have hf := franklin_involution hl.1.1 hl.1.2.1 hnf
      rw [List.mem_filter, mem_distOddList_iff]
      exact ⟨⟨hf.1, hf.2.1, by have := hf.2.2.2.1; have := hl.1.2.2; omega⟩, by simp [hf.2.2.1]⟩
    · intro l hl
      rw [List.mem_filter, mem_distOddList_iff] at hl
      have hnf : isPentFix l = false := by cases h : isPentFix l <;> simp [h] at hl ⊢
      have hf := franklin_involution hl.1.1 hl.1.2.1 hnf
      rw [List.mem_filter, mem_distEvenList_iff]
      exact ⟨⟨hf.1, hf.2.1, by have := hf.2.2.2.1; have := hl.1.2.2; omega⟩, by simp [hf.2.2.1]⟩
    · intro l hl
      rw [List.mem_filter, mem_distEvenList_iff] at hl
      have hnf : isPentFix l = false := by cases h : isPentFix l <;> simp [h] at hl ⊢
      exact (franklin_involution hl.1.1 hl.1.2.1 hnf).2.2.2.2
    · intro l hl
      rw [List.mem_filter, mem_distOddList_iff] at hl
      have hnf : isPentFix l = false := by cases h : isPentFix l <;> simp [h] at hl ⊢
      exact (franklin_involution hl.1.1 hl.1.2.1 hnf).2.2.2.2
  -- Fixed elements match pentFixList filtered by sum = n and parity!
  have hfix_ev : ((distEvenList n).filter isPentFix).length = if pentEven.contains n then 1 else 0 := by
    have hbij : ((distEvenList n).filter isPentFix).length =
        (pentFixList.filter (fun μ => decide (μ.sum = n ∧ μ.length % 2 = 0))).length := by
      apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l)
        ((nodup_distEvenList n).filter _) (checkPentFix_nodup.filter _)
      · intro l hl
        rw [List.mem_filter, mem_distEvenList_iff] at hl
        rw [List.mem_filter, decide_eq_true_eq]
        have hm := (pentFix_mem_iff hn).mp ⟨hl.1.1, hl.1.2.1, hl.2⟩
        exact ⟨hm.1, hm.2, hl.1.2.2⟩
      · intro l hl
        rw [List.mem_filter, decide_eq_true_eq] at hl
        rw [List.mem_filter, mem_distEvenList_iff]
        have hm := (pentFix_mem_iff hn).mpr ⟨hl.1, hl.2.1⟩
        exact ⟨⟨hm.1, hm.2.1, hl.2.2⟩, hm.2.2⟩
      · intro _ _; rfl
      · intro _ _; rfl
    rw [hbij]
    have hchk := binAll_spec 10 _ 0 checkPentFixEven_ok n (by omega) (by omega)
    have hnotgt : ¬ (n > 819) := by omega
    simp only [hnotgt, ↓reduceIte, decide_eq_true_eq] at hchk
    exact hchk
  have hfix_od : ((distOddList n).filter isPentFix).length = if pentOdd.contains n then 1 else 0 := by
    have hbij : ((distOddList n).filter isPentFix).length =
        (pentFixList.filter (fun μ => decide (μ.sum = n ∧ μ.length % 2 = 1))).length := by
      apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l)
        ((nodup_distOddList n).filter _) (checkPentFix_nodup.filter _)
      · intro l hl
        rw [List.mem_filter, mem_distOddList_iff] at hl
        rw [List.mem_filter, decide_eq_true_eq]
        have hm := (pentFix_mem_iff hn).mp ⟨hl.1.1, hl.1.2.1, hl.2⟩
        exact ⟨hm.1, hm.2, hl.1.2.2⟩
      · intro l hl
        rw [List.mem_filter, decide_eq_true_eq] at hl
        rw [List.mem_filter, mem_distOddList_iff]
        have hm := (pentFix_mem_iff hn).mpr ⟨hl.1, hl.2.1⟩
        exact ⟨⟨hm.1, hm.2.1, hl.2.2⟩, hm.2.2⟩
      · intro _ _; rfl
      · intro _ _; rfl
    rw [hbij]
    have hchk := binAll_spec 10 _ 0 checkPentFixOdd_ok n (by omega) (by omega)
    have hnotgt : ¬ (n > 819) := by omega
    simp only [hnotgt, ↓reduceIte, decide_eq_true_eq] at hchk
    exact hchk
  unfold de_cnt do_cnt
  omega

/-! #### 5C: Odd-partition cancellation involution `(q; q)_∞ ∑ p_o(n) q^n = (q²; q²)_∞` -/

def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: tl => if x > a then x :: a :: tl else a :: insertDesc x tl

theorem insertDesc_props (x : Nat) (l : List Nat) (hstr : l.Pairwise (· > ·)) (hnotmem : x ∉ l) :
    (insertDesc x l).Pairwise (· > ·) ∧
    (insertDesc x l).sum = l.sum + x ∧
    (insertDesc x l).length = l.length + 1 ∧
    (∀ y, y ∈ insertDesc x l ↔ y = x ∨ y ∈ l) ∧
    (insertDesc x l).erase x = l := by
  induction l with
  | nil => simp [insertDesc]
  | cons a tl ih =>
    have hpw_c := List.pairwise_cons.mp hstr
    have hxa : x ≠ a := fun h => hnotmem (h ▸ List.mem_cons_self)
    have hnot_tl : x ∉ tl := fun h => hnotmem (List.mem_cons_of_mem _ h)
    simp only [insertDesc]
    by_cases hgt : x > a
    · simp only [hgt, ↓reduceIte]
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, hstr⟩, by simp; omega, by simp, ?_, by simp⟩
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'; exact hgt; have := hpw_c.1 y hy'; omega
      · intro y; simp
    · simp only [hgt, ↓reduceIte]
      have hrec := ih hpw_c.2 hnot_tl
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, hrec.1⟩,
              by simp [hrec.2.1]; omega, by simp [hrec.2.2.1], ?_, ?_⟩
      · rw [hrec.2.2.2.1] at hy
        rcases hy with rfl | hy'; omega; exact hpw_c.1 y hy'
      · intro y; simp only [List.mem_cons, hrec.2.2.2.1]
        constructor
        · rintro (rfl | rfl | hy); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hy)
        · rintro (rfl | rfl | hy); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hy)
      · rw [List.erase_cons]
        have hba : (a == x) = false := by simp [show a ≠ x by omega]
        simp [hba, hrec.2.2.2.2]

theorem erase_strict_props (x : Nat) (l : List Nat) (hstr : l.Pairwise (· > ·)) (hmem : x ∈ l) :
    (l.erase x).Pairwise (· > ·) ∧
    (l.erase x).sum + x = l.sum ∧
    (l.erase x).length + 1 = l.length ∧
    (∀ y, y ∈ l.erase x ↔ y ∈ l ∧ y ≠ x) ∧
    insertDesc x (l.erase x) = l := by
  induction l with
  | nil => simp at hmem
  | cons a tl ih =>
    have hpw_c := List.pairwise_cons.mp hstr
    rw [List.erase_cons]
    by_cases hax : a = x
    · subst hax
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨hpw_c.2, by simp; omega, by simp, ?_, ?_⟩
      · intro y; constructor
        · intro hy; exact ⟨List.mem_cons_of_mem _ hy, fun heq => by subst heq; have := hpw_c.1 y hy; omega⟩
        · rintro ⟨hy, hne⟩; simp only [List.mem_cons] at hy; rcases hy with rfl | hy'; exact absurd rfl hne; exact hy'
      · cases tl with
        | nil => rfl
        | cons b tl' =>
          have hab : a > b := hpw_c.1 b (by simp)
          simp [insertDesc, hab]
    · have hba : (a == x) = false := by simp [hax]
      simp only [hba, Bool.false_eq_true, ↓reduceIte]
      have hxtl : x ∈ tl := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h; exact absurd rfl hax; exact h
      have hax_gt : a > x := hpw_c.1 x hxtl
      have hrec := ih hpw_c.2 hxtl
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => hpw_c.1 y ((hrec.2.2.2.1 y).mp hy).1, hrec.1⟩,
              by simp; omega, by simp; omega, ?_, ?_⟩
      · intro y; simp only [List.mem_cons, hrec.2.2.2.1]
        constructor
        · rintro (rfl | ⟨h1, h2⟩); exact ⟨Or.inl rfl, hax⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2⟩
      · simp only [insertDesc, show ¬ (x > a) by omega, ↓reduceIte, hrec.2.2.2.2]

def maxOdd (l : List Nat) : Nat := (l.filter (fun x => x % 2 == 1)).headD 0

theorem maxOdd_zero_iff {l : List Nat} (hpos : ∀ x ∈ l, 1 ≤ x) :
    maxOdd l = 0 ↔ ∀ x ∈ l, x % 2 = 0 := by
  unfold maxOdd
  cases hf : l.filter (fun x => x % 2 == 1) with
  | nil =>
    simp only [List.headD_nil, true_iff]
    intro x hx
    by_cases h1 : x % 2 = 1
    · have : x ∈ l.filter (fun y => y % 2 == 1) := List.mem_filter.mpr ⟨hx, by simp [h1]⟩
      rw [hf] at this; simp at this
    · omega
  | cons m tl =>
    simp only [List.headD_cons]
    have hm : m ∈ l.filter (fun x => x % 2 == 1) := by rw [hf]; simp
    have hml := (List.mem_filter.mp hm).1
    have hmo : m % 2 = 1 := by simpa using (List.mem_filter.mp hm).2
    have hmpos := hpos m hml
    constructor
    · intro h0; omega
    · intro hev; have := hev m hml; omega

theorem maxOdd_pos_props {l : List Nat} (hpw : l.Pairwise (· ≥ ·))
    (hgt : 0 < maxOdd l) :
    maxOdd l ∈ l ∧ maxOdd l % 2 = 1 ∧ ∀ x ∈ l, x % 2 = 1 → x ≤ maxOdd l := by
  unfold maxOdd at hgt ⊢
  cases hf : l.filter (fun x => x % 2 == 1) with
  | nil => rw [hf] at hgt; simp at hgt
  | cons m tl =>
    simp only [List.headD_cons]
    have hm : m ∈ l.filter (fun x => x % 2 == 1) := by rw [hf]; simp
    have hpw_f : (m :: tl).Pairwise (· ≥ ·) := hf ▸ hpw.filter _
    refine ⟨(List.mem_filter.mp hm).1, by simpa using (List.mem_filter.mp hm).2, ?_⟩
    intro x hx hxo
    have hxf : x ∈ m :: tl := hf ▸ List.mem_filter.mpr ⟨hx, by simp [hxo]⟩
    simp only [List.mem_cons] at hxf
    rcases hxf with rfl | hxf'
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp hpw_f).1 x hxf'

def oddCancelPair (p : List Nat × List Nat) : List Nat × List Nat :=
  let m1 := maxOdd p.1
  let m2 := p.2.headD 0
  if m1 = 0 ∧ m2 = 0 then p
  else if m1 ≥ m2 then (p.1.erase m1, m1 :: p.2)
  else (insertDesc m2 p.1, p.2.tail)

theorem pairwise_map_div2 {l : List Nat} (hstr : l.Pairwise (· > ·)) (hev : ∀ x ∈ l, x % 2 = 0) :
    (l.map (· / 2)).Pairwise (· > ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    have hpw_c := List.pairwise_cons.mp hstr
    have hae := hev a (by simp)
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih hpw_c.2 (fun x hx => hev x (List.mem_cons_of_mem _ hx))⟩
    intro y hy
    rw [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩
    have haz := hpw_c.1 z hz
    have hze := hev z (List.mem_cons_of_mem _ hz)
    omega

theorem odd_cancel_identity (n : Nat) :
    ((List.range (n + 1)).map (fun a => de_cnt a * po (n - a))).sum +
      (if n % 2 = 0 then do_cnt (n / 2) else 0) =
    ((List.range (n + 1)).map (fun a => do_cnt a * po (n - a))).sum +
      (if n % 2 = 0 then de_cnt (n / 2) else 0) := by
  let evPairs : List (List Nat × List Nat) :=
    (List.range (n + 1)).flatMap (fun a =>
      (distEvenList a).flatMap (fun μ => (oddPartList (n - a)).map (fun lam => (μ, lam))))
  let odPairs : List (List Nat × List Nat) :=
    (List.range (n + 1)).flatMap (fun a =>
      (distOddList a).flatMap (fun μ => (oddPartList (n - a)).map (fun lam => (μ, lam))))
  have hev_len : evPairs.length = ((List.range (n + 1)).map (fun a => de_cnt a * po (n - a))).sum := by
    dsimp only [evPairs]; rw [length_flatMap_eq_sum]
    congr 1; apply List.map_congr_left; intro a _
    rw [length_flatMap_eq_sum]
    have hrep : (distEvenList a).map (fun μ => ((oddPartList (n - a)).map (fun lam => (μ, lam))).length) =
        List.replicate (de_cnt a) (po (n - a)) := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp [de_cnt], fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; simp [po]⟩
    rw [hrep]
    clear hrep
    induction (de_cnt a) with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih, Nat.add_mul]; omega
  have hod_len : odPairs.length = ((List.range (n + 1)).map (fun a => do_cnt a * po (n - a))).sum := by
    dsimp only [odPairs]; rw [length_flatMap_eq_sum]
    congr 1; apply List.map_congr_left; intro a _
    rw [length_flatMap_eq_sum]
    have hrep : (distOddList a).map (fun μ => ((oddPartList (n - a)).map (fun lam => (μ, lam))).length) =
        List.replicate (do_cnt a) (po (n - a)) := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp [do_cnt], fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; simp [po]⟩
    rw [hrep]
    clear hrep
    induction (do_cnt a) with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih, Nat.add_mul]; omega
  have hev_mem : ∀ p, p ∈ evPairs ↔
      IsPartition p.1.sum p.1 ∧ p.1.Pairwise (· > ·) ∧ p.1.length % 2 = 0 ∧
      IsOddPart p.2.sum p.2 ∧ p.1.sum + p.2.sum = n := by
    intro ⟨μ, lam⟩; dsimp only [evPairs]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hp⟩
      rw [List.mem_range] at ha
      rw [List.mem_flatMap] at hp; rcases hp with ⟨μ', hμ', hp⟩
      rw [List.mem_map] at hp; rcases hp with ⟨lam', hlam', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [mem_distEvenList_iff] at hμ'; rw [mem_oddPartList_iff] at hlam'
      have h1 := hμ'.1.2.2; have h2 := hlam'.1.2.2
      exact ⟨h1 ▸ hμ'.1, hμ'.2.1, hμ'.2.2, h2 ▸ hlam', by omega⟩
    · rintro ⟨h1, h2, h3, h4, hsum⟩
      refine ⟨μ.sum, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨μ, (mem_distEvenList_iff μ.sum μ).mpr ⟨h1, h2, h3⟩, ?_⟩
      rw [List.mem_map]
      exact ⟨lam, (mem_oddPartList_iff (n - μ.sum) lam).mpr (by rw [show n - μ.sum = lam.sum by omega]; exact h4), rfl⟩
  have hod_mem : ∀ p, p ∈ odPairs ↔
      IsPartition p.1.sum p.1 ∧ p.1.Pairwise (· > ·) ∧ p.1.length % 2 = 1 ∧
      IsOddPart p.2.sum p.2 ∧ p.1.sum + p.2.sum = n := by
    intro ⟨μ, lam⟩; dsimp only [odPairs]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hp⟩
      rw [List.mem_range] at ha
      rw [List.mem_flatMap] at hp; rcases hp with ⟨μ', hμ', hp⟩
      rw [List.mem_map] at hp; rcases hp with ⟨lam', hlam', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [mem_distOddList_iff] at hμ'; rw [mem_oddPartList_iff] at hlam'
      have h1 := hμ'.1.2.2; have h2 := hlam'.1.2.2
      exact ⟨h1 ▸ hμ'.1, hμ'.2.1, hμ'.2.2, h2 ▸ hlam', by omega⟩
    · rintro ⟨h1, h2, h3, h4, hsum⟩
      refine ⟨μ.sum, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨μ, (mem_distOddList_iff μ.sum μ).mpr ⟨h1, h2, h3⟩, ?_⟩
      rw [List.mem_map]
      exact ⟨lam, (mem_oddPartList_iff (n - μ.sum) lam).mpr (by rw [show n - μ.sum = lam.sum by omega]; exact h4), rfl⟩
  have hev_nd : evPairs.Nodup := by
    dsimp only [evPairs]
    apply nodup_flatMap_disjoint List.nodup_range
    · intro a _
      apply nodup_flatMap_disjoint (nodup_distEvenList a)
      · intro μ _
        rw [List.Nodup, List.pairwise_map]
        exact (nodup_oddPartList (n - a)).imp (fun hne heq => hne (Prod.mk.inj heq).2)
      · intro μ1 _ μ2 _ hne p hp1 hp2
        rw [List.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    · intro a1 _ a2 _ hne p hp1 hp2
      rw [List.mem_flatMap] at hp1 hp2
      rcases hp1 with ⟨μ1, hμ1, hp1⟩; rcases hp2 with ⟨μ2, hμ2, hp2⟩
      rw [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
      have hμeq : μ1 = μ2 := (Prod.mk.inj heq).1.symm
      subst hμeq
      have h1 := ((mem_distEvenList_iff a1 μ1).mp hμ1).1.2.2
      have h2 := ((mem_distEvenList_iff a2 μ1).mp hμ2).1.2.2
      omega
  have hod_nd : odPairs.Nodup := by
    dsimp only [odPairs]
    apply nodup_flatMap_disjoint List.nodup_range
    · intro a _
      apply nodup_flatMap_disjoint (nodup_distOddList a)
      · intro μ _
        rw [List.Nodup, List.pairwise_map]
        exact (nodup_oddPartList (n - a)).imp (fun hne heq => hne (Prod.mk.inj heq).2)
      · intro μ1 _ μ2 _ hne p hp1 hp2
        rw [List.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    · intro a1 _ a2 _ hne p hp1 hp2
      rw [List.mem_flatMap] at hp1 hp2
      rcases hp1 with ⟨μ1, hμ1, hp1⟩; rcases hp2 with ⟨μ2, hμ2, hp2⟩
      rw [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
      have hμeq : μ1 = μ2 := (Prod.mk.inj heq).1.symm
      subst hμeq
      have h1 := ((mem_distOddList_iff a1 μ1).mp hμ1).1.2.2
      have h2 := ((mem_distOddList_iff a2 μ1).mp hμ2).1.2.2
      omega
  let isFix : List Nat × List Nat → Bool := fun p => decide (maxOdd p.1 = 0 ∧ p.2.headD 0 = 0)
  have hev_split := length_filter_add_not evPairs isFix
  have hod_split := length_filter_add_not odPairs isFix
  -- Step 1: Involution on non-fixed pairs
  have hstep : ∀ (μ lam : List Nat),
      IsPartition μ.sum μ → μ.Pairwise (· > ·) → IsOddPart lam.sum lam → μ.sum + lam.sum = n →
      isFix (μ, lam) = false →
      let q := oddCancelPair (μ, lam)
      IsPartition q.1.sum q.1 ∧ q.1.Pairwise (· > ·) ∧ q.1.length % 2 ≠ μ.length % 2 ∧
      IsOddPart q.2.sum q.2 ∧ q.1.sum + q.2.sum = n ∧
      isFix q = false ∧ oddCancelPair q = (μ, lam) := by
    intro μ lam hμ_p hμ_str hlam_p hsum hnf
    dsimp only [isFix] at hnf
    rw [decide_eq_false_iff_not] at hnf
    unfold oddCancelPair; dsimp only
    simp only [hnf, ↓reduceIte]
    by_cases h12 : maxOdd μ ≥ lam.headD 0
    · simp only [h12, ↓reduceIte]
      have hm1_pos : 0 < maxOdd μ := by omega
      have hm1_props := maxOdd_pos_props hμ_p.1 hm1_pos
      have her := erase_strict_props (maxOdd μ) μ hμ_str hm1_props.1
      have hm1_ge_lam : ∀ y ∈ lam, maxOdd μ ≥ y := fun y hy => by
        cases hlam : lam with
        | nil => simp [hlam] at hy
        | cons b tl =>
          rw [hlam] at hy h12 hlam_p
          simp only [List.headD_cons] at h12
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy'
          · omega
          · have := (List.pairwise_cons.mp hlam_p.1.1).1 y hy'; omega
      have hmax_er_lt : maxOdd (μ.erase (maxOdd μ)) < maxOdd μ := by
        by_cases h0 : maxOdd (μ.erase (maxOdd μ)) = 0
        · omega
        · have hp_er := maxOdd_pos_props (her.1.imp Nat.le_of_lt) (by omega)
          have hmem_er := (her.2.2.2.1 _).mp hp_er.1
          have hle := hm1_props.2.2 _ hmem_er.1 hp_er.2.1
          omega
      refine ⟨⟨her.1.imp Nat.le_of_lt, fun x hx => hμ_p.2.1 x ((her.2.2.2.1 x).mp hx).1, rfl⟩,
              her.1, by omega,
              ⟨⟨List.pairwise_cons.mpr ⟨hm1_ge_lam, hlam_p.1.1⟩,
                fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx'; omega; exact hlam_p.1.2.1 x hx',
                rfl⟩,
               fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx'; exact hm1_props.2.1; exact hlam_p.2 x hx'⟩,
              by simp only [List.sum_cons]; omega, ?_, ?_⟩
      · dsimp only [isFix]; rw [decide_eq_false_iff_not]; intro ⟨_, h0⟩; simp only [List.headD_cons] at h0; omega
      · simp only [List.headD_cons, List.tail_cons, her.2.2.2.2]
        split
        · omega
        · split
          · omega
          · rfl
    · simp only [h12, ↓reduceIte]
      have hm2_pos : 0 < lam.headD 0 := by omega
      cases hlam : lam with
      | nil => simp [hlam] at hm2_pos
      | cons b tl =>
        simp only [List.headD_cons, List.tail_cons]
        rw [hlam, List.headD_cons] at h12 hm2_pos
        have hb_odd : b % 2 = 1 := hlam_p.2 b (by rw [hlam]; simp)
        have hb_not_μ : b ∉ μ := by
          intro hbm
          by_cases hm1_0 : maxOdd μ = 0
          · have := (maxOdd_zero_iff hμ_p.2.1).mp hm1_0 b hbm; omega
          · have := (maxOdd_pos_props hμ_p.1 (by omega)).2.2 b hbm hb_odd; omega
        have hins := insertDesc_props b μ hμ_str hb_not_μ
        have hmax_ins : maxOdd (insertDesc b μ) = b := by
          have hb_in : b ∈ insertDesc b μ := (hins.2.2.2.1 b).mpr (Or.inl rfl)
          have hpos_ins : ∀ x ∈ insertDesc b μ, 1 ≤ x := fun x hx => by
            rcases (hins.2.2.2.1 x).mp hx with rfl | hx'; omega; exact hμ_p.2.1 x hx'
          have hne0 : 0 < maxOdd (insertDesc b μ) := by
            by_cases h0 : maxOdd (insertDesc b μ) = 0
            · have := (maxOdd_zero_iff hpos_ins).mp h0 b hb_in; omega
            · omega
          have hp_ins := maxOdd_pos_props (hins.1.imp Nat.le_of_lt) hne0
          have hle1 : b ≤ maxOdd (insertDesc b μ) := hp_ins.2.2 b hb_in hb_odd
          have hle2 : maxOdd (insertDesc b μ) ≤ b := by
            rcases (hins.2.2.2.1 _).mp hp_ins.1 with heq | hmem_μ
            · omega
            · by_cases hm1_0 : maxOdd μ = 0
              · have := (maxOdd_zero_iff hμ_p.2.1).mp hm1_0 _ hmem_μ; have := hp_ins.2.1; omega
              · have := (maxOdd_pos_props hμ_p.1 (by omega)).2.2 _ hmem_μ hp_ins.2.1; omega
          omega
        have htl_le_b : tl.headD 0 ≤ b := by
          cases tl with
          | nil => simp
          | cons c tl' =>
            simp only [List.headD_cons]
            rw [hlam] at hlam_p
            exact (List.pairwise_cons.mp hlam_p.1.1).1 c (by simp)
        have hpw_tl : tl.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (hlam ▸ hlam_p.1.1)).2
        have hsum_lam : b + tl.sum = lam.sum := by rw [hlam]; simp
        refine ⟨⟨hins.1.imp Nat.le_of_lt,
                 fun x hx => by rcases (hins.2.2.2.1 x).mp hx with rfl | hx'; omega; exact hμ_p.2.1 x hx',
                 rfl⟩,
                hins.1, by omega,
                ⟨⟨hpw_tl, fun x hx => hlam_p.1.2.1 x (hlam ▸ List.mem_cons_of_mem _ hx), rfl⟩,
                 fun x hx => hlam_p.2 x (hlam ▸ List.mem_cons_of_mem _ hx)⟩,
                by omega, ?_, ?_⟩
        · dsimp only [isFix]; rw [decide_eq_false_iff_not, hmax_ins]; omega
        · simp only [hmax_ins, hins.2.2.2.2]
          split
          · omega
          · rfl
  have hnonfix_eq : (evPairs.filter (fun p => !isFix p)).length = (odPairs.filter (fun p => !isFix p)).length := by
    apply length_eq_of_bij_on_nodup oddCancelPair oddCancelPair (hev_nd.filter _) (hod_nd.filter _)
    · intro p hp
      rcases p with ⟨μ, lam⟩
      rw [List.mem_filter, hev_mem] at hp
      dsimp only at hp
      have hnf : isFix (μ, lam) = false := by cases h : isFix (μ, lam) <;> simp [h] at hp ⊢
      have hs := hstep μ lam hp.1.1 hp.1.2.1 hp.1.2.2.2.1 hp.1.2.2.2.2 hnf
      rw [List.mem_filter, hod_mem]
      exact ⟨⟨hs.1, hs.2.1, by have := hs.2.2.1; have := hp.1.2.2.1; omega, hs.2.2.2.1, hs.2.2.2.2.1⟩, by simp [hs.2.2.2.2.2.1]⟩
    · intro p hp
      rcases p with ⟨μ, lam⟩
      rw [List.mem_filter, hod_mem] at hp
      dsimp only at hp
      have hnf : isFix (μ, lam) = false := by cases h : isFix (μ, lam) <;> simp [h] at hp ⊢
      have hs := hstep μ lam hp.1.1 hp.1.2.1 hp.1.2.2.2.1 hp.1.2.2.2.2 hnf
      rw [List.mem_filter, hev_mem]
      exact ⟨⟨hs.1, hs.2.1, by have := hs.2.2.1; have := hp.1.2.2.1; omega, hs.2.2.2.1, hs.2.2.2.2.1⟩, by simp [hs.2.2.2.2.2.1]⟩
    · intro p hp
      rcases p with ⟨μ, lam⟩
      rw [List.mem_filter, hev_mem] at hp
      have hnf : isFix (μ, lam) = false := by cases h : isFix (μ, lam) <;> simp [h] at hp ⊢
      exact (hstep μ lam hp.1.1 hp.1.2.1 hp.1.2.2.2.1 hp.1.2.2.2.2 hnf).2.2.2.2.2.2
    · intro p hp
      rcases p with ⟨μ, lam⟩
      rw [List.mem_filter, hod_mem] at hp
      have hnf : isFix (μ, lam) = false := by cases h : isFix (μ, lam) <;> simp [h] at hp ⊢
      exact (hstep μ lam hp.1.1 hp.1.2.1 hp.1.2.2.2.1 hp.1.2.2.2.2 hnf).2.2.2.2.2.2
  -- Step 2: Fixed pairs are (2 * ν, []) for ν ∈ D(n/2)
  have hsum_map_mul2 : ∀ l : List Nat, (l.map (2 * ·)).sum = 2 * l.sum := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih => simp [ih, Nat.mul_add]
  have hsum_map_div2 : ∀ l : List Nat, (∀ x ∈ l, x % 2 = 0) → 2 * (l.map (· / 2)).sum = l.sum := by
    intro l h; induction l with
    | nil => simp
    | cons a tl ih =>
      have ha := h a (by simp)
      have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega
  have hfix_ev : (evPairs.filter isFix).length = if n % 2 = 0 then de_cnt (n / 2) else 0 := by
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]; unfold de_cnt
      apply length_eq_of_bij_on_nodup (fun p => p.1.map (· / 2)) (fun ν => (ν.map (2 * ·), []))
        (hev_nd.filter _) (nodup_distEvenList (n / 2))
      · intro p hp
        rw [List.mem_filter, hev_mem] at hp
        rcases hp with ⟨⟨h1, h2, h3, h4, hsum⟩, hfx⟩
        dsimp only [isFix] at hfx; rw [decide_eq_true_eq] at hfx
        have hlam_nil : p.2 = [] := by
          cases h : p.2 with
          | nil => rfl
          | cons b _ => have := h4.1.2.1 b (by rw [h]; simp); rw [h] at hfx; simp at hfx; omega
        have hall_ev := (maxOdd_zero_iff h1.2.1).mp hfx.1
        rw [mem_distEvenList_iff]
        have hstr_div := pairwise_map_div2 h2 hall_ev
        exact ⟨⟨hstr_div.imp Nat.le_of_lt,
                fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := h1.2.1 y hy; have := hall_ev y hy; omega,
                by have := hsum_map_div2 p.1 hall_ev; rw [hlam_nil] at hsum; simp at hsum; omega⟩,
               hstr_div, by simp [h3]⟩
      · intro ν hν
        rw [mem_distEvenList_iff] at hν
        rw [List.mem_filter, hev_mem]
        have hstr2 : (ν.map (2 * ·)).Pairwise (· > ·) := by
          rw [List.pairwise_map]; exact hν.2.1.imp (fun h => by omega)
        have hpos2 : ∀ x ∈ ν.map (2 * ·), 1 ≤ x := fun x hx => by
          rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hν.1.2.1 y hy; omega
        have hall_ev2 : ∀ x ∈ ν.map (2 * ·), x % 2 = 0 := fun x hx => by
          rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; omega
        refine ⟨⟨⟨hstr2.imp Nat.le_of_lt, hpos2, rfl⟩, hstr2, by simp [hν.2.2],
                 ⟨⟨List.Pairwise.nil, by simp, rfl⟩, by simp⟩,
                 by simp [hsum_map_mul2, hν.1.2.2]; omega⟩, ?_⟩
        dsimp only [isFix]; rw [decide_eq_true_eq]
        exact ⟨(maxOdd_zero_iff hpos2).mpr hall_ev2, rfl⟩
      · intro p hp
        rw [List.mem_filter, hev_mem] at hp
        dsimp only [isFix] at hp; rw [decide_eq_true_eq] at hp
        have hlam_nil : p.2 = [] := by
          cases h : p.2 with
          | nil => rfl
          | cons b _ => have := hp.1.2.2.2.1.1.2.1 b (by rw [h]; simp); rw [h] at hp; simp at hp; omega
        have hall_ev := (maxOdd_zero_iff hp.1.1.2.1).mp hp.2.1
        apply Prod.ext
        · simp only [List.map_map]
          have hmap : p.1.map ((2 * ·) ∘ (· / 2)) = p.1.map id :=
            List.map_congr_left (fun x hx => by have := hall_ev x hx; dsimp only [Function.comp_def, id]; omega)
          rw [hmap, List.map_id]
        · exact hlam_nil.symm
      · intro ν _
        simp only [List.map_map]
        have hmap : ν.map ((· / 2) ∘ (2 * ·)) = ν.map id :=
          List.map_congr_left (fun x _ => by dsimp only [Function.comp_def, id]; omega)
        rw [hmap, List.map_id]
    · simp only [hev, ↓reduceIte]
      have hnil : evPairs.filter isFix = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p hp
        rw [List.mem_filter, hev_mem] at hp
        dsimp only [isFix] at hp; rw [decide_eq_true_eq] at hp
        have hlam_nil : p.2 = [] := by
          cases h : p.2 with
          | nil => rfl
          | cons b _ => have := hp.1.2.2.2.1.1.2.1 b (by rw [h]; simp); rw [h] at hp; simp at hp; omega
        have hall_ev := (maxOdd_zero_iff hp.1.1.2.1).mp hp.2.1
        have h2 := hsum_map_div2 p.1 hall_ev
        have hsum := hp.1.2.2.2.2; rw [hlam_nil] at hsum; simp at hsum; omega
      simp [hnil]
  have hfix_od : (odPairs.filter isFix).length = if n % 2 = 0 then do_cnt (n / 2) else 0 := by
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]; unfold do_cnt
      apply length_eq_of_bij_on_nodup (fun p => p.1.map (· / 2)) (fun ν => (ν.map (2 * ·), []))
        (hod_nd.filter _) (nodup_distOddList (n / 2))
      · intro p hp
        rw [List.mem_filter, hod_mem] at hp
        rcases hp with ⟨⟨h1, h2, h3, h4, hsum⟩, hfx⟩
        dsimp only [isFix] at hfx; rw [decide_eq_true_eq] at hfx
        have hlam_nil : p.2 = [] := by
          cases h : p.2 with
          | nil => rfl
          | cons b _ => have := h4.1.2.1 b (by rw [h]; simp); rw [h] at hfx; simp at hfx; omega
        have hall_ev := (maxOdd_zero_iff h1.2.1).mp hfx.1
        rw [mem_distOddList_iff]
        have hstr_div := pairwise_map_div2 h2 hall_ev
        exact ⟨⟨hstr_div.imp Nat.le_of_lt,
                fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := h1.2.1 y hy; have := hall_ev y hy; omega,
                by have := hsum_map_div2 p.1 hall_ev; rw [hlam_nil] at hsum; simp at hsum; omega⟩,
               hstr_div, by simp [h3]⟩
      · intro ν hν
        rw [mem_distOddList_iff] at hν
        rw [List.mem_filter, hod_mem]
        have hstr2 : (ν.map (2 * ·)).Pairwise (· > ·) := by
          rw [List.pairwise_map]; exact hν.2.1.imp (fun h => by omega)
        have hpos2 : ∀ x ∈ ν.map (2 * ·), 1 ≤ x := fun x hx => by
          rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hν.1.2.1 y hy; omega
        have hall_ev2 : ∀ x ∈ ν.map (2 * ·), x % 2 = 0 := fun x hx => by
          rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; omega
        refine ⟨⟨⟨hstr2.imp Nat.le_of_lt, hpos2, rfl⟩, hstr2, by simp [hν.2.2],
                 ⟨⟨List.Pairwise.nil, by simp, rfl⟩, by simp⟩,
                 by simp [hsum_map_mul2, hν.1.2.2]; omega⟩, ?_⟩
        dsimp only [isFix]; rw [decide_eq_true_eq]
        exact ⟨(maxOdd_zero_iff hpos2).mpr hall_ev2, rfl⟩
      · intro p hp
        rw [List.mem_filter, hod_mem] at hp
        dsimp only [isFix] at hp; rw [decide_eq_true_eq] at hp
        have hlam_nil : p.2 = [] := by
          cases h : p.2 with
          | nil => rfl
          | cons b _ => have := hp.1.2.2.2.1.1.2.1 b (by rw [h]; simp); rw [h] at hp; simp at hp; omega
        have hall_ev := (maxOdd_zero_iff hp.1.1.2.1).mp hp.2.1
        apply Prod.ext
        · simp only [List.map_map]
          have hmap : p.1.map ((2 * ·) ∘ (· / 2)) = p.1.map id :=
            List.map_congr_left (fun x hx => by have := hall_ev x hx; dsimp only [Function.comp_def, id]; omega)
          rw [hmap, List.map_id]
        · exact hlam_nil.symm
      · intro ν _
        simp only [List.map_map]
        have hmap : ν.map ((· / 2) ∘ (2 * ·)) = ν.map id :=
          List.map_congr_left (fun x _ => by dsimp only [Function.comp_def, id]; omega)
        rw [hmap, List.map_id]
    · simp only [hev, ↓reduceIte]
      have hnil : odPairs.filter isFix = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p hp
        rw [List.mem_filter, hod_mem] at hp
        dsimp only [isFix] at hp; rw [decide_eq_true_eq] at hp
        have hlam_nil : p.2 = [] := by
          cases h : p.2 with
          | nil => rfl
          | cons b _ => have := hp.1.2.2.2.1.1.2.1 b (by rw [h]; simp); rw [h] at hp; simp at hp; omega
        have hall_ev := (maxOdd_zero_iff hp.1.1.2.1).mp hp.2.1
        have h2 := hsum_map_div2 p.1 hall_ev
        have hsum := hp.1.2.2.2.2; rw [hlam_nil] at hsum; simp at hsum; omega
      simp [hnil]
  omega

/-! #### 5D: Connecting certified trees to partition counts and finishing `n ∈ {23, 25..819}` -/

theorem checkDpEven_ok :
    binAll 10 (fun n => if n > 819 then true else
      decide (dpEven.contains n = (n % 2 == 0 && pentEven.contains (n / 2)))) 0 = true := by decide

theorem checkDpOdd_ok :
    binAll 10 (fun n => if n > 819 then true else
      decide (dpOdd.contains n = (n % 2 == 0 && pentOdd.contains (n / 2)))) 0 = true := by decide

def sumShiftsF (f : Nat → Nat) (gs : List Nat) (n : Nat) : Nat :=
  gs.foldl (fun acc g => if g ≤ n then acc + f (n - g) else acc) 0

theorem sumShiftsF_eq_map_sum (f : Nat → Nat) (gs : List Nat) (n : Nat) :
    sumShiftsF f gs n = (gs.map (fun g => if g ≤ n then f (n - g) else 0)).sum := by
  unfold sumShiftsF
  suffices ∀ (acc : Nat) (l : List Nat),
      l.foldl (fun a g => if g ≤ n then a + f (n - g) else a) acc =
        acc + (l.map (fun g => if g ≤ n then f (n - g) else 0)).sum by
    have := this 0 gs; simp at this; exact this
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split
    · rw [ih]; omega
    · rw [ih]; omega

theorem sum_range_contains_eq (f : Nat → Nat) (gs : List Nat) (hnd : gs.Nodup) (n : Nat) :
    ((List.range (n + 1)).map (fun a => if gs.contains a then f (n - a) else 0)).sum =
      (gs.map (fun g => if g ≤ n then f (n - g) else 0)).sum := by
  induction gs with
  | nil =>
    have : ∀ xs : List Nat, (xs.map (fun _ => (0 : Nat))).sum = 0 := by
      intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
    simp [this]
  | cons g tl ih =>
    have hnd_c := List.nodup_cons.mp hnd
    have hsplit : ((List.range (n + 1)).map (fun a => if (g :: tl).contains a then f (n - a) else 0)).sum =
        ((List.range (n + 1)).map (fun a => if a = g then f (n - a) else 0)).sum +
        ((List.range (n + 1)).map (fun a => if tl.contains a then f (n - a) else 0)).sum := by
      rw [← sum_map_add]
      congr 1; apply List.map_congr_left; intro a _
      by_cases hag : a = g
      · subst hag
        simp [hnd_c.1]
      · simp [hag]
    have hsingle : ∀ (k : Nat), ((List.range k).map (fun a => if a = g then f (n - a) else 0)).sum =
        if g < k then f (n - g) else 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k' ihk =>
        rw [List.range_succ, List.map_append, List.sum_append, ihk]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        by_cases h1 : g < k'
        · have h2 : k' ≠ g := by omega
          have h3 : g < k' + 1 := by omega
          simp [h1, h2, h3]
        · by_cases h2 : k' = g
          · subst h2
            have h3 : k' < k' + 1 := by omega
            simp [h1, h3]
          · have h3 : ¬ g < k' + 1 := by omega
            simp [h1, h2, h3]
    have hs := hsingle (n + 1)
    have hlt_iff : (g < n + 1) ↔ (g ≤ n) := by omega
    rw [hsplit, hs, ih hnd_c.2]
    simp only [List.map_cons, List.sum_cons]
    by_cases hgn : g ≤ n
    · have hlt : g < n + 1 := by omega
      simp [hgn, hlt]
    · have hlt : ¬ g < n + 1 := by omega
      simp [hgn, hlt]

theorem po_pent_rec (n : Nat) (hn : n ≤ 819) :
    sumShiftsF po pentEven n + (if dpOdd.contains n then 1 else 0) =
    sumShiftsF po pentOdd n + (if dpEven.contains n then 1 else 0) := by
  have hoc := odd_cancel_identity n
  have hpe_nd : pentEven.Nodup := by decide
  have hpo_nd : pentOdd.Nodup := by decide
  have hdp_ev := binAll_spec 10 _ 0 checkDpEven_ok n (by omega) (by omega)
  have hdp_od := binAll_spec 10 _ 0 checkDpOdd_ok n (by omega) (by omega)
  have hgt : ¬ n > 819 := by omega
  simp only [hgt, ↓reduceIte, decide_eq_true_eq] at hdp_ev hdp_od
  have hhalf_eq : (if n % 2 = 0 then de_cnt (n / 2) else 0) + (if dpOdd.contains n then 1 else 0) =
      (if n % 2 = 0 then do_cnt (n / 2) else 0) + (if dpEven.contains n then 1 else 0) := by
    rw [hdp_ev, hdp_od]
    by_cases hev : n % 2 = 0
    · have hp := pentagonal_theorem (n / 2) (by omega)
      simp only [hev, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      exact hp
    · have hbeq : (n % 2 == 0) = false := by cases h : (n % 2 == 0); rfl; exact absurd (beq_iff_eq.mp h) hev
      simp [hev, hbeq]
  have hsum_eq :
      ((List.range (n + 1)).map (fun a => de_cnt a * po (n - a))).sum +
      ((List.range (n + 1)).map (fun a => if pentOdd.contains a then po (n - a) else 0)).sum =
      ((List.range (n + 1)).map (fun a => do_cnt a * po (n - a))).sum +
      ((List.range (n + 1)).map (fun a => if pentEven.contains a then po (n - a) else 0)).sum := by
    rw [← sum_map_add, ← sum_map_add]
    congr 1; apply List.map_congr_left; intro a ha
    rw [List.mem_range] at ha
    have hp := pentagonal_theorem a (by omega)
    have hmul := congrArg (· * po (n - a)) hp
    simp only [Nat.add_mul] at hmul
    have h1 : (if pentOdd.contains a then 1 else 0) * po (n - a) = if pentOdd.contains a then po (n - a) else 0 := by
      split <;> simp
    have h2 : (if pentEven.contains a then 1 else 0) * po (n - a) = if pentEven.contains a then po (n - a) else 0 := by
      split <;> simp
    rw [h1, h2] at hmul; exact hmul
  rw [sumShiftsF_eq_map_sum, sumShiftsF_eq_map_sum,
      ← sum_range_contains_eq po pentEven hpe_nd n,
      ← sum_range_contains_eq po pentOdd hpo_nd n]
  omega

theorem sumShifts_eq_map_sum (gs : List Nat) (n : Nat) :
    sumShifts gs n = (gs.map (fun g => if g ≤ n then poGet (n - g) else 0)).sum := by
  unfold sumShifts
  suffices ∀ (acc : Nat) (l : List Nat),
      l.foldl (fun a g => if g ≤ n then a + poGet (n - g) else a) acc =
        acc + (l.map (fun g => if g ≤ n then poGet (n - g) else 0)).sum by
    have := this 0 gs; simp at this; exact this
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split
    · rw [ih]; omega
    · rw [ih]; omega

theorem poGet_eq_po (n : Nat) (hn : n ≤ 819) : poGet n = po n := by
  suffices ∀ (k m : Nat), m < k → m ≤ 819 → poGet m = po m from this (n + 1) n (by omega) hn
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k' ih =>
    intro m hm hle
    have hchk := checkPent_all m hle
    unfold checkPent at hchk
    have hgt : ¬ m > 819 := by omega
    simp only [hgt, ↓reduceIte, beq_iff_eq] at hchk
    have hrec := po_pent_rec m hle
    have hpe_hd : pentEven = 0 :: pentEven.tail := rfl
    have hpe_tail_pos : pentEven.tail.all (fun g => decide (1 ≤ g)) = true := by decide
    have hpo_pos : pentOdd.all (fun g => decide (1 ≤ g)) = true := by decide
    have hcongr_tail : (pentEven.tail.map (fun g => if g ≤ m then poGet (m - g) else 0)).sum =
        (pentEven.tail.map (fun g => if g ≤ m then po (m - g) else 0)).sum := by
      apply congrArg List.sum; apply List.map_congr_left; intro g hg
      have hg1 : 1 ≤ g := decide_eq_true_eq.mp (List.all_eq_true.mp hpe_tail_pos g hg)
      split
      · exact ih (m - g) (by omega) (by omega)
      · rfl
    have hcongr_odd : (pentOdd.map (fun g => if g ≤ m then poGet (m - g) else 0)).sum =
        (pentOdd.map (fun g => if g ≤ m then po (m - g) else 0)).sum := by
      apply congrArg List.sum; apply List.map_congr_left; intro g hg
      have hg1 : 1 ≤ g := decide_eq_true_eq.mp (List.all_eq_true.mp hpo_pos g hg)
      split
      · exact ih (m - g) (by omega) (by omega)
      · rfl
    rw [sumShifts_eq_map_sum, sumShifts_eq_map_sum, hpe_hd] at hchk
    rw [sumShiftsF_eq_map_sum, sumShiftsF_eq_map_sum, hpe_hd] at hrec
    simp only [List.map_cons, List.sum_cons, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hchk hrec
    rw [hcongr_tail, hcongr_odd] at hchk
    omega

theorem conjecture_10_3_part2_mid (n : Nat) (h1 : 88 ≤ n) (h2 : n ≤ 819) :
    p_ou_ed_BW n > 2 * p_ed_ou_BW n := by
  have hchk := checkMid_all n h1 h2
  unfold checkMid at hchk
  have hcond : (decide (n < 88) || decide (n > 819)) = false := by
    have ha : ¬ n < 88 := by omega
    have hb : ¬ n > 819 := by omega
    simp [ha, hb]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
  have hred := main_reduction n (by omega)
  have hdebt := debtR_eq_po n (by omega)
  have hsurp : surplusPo n =
      (if 15 ≤ n then poGet (n - 15) else 0) +
      (if 20 ≤ n then poGet (n - 20) else 0) +
      (if 27 ≤ n then poGet (n - 27) else 0) +
      (if 36 ≤ n then poGet (n - 36) else 0) +
      (if 47 ≤ n then poGet (n - 47) else 0) +
      (if 60 ≤ n then poGet (n - 60) else 0) +
      (if 75 ≤ n then poGet (n - 75) else 0) +
      (if 92 ≤ n then poGet (n - 92) else 0) +
      (if 111 ≤ n then poGet (n - 111) else 0) +
      (if 132 ≤ n then poGet (n - 132) else 0) := by
    unfold surplusPo surplusShifts
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have e15 : (if 15 ≤ n then po (n - 15) else 0) = (if 15 ≤ n then poGet (n - 15) else 0) := by split; exact (poGet_eq_po _ (by omega)).symm; rfl
    have e20 : (if 20 ≤ n then po (n - 20) else 0) = (if 20 ≤ n then poGet (n - 20) else 0) := by split; exact (poGet_eq_po _ (by omega)).symm; rfl
    have e27 : (if 27 ≤ n then po (n - 27) else 0) = (if 27 ≤ n then poGet (n - 27) else 0) := by split; exact (poGet_eq_po _ (by omega)).symm; rfl
    have e36 : (if 36 ≤ n then po (n - 36) else 0) = (if 36 ≤ n then poGet (n - 36) else 0) := by split; exact (poGet_eq_po _ (by omega)).symm; rfl
    have e47 : (if 47 ≤ n then po (n - 47) else 0) = (if 47 ≤ n then poGet (n - 47) else 0) := by split; exact (poGet_eq_po _ (by omega)).symm; rfl
    have e60 : (if 60 ≤ n then po (n - 60) else 0) = (if 60 ≤ n then poGet (n - 60) else 0) := by split; exact (poGet_eq_po _ (by omega)).symm; rfl
    have e75 : (if 75 ≤ n then po (n - 75) else 0) = (if 75 ≤ n then poGet (n - 75) else 0) := by split; exact (poGet_eq_po _ (by omega)).symm; rfl
    have e92 : (if 92 ≤ n then po (n - 92) else 0) = (if 92 ≤ n then poGet (n - 92) else 0) := by split; exact (poGet_eq_po _ (by omega)).symm; rfl
    have e111 : (if 111 ≤ n then po (n - 111) else 0) = (if 111 ≤ n then poGet (n - 111) else 0) := by split; exact (poGet_eq_po _ (by omega)).symm; rfl
    have e132 : (if 132 ≤ n then po (n - 132) else 0) = (if 132 ≤ n then poGet (n - 132) else 0) := by split; exact (poGet_eq_po _ (by omega)).symm; rfl
    rw [e15, e20, e27, e36, e47, e60, e75, e92, e111, e132]; omega
  rw [poGet_eq_po n h2, poGet_eq_po (n - 1) (by omega), poGet_eq_po (n - 4) (by omega)] at hchk
  omega

/-! #### 5E: `poExact`, `deMax`, `poMin` recurrences and `n ∈ {23, 25..87}` -/

theorem poExact_zero (m : Nat) : poExact 0 m = if m = 0 then 1 else 0 := by
  unfold poExact
  cases m with
  | zero => simp [oddPartExactList, oddPartList, partitions, partitionsAux]
  | succ m' =>
    have hnil : oddPartExactList 0 (m' + 1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl; rw [mem_oddPartExactList_iff] at hl
      cases l with
      | nil => have := hl.1.1.2.2; simp at this
      | cons _ _ => have := hl.2; simp at this
    simp [hnil]

theorem poExact_succ_zero (l : Nat) : poExact (l + 1) 0 = 0 := by
  unfold poExact
  have hnil : oddPartExactList (l + 1) 0 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro μ hμ; rw [mem_oddPartExactList_iff] at hμ
    cases μ with
    | nil => have := hμ.2; simp at this
    | cons a _ => have := hμ.1.1.2.1 a (by simp); have := hμ.1.1.2.2; simp at this; omega
  simp [hnil]

theorem qoExact_eq_poExact (k m : Nat) :
    qoExact k m = if 2 * k ≤ m then poExact k (m - 2 * k) else 0 := by
  unfold qoExact poExact
  by_cases hkm : 2 * k ≤ m
  · simp only [hkm, ↓reduceIte]
    apply length_eq_of_bij_on_nodup (fun l => l.map (· - 2)) (fun l => l.map (· + 2))
      (nodup_oddPart3ExactList k m) (nodup_oddPartExactList k (m - 2 * k))
    · intro l hl
      rw [mem_oddPart3ExactList_iff] at hl
      rcases hl with ⟨⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hge3⟩, hlen⟩
      have hge2 : ∀ x ∈ l, 2 ≤ x := fun x hx => by have := hge3 x hx; omega
      have hsub := sum_map_sub2 hge2
      rw [mem_oddPartExactList_iff]
      refine ⟨⟨⟨by rw [List.pairwise_map]; exact hpw.imp (fun h => by omega),
                fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hge3 y hy; omega,
                by omega⟩,
               fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hodd y hy; have := hge3 y hy; omega⟩,
              by simp [hlen]⟩
    · intro l hl
      rw [mem_oddPartExactList_iff] at hl
      rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hlen⟩
      have hadd : (l.map (· + 2)).sum = l.sum + 2 * l.length := by
        clear hpw hpos hsum hodd hlen
        induction l with | nil => simp | cons a tl ih => simp [ih]; omega
      rw [mem_oddPart3ExactList_iff]
      refine ⟨⟨⟨⟨by rw [List.pairwise_map]; exact hpw.imp (fun h => by omega),
                 fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hpos y hy; omega,
                 by omega⟩,
                fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hodd y hy; omega⟩,
               fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hpos y hy; omega⟩,
              by simp [hlen]⟩
    · intro l hl
      rw [mem_oddPart3ExactList_iff] at hl
      simp only [List.map_map]
      have hmap : l.map ((· + 2) ∘ (· - 2)) = l.map id :=
        List.map_congr_left (fun x hx => by have := hl.1.2 x hx; dsimp only [Function.comp_def, id]; omega)
      rw [hmap, List.map_id]
    · intro l _
      simp only [List.map_map]
      have hmap : l.map ((· - 2) ∘ (· + 2)) = l.map id :=
        List.map_congr_left (fun x _ => by dsimp only [Function.comp_def, id]; omega)
      rw [hmap, List.map_id]
  · simp only [hkm, ↓reduceIte]
    have hnil : oddPart3ExactList k m = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl; rw [mem_oddPart3ExactList_iff] at hl
      have h3 := sum_ge_mul_length hl.1.2
      rw [hl.1.1.1.2.2, hl.2] at h3; omega
    simp [hnil]

theorem poExact_rec (k m : Nat) :
    poExact (k + 1) (m + 1) =
      poExact k m + (if 2 * (k + 1) ≤ m + 1 then poExact (k + 1) (m + 1 - 2 * (k + 1)) else 0) := by
  rw [← qoExact_eq_poExact]
  unfold poExact qoExact
  have hsplit := length_filter_add_not (oddPartExactList (k + 1) (m + 1)) (fun l => decide (l.getLast? = some 1))
  have hwith1 : ((oddPartExactList (k + 1) (m + 1)).filter (fun l => decide (l.getLast? = some 1))).length =
      (oddPartExactList k m).length := by
    apply length_eq_of_bij_on_nodup (fun l => l.dropLast) (fun l => l ++ [1])
      ((nodup_oddPartExactList _ _).filter _) (nodup_oddPartExactList _ _)
    · intro l hl
      rw [List.mem_filter, mem_oddPartExactList_iff, decide_eq_true_eq] at hl
      rcases hl with ⟨⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hlen⟩, hlast⟩
      have hne : l ≠ [] := by intro h; subst h; simp at hlast
      have hdl := dropLast_append_getLast l hne
      have hgl : l.getLast hne = 1 := by
        have := List.getLast?_eq_some_getLast hne; rw [hlast] at this; exact (Option.some.inj this).symm
      rw [hgl] at hdl
      rw [mem_oddPartExactList_iff]
      refine ⟨⟨⟨(List.pairwise_append.mp (hdl ▸ hpw)).1,
                fun x hx => hpos x (hdl ▸ List.mem_append_left _ hx),
                by have := congrArg List.sum hdl; simp [hsum] at this; omega⟩,
               fun x hx => hodd x (hdl ▸ List.mem_append_left _ hx)⟩,
              by have := congrArg List.length hdl; simp only [List.length_append, List.length_singleton, hlen] at this; omega⟩
    · intro l hl
      rw [mem_oddPartExactList_iff] at hl
      rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hlen⟩
      rw [List.mem_filter, mem_oddPartExactList_iff, decide_eq_true_eq]
      refine ⟨⟨⟨⟨List.pairwise_append.mpr ⟨hpw, by simp, fun x hx y hy => by simp at hy; subst hy; exact hpos x hx⟩,
                 fun x hx => by rw [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact hpos x hx; omega,
                 by simp [hsum]⟩,
                fun x hx => by rw [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact hodd x hx; omega⟩,
               by simp [hlen]⟩,
              by simp [List.getLast?_append]⟩
    · intro l hl
      rw [List.mem_filter, mem_oddPartExactList_iff, decide_eq_true_eq] at hl
      have hne : l ≠ [] := by intro h; subst h; simp at hl
      have hgl : l.getLast hne = 1 := by
        have := List.getLast?_eq_some_getLast hne; rw [hl.2] at this; exact (Option.some.inj this).symm
      have hdl := dropLast_append_getLast l hne; rw [hgl] at hdl; exact hdl
    · intro l _; simp [List.dropLast_append_of_ne_nil]
  have hno1 : ((oddPartExactList (k + 1) (m + 1)).filter (fun l => !decide (l.getLast? = some 1))).length =
      (oddPart3ExactList (k + 1) (m + 1)).length := by
    apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l)
      ((nodup_oddPartExactList _ _).filter _) (nodup_oddPart3ExactList _ _)
    · intro l hl
      rw [List.mem_filter, mem_oddPartExactList_iff] at hl
      rcases hl with ⟨⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, hlen⟩, hne1⟩
      have hne : l ≠ [] := by intro h; subst h; simp at hlen
      have hgl_ne : l.getLast hne ≠ 1 := by
        intro h1
        have : l.getLast? = some 1 := by rw [List.getLast?_eq_some_getLast hne, h1]
        simp [this] at hne1
      have hdl := dropLast_append_getLast l hne
      rw [mem_oddPart3ExactList_iff]
      refine ⟨⟨⟨⟨hpw, hpos, hsum⟩, hodd⟩, ?_⟩, hlen⟩
      intro x hx
      have hge_last : x ≥ l.getLast hne := by
        have hpw' := hpw
        rw [← hdl] at hpw'
        rw [← hdl, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact (List.pairwise_append.mp hpw').2.2 x hx _ (List.mem_singleton_self _)
        · exact Nat.le_refl _
      have hgl_odd := hodd _ (List.getLast_mem hne)
      have hgl_pos := hpos _ (List.getLast_mem hne)
      omega
    · intro l hl
      rw [mem_oddPart3ExactList_iff] at hl
      rw [List.mem_filter, mem_oddPartExactList_iff]
      refine ⟨⟨hl.1.1, hl.2⟩, ?_⟩
      have hne : l ≠ [] := by intro h; subst h; simp at hl
      have hgl_ge3 : 3 ≤ l.getLast hne := hl.1.2 _ (List.getLast_mem hne)
      have hne1 : l.getLast? ≠ some 1 := by
        rw [List.getLast?_eq_some_getLast hne]; intro h; have := Option.some.inj h; omega
      simp [hne1]
    · intro _ _; rfl
    · intro _ _; rfl
  omega

theorem poExGet_eq (l m : Nat) (hl : l ≤ 8) (hm : m ≤ 87) : poExGet l m = poExact l m := by
  induction l generalizing m with
  | zero =>
    have hchk := binAll_spec 10 checkPoExCell 0 poEx_ok m (by omega) (by omega)
    unfold checkPoExCell at hchk
    have hd : m / 96 = 0 := by omega
    have hr : m % 96 = m := by omega
    have hbd : (decide (0 > 8) || decide (m > 87)) = false := by
      have h2 : ¬ m > 87 := by omega
      simp [h2]
    simp only [hd, hr, hbd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, beq_iff_eq] at hchk
    rw [hchk, poExact_zero]
  | succ l' ihl =>
    suffices ∀ k m, m < k → m ≤ 87 → poExGet (l' + 1) m = poExact (l' + 1) m from this (m + 1) m (by omega) hm
    intro k
    induction k with
    | zero => intro m hlt; omega
    | succ k' ihk =>
      intro m hlt hle
      have hchk := binAll_spec 10 checkPoExCell 0 poEx_ok ((l' + 1) * 96 + m) (by omega) (by omega)
      unfold checkPoExCell at hchk
      have hd : ((l' + 1) * 96 + m) / 96 = l' + 1 := by omega
      have hr : ((l' + 1) * 96 + m) % 96 = m := by omega
      have hbd : (decide (l' + 1 > 8) || decide (m > 87)) = false := by
        have h1 : ¬ l' + 1 > 8 := by omega
        have h2 : ¬ m > 87 := by omega
        simp [h1, h2]
      have hnz : (l' + 1 == 0) = false := by simp
      simp only [hd, hr, hbd, hnz, Bool.false_eq_true, ↓reduceIte] at hchk
      cases m with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hchk
        rw [hchk, poExact_succ_zero]
      | succ m' =>
        have hmnz : (m' + 1 == 0) = false := by simp
        simp only [hmnz, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.add_sub_cancel] at hchk
        rw [hchk, poExact_rec, ihl m' (by omega) (by omega)]
        congr 1
        split
        · exact ihk (m' + 1 - 2 * (l' + 1)) (by omega) (by omega)
        · rfl

theorem poGe_add_sum_poExact (s m : Nat) :
    poGe s m + ((List.range s).map (fun l => poExact l m)).sum = po m := by
  induction s with
  | zero => simp [poGe_zero]
  | succ s' ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hstep : poGe (s' + 1) m + poExact s' m = poGe s' m := by
      unfold poGe poExact
      have hsplit := length_filter_add_not (oddPartGeList s' m) (fun l => decide (l.length = s'))
      have h1 : ((oddPartGeList s' m).filter (fun l => decide (l.length = s'))).length = (oddPartExactList s' m).length := by
        apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l) ((nodup_oddPartGeList _ _).filter _) (nodup_oddPartExactList _ _)
        · intro l hl; rw [List.mem_filter, mem_oddPartGeList_iff, decide_eq_true_eq] at hl; rw [mem_oddPartExactList_iff]; exact ⟨hl.1.1, hl.2⟩
        · intro l hl; rw [mem_oddPartExactList_iff] at hl; rw [List.mem_filter, mem_oddPartGeList_iff, decide_eq_true_eq]; exact ⟨⟨hl.1, by omega⟩, hl.2⟩
        · intro _ _; rfl
        · intro _ _; rfl
      have h2 : ((oddPartGeList s' m).filter (fun l => !decide (l.length = s'))).length = (oddPartGeList (s' + 1) m).length := by
        apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l) ((nodup_oddPartGeList _ _).filter _) (nodup_oddPartGeList _ _)
        · intro l hl; rw [List.mem_filter, mem_oddPartGeList_iff] at hl; rw [mem_oddPartGeList_iff]
          have hne : l.length ≠ s' := by intro h; simp [h] at hl
          exact ⟨hl.1.1, by omega⟩
        · intro l hl; rw [mem_oddPartGeList_iff] at hl; rw [List.mem_filter, mem_oddPartGeList_iff]
          have hne : l.length ≠ s' := by omega
          exact ⟨⟨hl.1, by omega⟩, by simp [hne]⟩
        · intro _ _; rfl
        · intro _ _; rfl
      omega
    omega

theorem qoGe_add_sum_qoExact (s m : Nat) :
    qoGe s m + ((List.range s).map (fun l => qoExact l m)).sum = qo m := by
  induction s with
  | zero => simp [qoGe_zero]
  | succ s' ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hstep : qoGe (s' + 1) m + qoExact s' m = qoGe s' m := by
      unfold qoGe qoExact
      have hsplit := length_filter_add_not (oddPart3GeList s' m) (fun l => decide (l.length = s'))
      have h1 : ((oddPart3GeList s' m).filter (fun l => decide (l.length = s'))).length = (oddPart3ExactList s' m).length := by
        apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l) ((nodup_oddPart3GeList _ _).filter _) (nodup_oddPart3ExactList _ _)
        · intro l hl; rw [List.mem_filter, mem_oddPart3GeList_iff, decide_eq_true_eq] at hl; rw [mem_oddPart3ExactList_iff]; exact ⟨hl.1.1, hl.2⟩
        · intro l hl; rw [mem_oddPart3ExactList_iff] at hl; rw [List.mem_filter, mem_oddPart3GeList_iff, decide_eq_true_eq]; exact ⟨⟨hl.1, by omega⟩, hl.2⟩
        · intro _ _; rfl
        · intro _ _; rfl
      have h2 : ((oddPart3GeList s' m).filter (fun l => !decide (l.length = s'))).length = (oddPart3GeList (s' + 1) m).length := by
        apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l) ((nodup_oddPart3GeList _ _).filter _) (nodup_oddPart3GeList _ _)
        · intro l hl; rw [List.mem_filter, mem_oddPart3GeList_iff] at hl; rw [mem_oddPart3GeList_iff]
          have hne : l.length ≠ s' := by intro h; simp [h] at hl
          exact ⟨hl.1.1, by omega⟩
        · intro l hl; rw [mem_oddPart3GeList_iff] at hl; rw [List.mem_filter, mem_oddPart3GeList_iff]
          have hne : l.length ≠ s' := by omega
          exact ⟨⟨hl.1, by omega⟩, by simp [hne]⟩
        · intro _ _; rfl
        · intro _ _; rfl
      omega
    omega

theorem poGeCert_eq (s m : Nat) (hs : s ≤ 9) (hm : m ≤ 87) : poGeCert s m = poGe s m := by
  unfold poGeCert
  rw [poGet_eq_po m (by omega)]
  have hsum : ((List.range s).map (fun l => poExGet l m)).sum = ((List.range s).map (fun l => poExact l m)).sum := by
    congr 1; apply List.map_congr_left; intro l hl
    rw [List.mem_range] at hl; exact poExGet_eq l m (by omega) hm
  rw [hsum]
  have hadd := poGe_add_sum_poExact s m
  omega

theorem qoGeCert_eq (s m : Nat) (hs : s ≤ 9) (hm : m ≤ 87) : qoGeCert s m = qoGe s m := by
  unfold qoGeCert
  have hqo_eq : (if m == 0 then 1 else poGet m - poGet (m - 1)) = qo m := by
    cases m with
    | zero => simp [qo, oddPart3List, oddPartList, partitions, partitionsAux]
    | succ m' =>
      have h := qo_add_po_pred (m' + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h ⊢
      rw [poGet_eq_po (m' + 1) (by omega), poGet_eq_po m' (by omega)]
      have hnz : (m' + 1 == 0) = false := by simp
      simp only [hnz, Bool.false_eq_true, ↓reduceIte]; omega
  dsimp only
  rw [hqo_eq]
  have hsum : ((List.range s).map (fun l => if 2 * l ≤ m then poExGet l (m - 2 * l) else 0)).sum =
      ((List.range s).map (fun l => qoExact l m)).sum := by
    congr 1; apply List.map_congr_left; intro l hl
    rw [List.mem_range] at hl; rw [qoExact_eq_poExact]
    split
    · exact poExGet_eq l (m - 2 * l) (by omega) (by omega)
    · rfl
  rw [hsum]
  have hadd := qoGe_add_sum_qoExact s m
  omega

theorem sum_range_truncate (K N : Nat) (f : Nat → Nat) (hKN : K ≤ N) (hzero : ∀ s, K ≤ s → f s = 0) :
    ((List.range N).map f).sum = ((List.range K).map f).sum := by
  have hr : List.range N = List.range K ++ (List.range (N - K)).map (K + ·) := by
    have heq : N = K + (N - K) := by omega
    rw [heq, List.range_add]
    have : K + (N - K) - K = N - K := by omega
    rw [this]
  rw [hr, List.map_append, List.sum_append]
  have hz : (((List.range (N - K)).map (K + ·)).map f).sum = 0 := by
    have hall : ∀ xs : List Nat, (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0 := by
      intro xs h; induction xs with | nil => rfl | cons a tl ih => simp [h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    apply hall; intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨t, _, rfl⟩; exact hzero (K + t) (by omega)
  omega

theorem conjecture_10_3_part2_47to87 (n : Nat) (h1 : 47 ≤ n) (h2 : n ≤ 87) :
    p_ou_ed_BW n > 2 * p_ed_ou_BW n := by
  have hchk := binAll_spec 7 check47to87 0 ok_47to87 n (by omega) (by omega)
  unfold check47to87 at hchk
  have hcond : (decide (n < 47) || decide (n > 87)) = false := by
    have ha : ¬ n < 47 := by omega
    have hb : ¬ n > 87 := by omega
    simp [ha, hb]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
  have hid1 := id1_exact n
  have hid2 := id2_upper n
  rw [sum_range_truncate 10 (n + 1) _ (by omega) (fun s hs => by
    have : 10 * 10 ≤ s * s := Nat.mul_le_mul hs hs; simp [show ¬ s * s ≤ n by omega])] at hid1
  rw [sum_range_truncate 10 (n + 1) (fun s => if 1 ≤ s ∧ s * s ≤ n then qoGe s (n - s * s) else 0) (by omega) (fun s hs => by
    have : 10 * 10 ≤ s * s := Nat.mul_le_mul hs hs; simp [show ¬ (1 ≤ s ∧ s * s ≤ n) by omega])] at hid2
  rw [sum_range_truncate 10 (n + 1) (fun s => if s * s + 2 ≤ n then qoGe s (n - 2 - s * s) else 0) (by omega) (fun s hs => by
    have : 10 * 10 ≤ s * s := Nat.mul_le_mul hs hs; simp [show ¬ s * s + 2 ≤ n by omega])] at hid2
  have heq1 : ((List.range 10).map (fun s => if s * s ≤ n then poGeCert s (n - s * s) else 0)).sum = p_ou_ed_BW n := by
    rw [hid1]; congr 1; apply List.map_congr_left; intro s hs; rw [List.mem_range] at hs
    split; exact poGeCert_eq s (n - s * s) (by omega) (by omega); rfl
  have heq2a : ((List.range 10).map (fun s => if (decide (1 ≤ s) && decide (s * s ≤ n)) = true then qoGeCert s (n - s * s) else 0)).sum =
      ((List.range 10).map (fun s => if 1 ≤ s ∧ s * s ≤ n then qoGe s (n - s * s) else 0)).sum := by
    congr 1; apply List.map_congr_left; intro s hs; rw [List.mem_range] at hs
    by_cases hc : 1 ≤ s ∧ s * s ≤ n
    · simp only [hc, decide_true, Bool.and_self, ↓reduceIte]; exact qoGeCert_eq s (n - s * s) (by omega) (by omega)
    · have hbf : (decide (1 ≤ s) && decide (s * s ≤ n)) = false := by
        by_cases h1' : 1 ≤ s <;> by_cases h2' : s * s ≤ n <;> simp [h1', h2'] at hc ⊢
      simp [hc, hbf]
  have heq2b : ((List.range 10).map (fun s => if s * s + 2 ≤ n then qoGeCert s (n - 2 - s * s) else 0)).sum =
      ((List.range 10).map (fun s => if s * s + 2 ≤ n then qoGe s (n - 2 - s * s) else 0)).sum := by
    congr 1; apply List.map_congr_left; intro s hs; rw [List.mem_range] at hs
    split; exact qoGeCert_eq s (n - 2 - s * s) (by omega) (by omega); rfl
  rw [heq1, poGet_eq_po n (by omega), heq2a, heq2b] at hchk
  omega

theorem partsFrom_append_singleton_length (coins : List Nat) (c m : Nat)
    (hc : 1 ≤ c) (hgt : ∀ x ∈ coins, x > c) :
    (partsFrom (coins ++ [c]) m).length =
      (partsFrom coins m).length +
      (if c ≤ m then (partsFrom (coins ++ [c]) (m - c)).length else 0) := by
  have hsplit := length_filter_add_not (partsFrom (coins ++ [c]) m) (fun l => decide (l.getLast? = some c))
  have hnot : ((partsFrom (coins ++ [c]) m).filter (fun l => !decide (l.getLast? = some c))).length =
      (partsFrom coins m).length := by
    apply length_eq_of_bij_on_nodup (fun l => l) (fun l => l)
      ((nodup_partsFrom _ _).filter _) (nodup_partsFrom _ _)
    · intro l hl
      rw [List.mem_filter, mem_partsFrom_iff] at hl
      rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hmem⟩, hne_gl⟩
      rw [mem_partsFrom_iff]
      refine ⟨⟨hpw, hpos, hsum⟩, ?_⟩
      intro x hx
      have hxin := hmem x hx
      rw [List.mem_append, List.mem_singleton] at hxin
      rcases hxin with hxc | rfl
      · exact hxc
      · exfalso
        have hne : l ≠ [] := by intro h; subst h; simp at hx
        have hdl := dropLast_append_getLast l hne
        have hle_last : l.getLast hne ≤ x := by
          rw [← hdl, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | hlast_eq
          · exact (List.pairwise_append.mp (hdl ▸ hpw)).2.2 x hx _ (List.mem_singleton_self _)
          · omega
        have hgl_in := hmem _ (List.getLast_mem hne)
        rw [List.mem_append, List.mem_singleton] at hgl_in
        rcases hgl_in with hgl_c | hgl_eq
        · have := hgt _ hgl_c; omega
        · have : l.getLast? = some x := by rw [List.getLast?_eq_some_getLast hne, hgl_eq]
          simp [this] at hne_gl
    · intro l hl
      rw [mem_partsFrom_iff] at hl
      rw [List.mem_filter, mem_partsFrom_iff]
      refine ⟨⟨hl.1, fun x hx => List.mem_append_left _ (hl.2 x hx)⟩, ?_⟩
      cases hl_c : l with
      | nil => simp
      | cons a tl =>
        have hne : a :: tl ≠ [] := List.cons_ne_nil a tl
        have hgl_gt : (a :: tl).getLast hne > c := hgt _ (hl.2 _ (hl_c ▸ List.getLast_mem hne))
        have hne_c : (a :: tl).getLast? ≠ some c := by
          rw [List.getLast?_eq_some_getLast hne]; intro h; have := Option.some.inj h; omega
        simp [hne_c]
    · intro _ _; rfl
    · intro _ _; rfl
  have hyes : ((partsFrom (coins ++ [c]) m).filter (fun l => decide (l.getLast? = some c))).length =
      if c ≤ m then (partsFrom (coins ++ [c]) (m - c)).length else 0 := by
    by_cases hcm : c ≤ m
    · simp only [hcm, ↓reduceIte]
      apply length_eq_of_bij_on_nodup (fun l => l.dropLast) (fun l => l ++ [c])
        ((nodup_partsFrom _ _).filter _) (nodup_partsFrom _ _)
      · intro l hl
        rw [List.mem_filter, mem_partsFrom_iff, decide_eq_true_eq] at hl
        rcases hl with ⟨⟨⟨hpw, hpos, hsum⟩, hmem⟩, hgl⟩
        have hne : l ≠ [] := by intro h; subst h; simp at hgl
        have hgl_eq : l.getLast hne = c := by
          have := List.getLast?_eq_some_getLast hne; rw [hgl] at this; exact (Option.some.inj this).symm
        have hdl := dropLast_append_getLast l hne; rw [hgl_eq] at hdl
        rw [mem_partsFrom_iff]
        refine ⟨⟨(List.pairwise_append.mp (hdl ▸ hpw)).1,
                 fun x hx => hpos x (hdl ▸ List.mem_append_left _ hx),
                 by have := congrArg List.sum hdl; simp [hsum] at this; omega⟩,
                fun x hx => hmem x (hdl ▸ List.mem_append_left _ hx)⟩
      · intro l hl
        rw [mem_partsFrom_iff] at hl
        rcases hl with ⟨⟨hpw, hpos, hsum⟩, hmem⟩
        rw [List.mem_filter, mem_partsFrom_iff, decide_eq_true_eq]
        refine ⟨⟨⟨List.pairwise_append.mpr ⟨hpw, by simp, fun x hx y hy => by
                    simp at hy; subst hy
                    have hxin := hmem x hx; rw [List.mem_append, List.mem_singleton] at hxin
                    rcases hxin with hxc | heq
                    · exact Nat.le_of_lt (hgt x hxc)
                    · rw [heq]; exact Nat.le_refl y⟩,
                  fun x hx => by
                    rw [List.mem_append, List.mem_singleton] at hx
                    rcases hx with hx | heq
                    · exact hpos x hx
                    · rw [heq]; exact hc,
                  by simp [hsum]; omega⟩,
                 fun x hx => by
                   rw [List.mem_append, List.mem_singleton] at hx
                   rcases hx with hx | heq
                   · exact hmem x hx
                   · rw [heq]; exact List.mem_append_right _ (List.mem_singleton_self c)⟩,
                by simp [List.getLast?_append]⟩
      · intro l hl
        rw [List.mem_filter, mem_partsFrom_iff, decide_eq_true_eq] at hl
        have hne : l ≠ [] := by intro h; subst h; simp at hl
        have hgl_eq : l.getLast hne = c := by
          have := List.getLast?_eq_some_getLast hne; rw [hl.2] at this; exact (Option.some.inj this).symm
        have hdl := dropLast_append_getLast l hne; rw [hgl_eq] at hdl; exact hdl
      · intro l _; simp [List.dropLast_append_of_ne_nil]
    · simp only [hcm, ↓reduceIte]
      have hnil : (partsFrom (coins ++ [c]) m).filter (fun l => decide (l.getLast? = some c)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl; rw [List.mem_filter, mem_partsFrom_iff, decide_eq_true_eq] at hl
        have hne : l ≠ [] := by intro h; subst h; simp at hl
        have hgl_eq : l.getLast hne = c := by
          have := List.getLast?_eq_some_getLast hne; rw [hl.2] at this; exact (Option.some.inj this).symm
        have hle := le_sum_of_mem (hgl_eq ▸ List.getLast_mem hne)
        rw [hl.1.1.2.2] at hle; omega
      simp [hnil]
  omega

theorem descRange_eq_of_strict_mem {l1 l2 : List Nat}
    (hpw1 : l1.Pairwise (· > ·)) (hpw2 : l2.Pairwise (· > ·))
    (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ => exact absurd ((hiff b).mpr (by simp)) (by simp)
  | cons a tl1 ih =>
    cases l2 with
    | nil => exact absurd ((hiff a).mp (by simp)) (by simp)
    | cons b tl2 =>
      have hp1 := List.pairwise_cons.mp hpw1
      have hp2 := List.pairwise_cons.mp hpw2
      have hab : a = b := by
        have ha : a ∈ b :: tl2 := (hiff a).mp (by simp)
        have hb : b ∈ a :: tl1 := (hiff b).mpr (by simp)
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha'
        · rfl
        · rcases hb with rfl | hb'
          · rfl
          · have h1 := hp2.1 a ha'; have h2 := hp1.1 b hb'; omega
      subst hab
      congr 1
      apply ih hp1.2 hp2.2
      intro x
      constructor
      · intro hx
        have hxa : x ≠ a := by have := hp1.1 x hx; omega
        have := (hiff x).mp (List.mem_cons_of_mem _ hx)
        simp only [List.mem_cons] at this
        rcases this with rfl | h'; exact absurd rfl hxa; exact h'
      · intro hx
        have hxa : x ≠ a := by have := hp2.1 x hx; omega
        have := (hiff x).mpr (List.mem_cons_of_mem _ hx)
        simp only [List.mem_cons] at this
        rcases this with rfl | h'; exact absurd rfl hxa; exact h'

theorem deMaxGet_eq (r m : Nat) (hr : r ≤ 22) (hm : m ≤ 46) :
    deMaxGet r m = (distinctPartsFrom (descRange 2 (2 * r) 2) m).length := by
  induction r generalizing m with
  | zero =>
    have hchk := binAll_spec 10 checkDeMaxCell 0 deMax_ok_0 m (by omega) (by omega)
    unfold checkDeMaxCell at hchk
    have hd : m / 48 = 0 := by omega
    have hrm : m % 48 = m := by omega
    have hbd : (decide (0 > 22) || decide (m > 46)) = false := by
      have h2 : ¬ m > 46 := by omega
      simp [h2]
    simp only [hd, hrm, hbd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, beq_iff_eq] at hchk
    have hnil : descRange 2 0 2 = [] := rfl
    rw [hchk, Nat.mul_zero, hnil, distinctPartsFrom_nil_length]
  | succ r' ih =>
    have hchk : checkDeMaxCell ((r' + 1) * 48 + m) = true := by
      by_cases h1024 : (r' + 1) * 48 + m < 1024
      · exact binAll_spec 10 checkDeMaxCell 0 deMax_ok_0 _ (by omega) h1024
      · exact binAll_spec 10 checkDeMaxCell 1024 deMax_ok_1 _ (by omega) (by omega)
    unfold checkDeMaxCell at hchk
    have hd : ((r' + 1) * 48 + m) / 48 = r' + 1 := by omega
    have hrm : ((r' + 1) * 48 + m) % 48 = m := by omega
    have hbd : (decide (r' + 1 > 22) || decide (m > 46)) = false := by
      have h1 : ¬ r' + 1 > 22 := by omega
      have h2 : ¬ m > 46 := by omega
      simp [h1, h2]
    have hnz : (r' + 1 == 0) = false := by simp
    simp only [hd, hrm, hbd, hnz, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.add_sub_cancel] at hchk
    have hcons : descRange 2 (2 * (r' + 1)) 2 = (2 * (r' + 1)) :: descRange 2 (2 * r') 2 := by
      have hp1 := descRange_props 2 (2 * (r' + 1)) 2 (by omega)
      have hp2 := descRange_props 2 (2 * r') 2 (by omega)
      apply descRange_eq_of_strict_mem hp1.1
        (List.pairwise_cons.mpr ⟨fun y hy => by have := (hp2.2.2 y).mp hy; omega, hp2.1⟩)
      intro x; rw [hp1.2.2, List.mem_cons, hp2.2.2]; omega
    rw [hchk, hcons, distinctPartsFrom_cons_length (2 * (r' + 1)) (descRange 2 (2 * r') 2) m (by omega)
      (fun y hy => by have := ((descRange_props 2 (2 * r') 2 (by omega)).2.2 y).mp hy; omega)]
    rw [ih m (by omega) hm]
    congr 1
    split
    · exact ih (m - 2 * (r' + 1)) (by omega) (by omega)
    · rfl

theorem poMinGet_eq (r m : Nat) (hr : r ≤ 23) (hm : m ≤ 46) :
    poMinGet r m = (partsFrom (descRange (2 * r + 1) 46 2) m).length := by
  suffices ∀ d r m, r + d = 23 → m ≤ 46 → poMinGet r m = (partsFrom (descRange (2 * r + 1) 46 2) m).length from
    this (23 - r) r m (by omega) hm
  intro d
  induction d with
  | zero =>
    intro r m hrd hm
    have hr23 : r = 23 := by omega
    subst hr23
    have hchk := binAll_spec 10 checkPoMinCell 1024 poMin_ok_1 (23 * 48 + m) (by omega) (by omega)
    unfold checkPoMinCell at hchk
    have hd : (23 * 48 + m) / 48 = 23 := by omega
    have hrm : (23 * 48 + m) % 48 = m := by omega
    have hbd : (decide (23 > 23) || decide (m > 46)) = false := by
      have h2 : ¬ m > 46 := by omega
      simp [h2]
    simp only [hd, hrm, hbd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, beq_iff_eq] at hchk
    have hnil : descRange 47 46 2 = [] := by
      apply descRange_eq_of_strict_mem (descRange_props 47 46 2 (by omega)).1 List.Pairwise.nil
      intro x; rw [(descRange_props 47 46 2 (by omega)).2.2]; simp only [List.not_mem_nil, iff_false]; omega
    rw [hchk, show 2 * 23 + 1 = 47 by omega, hnil, partsFrom_nil_length]
  | succ d' ihd =>
    intro r m hrd hm
    suffices ∀ k m, m < k → m ≤ 46 → poMinGet r m = (partsFrom (descRange (2 * r + 1) 46 2) m).length from
      this (m + 1) m (by omega) hm
    intro k
    induction k with
    | zero => intro m hlt; omega
    | succ k' ihk =>
      intro m hlt hle
      have hchk : checkPoMinCell (r * 48 + m) = true := by
        by_cases h1024 : r * 48 + m < 1024
        · exact binAll_spec 10 checkPoMinCell 0 poMin_ok_0 _ (by omega) h1024
        · exact binAll_spec 10 checkPoMinCell 1024 poMin_ok_1 _ (by omega) (by omega)
      unfold checkPoMinCell at hchk
      have hd : (r * 48 + m) / 48 = r := by omega
      have hrm : (r * 48 + m) % 48 = m := by omega
      have hbd : (decide (r > 23) || decide (m > 46)) = false := by
        have h1 : ¬ r > 23 := by omega
        have h2 : ¬ m > 46 := by omega
        simp [h1, h2]
      have hne23 : (r == 23) = false := by cases h : (r == 23); rfl; have := beq_iff_eq.mp h; omega
      simp only [hd, hrm, hbd, hne23, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hchk
      have happ : descRange (2 * r + 1) 46 2 = descRange (2 * (r + 1) + 1) 46 2 ++ [2 * r + 1] := by
        have hp1 := descRange_props (2 * r + 1) 46 2 (by omega)
        have hp2 := descRange_props (2 * (r + 1) + 1) 46 2 (by omega)
        apply descRange_eq_of_strict_mem hp1.1
          (List.pairwise_append.mpr ⟨hp2.1, by simp, fun x hx y hy => by simp at hy; subst hy; have := (hp2.2.2 x).mp hx; omega⟩)
        intro x; rw [hp1.2.2, List.mem_append, List.mem_singleton, hp2.2.2]; omega
      rw [hchk, happ, partsFrom_append_singleton_length (descRange (2 * (r + 1) + 1) 46 2) (2 * r + 1) m (by omega)
        (fun x hx => by have := ((descRange_props (2 * (r + 1) + 1) 46 2 (by omega)).2.2 x).mp hx; omega)]
      rw [ihd (r + 1) m (by omega) hle]
      congr 1
      split
      · rw [← happ]; exact ihk (m - (2 * r + 1)) (by omega) (by omega)
      · rfl

theorem conjecture_10_3_part2_small46 (n : Nat) (hn : n = 23 ∨ (25 ≤ n ∧ n ≤ 46)) :
    p_ou_ed_BW n > 2 * p_ed_ou_BW n := by
  have hchk := binAll_spec 6 checkSmall46 0 ok_small46 n (by omega) (by omega)
  unfold checkSmall46 at hchk
  have hcond : (n != 23 && (decide (n < 25) || decide (n > 46))) = false := by
    rcases hn with rfl | ⟨h1, h2⟩
    · decide
    · have ha : ¬ n < 25 := by omega
      have hb : ¬ n > 46 := by omega
      simp [ha, hb]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
  have hid1 := id1_exact n
  rw [sum_range_truncate 7 (n + 1) _ (by omega) (fun s hs => by
    have : 7 * 7 ≤ s * s := Nat.mul_le_mul hs hs; simp [show ¬ s * s ≤ n by omega])] at hid1
  have heq1 : ((List.range 7).map (fun s => if s * s ≤ n then poGeCert s (n - s * s) else 0)).sum = p_ou_ed_BW n := by
    rw [hid1]; congr 1; apply List.map_congr_left; intro s hs; rw [List.mem_range] at hs
    split; exact poGeCert_eq s (n - s * s) (by omega) (by omega); rfl
  have hped := p_ed_ou_BW_exact_decomp 46 n (by omega)
  rw [partsFrom_odds_eq_po 46 n (by omega)] at hped
  have heq_ped : poGet n +
      ((List.range 23).map (fun k =>
        let me := 2 * (k + 1)
        if me ≤ n then
          ((List.range (n - me + 1)).map (fun j => deMaxGet k j * poMinGet (k + 1) (n - me - j))).sum
        else 0)).sum = p_ed_ou_BW n := by
    rw [hped, poGet_eq_po n (by omega)]
    apply congrArg (po n + ·)
    rw [show 46 / 2 = 23 by decide, List.map_map]
    apply congrArg List.sum; apply List.map_congr_left; intro k hk
    rw [List.mem_range] at hk
    dsimp only [Function.comp_def]
    split
    · next hle =>
      apply congrArg List.sum; apply List.map_congr_left; intro j hj
      rw [List.mem_range] at hj
      rw [deMaxGet_eq k j (by omega) (by omega), poMinGet_eq (k + 1) (n - 2 * (k + 1) - j) (by omega) (by omega)]
      have h1 : 2 * (k + 1) - 2 = 2 * k := by omega
      rw [h1]
    · rfl
  rw [heq1, heq_ped] at hchk
  exact hchk

/-- **Conjecture 10.3 (Part 2)** of Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934):
Under Convention (BW), for `n = 23` and all `n ≥ 25`,
`p_ou_ed_BW n > 2 * p_ed_ou_BW n`. -/
theorem conjecture_10_3_part2 (n : Nat) (hn : n = 23 ∨ 25 ≤ n) :
    p_ou_ed_BW n > 2 * p_ed_ou_BW n := by
  by_cases h46 : n ≤ 46
  · exact conjecture_10_3_part2_small46 n (by omega)
  · by_cases h87 : n ≤ 87
    · exact conjecture_10_3_part2_47to87 n (by omega) h87
    · by_cases h819 : n ≤ 819
      · exact conjecture_10_3_part2_mid n (by omega) h819
      · exact conjecture_10_3_part2_ge820 n (by omega)

end ParityBias
