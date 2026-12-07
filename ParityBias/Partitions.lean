namespace ParityBias

/-- A partition of `n` is a weakly decreasing list of positive integers summing to `n`. -/
def IsPartition (n : Nat) (l : List Nat) : Prop :=
  l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n

theorem le_sum_of_mem {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a tl ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-- Enumerate all partitions of `rem` whose parts are all at most `maxPart`. -/
def partitionsAux (maxPart rem : Nat) : List (List Nat) :=
  match rem, maxPart with
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | rem' + 1, k + 1 =>
    let withHead :=
      if k + 1 ≤ rem' + 1 then
        (partitionsAux (k + 1) (rem' + 1 - (k + 1))).map ((k + 1) :: ·)
      else
        []
    withHead ++ partitionsAux k (rem' + 1)
termination_by (rem, maxPart)

/-- Enumerate all partitions of `n`. -/
def partitions (n : Nat) : List (List Nat) :=
  partitionsAux n n

/-- The ordinary partition function `p(n)`. -/
def p (n : Nat) : Nat :=
  (partitions n).length

theorem mem_partitionsAux_iff (maxPart rem : Nat) (l : List Nat) :
    l ∈ partitionsAux maxPart rem ↔ IsPartition rem l ∧ ∀ x ∈ l, x ≤ maxPart := by
  induction maxPart, rem using partitionsAux.induct generalizing l with
  | case1 maxPart =>
    simp only [partitionsAux, List.mem_singleton, IsPartition]
    constructor
    · rintro rfl
      refine ⟨⟨List.Pairwise.nil, ?_, rfl⟩, ?_⟩ <;> simp
    · rintro ⟨⟨_, hpos, hsum⟩, _⟩
      cases l with
      | nil => rfl
      | cons a tl =>
        have ha := hpos a (by simp)
        simp only [List.sum_cons] at hsum
        omega
  | case2 rem' =>
    simp only [partitionsAux, List.not_mem_nil, false_iff, IsPartition]
    rintro ⟨⟨_, hpos, hsum⟩, hle⟩
    cases l with
    | nil => simp at hsum
    | cons a tl =>
      have ha1 := hpos a (by simp)
      have ha0 := hle a (by simp)
      omega
  | case3 rem' k ih1 ih2 =>
    rw [partitionsAux]
    by_cases hle_k : k + 1 ≤ rem' + 1
    · simp only [hle_k, ↓reduceIte, List.mem_append, List.mem_map, ih1 hle_k, ih2]
      constructor
      · rintro (⟨tl, ⟨⟨hpw, hpos, hsum⟩, hbound⟩, rfl⟩ | ⟨⟨hpw, hpos, hsum⟩, hbound⟩)
        · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · exact List.pairwise_cons.mpr ⟨fun y hy => hbound y hy, hpw⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · omega
            · exact hpos x hx
          · simp only [List.sum_cons, hsum]
            omega
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · omega
            · exact hbound x hx
        · refine ⟨⟨hpw, hpos, hsum⟩, fun x hx => Nat.le_succ_of_le (hbound x hx)⟩
      · rintro ⟨⟨hpw, hpos, hsum⟩, hbound⟩
        cases l with
        | nil => simp at hsum
        | cons a tl =>
          have ha_le : a ≤ k + 1 := hbound a (by simp)
          rcases Nat.eq_or_lt_of_le ha_le with rfl | hlt
          · left
            refine ⟨tl, ⟨⟨(List.pairwise_cons.mp hpw).2, ?_, ?_⟩, ?_⟩, rfl⟩
            · intro x hx
              exact hpos x (List.mem_cons_of_mem _ hx)
            · simp only [List.sum_cons] at hsum
              omega
            · intro x hx
              exact (List.pairwise_cons.mp hpw).1 x hx
          · right
            refine ⟨⟨hpw, hpos, hsum⟩, ?_⟩
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · omega
            · have hax : a ≥ x := (List.pairwise_cons.mp hpw).1 x hx
              omega
    · simp only [hle_k, ↓reduceIte, List.nil_append, ih2]
      constructor
      · rintro ⟨hp, hbound⟩
        exact ⟨hp, fun x hx => Nat.le_succ_of_le (hbound x hx)⟩
      · rintro ⟨⟨hpw, hpos, hsum⟩, hbound⟩
        refine ⟨⟨hpw, hpos, hsum⟩, ?_⟩
        intro x hx
        have hle_sum : x ≤ l.sum := le_sum_of_mem hx
        rw [hsum] at hle_sum
        omega

theorem mem_partitions_iff (n : Nat) (l : List Nat) :
    l ∈ partitions n ↔ IsPartition n l := by
  rw [partitions, mem_partitionsAux_iff]
  constructor
  · exact fun h => h.1
  · intro hp
    refine ⟨hp, ?_⟩
    intro x hx
    have := le_sum_of_mem hx
    rw [hp.2.2] at this
    exact this

theorem nodup_partitionsAux (maxPart rem : Nat) :
    (partitionsAux maxPart rem).Nodup := by
  induction maxPart, rem using partitionsAux.induct with
  | case1 maxPart =>
    simp [partitionsAux]
  | case2 rem' =>
    simp [partitionsAux]
  | case3 rem' k ih1 ih2 =>
    rw [partitionsAux]
    by_cases hle_k : k + 1 ≤ rem' + 1
    · simp only [hle_k, ↓reduceIte]
      rw [List.nodup_append]
      refine ⟨?_, ih2, ?_⟩
      · rw [List.Nodup, List.pairwise_map]
        exact (ih1 hle_k).imp (fun hne heq => hne (List.cons.inj heq).2)
      · intro x hx1 y hy2 hxy
        subst hxy
        rw [List.mem_map] at hx1
        rcases hx1 with ⟨tl, _, rfl⟩
        have hbound := ((mem_partitionsAux_iff k (rem' + 1) ((k + 1) :: tl)).mp hy2).2 (k + 1) (by simp)
        omega
    · simp only [hle_k, ↓reduceIte, List.nil_append]
      exact ih2

theorem nodup_partitions (n : Nat) : (partitions n).Nodup :=
  nodup_partitionsAux n n

/-! ### Cardinality comparison via injections on Nodup lists -/

theorem length_le_of_inj_on_nodup {α β : Type} [BEq β] [LawfulBEq β]
    {xs : List α} {ys : List β} (f : α → β)
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a tl ih =>
    have hnd := List.nodup_cons.mp hxs
    have hfa : f a ∈ ys := hmem a (by simp)
    have hlen_erase : (ys.erase (f a)).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hfa]
      have hpos : 0 < ys.length := List.length_pos_of_mem hfa
      omega
    have hrec : tl.length ≤ (ys.erase (f a)).length := by
      apply ih hnd.2 (hys.erase (f a))
      · intro x hx
        have hfx : f x ∈ ys := hmem x (List.mem_cons_of_mem _ hx)
        have hne : f x ≠ f a := by
          intro heq
          have := hinj x (List.mem_cons_of_mem _ hx) a (by simp) heq
          subst this
          exact hnd.1 hx
        exact (List.mem_erase_of_ne hne).mpr hfx
      · intro x₁ hx₁ x₂ hx₂ heq
        exact hinj x₁ (List.mem_cons_of_mem _ hx₁) x₂ (List.mem_cons_of_mem _ hx₂) heq
    simp only [List.length_cons]
    omega

theorem length_lt_of_inj_on_nodup {α β : Type} [BEq β] [LawfulBEq β]
    {xs : List α} {ys : List β} (f : α → β) (w : β)
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂)
    (hw_mem : w ∈ ys) (hw_not_img : ∀ x ∈ xs, f x ≠ w) :
    xs.length < ys.length := by
  have hle : xs.length ≤ (ys.erase w).length := by
    apply length_le_of_inj_on_nodup f hxs (hys.erase w)
    · intro x hx
      exact (List.mem_erase_of_ne (hw_not_img x hx)).mpr (hmem x hx)
    · exact hinj
  rw [List.length_erase_of_mem hw_mem] at hle
  have hpos : 0 < ys.length := List.length_pos_of_mem hw_mem
  omega

end ParityBias
