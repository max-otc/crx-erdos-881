module

public import Erdos881.Core_BEL
/-!
# PLANT part 3, core
Labels `(γ, j)`, `j < 14`, with values `v`; the last value of a group is fixed by the others.
A code has 18 slots for `O`, 15 for `Xs`, 16 for planted labels.
-/

public section

open Finset

namespace Erdos881No

/-- The value of a slot. -/
@[expose] def p3ow {α : Type*} (v : α → ℕ) (x : Option α) : ℕ := x.elim 0 v

lemma p3ow_none {α : Type*} (v : α → ℕ) : p3ow v none = 0 := rfl

lemma p3ow_some {α : Type*} (v : α → ℕ) (a : α) : p3ow v (some a) = v a := rfl

lemma p3ow_sum {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℕ) (x : Option α) :
    p3ow v x = ∑ l, (if x = some l then 1 else 0) * v l := by
  rcases x with _ | a
  · simp [p3ow]
  · simp [p3ow]

lemma p3_cnt {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (v : α → ℕ)
    (c : Fin k → Option α) : ∑ i, p3ow v (c i) = ∑ l, #{i | c i = some l} * v l := by
  rw [sum_congr rfl fun i _ => p3ow_sum v (c i), sum_comm]
  simp only [card_filter, sum_mul]

/-- Pack the slots in use into `k` slots. -/
theorem p3_pad {α : Type*} {m k : ℕ} (p : Fin m → Option α)
    (hk : ∀ I : Finset (Fin m), (∀ i ∈ I, p i ≠ none) → #I ≤ k) :
    ∃ c : Fin k → Option α, ∀ w : Option α → ℕ, w none = 0 →
      ∑ i, w (c i) = ∑ i, w (p i) := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin m), ∀ i, i ∈ I ↔ p i ≠ none :=
    ⟨univ.filter fun i => p i ≠ none, fun i => by
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩⟩
  have hcard := hk I fun i hi => (hI i).mp hi
  obtain ⟨c, hc⟩ := bel_exists_fin k (I.val.map p + Multiset.replicate (k - #I) none)
    (by simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, card_val]; omega)
  refine ⟨c, fun w hw => ?_⟩
  have h1 : ∑ i, w (c i) = (((univ : Finset (Fin k)).val.map c).map w).sum := by
    rw [Multiset.map_map]
    rfl
  rw [h1, hc, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, hw,
    Multiset.sum_replicate, smul_zero, add_zero, Multiset.map_map]
  have h2 : ∑ i ∈ I, w (p i) = ∑ i, w (p i) :=
    sum_subset (subset_univ I) fun i _ hi => by
      have : p i = none := by
        by_contra h
        exact hi ((hI i).mpr h)
      rw [this, hw]
  exact h2

/-- An 18-sum that uses a planted value gives a code with multiplicities that are not constant on
some group. -/
theorem p3_code {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {Q n b : ℕ} {O Xs : Finset ℕ}
    (hb0 : 0 < b) (hbQ : b < Q) (hnb : n ≡ b [MOD Q]) (hcls : ∀ x ∈ O, x ≡ b [MOD Q] → x = b)
    (hno : ¬ IsSum 18 ((oldU Q O Xs : Set ℕ) \ {b}) n) (κ : Γ → ℕ)
    (hR4 : ∀ γ, ∀ f : Fin 4 → ℕ, (∀ j, f j ∈ (oldU Q O Xs : Set ℕ) \ {b}) →
      ∑ j, f j + Q * κ γ ≠ n)
    (v : Γ × Fin 14 → ℕ) (hdiv : ∀ l, Q ∣ v l) (hgrp : ∀ γ, ∑ j, v (γ, j) = Q * κ γ)
    (f : Fin 18 → ℕ) (hfb : ∀ i, f i ≠ b)
    (hf : ∀ i, f i ∈ oldU Q O Xs ∨ ∃ l, f i = v l) (hsum : ∑ i, f i = n) :
    ∃ (c1 : Fin 18 → Option O) (c2 : Fin 15 → Option Xs) (c3 : Fin 16 → Option (Γ × Fin 14)),
      (∃ γ, ∃ j : Fin 13,
        #{i | c3 i = some (γ, j.castSucc)} ≠ #{i | c3 i = some (γ, Fin.last 13)}) ∧
      ∑ i, p3ow (fun o : O => (o : ℕ)) (c1 i) + Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (c2 i) +
        ∑ i, p3ow v (c3 i) = n := by
  classical
  have hcl : ∀ i, ∃ (t1 : Option O) (t2 : Option Xs) (t3 : Option (Γ × Fin 14)),
      f i = p3ow (fun o : O => (o : ℕ)) t1 + Q * p3ow (fun x : Xs => (x : ℕ)) t2 + p3ow v t3 ∧
      ((t1 ≠ none ∧ t2 = none ∧ t3 = none) ∨ (t1 = none ∧ t2 ≠ none ∧ t3 = none) ∨
        (t1 = none ∧ t2 = none ∧ t3 ≠ none)) ∧ (t3 = none → f i ∈ oldU Q O Xs) := by
    intro i
    rcases hf i with h | ⟨l, hl⟩
    · have h' : f i ∈ O ∪ Xs.image (Q * ·) := h
      rcases mem_union.mp h' with h1 | h1
      · refine ⟨some ⟨f i, h1⟩, none, none, ?_, Or.inl ⟨Option.some_ne_none _, rfl, rfl⟩,
          fun _ => h⟩
        rw [p3ow_some, p3ow_none, p3ow_none, mul_zero, add_zero, add_zero]
      · obtain ⟨x, hx, hxe⟩ := mem_image.mp h1
        refine ⟨none, some ⟨x, hx⟩, none, ?_, Or.inr (Or.inl ⟨rfl, Option.some_ne_none _, rfl⟩),
          fun _ => h⟩
        rw [p3ow_some, p3ow_none, p3ow_none, zero_add, add_zero]
        exact hxe.symm
    · refine ⟨none, none, some l, ?_, Or.inr (Or.inr ⟨rfl, rfl, Option.some_ne_none _⟩),
        fun h0 => absurd h0 (Option.some_ne_none _)⟩
      rw [p3ow_some, p3ow_none, p3ow_none, mul_zero, zero_add, zero_add]
      exact hl
  choose p1 p2 p3 hval hex hold using hcl
  -- the three kinds of slots
  obtain ⟨I1, hI1⟩ : ∃ I : Finset (Fin 18), ∀ i, i ∈ I ↔ p1 i ≠ none :=
    ⟨univ.filter fun i => p1 i ≠ none, fun i => by
      rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩⟩
  obtain ⟨I2, hI2⟩ : ∃ I : Finset (Fin 18), ∀ i, i ∈ I ↔ p2 i ≠ none :=
    ⟨univ.filter fun i => p2 i ≠ none, fun i => by
      rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩⟩
  obtain ⟨I3, hI3⟩ : ∃ I : Finset (Fin 18), ∀ i, i ∈ I ↔ p3 i ≠ none :=
    ⟨univ.filter fun i => p3 i ≠ none, fun i => by
      rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩⟩
  have hd12 : Disjoint I1 I2 := disjoint_left.mpr fun i h1 h2 => by
    have a := (hI1 i).mp h1
    have c := (hI2 i).mp h2
    rcases hex i with h | h | h
    · exact c h.2.1
    · exact a h.1
    · exact a h.1
  have hd3 : Disjoint (I1 ∪ I2) I3 := disjoint_left.mpr fun i h1 h2 => by
    have c := (hI3 i).mp h2
    rcases mem_union.mp h1 with h1 | h1
    · have a := (hI1 i).mp h1
      rcases hex i with h | h | h
      · exact c h.2.2
      · exact c h.2.2
      · exact a h.1
    · have a := (hI2 i).mp h1
      rcases hex i with h | h | h
      · exact c h.2.2
      · exact c h.2.2
      · exact a h.2.1
  have hcov : (I1 ∪ I2) ∪ I3 = univ := by
    ext i
    refine ⟨fun _ => mem_univ i, fun _ => ?_⟩
    rcases hex i with h | h | h
    · exact mem_union_left _ (mem_union_left _ ((hI1 i).mpr h.1))
    · exact mem_union_left _ (mem_union_right _ ((hI2 i).mpr h.2.1))
    · exact mem_union_right _ ((hI3 i).mpr h.2.2)
  have hn : #I1 + #I2 + #I3 = 18 := by
    rw [← card_union_of_disjoint hd12, ← card_union_of_disjoint hd3, hcov, card_univ,
      Fintype.card_fin]
  -- at least one planted slot
  have hn3 : 1 ≤ #I3 := by
    by_contra hlt
    have h0 : I3 = ∅ := card_eq_zero.mp (by omega)
    refine hno ⟨f, fun i => ⟨mem_coe.mpr (hold i ?_), fun h => hfb i (Set.mem_singleton_iff.mp h)⟩,
      hsum⟩
    by_contra h
    have := (hI3 i).mpr h
    rw [h0] at this
    exact absurd this (notMem_empty i)
  -- at least two slots in `O`
  have hS : n = ∑ i, p3ow (fun o : O => (o : ℕ)) (p1 i) +
      (Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (p2 i) + ∑ i, p3ow v (p3 i)) := by
    rw [← hsum, sum_congr rfl fun i _ => hval i, sum_add_distrib, sum_add_distrib, ← mul_sum,
      add_assoc]
  have hdv : ∀ x : Option (Γ × Fin 14), Q ∣ p3ow v x := by
    intro x
    rcases x with _ | l
    · exact dvd_zero Q
    · exact hdiv l
  have hmod : ∑ i, p3ow (fun o : O => (o : ℕ)) (p1 i) ≡ b [MOD Q] := by
    obtain ⟨M, hM⟩ : Q ∣ Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (p2 i) + ∑ i, p3ow v (p3 i) :=
      dvd_add (Dvd.intro _ rfl) (dvd_sum fun i _ => hdv (p3 i))
    rw [hM] at hS
    have h0 : n % Q = (∑ i, p3ow (fun o : O => (o : ℕ)) (p1 i)) % Q := by
      rw [hS]
      exact Nat.add_mul_mod_self_left _ _ _
    exact Nat.ModEq.trans (show _ ≡ n [MOD Q] from h0.symm) hnb
  have hn1 : 2 ≤ #I1 := by
    by_contra hlt
    rcases Nat.eq_zero_or_pos #I1 with h0 | hpos
    · have h1 : I1 = ∅ := card_eq_zero.mp h0
      have h2 : ∑ i, p3ow (fun o : O => (o : ℕ)) (p1 i) = 0 := sum_eq_zero fun i _ => by
        have : p1 i = none := by
          by_contra h
          have := (hI1 i).mpr h
          rw [h1] at this
          exact absurd this (notMem_empty i)
        rw [this, p3ow_none]
      rw [h2, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hbQ] at hmod
      omega
    · obtain ⟨i0, hi0⟩ := card_eq_one.mp (show #I1 = 1 by omega)
      have h2 : ∑ i, p3ow (fun o : O => (o : ℕ)) (p1 i) =
          p3ow (fun o : O => (o : ℕ)) (p1 i0) :=
        sum_eq_single i0 (fun i _ hi => by
          have : p1 i = none := by
            by_contra h
            have := (hI1 i).mpr h
            rw [hi0, mem_singleton] at this
            exact hi this
          rw [this, p3ow_none]) fun h => absurd (mem_univ i0) h
      have h3 : p1 i0 ≠ none := (hI1 i0).mp (by rw [hi0]; exact mem_singleton_self i0)
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp h3
      rw [h2, ho, p3ow_some] at hmod
      have h4 : (o : ℕ) = b := hcls o o.2 hmod
      refine hfb i0 ?_
      rcases hex i0 with h | h | h
      · rw [hval i0, ho, h.2.1, h.2.2, p3ow_some, p3ow_none, p3ow_none, mul_zero, add_zero,
          add_zero]
        exact h4
      · exact absurd h.1 h3
      · exact absurd h.1 h3
  have hsub1 : ∀ I : Finset (Fin 18), (∀ i ∈ I, p1 i ≠ none) → #I ≤ 18 := fun I _ => by
    have := card_le_univ I
    rwa [Fintype.card_fin] at this
  have hsub2 : ∀ I : Finset (Fin 18), (∀ i ∈ I, p2 i ≠ none) → #I ≤ 15 := fun I hI => by
    have := card_le_card (show I ⊆ I2 from fun i hi => (hI2 i).mpr (hI i hi))
    omega
  have hsub3 : ∀ I : Finset (Fin 18), (∀ i ∈ I, p3 i ≠ none) → #I ≤ 16 := fun I hI => by
    have := card_le_card (show I ⊆ I3 from fun i hi => (hI3 i).mpr (hI i hi))
    omega
  obtain ⟨c1, hc1⟩ := p3_pad p1 hsub1
  obtain ⟨c2, hc2⟩ := p3_pad p2 hsub2
  obtain ⟨c3, hc3⟩ := p3_pad p3 hsub3
  refine ⟨c1, c2, c3, ?_, ?_⟩
  · by_contra hcon
    -- multiplicities
    obtain ⟨M, hM⟩ : ∃ M : Γ × Fin 14 → ℕ, ∀ l, M l = #{i | c3 i = some l} :=
      ⟨_, fun _ => rfl⟩
    have hMconst : ∀ γ (j : Fin 14), M (γ, j) = M (γ, Fin.last 13) := fun γ j =>
      Fin.lastCases (motive := fun j => M (γ, j) = M (γ, Fin.last 13)) rfl (fun j => by
        by_contra hj
        rw [hM, hM] at hj
        exact hcon ⟨γ, j, hj⟩) j
    have hMsum : ∀ w : Γ × Fin 14 → ℕ, ∑ i, p3ow w (p3 i) = ∑ l, M l * w l := fun w => by
      rw [← hc3 (p3ow w) (p3ow_none w), p3_cnt w c3]
      exact sum_congr rfl fun l _ => by rw [hM]
    have hgen : ∀ w : Γ × Fin 14 → ℕ, ∑ i, p3ow w (p3 i) =
        ∑ γ, M (γ, Fin.last 13) * ∑ j, w (γ, j) := fun w => by
      rw [hMsum w, Fintype.sum_prod_type]
      refine sum_congr rfl fun γ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [hMconst γ j]
    have hcount : #I3 = 14 * ∑ γ, M (γ, Fin.last 13) := by
      have h1 : ∑ i, p3ow (fun _ : Γ × Fin 14 => 1) (p3 i) = #I3 := by
        have h2 : ∑ i ∈ I3, p3ow (fun _ : Γ × Fin 14 => 1) (p3 i) =
            ∑ i, p3ow (fun _ : Γ × Fin 14 => 1) (p3 i) :=
          sum_subset (subset_univ I3) fun i _ hi => by
            have : p3 i = none := by
              by_contra h
              exact hi ((hI3 i).mpr h)
            rw [this, p3ow_none]
        rw [← h2, card_eq_sum_ones]
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp ((hI3 i).mp hi)
        rw [hl, p3ow_some]
      rw [← h1, hgen, mul_sum]
      refine sum_congr rfl fun γ _ => ?_
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.mul_comm]
    have hone : ∑ γ, M (γ, Fin.last 13) = 1 := by omega
    have hI3card : #I3 = 14 := by omega
    obtain ⟨γ0, hγ0⟩ : ∃ γ0, M (γ0, Fin.last 13) ≠ 0 := by
      by_contra h
      have h1 : ∀ γ, M (γ, Fin.last 13) = 0 := fun γ => by
        by_contra hγ
        exact h ⟨γ, hγ⟩
      rw [sum_eq_zero fun γ _ => h1 γ] at hone
      omega
    have hsplit : M (γ0, Fin.last 13) + ∑ γ ∈ univ.erase γ0, M (γ, Fin.last 13) =
        ∑ γ, M (γ, Fin.last 13) :=
      add_sum_erase univ (fun γ => M (γ, Fin.last 13)) (mem_univ γ0)
    have hγ1 : M (γ0, Fin.last 13) = 1 := by
      omega
    have hrest : ∀ γ, γ ≠ γ0 → M (γ, Fin.last 13) = 0 := by
      have h0 : ∑ γ ∈ univ.erase γ0, M (γ, Fin.last 13) = 0 := by
        omega
      intro γ hγ
      exact sum_eq_zero_iff.mp h0 γ (mem_erase.mpr ⟨hγ, mem_univ γ⟩)
    have hpl : ∑ i, p3ow v (p3 i) = Q * κ γ0 := by
      rw [hgen v, sum_eq_single γ0 (fun γ _ hγ => by rw [hrest γ hγ, zero_mul])
        fun h => absurd (mem_univ γ0) h, hγ1, one_mul, hgrp]
    -- the other four terms
    have hI4 : #(I1 ∪ I2) = 4 := by
      rw [card_union_of_disjoint hd12]
      omega
    have hfsum : ∑ i ∈ I1 ∪ I2, f i + Q * κ γ0 = n := by
      have h1 : ∑ i ∈ I3, f i = Q * κ γ0 := by
        have h2 : ∑ i ∈ I3, p3ow v (p3 i) = ∑ i, p3ow v (p3 i) :=
          sum_subset (subset_univ I3) fun i _ hi => by
            have : p3 i = none := by
              by_contra h
              exact hi ((hI3 i).mpr h)
            rw [this, p3ow_none]
        rw [← hpl, ← h2]
        refine sum_congr rfl fun i hi => ?_
        have h3 := (hI3 i).mp hi
        rcases hex i with h | h | h
        · exact absurd h.2.2 h3
        · exact absurd h.2.2 h3
        · rw [hval i, h.1, h.2.1, p3ow_none, p3ow_none, mul_zero, zero_add, zero_add]
      rw [← h1, ← sum_union hd3, hcov, hsum]
    obtain ⟨a, ha⟩ := bel_exists_fin 4 ((I1 ∪ I2).val.map f) (by
      rw [Multiset.card_map, card_val, hI4])
    refine hR4 γ0 a (fun j => ?_) ?_
    · have h1 : a j ∈ (univ : Finset (Fin 4)).val.map a :=
        Multiset.mem_map_of_mem a (mem_univ j)
      rw [ha] at h1
      obtain ⟨i, hi, hia⟩ := Multiset.mem_map.mp h1
      have hi' : i ∈ I1 ∪ I2 := hi
      rw [← hia]
      refine ⟨mem_coe.mpr (hold i ?_), fun h => hfb i (Set.mem_singleton_iff.mp h)⟩
      by_contra h3
      exact disjoint_left.mp hd3 hi' ((hI3 i).mpr h3)
    · have h1 : ∑ j, a j = ∑ i ∈ I1 ∪ I2, f i := by
        have h2 : ∑ j, a j = ((univ : Finset (Fin 4)).val.map a).sum := rfl
        rw [h2, ha]
        rfl
      rw [h1]
      exact hfsum
  · rw [hc1 (p3ow fun o : O => (o : ℕ)) (p3ow_none _), hc2 (p3ow fun x : Xs => (x : ℕ)) (p3ow_none _),
      hc3 (p3ow v) (p3ow_none v), add_assoc]
    exact hS.symm

/-- The labelings with a spoiled 18-sum are few. -/
theorem p3_count {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {Q n D : ℕ} (hQ : 0 < Q)
    {O Xs : Finset ℕ} (J : Γ × Fin 13 → Finset ℕ) (hD : ∀ a, D ≤ #(J a)) (κ : Γ → ℕ)
    (val : (Γ × Fin 13 → ℕ) → Γ × Fin 14 → ℕ)
    (hv : ∀ z ∈ Fintype.piFinset J, ∀ γ (j : Fin 13), val z (γ, j.castSucc) = Q * z (γ, j))
    (hlast : ∀ z ∈ Fintype.piFinset J, ∀ γ,
      val z (γ, Fin.last 13) + Q * ∑ j, z (γ, j) = Q * κ γ)
    (Bad : Finset (Γ × Fin 13 → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧
      ∃ (c1 : Fin 18 → Option O) (c2 : Fin 15 → Option Xs) (c3 : Fin 16 → Option (Γ × Fin 14)),
      (∃ γ, ∃ j : Fin 13,
        #{i | c3 i = some (γ, j.castSucc)} ≠ #{i | c3 i = some (γ, Fin.last 13)}) ∧
      ∑ i, p3ow (fun o : O => (o : ℕ)) (c1 i) + Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (c2 i) +
        ∑ i, p3ow (val z) (c3 i) = n) :
    #Bad * D ≤ ((#O + 1) ^ 18 * ((#Xs + 1) ^ 15 * (14 * Fintype.card Γ + 1) ^ 16)) *
      #(Fintype.piFinset J) := by
  have hcard : Fintype.card ((Fin 18 → Option O) × (Fin 15 → Option Xs) ×
      (Fin 16 → Option (Γ × Fin 14))) =
      (#O + 1) ^ 18 * ((#Xs + 1) ^ 15 * (14 * Fintype.card Γ + 1) ^ 16) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_coe]
    rw [Nat.mul_comm (Fintype.card Γ) 14]
  rw [← hcard]
  refine bel_union_bound (Fintype.piFinset J) Bad
    (fun (c : (Fin 18 → Option O) × (Fin 15 → Option Xs) × (Fin 16 → Option (Γ × Fin 14))) z =>
      (∃ γ, ∃ j : Fin 13,
        #{i | c.2.2 i = some (γ, j.castSucc)} ≠ #{i | c.2.2 i = some (γ, Fin.last 13)}) ∧
      ∑ i, p3ow (fun o : O => (o : ℕ)) (c.1 i) + Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (c.2.1 i) +
        ∑ i, p3ow (val z) (c.2.2 i) = n) (fun z hz => ?_) _ D ?_
  · obtain ⟨h1, c1, c2, c3, h2⟩ := hBad z hz
    exact ⟨h1, (c1, c2, c3), h2⟩
  rintro ⟨c1, c2, c3⟩ S hS
  simp only at hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [h0]; simp
  obtain ⟨γ, j, hj⟩ := (hS z₀ hz₀).2.1
  obtain ⟨m, hm⟩ : ∃ m : Γ × Fin 14 → ℕ, ∀ l, m l = #{i | c3 i = some l} := ⟨_, fun _ => rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1 : ℕ, s1 = ∑ i, p3ow (fun o : O => (o : ℕ)) (c1 i) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℕ, s2 = Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (c2 i) := ⟨_, rfl⟩
  refine (Nat.mul_le_mul ?_ (hD (γ, j))).trans (card_linear_mul_le J
    (fun a => (Q : ℤ) * ((m (a.1, a.2.castSucc) : ℤ) - (m (a.1, Fin.last 13) : ℤ)))
    (a := (γ, j)) ?_
    ((n : ℤ) - s1 - s2 - ∑ g, (m (g, Fin.last 13) : ℤ) * ((Q : ℤ) * (κ g : ℤ))))
  · refine card_le_card fun z hz => ?_
    obtain ⟨hzJ, -, hz2⟩ := hS z hz
    refine mem_filter.mpr ⟨hzJ, ?_⟩
    rw [← hs1, ← hs2, p3_cnt (val z) c3] at hz2
    have e : (s1 : ℤ) + s2 + ∑ l, (m l : ℤ) * (val z l : ℤ) = n := by
      rw [← hz2, Nat.cast_add, Nat.cast_add, Nat.cast_sum]
      congr 1
      exact sum_congr rfl fun l _ => by rw [hm, Nat.cast_mul]
    have e2 : ∑ l, (m l : ℤ) * (val z l : ℤ) =
        ∑ a : Γ × Fin 13, (Q : ℤ) * ((m (a.1, a.2.castSucc) : ℤ) -
          (m (a.1, Fin.last 13) : ℤ)) * (z a : ℤ) +
        ∑ g, (m (g, Fin.last 13) : ℤ) * ((Q : ℤ) * (κ g : ℤ)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      have h1 : (val z (g, Fin.last 13) : ℤ) = (Q : ℤ) * κ g - Q * ∑ j, (z (g, j) : ℤ) := by
        have h' : ((val z (g, Fin.last 13) + Q * ∑ j, z (g, j) : ℕ) : ℤ) = ((Q * κ g : ℕ) : ℤ) := by
          rw [hlast z hzJ g]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_mul] at h'
        linarith
      have h2 : ∑ j : Fin 13, (m (g, j.castSucc) : ℤ) * (val z (g, j.castSucc) : ℤ) =
          ∑ j : Fin 13, (Q : ℤ) * (m (g, j.castSucc) : ℤ) * (z (g, j) : ℤ) :=
        sum_congr rfl fun j _ => by
          rw [hv z hzJ g j, Nat.cast_mul]
          ring
      have h3 : ∑ j : Fin 13, (Q : ℤ) * ((m (g, j.castSucc) : ℤ) - (m (g, Fin.last 13) : ℤ)) *
            (z (g, j) : ℤ) =
          ∑ j : Fin 13, (Q : ℤ) * (m (g, j.castSucc) : ℤ) * (z (g, j) : ℤ) -
            (m (g, Fin.last 13) : ℤ) * ((Q : ℤ) * ∑ j, (z (g, j) : ℤ)) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      dsimp only
      rw [Fin.sum_univ_castSucc, h1, h2, h3]
      ring
    have e3 : ∑ a : Γ × Fin 13, (Q : ℤ) * ((m (a.1, a.2.castSucc) : ℤ) -
          (m (a.1, Fin.last 13) : ℤ)) * (z a : ℤ) =
        (n : ℤ) - s1 - s2 - ∑ g, (m (g, Fin.last 13) : ℤ) * ((Q : ℤ) * (κ g : ℤ)) := by
      linarith
    exact e3
  · refine mul_ne_zero (by exact_mod_cast hQ.ne') (sub_ne_zero.mpr ?_)
    rw [hm, hm]
    exact_mod_cast hj

/-- Numbers of part 3. -/
lemma p3_num {A o x g D : ℕ} (hA : 2 ^ 256 * ((1 + o) ^ 18 * (1 + g) ^ 16) ≤ A)
    (hx : x ≤ 3200 * A ^ 6) (hD : A ^ 94 ≤ 4 * D) :
    16 * ((o + 1) ^ 18 * ((x + 1) ^ 15 * (14 * g + 1) ^ 16)) ≤ D := by
  have hp : 1 ≤ (1 + o) ^ 18 * (1 + g) ^ 16 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hA256 : 2 ^ 256 ≤ A := le_trans (Nat.le_mul_of_pos_right _ hp) hA
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA256
  have h6 : 1 ≤ A ^ 6 := Nat.one_le_pow _ _ hA1
  have h1 : x + 1 ≤ 4096 * A ^ 6 := by omega
  have h2 : 14 * g + 1 ≤ 16 * (1 + g) := by omega
  have h3 : 64 * ((o + 1) ^ 18 * ((x + 1) ^ 15 * (14 * g + 1) ^ 16)) ≤ A ^ 94 := by
    calc 64 * ((o + 1) ^ 18 * ((x + 1) ^ 15 * (14 * g + 1) ^ 16))
        ≤ 64 * ((o + 1) ^ 18 * ((4096 * A ^ 6) ^ 15 * (16 * (1 + g)) ^ 16)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul (Nat.pow_le_pow_left h1 15) (Nat.pow_le_pow_left h2 16)))
      _ = 2 ^ 250 * ((1 + o) ^ 18 * (1 + g) ^ 16) * A ^ 90 := by
          rw [Nat.add_comm o 1, mul_pow, mul_pow, ← pow_mul]
          generalize (1 + o) ^ 18 = X
          generalize (1 + g) ^ 16 = Y
          ring
      _ ≤ A ^ 94 := by
          refine bel_pow_le hA1 (le_trans (Nat.mul_le_mul_right _ ?_) hA) (by norm_num)
          exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  omega

end Erdos881No

end
