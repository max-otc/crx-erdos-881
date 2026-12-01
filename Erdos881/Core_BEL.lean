module

public import Erdos881.Core17
/-!
# BEL (one phase at a level), counting core
Labels are indexed by `Lab K = (Fin 15 × Fin K) ⊕ Fin K`. All numeric facts are hypotheses of
`bel_abstract`.
-/

public section

open Finset

namespace Erdos881No

/-! ## Generic counting -/

theorem bel_markov {β : Type*} (Ω : Finset β) (f : β → ℕ) (M : ℕ) :
    #{z ∈ Ω | M ≤ f z} * M ≤ ∑ z ∈ Ω, f z :=
  calc #{z ∈ Ω | M ≤ f z} * M = ∑ z ∈ {z ∈ Ω | M ≤ f z}, M := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ {z ∈ Ω | M ≤ f z}, f z := sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ Ω, f z := sum_le_sum_of_subset (filter_subset _ _)

theorem bel_union_bound {β γ : Type*} [Fintype γ] (Ω Bad : Finset β) (P : γ → β → Prop)
    (hBad : ∀ z ∈ Bad, z ∈ Ω ∧ ∃ i, P i z) (N D : ℕ)
    (hP : ∀ i, ∀ S : Finset β, (∀ z ∈ S, z ∈ Ω ∧ P i z) → #S * D ≤ N) :
    #Bad * D ≤ Fintype.card γ * N := by
  classical
  have h1 : Bad ⊆ (univ : Finset γ).biUnion fun i => Bad.filter (P i) := fun z hz => by
    obtain ⟨-, i, hi⟩ := hBad z hz
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hz, hi⟩⟩
  calc #Bad * D ≤ (∑ i : γ, #(Bad.filter (P i))) * D :=
        Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
    _ = ∑ i : γ, #(Bad.filter (P i)) * D := sum_mul _ _ _
    _ ≤ ∑ _i : γ, N := sum_le_sum fun i _ => hP i _ fun z hz =>
        ⟨(hBad z (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
    _ = Fintype.card γ * N := by rw [sum_const, card_univ, smul_eq_mul]

theorem bel_sum_count_mul_le {β γ : Type*} [Fintype γ] (Ω : Finset β) (P : β → γ → Prop)
    [∀ z i, Decidable (P z i)] (D : ℕ) (N : γ → ℕ) (h : ∀ i, #{z ∈ Ω | P z i} * D ≤ N i) :
    (∑ z ∈ Ω, #{i | P z i}) * D ≤ ∑ i, N i := by
  have hs : ∑ z ∈ Ω, #{i | P z i} = ∑ i, #{z ∈ Ω | P z i} := by
    simp only [card_filter]
    exact sum_comm
  rw [hs, sum_mul]
  exact sum_le_sum fun i _ => h i

theorem bel_card_le_image_add {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (f : α → β) :
    #S ≤ #(S.image f) + #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ f p.1 = f p.2} := by
  classical
  have hrep : ∀ v, v ∈ S.image f → ∃ a, a ∈ S ∧ f a = v := fun v hv => by
    obtain ⟨a, ha, hv⟩ := mem_image.mp hv
    exact ⟨a, ha, hv⟩
  have hne : ∀ v : β, ∃ a : Option α, v ∈ S.image f → ∃ a', a = some a' ∧ a' ∈ S ∧ f a' = v := by
    intro v
    by_cases hv : v ∈ S.image f
    · obtain ⟨a, ha, hf⟩ := hrep v hv
      exact ⟨some a, fun _ => ⟨a, rfl, ha, hf⟩⟩
    · exact ⟨none, fun h => absurd h hv⟩
  choose g hg using hne
  have hg' : ∀ a ∈ S, ∃ a', g (f a) = some a' ∧ a' ∈ S ∧ f a' = f a := fun a ha =>
    hg (f a) (mem_image_of_mem f ha)
  refine (card_le_card_of_injOn (t := (S.image f).disjSum
    {p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ f p.1 = f p.2})
    (fun a => if g (f a) = some a then Sum.inl (f a) else Sum.inr (a, (g (f a)).getD a))
    ?_ ?_).trans_eq (card_disjSum _ _)
  · intro a ha
    have haS : a ∈ S := mem_coe.mp ha
    obtain ⟨a', h1, h2, h3⟩ := hg' a haS
    refine mem_coe.mpr ?_
    by_cases h : g (f a) = some a
    · simp only [h, if_true]
      exact inl_mem_disjSum.mpr (mem_image_of_mem f haS)
    · simp only [h, if_false]
      refine inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨haS, ?_⟩, ?_, ?_⟩)
      · simpa [h1] using h2
      · intro hEq
        apply h
        rw [h1] at hEq ⊢
        simp only [Option.getD_some] at hEq
        rw [← hEq]
      · simpa [h1] using h3.symm
  · intro a ha b hb hab
    by_cases h : g (f a) = some a
    · by_cases h' : g (f b) = some b
      · simp only [h, h', if_true, Sum.inl.injEq] at hab
        rw [hab] at h
        exact Option.some.inj (h.symm.trans h')
      · simp [h, h'] at hab
    · by_cases h' : g (f b) = some b
      · simp [h, h'] at hab
      · simp only [h, h', if_false, Sum.inr.injEq, Prod.mk.injEq] at hab
        exact hab.1

theorem bel_exists_fin {α : Type*} (m : ℕ) (u : Multiset α) (h : u.card = m) :
    ∃ a : Fin m → α, (univ : Finset (Fin m)).val.map a = u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  have hl : l.length = m := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

/-! ## Linear forms -/

lemma bel_sum_label {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] (g : κ → ι)
    (z : ι → ℤ) : ∑ i, z (g i) = ∑ l, (#{i | g i = l} : ℤ) * z l := by
  have h : ∀ i, z (g i) = ∑ l, if g i = l then z l else 0 := fun i => by simp
  rw [sum_congr rfl fun i _ => h i, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

section atoms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Old : Finset ℕ}

lemma bel_atomVal_eq (val : ι → ℕ) (x : Option (Old ⊕ ι)) :
    atomVal val x = atomVal (fun _ : ι => 0) x +
      ∑ l, (if x = some (Sum.inr l) then 1 else 0) * val l := by
  rcases x with _ | (x | l0)
  · simp [atomVal]
  · simp [atomVal]
  · simp [atomVal]

lemma bel_atomVal_sum {m : ℕ} (val : ι → ℕ) (p : Fin m → Option (Old ⊕ ι)) :
    ∑ i, atomVal val (p i) = ∑ i, atomVal (fun _ : ι => 0) (p i) +
      ∑ l, #{i | p i = some (Sum.inr l)} * val l := by
  rw [sum_congr rfl fun i _ => bel_atomVal_eq val (p i), sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [card_filter, sum_mul]

lemma bel_ind_le (x : Option (Old ⊕ ι)) :
    (∑ l, if x = some (Sum.inr l) then 1 else 0) ≤ 1 := by
  rcases x with _ | (x | l0) <;> simp

lemma bel_ind_eq (x : Option (Old ⊕ ι))
    (h : (∑ l, if x = some (Sum.inr l) then 1 else 0) = 1) : ∃ l, x = some (Sum.inr l) := by
  rcases x with _ | (x | l0)
  · simp at h
  · simp at h
  · exact ⟨l0, rfl⟩

lemma bel_cnt_sum {m : ℕ} (p : Fin m → Option (Old ⊕ ι)) :
    ∑ l, #{i | p i = some (Sum.inr l)} =
      ∑ i, ∑ l, if p i = some (Sum.inr l) then 1 else 0 := by
  simp only [card_filter]
  exact sum_comm

/-- Event 1: the codes that break B5. -/
theorem bel_bad_B5 (J : ι → Finset ℕ) {D : ℕ} (hD : ∀ l, D ≤ #(J l)) {Q : ℕ} (hQ : 0 < Q)
    (Bad : Finset (ι → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧ ∃ p p' : Fin 5 → Option (Old ⊕ ι),
      (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
        ∑ i, atomVal (fun l => Q * z l) (p i) = ∑ i, atomVal (fun l => Q * z l) (p' i)) :
    #Bad * D ≤ (#Old + Fintype.card ι + 1) ^ 10 * #(Fintype.piFinset J) := by
  have hcard : Fintype.card ((Fin 5 → Option (Old ⊕ ι)) × (Fin 5 → Option (Old ⊕ ι))) =
      (#Old + Fintype.card ι + 1) ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_sum, Fintype.card_coe]
    rw [← pow_add]
  rw [← hcard]
  refine bel_union_bound (Fintype.piFinset J) Bad
    (fun (c : (Fin 5 → Option (Old ⊕ ι)) × (Fin 5 → Option (Old ⊕ ι))) z =>
      (∃ l, #{i | c.1 i = some (Sum.inr l)} ≠ #{i | c.2 i = some (Sum.inr l)}) ∧
        ∑ i, atomVal (fun l => Q * z l) (c.1 i) = ∑ i, atomVal (fun l => Q * z l) (c.2 i))
    (fun z hz => ?_) _ D ?_
  · obtain ⟨h1, p, p', h2⟩ := hBad z hz
    exact ⟨h1, (p, p'), h2⟩
  · rintro ⟨p, p'⟩ S hS
    rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0]; simp
    obtain ⟨l, hl⟩ := (hS z₀ hz₀).2.1
    simp only at hl
    refine (Nat.mul_le_mul ?_ (hD l)).trans (card_linear_mul_le J
      (fun l => (Q : ℤ) * ((#{i | p i = some (Sum.inr l)} : ℤ) -
        (#{i | p' i = some (Sum.inr l)} : ℤ))) (a := l) ?_
      ((∑ i, atomVal (fun _ : ι => 0) (p' i) : ℕ) - (∑ i, atomVal (fun _ : ι => 0) (p i) : ℕ) : ℤ))
    · refine card_le_card fun z hz => ?_
      obtain ⟨hz1, -, hz2⟩ := hS z hz
      refine mem_filter.mpr ⟨hz1, ?_⟩
      simp only at hz2
      rw [bel_atomVal_sum (fun l => Q * z l) p, bel_atomVal_sum (fun l => Q * z l) p'] at hz2
      have e : ((∑ i, atomVal (fun _ : ι => 0) (p i) : ℕ) : ℤ) +
          ∑ l, ((#{i | p i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) =
          ((∑ i, atomVal (fun _ : ι => 0) (p' i) : ℕ) : ℤ) +
          ∑ l, ((#{i | p' i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, ← Nat.cast_add, hz2]
      have e2 : ∑ l, (Q : ℤ) * ((#{i | p i = some (Sum.inr l)} : ℤ) -
          (#{i | p' i = some (Sum.inr l)} : ℤ)) * (z l : ℤ) =
          ∑ l, ((#{i | p i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) -
          ∑ l, ((#{i | p' i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        ring
      rw [e2]
      linarith
    · have hQ' : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
      refine mul_ne_zero hQ' (sub_ne_zero.mpr ?_)
      exact_mod_cast hl

end atoms

/-! ## Labels of one phase -/

/-- Labels: `15` rows of `K` small ones and `K` big ones. -/
abbrev Lab (K : ℕ) : Type := (Fin 15 × Fin K) ⊕ Fin K

/-- The sum of a choice of small labels. -/
@[expose] def ysum {K : ℕ} (y : Fin 15 × Fin K → ℕ) (ρ : Fin 15 → Fin K) : ℕ := ∑ r, y (r, ρ r)

/-- The sixteen labels of a representation. -/
@[expose] def rsLab {K : ℕ} (ρ : Fin 15 → Fin K) (a : Fin K) : Option (Fin 15) → Lab K
  | none => Sum.inr a
  | some r => Sum.inl (r, ρ r)

lemma rsLab_injective {K : ℕ} (ρ : Fin 15 → Fin K) (a : Fin K) :
    Function.Injective (rsLab ρ a) := by
  rintro (_ | r) (_ | r') h
  · rfl
  · simp [rsLab] at h
  · simp [rsLab] at h
  · simp only [rsLab, Sum.inl.injEq, Prod.mk.injEq] at h
    rw [h.1]

/-- Number of collisions between sums. -/
@[expose] def bcoll {K : ℕ} (y : Fin 15 × Fin K → ℕ) : ℕ :=
  #{p : (Fin 15 → Fin K) × (Fin 15 → Fin K) | p.1 ≠ p.2 ∧ ysum y p.1 = ysum y p.2}

/-- Number of congruent pairs of sums. -/
@[expose] def bcong {K : ℕ} (q' : ℕ) (y : Fin 15 × Fin K → ℕ) : ℕ :=
  #{p : (Fin 15 → Fin K) × (Fin 15 → Fin K) | (q' : ℤ) ∣ (ysum y p.1 : ℤ) - (ysum y p.2 : ℤ)}

/-- Big values that complete a choice of small labels to `u`. -/
@[expose] def bcand {K : ℕ} (Jb : Finset ℕ) (u : ℕ) (y : Fin 15 × Fin K → ℕ) : Finset ℕ :=
  {w ∈ Jb | ∃ ρ : Fin 15 → Fin K, w + ysum y ρ = u}

/-- The form `ysum ρ - ysum ρ'`. -/
@[expose] def pairForm {K : ℕ} (ρ ρ' : Fin 15 → Fin K) (l : Lab K) : ℤ :=
  (#{r : Fin 15 | (Sum.inl (r, ρ r) : Lab K) = l} : ℤ) -
    (#{r : Fin 15 | (Sum.inl (r, ρ' r) : Lab K) = l} : ℤ)

lemma ysum_sub_eq {K : ℕ} (z : Lab K → ℕ) (ρ ρ' : Fin 15 → Fin K) :
    (ysum (fun q => z (Sum.inl q)) ρ : ℤ) - (ysum (fun q => z (Sum.inl q)) ρ' : ℤ) =
      ∑ l, pairForm ρ ρ' l * (z l : ℤ) := by
  have h1 := bel_sum_label (fun r : Fin 15 => (Sum.inl (r, ρ r) : Lab K)) (fun l => (z l : ℤ))
  have h2 := bel_sum_label (fun r : Fin 15 => (Sum.inl (r, ρ' r) : Lab K)) (fun l => (z l : ℤ))
  have h3 : ∑ l, pairForm ρ ρ' l * (z l : ℤ) =
      ∑ l, (#{r : Fin 15 | (Sum.inl (r, ρ r) : Lab K) = l} : ℤ) * (z l : ℤ) -
      ∑ l, (#{r : Fin 15 | (Sum.inl (r, ρ' r) : Lab K) = l} : ℤ) * (z l : ℤ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [pairForm, sub_mul]
  have e1 : (ysum (fun q => z (Sum.inl q)) ρ : ℤ) = ∑ r : Fin 15, (z (Sum.inl (r, ρ r)) : ℤ) := by
    rw [ysum, Nat.cast_sum]
  have e2 : (ysum (fun q => z (Sum.inl q)) ρ' : ℤ) =
      ∑ r : Fin 15, (z (Sum.inl (r, ρ' r)) : ℤ) := by
    rw [ysum, Nat.cast_sum]
  rw [h3, e1, e2, ← h1, ← h2]

lemma pairForm_coeff {K : ℕ} {ρ ρ' : Fin 15 → Fin K} {r0 : Fin 15} (h : ρ r0 ≠ ρ' r0) :
    pairForm ρ ρ' (Sum.inl (r0, ρ r0)) = 1 := by
  have h1 : #{r : Fin 15 | (Sum.inl (r, ρ r) : Lab K) = Sum.inl (r0, ρ r0)} = 1 := by
    rw [card_eq_one]
    refine ⟨r0, ?_⟩
    ext r
    simp only [mem_filter, mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
  have h2 : #{r : Fin 15 | (Sum.inl (r, ρ' r) : Lab K) = Sum.inl (r0, ρ r0)} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro r _ hr
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, h3⟩ := hr
    exact h h3.symm
  rw [pairForm, h1, h2]
  norm_num

lemma bel_card_choices (K : ℕ) : Fintype.card (Fin 15 → Fin K) = K ^ 15 := by
  simp only [Fintype.card_fun, Fintype.card_fin]

lemma bel_card_pairs (K : ℕ) :
    Fintype.card ((Fin 15 → Fin K) × (Fin 15 → Fin K)) = K ^ 30 := by
  rw [Fintype.card_prod, bel_card_choices, ← pow_add]

lemma bel_card_lab (K : ℕ) : Fintype.card (Lab K) = 16 * K := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Event 2: collisions, first moment. -/
theorem bel_sum_coll {K D : ℕ} (J : Lab K → Finset ℕ) (hD : ∀ l, D ≤ #(J l)) :
    (∑ z ∈ Fintype.piFinset J, bcoll fun q => z (Sum.inl q)) * D ≤
      K ^ 30 * #(Fintype.piFinset J) := by
  have key := bel_sum_count_mul_le (Fintype.piFinset J)
    (fun (z : Lab K → ℕ) (p : (Fin 15 → Fin K) × (Fin 15 → Fin K)) => p.1 ≠ p.2 ∧
      ysum (fun q => z (Sum.inl q)) p.1 = ysum (fun q => z (Sum.inl q)) p.2) D
    (fun _ => #(Fintype.piFinset J)) ?_
  · rw [sum_const, card_univ, bel_card_pairs, smul_eq_mul] at key
    exact key
  · intro p
    by_cases hp : p.1 = p.2
    · have h0 : {z ∈ Fintype.piFinset J | p.1 ≠ p.2 ∧
          ysum (fun q => z (Sum.inl q)) p.1 = ysum (fun q => z (Sum.inl q)) p.2} = ∅ := by
        rw [filter_eq_empty_iff]
        intro z _ hz
        exact hz.1 hp
      rw [h0]
      simp
    · obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hp
      refine (Nat.mul_le_mul ?_ (hD (Sum.inl (r0, p.1 r0)))).trans
        (card_linear_mul_le J (pairForm p.1 p.2) (a := Sum.inl (r0, p.1 r0)) ?_ 0)
      · refine card_le_card fun z hz => ?_
        obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨hz1, ?_⟩
        rw [← ysum_sub_eq, hz2.2, sub_self]
      · rw [pairForm_coeff hr0]
        exact one_ne_zero

/-- Event 3: congruent pairs, first moment. -/
theorem bel_sum_cong {K D c q' : ℕ} (J : Lab K → Finset ℕ) (hD : ∀ l, D ≤ #(J l))
    (hc : ∀ q, ∀ t₀ : ℕ,
      #((J (Sum.inl q)).filter fun t : ℕ => (q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ c) :
    (∑ z ∈ Fintype.piFinset J, bcong q' fun q => z (Sum.inl q)) * D ≤
      (K ^ 15 * D + K ^ 30 * c) * #(Fintype.piFinset J) := by
  have key := bel_sum_count_mul_le (Fintype.piFinset J)
    (fun (z : Lab K → ℕ) (p : (Fin 15 → Fin K) × (Fin 15 → Fin K)) =>
      (q' : ℤ) ∣ (ysum (fun q => z (Sum.inl q)) p.1 : ℤ) -
        (ysum (fun q => z (Sum.inl q)) p.2 : ℤ)) D
    (fun p => ((if p.1 = p.2 then D else 0) + c) * #(Fintype.piFinset J)) ?_
  · have hd : ∑ p : (Fin 15 → Fin K) × (Fin 15 → Fin K), (if p.1 = p.2 then D else 0) =
        K ^ 15 * D := by
      rw [Fintype.sum_prod_type]
      have : ∀ a : Fin 15 → Fin K, ∑ b : Fin 15 → Fin K, (if a = b then D else 0) = D :=
        fun a => by simp
      simp only [this]
      rw [sum_const, card_univ, bel_card_choices, smul_eq_mul]
    rw [← sum_mul, sum_add_distrib, hd, sum_const, card_univ, bel_card_pairs, smul_eq_mul] at key
    exact key
  · intro p
    by_cases hp : p.1 = p.2
    · rw [if_pos hp]
      calc #{z ∈ Fintype.piFinset J | (q' : ℤ) ∣ (ysum (fun q => z (Sum.inl q)) p.1 : ℤ) -
            (ysum (fun q => z (Sum.inl q)) p.2 : ℤ)} * D
          ≤ #(Fintype.piFinset J) * D := Nat.mul_le_mul_right _ (card_filter_le _ _)
        _ = D * #(Fintype.piFinset J) := Nat.mul_comm _ _
        _ ≤ (D + c) * #(Fintype.piFinset J) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · rw [if_neg hp, zero_add]
      obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hp
      refine (Nat.mul_le_mul ?_ (hD (Sum.inl (r0, p.1 r0)))).trans
        (card_congr_mul_le J (pairForm p.1 p.2) (a := Sum.inl (r0, p.1 r0))
          (Or.inl (pairForm_coeff hr0)) q' c 0 (hc _))
      refine card_le_card fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨hz1, ?_⟩
      rw [sub_zero, ← ysum_sub_eq]
      exact hz2

lemma bel_nat1 {N e s im c co cand : ℕ} (h1 : e + s = N) (h2 : 4 * e < N) (h3 : s ≤ im + c)
    (h4 : c ≤ co) (h5 : 4 * co < N) (h6 : im ≤ cand) : N ≤ 2 * cand := by omega

lemma bel_nat2 {N e co : ℕ} (h : e * e ≤ co) (h2 : 16 * co < N * N) : 4 * e < N := by
  by_contra hcon
  have hcon' : N ≤ 4 * e := not_lt.mp hcon
  have h3 : N * N ≤ 4 * e * (4 * e) := Nat.mul_le_mul hcon' hcon'
  have h4 : 4 * e * (4 * e) = 16 * (e * e) := by ring
  have h5 : 16 * (e * e) ≤ 16 * co := Nat.mul_le_mul_left 16 h
  rw [h4] at h3
  exact absurd (h3.trans h5) (not_le.mpr h2)

/-- The candidates are many. -/
theorem bel_cand_card {K q' : ℕ} (y : Fin 15 × Fin K → ℕ) (Jb : Finset ℕ) (u : ℕ)
    (hle : ∀ ρ, ysum y ρ ≤ u)
    (hbad : ∀ ρ ρ', u - ysum y ρ ∉ Jb → u - ysum y ρ' ∉ Jb →
      (q' : ℤ) ∣ (ysum y ρ : ℤ) - (ysum y ρ' : ℤ))
    (hcoll : 4 * bcoll y < K ^ 15) (hcong : 16 * bcong q' y < K ^ 30) :
    K ^ 15 ≤ 2 * #(bcand Jb u y) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 15 → Fin K), ∀ ρ, ρ ∈ S ↔ u - ysum y ρ ∈ Jb :=
    ⟨univ.filter fun ρ => u - ysum y ρ ∈ Jb, fun ρ => by simp⟩
  have hN : #Sᶜ + #S = K ^ 15 := by
    rw [card_compl_add_card, bel_card_choices]
  have hE : #Sᶜ * #Sᶜ ≤ bcong q' y := by
    rw [← card_product, bcong]
    refine card_le_card fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_univ _, hbad _ _ ?_ ?_⟩
    · exact fun h => (mem_compl.mp h1) ((hS _).mpr h)
    · exact fun h => (mem_compl.mp h2) ((hS _).mpr h)
  have h4 : 4 * #Sᶜ < K ^ 15 := bel_nat2 hE (by rw [← pow_add]; exact hcong)
  have hS2 := bel_card_le_image_add S fun ρ => u - ysum y ρ
  have hc2 : #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ u - ysum y p.1 = u - ysum y p.2} ≤ bcoll y := by
    rw [bcoll]
    refine card_le_card fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_univ _, h1, ?_⟩
    have h3 := hle p.1
    have h5 := hle p.2
    omega
  have him : #(S.image fun ρ => u - ysum y ρ) ≤ #(bcand Jb u y) := by
    refine card_le_card fun w hw => ?_
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hw
    refine mem_filter.mpr ⟨(hS ρ).mp hρ, ρ, ?_⟩
    have h3 := hle ρ
    omega
  exact bel_nat1 hN h4 hS2 hc2 hcoll him

/-- Big labels miss a large candidate set rarely. -/
theorem bel_miss_card {K : ℕ} (Jb C : Finset ℕ) (hC : C ⊆ Jb) {M : ℕ} (hM : M ≤ 2 * #C) :
    #{x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ C} * (K * M) ≤
      2 * #Jb * #Jb ^ K := by
  rw [card_avoid Jb C hC]
  have h1 := pow_mul_le_pow_succ (#Jb - #C) #C K
  rw [Nat.sub_add_cancel (card_le_card hC)] at h1
  calc (#Jb - #C) ^ K * (K * M) ≤ (#Jb - #C) ^ K * (K * (2 * #C)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
    _ = 2 * ((#Jb - #C) ^ K * (K * #C)) := by ring
    _ ≤ 2 * ((#Jb - #C) ^ K * (#Jb + K * #C)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    _ ≤ 2 * #Jb ^ (K + 1) := Nat.mul_le_mul_left 2 h1
    _ = 2 * #Jb * #Jb ^ K := by ring

theorem bel_miss_total {K M : ℕ} (JY : Fin 15 × Fin K → Finset ℕ) (Jb : Finset ℕ)
    (Cand : (Fin 15 × Fin K → ℕ) → Finset ℕ) (hC : ∀ y, Cand y ⊆ Jb)
    (good : (Fin 15 × Fin K → ℕ) → Prop)
    (hgood : ∀ y ∈ Fintype.piFinset JY, good y → M ≤ 2 * #(Cand y))
    (Bad : Finset (Lab K → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb) ∧
      good (fun q => z (Sum.inl q)) ∧ ∀ a, z (Sum.inr a) ∉ Cand fun q => z (Sum.inl q)) :
    #Bad * (K * M) ≤ 2 * #Jb * #(Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb)) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin 15 × Fin K → ℕ),
      F = (Fintype.piFinset JY).filter good := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : (Fin 15 × Fin K → ℕ) → Finset (Fin K → ℕ),
      ∀ y, X y = {x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ Cand y} :=
    ⟨_, fun _ => rfl⟩
  have h1 : #Bad ≤ ∑ y ∈ F, #(X y) := by
    have h2 : #Bad ≤ #(F.biUnion fun y => ({y} : Finset _) ×ˢ X y) := by
      refine card_le_card_of_injOn
        (fun z => ((fun q => z (Sum.inl q)), (fun a => z (Sum.inr a)))) ?_ ?_
      · intro z hz
        obtain ⟨hΩ, hg, hm⟩ := hBad z (mem_coe.mp hz)
        have hΩ' := Fintype.mem_piFinset.mp hΩ
        refine mem_coe.mpr (mem_biUnion.mpr ⟨fun q => z (Sum.inl q), ?_, ?_⟩)
        · rw [hF]
          exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun q => hΩ' (Sum.inl q), hg⟩
        · refine mem_product.mpr ⟨mem_singleton.mpr rfl, ?_⟩
          rw [hX]
          exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => hΩ' (Sum.inr a), hm⟩
      · intro z _ z' _ h
        obtain ⟨e1, e2⟩ := Prod.mk.inj h
        funext l
        rcases l with q | a
        · exact congrFun e1 q
        · exact congrFun e2 a
    refine h2.trans (card_biUnion_le.trans (le_of_eq ?_))
    refine sum_congr rfl fun y _ => ?_
    rw [card_product, card_singleton, one_mul]
  have h2 : ∀ y ∈ F, #(X y) * (K * M) ≤ 2 * #Jb * #Jb ^ K := fun y hy => by
    rw [hF] at hy
    rw [hX]
    exact bel_miss_card Jb _ (hC y) (hgood y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
  have hΩ : #(Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb)) =
      #(Fintype.piFinset JY) * #Jb ^ K := by
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Fintype.prod_sum_type]
    simp
  have hFle : #F ≤ #(Fintype.piFinset JY) := by
    rw [hF]
    exact card_filter_le _ _
  calc #Bad * (K * M) ≤ (∑ y ∈ F, #(X y)) * (K * M) := Nat.mul_le_mul_right _ h1
    _ = ∑ y ∈ F, #(X y) * (K * M) := sum_mul _ _ _
    _ ≤ ∑ _y ∈ F, 2 * #Jb * #Jb ^ K := sum_le_sum h2
    _ = #F * (2 * #Jb * #Jb ^ K) := by rw [sum_const, smul_eq_mul]
    _ ≤ #(Fintype.piFinset JY) * (2 * #Jb * #Jb ^ K) := Nat.mul_le_mul_right _ hFle
    _ = 2 * #Jb * #(Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb)) := by
        rw [hΩ]; ring

/-! ## Spoiled representations -/

theorem bel_rs_card {K D : ℕ} (J : Lab K → Finset ℕ) (hD : ∀ l, D ≤ #(J l)) (G X : Finset ℕ)
    (u : ℕ) (E : (Fin 15 → Option (G ⊕ Lab K)) → Prop)
    (hE : ∀ c', E c' → (∀ i, ∃ l, c' i = some (Sum.inr l)) → u ∉ X)
    (Bad : Finset (Lab K → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧
      ∃ c : ((Fin 15 → Fin K) × Fin K) × Option (Fin 15) × (Fin 15 → Option (G ⊕ Lab K)) × X,
        E c.2.2.1 ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ)) :
    #Bad * (D * D) ≤
      (K ^ 16 * (16 * ((#G + 16 * K + 1) ^ 15 * #X))) * #(Fintype.piFinset J) := by
  have hcard : Fintype.card (((Fin 15 → Fin K) × Fin K) × Option (Fin 15) ×
      (Fin 15 → Option (G ⊕ Lab K)) × X) =
      K ^ 16 * (16 * ((#G + 16 * K + 1) ^ 15 * #X)) := by
    have h1 : Fintype.card (Option (G ⊕ Lab K)) = #G + 16 * K + 1 := by
      rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, bel_card_lab]
    have h2 : Fintype.card (Fin 15 → Option (G ⊕ Lab K)) = (#G + 16 * K + 1) ^ 15 := by
      rw [Fintype.card_fun, h1, Fintype.card_fin]
    have h3 : Fintype.card (Option (Fin 15)) = 16 := by
      rw [Fintype.card_option, Fintype.card_fin]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      bel_card_choices, h2, h3, Fintype.card_fin, Fintype.card_coe, pow_succ K 15]
  rw [← hcard]
  refine bel_union_bound (Fintype.piFinset J) Bad
    (fun (c : ((Fin 15 → Fin K) × Fin K) × Option (Fin 15) ×
      (Fin 15 → Option (G ⊕ Lab K)) × X) z => E c.2.2.1 ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ)) hBad _ _ ?_
  rintro ⟨⟨ρ, a⟩, o0, c', h⟩ S hS
  simp only at hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [h0]; simp
  -- the two forms
  obtain ⟨α, hα⟩ : ∃ α : Lab K → ℤ, ∀ l, α l = (#{o | rsLab ρ a o = l} : ℤ) := ⟨_, fun _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Lab K → ℕ, ∀ l, n l = #{i | c' i = some (Sum.inr l)} := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Lab K → ℤ, ∀ l, β l = (if rsLab ρ a o0 = l then 1 else 0) + (n l : ℤ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = ∑ i, atomVal (fun _ : Lab K => 0) (c' i) := ⟨_, rfl⟩
  have hαsum : ∀ z : Lab K → ℤ, ∑ o, z (rsLab ρ a o) = ∑ l, α l * z l := fun z => by
    rw [bel_sum_label (rsLab ρ a) z]
    exact sum_congr rfl fun l _ => by rw [hα]
  have hβsum : ∀ z : Lab K → ℤ,
      ∑ l, β l * z l = z (rsLab ρ a o0) + ∑ l, (n l : ℤ) * z l := fun z => by
    have : ∀ l, β l * z l = (if rsLab ρ a o0 = l then z l else 0) + (n l : ℤ) * z l := fun l => by
      rw [hβ, add_mul, ite_mul, one_mul, zero_mul]
    rw [sum_congr rfl fun l _ => this l, sum_add_distrib]
    simp
  have hform1 : ∀ z ∈ S, ∑ l, α l * (z l : ℤ) = (u : ℤ) := fun z hz => by
    rw [← hαsum fun l => (z l : ℤ), ← Nat.cast_sum, (hS z hz).2.2.1]
  have hform2 : ∀ z ∈ S, ∑ l, β l * (z l : ℤ) = ((h : ℕ) : ℤ) - (C : ℤ) := fun z hz => by
    have e := (hS z hz).2.2.2
    rw [bel_atomVal_sum, ← hC] at e
    have e' : ((z (rsLab ρ a o0) : ℕ) : ℤ) + ((C : ℤ) + ∑ l, (n l : ℤ) * (z l : ℤ)) =
        ((h : ℕ) : ℤ) := by
      rw [← e, Nat.cast_add, Nat.cast_add, Nat.cast_sum]
      congr 2
      exact sum_congr rfl fun l _ => by rw [hn, Nat.cast_mul]
    rw [hβsum fun l => (z l : ℤ)]
    linarith
  have hαℓ : α (rsLab ρ a o0) = 1 := by
    rw [hα]
    have : #{o | rsLab ρ a o = rsLab ρ a o0} = 1 := by
      rw [card_eq_one]
      refine ⟨o0, ?_⟩
      ext o
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => rsLab_injective ρ a h, fun h => by rw [h]⟩
    rw [this]
    norm_num
  by_cases hb : ∃ b, α (rsLab ρ a o0) * β b - α b * β (rsLab ρ a o0) ≠ 0
  · obtain ⟨b, hb⟩ := hb
    refine (Nat.mul_le_mul ?_ (Nat.mul_le_mul (hD (rsLab ρ a o0)) (hD b))).trans
      (card_two_linear_mul_le J α β hb (u : ℤ) (((h : ℕ) : ℤ) - (C : ℤ)))
    exact card_le_card fun z hz =>
      mem_filter.mpr ⟨(hS z hz).1, hform1 z hz, hform2 z hz⟩
  · exfalso
    have hb' : ∀ b, β b = α b * β (rsLab ρ a o0) := fun b => by
      by_contra hne
      refine hb ⟨b, ?_⟩
      rw [hαℓ, one_mul]
      exact sub_ne_zero.mpr hne
    have hβℓ : (1 : ℤ) ≤ β (rsLab ρ a o0) := by
      rw [hβ, if_pos rfl]
      have : (0 : ℤ) ≤ (n (rsLab ρ a o0) : ℤ) := Int.natCast_nonneg _
      linarith
    have hα1 : ∑ l, α l = 16 := by
      have := hαsum fun _ => 1
      simp only [mul_one] at this
      rw [← this, sum_const, card_univ, Fintype.card_option, Fintype.card_fin]
      norm_num
    have hβ1 : ∑ l, β l = 1 + ((∑ l, n l : ℕ) : ℤ) := by
      have := hβsum fun _ => 1
      simp only [mul_one] at this
      rw [this, Nat.cast_sum]
    have hβ2 : ∑ l, β l = 16 * β (rsLab ρ a o0) := by
      rw [sum_congr rfl fun l _ => hb' l, ← sum_mul, hα1]
    have hn1 : ∑ l, n l = ∑ i, ∑ l, if c' i = some (Sum.inr l) then 1 else 0 := by
      rw [← bel_cnt_sum c']
      exact sum_congr rfl fun l _ => hn l
    have hn2 : ∑ l, n l ≤ 15 := by
      rw [hn1]
      refine (sum_le_sum fun i _ => bel_ind_le (c' i)).trans ?_
      simp
    have hn3 : ∑ l, n l = 15 := by
      have h3 : ((∑ l, n l : ℕ) : ℤ) ≤ 15 := by exact_mod_cast hn2
      have h4 : (15 : ℤ) ≤ ((∑ l, n l : ℕ) : ℤ) := by linarith
      have h5 : 15 ≤ ∑ l, n l := by exact_mod_cast h4
      exact le_antisymm hn2 h5
    have hβ3 : β (rsLab ρ a o0) = 1 := by
      have : (16 : ℤ) * β (rsLab ρ a o0) = 16 := by
        rw [← hβ2, hβ1, hn3]
        norm_num
      linarith
    have hall : ∀ i, ∃ l, c' i = some (Sum.inr l) := by
      intro i
      refine bel_ind_eq (c' i) (le_antisymm (bel_ind_le _) ?_)
      by_contra hlt
      have hlt' : (∑ l, if c' i = some (Sum.inr l) then 1 else 0) < 1 := not_le.mp hlt
      have : ∑ i, ∑ l, (if c' i = some (Sum.inr l) then 1 else 0) < ∑ _i : Fin 15, 1 :=
        sum_lt_sum (fun i _ => bel_ind_le (c' i)) ⟨i, mem_univ i, hlt'⟩
      rw [← hn1, hn3] at this
      simp at this
    have hC0 : C = 0 := by
      rw [hC]
      refine sum_eq_zero fun i _ => ?_
      obtain ⟨l, hl⟩ := hall i
      rw [hl]
      rfl
    have hu : (u : ℤ) = ((h : ℕ) : ℤ) := by
      rw [← hform1 z₀ hz₀]
      have e := hform2 z₀ hz₀
      rw [hC0, Nat.cast_zero, sub_zero] at e
      rw [← e]
      exact sum_congr rfl fun l _ => by rw [hb' l, hβ3, mul_one]
    have hu' : u = (h : ℕ) := by exact_mod_cast hu
    exact hE c' (hS z₀ hz₀).2.1 hall (hu' ▸ h.2)

/-- Lift a multiset of at most fifteen values to atoms. -/
theorem bel_lift {K : ℕ} (G : Finset ℕ) (z : Lab K → ℕ) (t : Multiset ℕ)
    (ht : ∀ x ∈ t, x ∈ G ∨ ∃ l, z l = x) (hcard : t.card ≤ 15) :
    ∃ c' : Fin 15 → Option (G ⊕ Lab K), ∑ i, atomVal z (c' i) = t.sum ∧
      (t.card < 15 → ∃ i, c' i = none) := by
  classical
  have hat : ∀ x : ℕ, ∃ o : Option (G ⊕ Lab K),
      (x ∈ G ∨ ∃ l, z l = x) → atomVal z o = x := by
    intro x
    by_cases hx : x ∈ G
    · exact ⟨some (Sum.inl ⟨x, hx⟩), fun _ => rfl⟩
    · by_cases hl : ∃ l, z l = x
      · obtain ⟨l, hl⟩ := hl
        exact ⟨some (Sum.inr l), fun _ => hl⟩
      · exact ⟨none, fun h => absurd h (by tauto)⟩
  choose at_ hat using hat
  obtain ⟨c', hc'⟩ := bel_exists_fin 15 (t.map at_ + Multiset.replicate (15 - t.card) none)
    (by simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega)
  refine ⟨c', ?_, ?_⟩
  · have h1 : ∑ i, atomVal z (c' i) = (((univ : Finset (Fin 15)).val.map c').map (atomVal z)).sum := by
      rw [Multiset.map_map]
      rfl
    rw [h1, hc', Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.map_map]
    have h2 : (t.map (atomVal z ∘ at_)) = t := by
      conv_rhs => rw [← Multiset.map_id t]
      exact Multiset.map_congr rfl fun x hx => hat x (ht x hx)
    have h3 : atomVal z (none : Option (G ⊕ Lab K)) = 0 := rfl
    rw [h2, h3, Multiset.sum_replicate, smul_zero, add_zero]
  · intro hlt
    have h1 : (none : Option (G ⊕ Lab K)) ∈ (univ : Finset (Fin 15)).val.map c' := by
      rw [hc']
      refine Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨?_, rfl⟩))
      omega
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp h1
    exact ⟨i, hi⟩

/-! ## One phase, with numeric hypotheses -/

lemma bel_scale {x D N W m : ℕ} (hD : 0 < D) (h : x * D ≤ N * W) (h2 : m * N ≤ D) :
    m * x ≤ W := by
  refine Nat.le_of_mul_le_mul_right ?_ hD
  calc m * x * D = m * (x * D) := by ring
    _ ≤ m * (N * W) := Nat.mul_le_mul_left m h
    _ = m * N * W := by ring
    _ ≤ D * W := Nat.mul_le_mul_right W h2
    _ = W * D := Nat.mul_comm _ _

lemma bel_nat3 {a m h t W x : ℕ} (h1 : 16 * a * m ≤ W) (h2 : 32 * a * h ≤ W)
    (h3 : 32 * a * t ≤ W) (hx : x ≤ m + h + t) : 8 * a * x ≤ W := by
  have h4 : 8 * a * x ≤ 8 * a * (m + h + t) := Nat.mul_le_mul_left _ hx
  have e : 4 * (8 * a * (m + h + t)) = 2 * (16 * a * m) + 32 * a * h + 32 * a * t := by ring
  linarith

theorem bel_abstract {K D A c Q Q' : ℕ} (Js Jb U G H Tt Old : Finset ℕ) (hK : 0 < K)
    (hD0 : 0 < D) (hQ : 0 < Q) (hJs : D ≤ #Js) (hJb : D ≤ #Jb) (hOld : B5 (Old : Set ℕ))
    (hcls : ∀ t₀ : ℕ, #(Js.filter fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ c)
    (hcand1 : ∀ u ∈ U, ∀ y : Fin 15 × Fin K → ℕ, (∀ q, y q ∈ Js) → ∀ ρ, ysum y ρ ≤ u)
    (hcand2 : ∀ u ∈ U, ∀ y : Fin 15 × Fin K → ℕ, (∀ q, y q ∈ Js) → ∀ ρ ρ',
      u - ysum y ρ ∉ Jb → u - ysum y ρ' ∉ Jb → (Q' : ℤ) ∣ (ysum y ρ : ℤ) - (ysum y ρ' : ℤ))
    (hUH : ∀ u ∈ U, u ∉ H) (hG : ForbFree H Tt G)
    (n1 : 8 * (#Old + 16 * K + 1) ^ 10 ≤ D) (n2 : 32 * K ^ 15 ≤ D)
    (n3 : 128 * (K ^ 15 * D + K ^ 30 * c) ≤ K ^ 30 * D) (n4 : 32 * (A * #Jb) ≤ K ^ 16)
    (n5 : 32 * (A * (K ^ 16 * (16 * ((#G + 16 * K + 1) ^ 15 * #H)))) ≤ D * D)
    (n6 : 32 * (A * (K ^ 16 * (16 * ((#G + 16 * K + 1) ^ 15 * #Tt)))) ≤ D * D) :
    ∃ V Bad : Finset ℕ, (∀ z ∈ V, z ∈ Js ∪ Jb) ∧ #V ≤ 16 * K ∧
      B5 (oldU Q Old V : Set ℕ) ∧ ForbFree H Tt (G ∪ V) ∧ Bad ⊆ U ∧ A * #Bad ≤ #U ∧
      ∀ u ∈ U, u ∉ Bad → IsSum 16 (V : Set ℕ) u := by
  obtain ⟨J, hJ⟩ : ∃ J : Lab K → Finset ℕ, J = Sum.elim (fun _ => Js) (fun _ => Jb) := ⟨_, rfl⟩
  have hJl : ∀ q, J (Sum.inl q) = Js := fun q => by rw [hJ]; rfl
  have hJr : ∀ a, J (Sum.inr a) = Jb := fun a => by rw [hJ]; rfl
  have hDJ : ∀ l, D ≤ #(J l) := by
    rintro (q | a)
    · rw [hJl]; exact hJs
    · rw [hJr]; exact hJb
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset (Lab K → ℕ), Ω = Fintype.piFinset J := ⟨_, rfl⟩
  have hΩ0 : 0 < #Ω := by
    rw [hΩ, Fintype.card_piFinset]
    exact prod_pos fun l _ => lt_of_lt_of_le hD0 (hDJ l)
  -- the four bad events
  obtain ⟨P1, hP1⟩ : ∃ P1 : (Lab K → ℕ) → Prop, ∀ z, P1 z ↔
      ∃ p p' : Fin 5 → Option (Old ⊕ Lab K),
        (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
          ∑ i, atomVal (fun l => Q * z l) (p i) = ∑ i, atomVal (fun l => Q * z l) (p' i) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : ℕ → (Lab K → ℕ) → Prop, ∀ u z, Pm u z ↔
      (4 * bcoll (fun q => z (Sum.inl q)) < K ^ 15 ∧
        16 * bcong Q' (fun q => z (Sum.inl q)) < K ^ 30) ∧
        ∀ a, z (Sum.inr a) ∉ bcand Jb u fun q => z (Sum.inl q) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Ph, hPh⟩ : ∃ Ph : ℕ → (Lab K → ℕ) → Prop, ∀ u z, Ph u z ↔
      ∃ c : ((Fin 15 → Fin K) × Fin K) × Option (Fin 15) × (Fin 15 → Option (G ⊕ Lab K)) × H,
        True ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℕ → (Lab K → ℕ) → Prop, ∀ u z, Pt u z ↔
      ∃ c : ((Fin 15 → Fin K) × Fin K) × Option (Fin 15) × (Fin 15 → Option (G ⊕ Lab K)) × Tt,
        (∃ i, c.2.2.1 i = none) ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  classical
  obtain ⟨P4, hP4⟩ : ∃ P4 : (Lab K → ℕ) → Prop, ∀ z, P4 z ↔
      #U < A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z) := ⟨_, fun _ => Iff.rfl⟩
  -- event 1
  have b1 : 8 * #(Ω.filter P1) ≤ #Ω := by
    have h := bel_bad_B5 (Old := Old) J hDJ hQ (Ω.filter P1) (fun z hz => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hz
      exact ⟨hΩ ▸ h1, (hP1 z).mp h2⟩)
    rw [bel_card_lab, ← hΩ] at h
    exact bel_scale hD0 h n1
  -- event 2
  have b2 : 8 * #(Ω.filter fun z => K ^ 15 ≤ 4 * bcoll fun q => z (Sum.inl q)) ≤ #Ω := by
    have h1 := bel_markov Ω (fun z => 4 * bcoll fun q => z (Sum.inl q)) (K ^ 15)
    rw [← mul_sum] at h1
    have h2 := bel_sum_coll J hDJ
    rw [← hΩ] at h2
    refine bel_scale (D := K ^ 15 * D) (N := 4 * K ^ 30) (by positivity) ?_ ?_
    · calc _ = #(Ω.filter fun z => K ^ 15 ≤ 4 * bcoll fun q => z (Sum.inl q)) * K ^ 15 * D := by
            ring
        _ ≤ 4 * (∑ z ∈ Ω, bcoll fun q => z (Sum.inl q)) * D := Nat.mul_le_mul_right D h1
        _ = 4 * ((∑ z ∈ Ω, bcoll fun q => z (Sum.inl q)) * D) := by ring
        _ ≤ 4 * (K ^ 30 * #Ω) := Nat.mul_le_mul_left 4 h2
        _ = 4 * K ^ 30 * #Ω := by ring
    · calc 8 * (4 * K ^ 30) = K ^ 15 * (32 * K ^ 15) := by ring
        _ ≤ K ^ 15 * D := Nat.mul_le_mul_left _ n2
  -- event 3
  have b3 : 8 * #(Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ≤ #Ω := by
    have h1 := bel_markov Ω (fun z => 16 * bcong Q' fun q => z (Sum.inl q)) (K ^ 30)
    rw [← mul_sum] at h1
    have h2 := bel_sum_cong (q' := Q') (c := c) J hDJ (fun q t₀ => by rw [hJl]; exact hcls t₀)
    rw [← hΩ] at h2
    refine bel_scale (D := K ^ 30 * D) (N := 16 * (K ^ 15 * D + K ^ 30 * c)) (by positivity) ?_ ?_
    · calc _ = #(Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) * K ^ 30 * D := by
            ring
        _ ≤ 16 * (∑ z ∈ Ω, bcong Q' fun q => z (Sum.inl q)) * D := Nat.mul_le_mul_right D h1
        _ = 16 * ((∑ z ∈ Ω, bcong Q' fun q => z (Sum.inl q)) * D) := by ring
        _ ≤ 16 * ((K ^ 15 * D + K ^ 30 * c) * #Ω) := Nat.mul_le_mul_left 16 h2
        _ = 16 * (K ^ 15 * D + K ^ 30 * c) * #Ω := by ring
    · calc 8 * (16 * (K ^ 15 * D + K ^ 30 * c)) = 128 * (K ^ 15 * D + K ^ 30 * c) := by ring
        _ ≤ K ^ 30 * D := n3
  -- one target
  have bu : ∀ u ∈ U, 8 * A * #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z) ≤ #Ω := by
    intro u hu
    have hm : 16 * A * #(Ω.filter (Pm u)) ≤ #Ω := by
      have h := bel_miss_total (M := K ^ 15) (fun _ => Js) Jb (bcand Jb u)
        (fun y => filter_subset _ _)
        (fun y => 4 * bcoll y < K ^ 15 ∧ 16 * bcong Q' y < K ^ 30)
        (fun y hy hg => by
          have hy' := Fintype.mem_piFinset.mp hy
          exact bel_cand_card y Jb u (hcand1 u hu y hy') (hcand2 u hu y hy') hg.1 hg.2)
        (Ω.filter (Pm u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          refine ⟨?_, (hPm u z).mp h2⟩
          rw [hΩ, hJ] at h1
          exact h1)
      rw [← hJ, ← hΩ] at h
      refine bel_scale (D := K * K ^ 15) (N := 2 * #Jb) (by positivity) h ?_
      calc 16 * A * (2 * #Jb) = 32 * (A * #Jb) := by ring
        _ ≤ K ^ 16 := n4
        _ = K * K ^ 15 := by ring
    have hh : 32 * A * #(Ω.filter (Ph u)) ≤ #Ω := by
      have h := bel_rs_card J hDJ G H u (fun _ => True) (fun _ _ _ => hUH u hu)
        (Ω.filter (Ph u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          exact ⟨hΩ ▸ h1, (hPh u z).mp h2⟩)
      rw [← hΩ] at h
      refine bel_scale (by positivity) h ?_
      rw [Nat.mul_assoc]
      exact n5
    have ht : 32 * A * #(Ω.filter (Pt u)) ≤ #Ω := by
      have h := bel_rs_card J hDJ G Tt u (fun c' => ∃ i, c' i = none)
        (fun c' hc' hall => by
          obtain ⟨i, hi⟩ := hc'
          obtain ⟨l, hl⟩ := hall i
          rw [hi] at hl
          exact absurd hl (by simp))
        (Ω.filter (Pt u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          exact ⟨hΩ ▸ h1, (hPt u z).mp h2⟩)
      rw [← hΩ] at h
      refine bel_scale (by positivity) h ?_
      rw [Nat.mul_assoc]
      exact n6
    refine bel_nat3 hm hh ht ?_
    have hsub : Ω.filter (fun z => Pm u z ∨ Ph u z ∨ Pt u z) ⊆
        Ω.filter (Pm u) ∪ (Ω.filter (Ph u) ∪ Ω.filter (Pt u)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_filter.mp hz
      rcases h2 with h2 | h2 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h1, h2⟩))
    have c0 := card_le_card hsub
    have c1 := card_union_le (Ω.filter (Pm u)) (Ω.filter (Ph u) ∪ Ω.filter (Pt u))
    have c2 := card_union_le (Ω.filter (Ph u)) (Ω.filter (Pt u))
    omega
  -- event 4
  have b4 : 8 * #(Ω.filter P4) ≤ #Ω := by
    rcases U.eq_empty_or_nonempty with h0 | hne
    · have : Ω.filter P4 = ∅ := by
        rw [filter_eq_empty_iff]
        intro z _ hz
        rw [hP4, h0] at hz
        simp at hz
      rw [this]
      simp
    · have hU0 : 0 < #U := card_pos.mpr hne
      have h1 := bel_markov Ω (fun z => A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z)) #U
      have h2 : #(Ω.filter P4) ≤
          #(Ω.filter fun z => #U ≤ A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z)) := by
        refine card_le_card fun z hz => ?_
        obtain ⟨h3, h4⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨h3, ((hP4 z).mp h4).le⟩
      have hs : ∑ z ∈ Ω, #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z) =
          ∑ u ∈ U, #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z) := by
        simp only [card_filter]
        exact sum_comm
      refine Nat.le_of_mul_le_mul_right ?_ hU0
      calc 8 * #(Ω.filter P4) * #U = 8 * (#(Ω.filter P4) * #U) := by ring
        _ ≤ 8 * ∑ z ∈ Ω, A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z) :=
            Nat.mul_le_mul_left 8 ((Nat.mul_le_mul_right _ h2).trans h1)
        _ = ∑ u ∈ U, 8 * A * #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z) := by
            rw [← mul_sum, hs, ← mul_sum]
            ring
        _ ≤ ∑ _u ∈ U, #Ω := sum_le_sum bu
        _ = #Ω * #U := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  -- a good labelling
  obtain ⟨z, hzΩ, hz1, hz2, hz3, hz4⟩ : ∃ z, z ∈ Ω ∧ ¬ P1 z ∧
      ¬ K ^ 15 ≤ 4 * bcoll (fun q => z (Sum.inl q)) ∧
      ¬ K ^ 30 ≤ 16 * bcong Q' (fun q => z (Sum.inl q)) ∧ ¬ P4 z := by
    by_contra hcon
    have hsub : Ω ⊆ Ω.filter P1 ∪
        ((Ω.filter fun z => K ^ 15 ≤ 4 * bcoll fun q => z (Sum.inl q)) ∪
          ((Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ∪ Ω.filter P4)) := by
      intro z hz
      by_contra hz'
      rw [mem_union, mem_union, mem_union, not_or, not_or, not_or] at hz'
      obtain ⟨q1, q2, q3, q4⟩ := hz'
      exact hcon ⟨z, hz, fun h => q1 (mem_filter.mpr ⟨hz, h⟩),
        fun h => q2 (mem_filter.mpr ⟨hz, h⟩), fun h => q3 (mem_filter.mpr ⟨hz, h⟩),
        fun h => q4 (mem_filter.mpr ⟨hz, h⟩)⟩
    have c0 := card_le_card hsub
    have c1 := card_union_le (Ω.filter P1)
      ((Ω.filter fun z => K ^ 15 ≤ 4 * bcoll fun q => z (Sum.inl q)) ∪
          ((Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ∪ Ω.filter P4))
    have c2 := card_union_le (Ω.filter fun z => K ^ 15 ≤ 4 * bcoll fun q => z (Sum.inl q))
          ((Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ∪ Ω.filter P4)
    have c3 := card_union_le (Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q))
      (Ω.filter P4)
    omega
  have hzJ : ∀ l, z l ∈ J l := fun l => by
    rw [hΩ] at hzΩ
    exact Fintype.mem_piFinset.mp hzΩ l
  -- the new units
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = (univ.image z).filter fun v =>
      ¬ (v ∉ G ∧ ∃ s : Multiset ℕ, v ∈ s ∧ (∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x) ∧
        ((s.card < 16 ∧ s.sum ∈ Tt) ∨ (s.card = 16 ∧ s.sum ∈ H))) := ⟨_, rfl⟩
  have hVmem : ∀ v, v ∈ V ↔ (∃ l, z l = v) ∧
      ¬ (v ∉ G ∧ ∃ s : Multiset ℕ, v ∈ s ∧ (∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x) ∧
        ((s.card < 16 ∧ s.sum ∈ Tt) ∨ (s.card = 16 ∧ s.sum ∈ H))) := fun v => by
    rw [hV, mem_filter, mem_image]
    simp only [mem_univ, true_and]
  refine ⟨V, U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z, ?_, ?_, ?_, ?_, filter_subset _ _, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨l, hl⟩, -⟩ := (hVmem v).mp hv
    rcases l with q | a
    · have h := hzJ (Sum.inl q)
      rw [hJl, hl] at h
      exact mem_union_left _ h
    · have h := hzJ (Sum.inr a)
      rw [hJr, hl] at h
      exact mem_union_right _ h
  · rw [hV]
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ, bel_card_lab]
  · have h5 : B5 ((Old : Set ℕ) ∪ Set.range fun l => Q * z l) :=
      B5_of_codes Old hOld _ fun p p' hl heq => hz1 ((hP1 z).mpr ⟨p, p', hl, heq⟩)
    refine h5.mono fun x hx => ?_
    have hx' : x ∈ Old ∪ V.image (Q * ·) := mem_coe.mp hx
    rcases mem_union.mp hx' with h | h
    · exact Or.inl (mem_coe.mpr h)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      obtain ⟨⟨l, hl⟩, -⟩ := (hVmem v).mp hv
      refine Or.inr ⟨l, ?_⟩
      simp only [hl]
  · intro s hs0 hsG
    by_cases hall : ∀ x ∈ s, x ∈ G
    · exact hG s hs0 hall
    · obtain ⟨v, hvs, hvG⟩ : ∃ v, v ∈ s ∧ v ∉ G := by
        by_contra hc
        exact hall fun x hx => by
          by_contra hx'
          exact hc ⟨x, hx, hx'⟩
      have hvV : v ∈ V := (mem_union.mp (hsG v hvs)).resolve_left hvG
      have hns := ((hVmem v).mp hvV).2
      have hsv : ∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x := fun x hx =>
        (mem_union.mp (hsG x hx)).imp id fun h => ((hVmem x).mp h).1
      exact ⟨fun hc hmem => hns ⟨hvG, s, hvs, hsv, Or.inl ⟨hc, hmem⟩⟩,
        fun hc hmem => hns ⟨hvG, s, hvs, hsv, Or.inr ⟨hc, hmem⟩⟩⟩
  · exact not_lt.mp fun h => hz4 ((hP4 z).mpr h)
  · intro u hu huB
    have hnb : ¬ (Pm u z ∨ Ph u z ∨ Pt u z) := fun h => huB (mem_filter.mpr ⟨hu, h⟩)
    rw [not_or, not_or] at hnb
    obtain ⟨hnm, hnh, hnt⟩ := hnb
    have hcand : ∃ a, z (Sum.inr a) ∈ bcand Jb u fun q => z (Sum.inl q) := by
      by_contra hc
      exact hnm ((hPm u z).mpr ⟨⟨not_le.mp hz2, not_le.mp hz3⟩, fun a ha => hc ⟨a, ha⟩⟩)
    obtain ⟨a, ha⟩ := hcand
    rw [bcand] at ha
    obtain ⟨ρ, hρ⟩ := (mem_filter.mp ha).2
    have hsum : ∑ o, z (rsLab ρ a o) = u := by
      rw [Fintype.sum_option]
      exact hρ
    have hgood : ∀ o, z (rsLab ρ a o) ∈ V := by
      intro o
      rw [hVmem]
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro ⟨-, s, hvs, hsv, hviol⟩
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hvs
      have ht : ∀ x ∈ t, x ∈ G ∨ ∃ l, z l = x := fun x hx => hsv x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.card_cons, Multiset.sum_cons] at hviol
      rcases hviol with ⟨hc, hm⟩ | ⟨hc, hm⟩
      · obtain ⟨c', e1, e2⟩ := bel_lift G z t ht (by omega)
        refine hnt ((hPt u z).mpr ⟨((ρ, a), o, c', ⟨_, hm⟩), e2 (by omega), hsum, ?_⟩)
        show z (rsLab ρ a o) + ∑ i, atomVal z (c' i) = z (rsLab ρ a o) + t.sum
        rw [e1]
      · obtain ⟨c', e1, -⟩ := bel_lift G z t ht (by omega)
        refine hnh ((hPh u z).mpr ⟨((ρ, a), o, c', ⟨_, hm⟩), trivial, hsum, ?_⟩)
        show z (rsLab ρ a o) + ∑ i, atomVal z (c' i) = z (rsLab ρ a o) + t.sum
        rw [e1]
    refine ⟨fun i => z (rsLab ρ a (finSuccEquiv 15 i)), fun i => mem_coe.mpr (hgood _), ?_⟩
    rw [← hsum]
    exact Equiv.sum_comp (finSuccEquiv 15) fun o => z (rsLab ρ a o)

/-! ## Residue classes in an interval -/

lemma bel_dvd {Q Q' x y : ℕ} (hcop : Nat.Coprime Q Q') (h : Q * x ≡ Q * y [MOD Q']) :
    (Q' : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
  have h1 : x ≡ y [MOD Q'] := Nat.ModEq.cancel_left_of_coprime hcop.symm h
  exact Nat.modEq_iff_dvd.mp h1.symm

lemma bel_class_card (a b q' : ℕ) (hq : 0 < q') (t₀ : ℕ) :
    #((Ioc a b).filter fun t : ℕ => (q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ (b - a) / q' + 1 := by
  refine (card_le_card_of_injOn (t := range ((b - a) / q' + 1))
    (fun t => (t - (a + 1)) / q') ?_ ?_).trans_eq (card_range _)
  · intro t ht
    obtain ⟨h1, -⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨h2, h3⟩ := mem_Ioc.mp h1
    refine mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ?_)))
    omega
  · intro t ht t' ht' heq
    obtain ⟨h1, h4⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨h1', h4'⟩ := mem_filter.mp (mem_coe.mp ht')
    obtain ⟨h2, h3⟩ := mem_Ioc.mp h1
    obtain ⟨h2', h3'⟩ := mem_Ioc.mp h1'
    have heq' : (t - (a + 1)) / q' = (t' - (a + 1)) / q' := heq
    have e1 := Nat.div_add_mod (t - (a + 1)) q'
    have e2 := Nat.div_add_mod (t' - (a + 1)) q'
    have m1 := Nat.mod_lt (t - (a + 1)) hq
    have m2 := Nat.mod_lt (t' - (a + 1)) hq
    rw [heq'] at e1
    generalize q' * ((t' - (a + 1)) / q') = w at e1 e2
    generalize (t - (a + 1)) % q' = r1 at e1 m1
    generalize (t' - (a + 1)) % q' = r2 at e2 m2
    obtain ⟨k, hk⟩ : (q' : ℤ) ∣ (t : ℤ) - (t' : ℤ) := by
      have h := dvd_sub h4 h4'
      have e : ((t : ℤ) - (t₀ : ℤ)) - ((t' : ℤ) - (t₀ : ℤ)) = (t : ℤ) - (t' : ℤ) := by ring
      rwa [e] at h
    have hlt1 : (t : ℤ) - (t' : ℤ) < (q' : ℤ) := by omega
    have hlt2 : -(q' : ℤ) < (t : ℤ) - (t' : ℤ) := by omega
    have hq0 : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with h | h | h
      · exfalso
        have : (q' : ℤ) * k ≤ (q' : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) hq0.le
        linarith
      · exact h
      · exfalso
        have : (q' : ℤ) * 1 ≤ (q' : ℤ) * k := mul_le_mul_of_nonneg_left (by omega) hq0.le
        linarith
    rw [hk0, mul_zero] at hk
    have : (t : ℤ) = (t' : ℤ) := by linarith
    exact_mod_cast this

lemma bel_al_card {Q Q' b' a b : ℕ} (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q')
    (hab : 4 ≤ b - a) (S : Finset ℕ) (hS : ∀ z, z ∈ S ↔ (a < z ∧ z ≤ b) ∧ Al Q Q' b' z) :
    b - a ≤ 2 * #S := by
  have hcompl : #(Ioc a b \ S) ≤ (b - a) / Q' + 1 := by
    rcases (Ioc a b \ S).eq_empty_or_nonempty with h0 | ⟨z0, hz0⟩
    · rw [h0]; simp
    · refine (card_le_card fun z hz => ?_).trans (bel_class_card a b Q' (by omega) z0)
      have key : ∀ x ∈ Ioc a b \ S, Q * x ≡ b' [MOD Q'] := fun x hx => by
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
        by_contra hne
        exact h2 ((hS x).mpr ⟨mem_Ioc.mp h1, hne⟩)
      exact mem_filter.mpr ⟨(mem_sdiff.mp hz).1, bel_dvd hcop ((key z hz).trans (key z0 hz0).symm)⟩
  have hsub : S ⊆ Ioc a b := fun z hz => mem_Ioc.mpr ((hS z).mp hz).1
  have hc : #(Ioc a b \ S) + #S = b - a := by
    rw [card_sdiff_add_card_eq_card hsub, Nat.card_Ioc]
  have hdiv : (b - a) / Q' ≤ (b - a) / 1024 := Nat.div_le_div_left hQ' (by norm_num)
  omega

/-! ## Numbers -/

lemma bel_pow_le {A c m n : ℕ} (hA : 1 ≤ A) (hc : c ≤ A) (h : m < n) : c * A ^ m ≤ A ^ n :=
  calc c * A ^ m ≤ A * A ^ m := Nat.mul_le_mul_right _ hc
    _ = A ^ (m + 1) := by ring
    _ ≤ A ^ n := Nat.pow_le_pow_right hA h

lemma bel_n1 {A E o : ℕ} (hA : 2 ^ 256 ≤ A) (hE : A ^ 94 = 128 * E) (ho : o ≤ A ^ 8) :
    8 * (o + 16 * A ^ 6 + 1) ^ 10 ≤ E := by
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA
  have h1 : 16 * A ^ 6 ≤ A ^ 8 := bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num)
  have h2 : 1 ≤ A ^ 8 := Nat.one_le_pow _ _ hA1
  have h3 : o + 16 * A ^ 6 + 1 ≤ 3 * A ^ 8 := by omega
  have h4 : 128 * (8 * (o + 16 * A ^ 6 + 1) ^ 10) ≤ 128 * E := by
    calc 128 * (8 * (o + 16 * A ^ 6 + 1) ^ 10) ≤ 128 * (8 * (3 * A ^ 8) ^ 10) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 10))
      _ = 128 * 8 * 3 ^ 10 * A ^ 80 := by ring
      _ ≤ A ^ 94 := bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num)
      _ = 128 * E := hE
  omega

lemma bel_n2 {A E : ℕ} (hA : 2 ^ 256 ≤ A) (hE : A ^ 94 = 128 * E) :
    32 * (A ^ 6) ^ 15 ≤ E := by
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA
  have h4 : 128 * (32 * (A ^ 6) ^ 15) ≤ 128 * E := by
    calc 128 * (32 * (A ^ 6) ^ 15) = 4096 * A ^ 90 := by ring
      _ ≤ A ^ 94 := bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num)
      _ = 128 * E := hE
  omega

lemma bel_n3 {K E c : ℕ} (h1 : 512 * K ^ 15 ≤ K ^ 30) (h2 : 512 * c ≤ 2 * E) :
    128 * (K ^ 15 * E + K ^ 30 * c) ≤ K ^ 30 * E := by
  have h3 : 512 * K ^ 15 * E ≤ K ^ 30 * E := Nat.mul_le_mul_right E h1
  have h4 : K ^ 30 * (512 * c) ≤ K ^ 30 * (2 * E) := Nat.mul_le_mul_left _ h2
  have e : 4 * (128 * (K ^ 15 * E + K ^ 30 * c)) = 512 * K ^ 15 * E + K ^ 30 * (512 * c) := by ring
  have e2 : K ^ 30 * (2 * E) = 2 * (K ^ 30 * E) := by ring
  have h5 : 4 * (128 * (K ^ 15 * E + K ^ 30 * c)) ≤ 3 * (K ^ 30 * E) := by
    rw [e]
    linarith
  have h6 : 3 * (K ^ 30 * E) ≤ 4 * (K ^ 30 * E) := Nat.mul_le_mul_right _ (by norm_num)
  exact Nat.le_of_mul_le_mul_left (h5.trans h6) (by norm_num)

lemma bel_n4 {A j : ℕ} (hA : 2 ^ 256 ≤ A) (hj : j ≤ 2 ^ 94 * A ^ 94) :
    32 * (A * j) ≤ (A ^ 6) ^ 16 := by
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA
  calc 32 * (A * j) ≤ 32 * (A * (2 ^ 94 * A ^ 94)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj)
    _ = 2 ^ 99 * A ^ 95 := by ring
    _ ≤ A ^ 96 := bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num)
    _ = (A ^ 6) ^ 16 := by ring

lemma bel_n5 {A E g h S0 : ℕ} (hA : 2 ^ 256 * (S0 + 1) ≤ A) (hE : A ^ 94 = 128 * E)
    (hg : g ≤ 3040 * A ^ 6) (hh : h ≤ S0) :
    32 * (A * ((A ^ 6) ^ 16 * (16 * ((g + 16 * A ^ 6 + 1) ^ 15 * h)))) ≤ E * E := by
  have hA1 : 1 ≤ A := le_trans (Nat.le_trans (by norm_num : 1 ≤ 2 ^ 256)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) hA
  have h2 : 1 ≤ A ^ 6 := Nat.one_le_pow _ _ hA1
  have h3 : g + 16 * A ^ 6 + 1 ≤ 4096 * A ^ 6 := by omega
  have h4 : 2 ^ 203 * S0 ≤ A := by
    refine le_trans ?_ hA
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (Nat.le_succ _)
  have h5 : 16384 * (32 * (A * ((A ^ 6) ^ 16 * (16 * ((g + 16 * A ^ 6 + 1) ^ 15 * h))))) ≤
      16384 * (E * E) := by
    calc 16384 * (32 * (A * ((A ^ 6) ^ 16 * (16 * ((g + 16 * A ^ 6 + 1) ^ 15 * h)))))
        ≤ 16384 * (32 * (A * ((A ^ 6) ^ 16 * (16 * ((4096 * A ^ 6) ^ 15 * S0))))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.mul_le_mul (Nat.pow_le_pow_left h3 15) hh)))))
      _ = 2 ^ 203 * S0 * A ^ 187 := by ring
      _ ≤ A ^ 188 := bel_pow_le hA1 h4 (by norm_num)
      _ = A ^ 94 * A ^ 94 := by ring
      _ = 16384 * (E * E) := by rw [hE]; ring
  exact Nat.le_of_mul_le_mul_left h5 (by norm_num)

/-! ## The node -/

theorem BEL : BELStmt := by
  intro Q Q' b' i S0 H Ta Old G U hQ hcop hQ' hC hH hTa hGO hOld hOldc hGc hFF hU
  classical
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ, A = 2 ^ i := ⟨_, rfl⟩
  have hT : 4 ^ i = A ^ 2 := by
    rw [hAdef, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hKA : 64 ^ i = A ^ 6 := by
    rw [hAdef, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hloA : lo i = A ^ 94 := by
    rw [lo, hAdef, ← pow_mul, show 47 * i = i * 47 from Nat.mul_comm _ _,
      show i * 94 = 2 * (i * 47) by ring, pow_mul 2 2]
    norm_num
  have hhiA : hi i = 2 ^ 94 * A ^ 94 := by
    rw [hi, hloA]
    norm_num
  have hAS : 2 ^ 256 * (S0 + 1) ≤ A := by
    rw [hAdef]
    exact hC
  have hA : 2 ^ 256 ≤ A := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hAS
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA
  have hi7 : 7 ≤ i := by
    by_contra h
    have h6 : i ≤ 6 := by omega
    have h7 : A ≤ 2 ^ 6 := by
      rw [hAdef]
      exact Nat.pow_le_pow_right (by norm_num) h6
    have h8 : (2 : ℕ) ^ 6 < 2 ^ 256 := by norm_num
    exact absurd (hA.trans h7) (not_le.mpr h8)
  obtain ⟨E, hE⟩ : ∃ E, A ^ 94 = 128 * E := by
    have h1 : (2 : ℕ) ^ 7 ∣ A := by
      rw [hAdef]
      exact pow_dvd_pow 2 hi7
    have h2 : (128 : ℕ) ∣ A ^ 94 := by
      have h3 := dvd_pow h1 (n := 94) (by norm_num)
      norm_num at h3
      exact h3
    exact h2
  have hEbig : 512 ≤ E := by
    have h1 : 65536 * A ^ 0 ≤ A ^ 94 := bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num)
    rw [hE, pow_zero] at h1
    omega
  obtain ⟨Js, hJsdef⟩ : ∃ Js : Finset ℕ, ∀ z, z ∈ Js ↔
      (2 * E < z ∧ z ≤ 4 * E) ∧ Al Q Q' b' z :=
    ⟨(Ioc (2 * E) (4 * E)).filter (Al Q Q' b'), fun z => by rw [mem_filter, mem_Ioc]⟩
  obtain ⟨Jb, hJbdef⟩ : ∃ Jb : Finset ℕ, ∀ z, z ∈ Jb ↔
      (64 * E < z ∧ z ≤ hi i) ∧ Al Q Q' b' z :=
    ⟨(Ioc (64 * E) (hi i)).filter (Al Q Q' b'), fun z => by rw [mem_filter, mem_Ioc]⟩
  have hhiE : 128 * E ≤ hi i := by
    rw [hhiA, hE]
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  have hJs : E ≤ #Js := by
    have := bel_al_card hcop hQ' (by omega) Js hJsdef
    omega
  have hJb : E ≤ #Jb := by
    have := bel_al_card hcop hQ' (by omega) Jb hJbdef
    omega
  have hJbcard : #Jb ≤ 2 ^ 94 * A ^ 94 := by
    have h1 : Jb ⊆ Ioc (64 * E) (hi i) := fun z hz => mem_Ioc.mpr ((hJbdef z).mp hz).1
    have h2 := card_le_card h1
    rw [Nat.card_Ioc] at h2
    rw [← hhiA]
    omega
  have hJsle : ∀ z ∈ Js, z ≤ 4 * E := fun z hz => ((hJsdef z).mp hz).1.2
  have hys : ∀ (y : Fin 15 × Fin (64 ^ i) → ℕ), (∀ q, y q ∈ Js) → ∀ ρ, ysum y ρ ≤ 60 * E := by
    intro y hy ρ
    have h1 : ysum y ρ ≤ ∑ _r : Fin 15, 4 * E :=
      sum_le_sum fun r _ => hJsle _ (hy (r, ρ r))
    refine h1.trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hUE : ∀ u ∈ U, 128 * E ≤ u ∧ u ≤ hi i := fun u hu => by
    have h1 := (hU u hu).1
    rw [hloA, hE] at h1
    exact ⟨h1, (hU u hu).2.1⟩
  have hmain := bel_abstract (K := 64 ^ i) (D := E) (A := A)
    (c := (4 * E - 2 * E) / Q' + 1) (Q := Q) (Q' := Q') Js Jb U G H Ta Old (by positivity)
    (by omega) hQ hJs hJb hOld
    (fun t₀ => by
      refine (card_le_card fun t ht => ?_).trans
        (bel_class_card (2 * E) (4 * E) Q' (by omega) t₀)
      obtain ⟨h1, h2⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_Ioc.mpr ((hJsdef t).mp h1).1, h2⟩)
    (fun u hu y hy ρ => by
      have h1 := hys y hy ρ
      have h2 := (hUE u hu).1
      omega)
    (fun u hu y hy ρ ρ' h1 h2 => by
      have k1 := hys y hy ρ
      have k2 := hys y hy ρ'
      obtain ⟨k3, k4⟩ := hUE u hu
      have key : ∀ s, s ≤ 60 * E → u - s ∉ Jb → Q * (u - s) ≡ b' [MOD Q'] := fun s hs hn => by
        by_contra hne
        exact hn ((hJbdef _).mpr ⟨⟨by omega, by omega⟩, hne⟩)
      have h3 := bel_dvd hcop ((key _ k2 h2).trans (key _ k1 h1).symm)
      have e : ((u - ysum y ρ' : ℕ) : ℤ) - ((u - ysum y ρ : ℕ) : ℤ) =
          (ysum y ρ : ℤ) - (ysum y ρ' : ℤ) := by omega
      rwa [e] at h3)
    (fun u hu => (hU u hu).2.2) hFF
    (by
      rw [hKA]
      exact bel_n1 hA hE (hOldc.trans_eq (by rw [hT]; ring)))
    (by
      rw [hKA]
      exact bel_n2 hA hE)
    (bel_n3
      (by
        rw [hKA, ← pow_mul, ← pow_mul]
        exact bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num))
      (by
        have hdiv : (4 * E - 2 * E) / Q' ≤ (4 * E - 2 * E) / 1024 :=
          Nat.div_le_div_left hQ' (by norm_num)
        omega))
    (by
      rw [hKA]
      exact bel_n4 hA hJbcard)
    (by
      rw [hKA]
      exact bel_n5 hAS hE (hKA ▸ hGc) hH)
    (by
      rw [hKA]
      exact bel_n5 hAS hE (hKA ▸ hGc) hTa)
  obtain ⟨V, Bad, hV1, hV2, hV3, hV4, hB1, hB2, hB3⟩ := hmain
  refine ⟨V, Bad, fun z hz => ?_, hV2, hV3, hV4, hB1, ?_, hB3⟩
  · rcases mem_union.mp (hV1 z hz) with h | h
    · obtain ⟨⟨h1, h2⟩, h3⟩ := (hJsdef z).mp h
      refine ⟨?_, ?_, h3⟩
      · rw [hloA, hE]; omega
      · omega
    · obtain ⟨⟨h1, h2⟩, h3⟩ := (hJbdef z).mp h
      refine ⟨?_, h2, h3⟩
      rw [hloA, hE]; omega
  · rw [← hAdef]
    exact hB2

end Erdos881No

end
