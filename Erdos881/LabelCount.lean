module

public import Mathlib

/-!
# Counting lemmas L1-L5
Labels `z : ι → ℕ` with `z i ∈ J i`; `Fintype.piFinset J` is the set of all labelings.
-/

public section

namespace Erdos881No

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ι → Finset ℕ)

/-- L1: a linear form with a nonzero coefficient at `a` takes a given value rarely. -/
theorem card_linear_mul_le (α : ι → ℤ) {a : ι} (ha : α a ≠ 0) (τ : ℤ) :
    #{z ∈ Fintype.piFinset J | ∑ i, α i * (z i : ℤ) = τ} * #(J a) ≤ #(Fintype.piFinset J) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => Function.update p.1 a p.2) ?_ ?_
  · rintro ⟨z, t⟩ h
    have h' := mem_product.mp (mem_coe.mp h)
    have hz := Fintype.mem_piFinset.mp (mem_filter.mp h'.1).1
    refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => ?_)
    by_cases hi : i = a
    · subst hi
      simpa using h'.2
    · simpa [hi] using hz i
  · rintro ⟨z, t⟩ h ⟨z', t'⟩ h' heq
    have hz := (mem_filter.mp (mem_product.mp (mem_coe.mp h)).1).2
    have hz' := (mem_filter.mp (mem_product.mp (mem_coe.mp h')).1).2
    have hoff : ∀ i, i ≠ a → z i = z' i := fun i hi => by simpa [hi] using congrFun heq i
    have ht : t = t' := by simpa using congrFun heq a
    have hrest : ∑ i ∈ univ.erase a, α i * (z i : ℤ) = ∑ i ∈ univ.erase a, α i * (z' i : ℤ) :=
      sum_congr rfl fun i hi => by rw [hoff i (ne_of_mem_erase hi)]
    rw [← add_sum_erase univ _ (mem_univ a)] at hz hz'
    have hmul : α a * (z a : ℤ) = α a * (z' a : ℤ) := by linarith
    have hza : z a = z' a := by exact_mod_cast mul_left_cancel₀ ha hmul
    have hzz : z = z' := funext fun i => by
      by_cases hi : i = a
      · rw [hi]; exact hza
      · exact hoff i hi
    rw [hzz, ht]

/-- L2: two independent linear forms. -/
theorem card_two_linear_mul_le (α β : ι → ℤ) {a b : ι} (hdet : α a * β b - α b * β a ≠ 0)
    (σ τ : ℤ) :
    #{z ∈ Fintype.piFinset J | ∑ i, α i * (z i : ℤ) = σ ∧ ∑ i, β i * (z i : ℤ) = τ} *
      (#(J a) * #(J b)) ≤ #(Fintype.piFinset J) := by
  have hab : a ≠ b := by
    rintro rfl
    exact hdet (by ring)
  rw [← card_product, ← card_product]
  refine card_le_card_of_injOn
    (fun p => Function.update (Function.update p.1 a p.2.1) b p.2.2) ?_ ?_
  · rintro ⟨z, t, u⟩ h
    have h' := mem_product.mp (mem_coe.mp h)
    have hz := Fintype.mem_piFinset.mp (mem_filter.mp h'.1).1
    have htu := mem_product.mp h'.2
    refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => ?_)
    by_cases hib : i = b
    · subst hib
      simpa using htu.2
    · by_cases hia : i = a
      · subst hia
        simpa [hib] using htu.1
      · simpa [hia, hib] using hz i
  · rintro ⟨z, t, u⟩ h ⟨z', t', u'⟩ h' heq
    obtain ⟨hz1, hz2⟩ := (mem_filter.mp (mem_product.mp (mem_coe.mp h)).1).2
    obtain ⟨hz1', hz2'⟩ := (mem_filter.mp (mem_product.mp (mem_coe.mp h')).1).2
    have hoff : ∀ i, i ≠ a → i ≠ b → z i = z' i := fun i hia hib => by
      simpa [hia, hib] using congrFun heq i
    have hu : u = u' := by simpa using congrFun heq b
    have ht : t = t' := by simpa [hab] using congrFun heq a
    have hbm : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
    have hrest : ∀ γ : ι → ℤ, ∑ i ∈ (univ.erase a).erase b, γ i * (z i : ℤ) =
        ∑ i ∈ (univ.erase a).erase b, γ i * (z' i : ℤ) := fun γ =>
      sum_congr rfl fun i hi => by
        rw [hoff i (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi)]
    rw [← add_sum_erase univ _ (mem_univ a), ← add_sum_erase _ _ hbm] at hz1 hz2 hz1' hz2'
    have e1 := hrest α
    have e2 := hrest β
    set x : ℤ := (z a : ℤ) - z' a with hx
    set y : ℤ := (z b : ℤ) - z' b with hy
    have f1 : α a * x + α b * y = 0 := by rw [hx, hy]; linarith
    have f2 : β a * x + β b * y = 0 := by rw [hx, hy]; linarith
    have hx0 : x = 0 := by
      have : (α a * β b - α b * β a) * x = 0 := by linear_combination β b * f1 - α b * f2
      exact (mul_eq_zero.mp this).resolve_left hdet
    have hy0 : y = 0 := by
      have : (α a * β b - α b * β a) * y = 0 := by linear_combination α a * f2 - β a * f1
      exact (mul_eq_zero.mp this).resolve_left hdet
    have hza : z a = z' a := by
      have : (z a : ℤ) = z' a := by linarith
      exact_mod_cast this
    have hzb : z b = z' b := by
      have : (z b : ℤ) = z' b := by linarith
      exact_mod_cast this
    have hzz : z = z' := funext fun i => by
      by_cases hia : i = a
      · rw [hia]; exact hza
      · by_cases hib : i = b
        · rw [hib]; exact hzb
        · exact hoff i hia hib
    rw [hzz, ht, hu]

/-- L3: a form with coefficient `±1` at `a`, modulo `q'`. -/
theorem card_congr_mul_le (α : ι → ℤ) {a : ι} (ha : α a = 1 ∨ α a = -1) (q' c : ℕ) (r : ℤ)
    (hc : ∀ t₀ : ℕ, #((J a).filter fun t : ℕ => (q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ c) :
    #{z ∈ Fintype.piFinset J | (q' : ℤ) ∣ ∑ i, α i * (z i : ℤ) - r} * #(J a) ≤
      c * #(Fintype.piFinset J) := by
  rw [← card_product]
  refine card_le_mul_card_image_of_maps_to (f := fun p => Function.update p.1 a p.2) ?_ c ?_
  · rintro ⟨z, t⟩ h
    have h' := mem_product.mp h
    have hz := Fintype.mem_piFinset.mp (mem_filter.mp h'.1).1
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = a
    · subst hi
      simpa using h'.2
    · simpa [hi] using hz i
  · intro w _
    rcases eq_empty_or_nonempty
      {p ∈ ({z ∈ Fintype.piFinset J | (q' : ℤ) ∣ ∑ i, α i * (z i : ℤ) - r} ×ˢ J a) |
        Function.update p.1 a p.2 = w} with h0 | ⟨⟨z₀, t₀⟩, h₀⟩
    · rw [h0]; simp
    · refine le_trans (card_le_card_of_injOn (fun p => p.1 a) ?_ ?_) (hc (z₀ a))
      · rintro ⟨z, t⟩ h
        obtain ⟨hp, hw⟩ := mem_filter.mp (mem_coe.mp h)
        obtain ⟨hp₀, hw₀⟩ := mem_filter.mp h₀
        obtain ⟨hzJ, hzd⟩ := mem_filter.mp (mem_product.mp hp).1
        have hzd₀ := (mem_filter.mp (mem_product.mp hp₀).1).2
        have hoff : ∀ i, i ≠ a → z i = z₀ i := fun i hi => by
          simpa [hi] using congrFun (hw.trans hw₀.symm) i
        refine mem_coe.mpr (mem_filter.mpr ⟨Fintype.mem_piFinset.mp hzJ a, ?_⟩)
        have hrest : ∑ i ∈ univ.erase a, α i * (z i : ℤ) = ∑ i ∈ univ.erase a, α i * (z₀ i : ℤ) :=
          sum_congr rfl fun i hi => by rw [hoff i (ne_of_mem_erase hi)]
        rw [← add_sum_erase univ _ (mem_univ a)] at hzd hzd₀
        have hd : (q' : ℤ) ∣ α a * ((z a : ℤ) - z₀ a) := by
          have := dvd_sub hzd hzd₀
          rw [hrest] at this
          have e : α a * ((z a : ℤ) - z₀ a) =
              α a * (z a : ℤ) + ∑ i ∈ univ.erase a, α i * (z₀ i : ℤ) - r -
                (α a * (z₀ a : ℤ) + ∑ i ∈ univ.erase a, α i * (z₀ i : ℤ) - r) := by ring
          rw [e]; exact this
        rcases ha with h1 | h1
        · simpa [h1] using hd
        · rw [h1, neg_one_mul] at hd
          exact (dvd_neg).mp hd
      · rintro ⟨z, t⟩ h ⟨z', t'⟩ h' heq
        have hw := (mem_filter.mp (mem_coe.mp h)).2
        have hw' := (mem_filter.mp (mem_coe.mp h')).2
        have hupd : Function.update z a t = Function.update z' a t' := hw.trans hw'.symm
        have ht : t = t' := by simpa using congrFun hupd a
        have hzz : z = z' := funext fun i => by
          by_cases hi : i = a
          · rw [hi]; exact heq
          · simpa [hi] using congrFun hupd i
        rw [hzz, ht]

/-- L4 (Bernoulli), with `D = J - c`. -/
theorem pow_mul_le_pow_succ (D c K : ℕ) : D ^ K * (D + c + K * c) ≤ (D + c) ^ (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : D * (D + c + (K + 1) * c) ≤ (D + c) * (D + c + K * c) := by
      have : (D + c) * (D + c + K * c) = D * (D + c + (K + 1) * c) + (c * c + K * c * c) := by ring
      omega
    calc D ^ (K + 1) * (D + c + (K + 1) * c) = D ^ K * (D * (D + c + (K + 1) * c)) := by ring
      _ ≤ D ^ K * ((D + c) * (D + c + K * c)) := Nat.mul_le_mul_left _ h1
      _ = (D + c) * (D ^ K * (D + c + K * c)) := by ring
      _ ≤ (D + c) * (D + c) ^ (K + 1) := Nat.mul_le_mul_left _ ih
      _ = (D + c) ^ (K + 1 + 1) := by ring

/-- L4, second part: functions into `Jb` that avoid `C`. -/
theorem card_avoid {K : ℕ} (Jb C : Finset ℕ) (hC : C ⊆ Jb) :
    #{x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ C} = (#Jb - #C) ^ K := by
  have : {x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ C} =
      Fintype.piFinset (fun _ : Fin K => Jb \ C) := by
    ext x
    simp only [mem_filter, Fintype.mem_piFinset, mem_sdiff]
    exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_sdiff_of_subset hC]

/-- L5 (choice): at most seven bad sets, each at most an eighth, do not cover. -/
theorem exists_good {β κ : Type*} [DecidableEq β] (Ω : Finset β) (hΩ : Ω.Nonempty)
    (I : Finset κ) (hI : #I ≤ 7) (Bad : κ → Finset β) (hBad : ∀ i ∈ I, 8 * #(Bad i) ≤ #Ω) :
    ∃ z ∈ Ω, ∀ i ∈ I, z ∉ Bad i := by
  by_contra hcon
  push Not at hcon
  have hsub : Ω ⊆ I.biUnion Bad := fun z hz => by
    obtain ⟨i, hi, hb⟩ := hcon z hz
    exact mem_biUnion.mpr ⟨i, hi, hb⟩
  have h1 : #Ω ≤ ∑ i ∈ I, #(Bad i) := (card_le_card hsub).trans card_biUnion_le
  have h2 : 8 * ∑ i ∈ I, #(Bad i) ≤ #I * #Ω := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hBad
  have h3 : 0 < #Ω := card_pos.mpr hΩ
  have h4 : #I * #Ω ≤ 7 * #Ω := Nat.mul_le_mul_right _ hI
  omega

end Erdos881No

end
