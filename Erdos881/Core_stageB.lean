module

public import Erdos881.Core_stageA
/-! # Node stage_step, part 2: steps 2, 3 and 4 -/

public section

open Finset

namespace Erdos881No

/-- Step 3: no 18-sum equals `n` before planting. -/
lemma stage_private {Q b n N v : ℕ} {O X H Ta : Finset ℕ} (hb : 0 < b) (hbQ : b < Q)
    (hn : n = Q * N + b) (hcl : ∀ x ∈ O, x ≡ b [MOD Q] → x = b) (hO : ∀ x ∈ O, x ≤ v)
    (hvn : 18 * v < n) (hFF : ForbFree H Ta X)
    (hH : ∀ y, ∀ c₁ ∈ O, ∀ c₂ ∈ O, c₁ ≠ b → c₂ ≠ b → Q * y + c₁ + c₂ = n → y ∈ H)
    (hTa : ∀ (y : ℕ) (Γ : Multiset ℕ), Γ.card ≤ 18 → (∀ c ∈ Γ, c ∈ O ∧ c ≠ b) →
      Q * y + Γ.sum = n → y ∈ Ta) :
    ¬ IsSum 18 ((oldU Q O X : Set ℕ) \ {b}) n := by
  classical
  rintro ⟨f, hf, hs⟩
  have hz : ∀ i, ∃ z, f i ∉ O → z ∈ X ∧ Q * z = f i := by
    intro i
    by_cases hi : f i ∈ O
    · exact ⟨0, fun h => absurd hi h⟩
    · rcases stage_mem_oldU.mp (mem_coe.mp (hf i).1) with h | ⟨z, hzX, hzQ⟩
      · exact absurd h hi
      · exact ⟨z, fun _ => ⟨hzX, hzQ⟩⟩
  choose z hz using hz
  set I : Finset (Fin 18) := univ.filter fun i => f i ∈ O with hI
  set J : Finset (Fin 18) := univ.filter fun i => ¬ f i ∈ O with hJ
  have hcard : #I + #J = 18 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 18))) fun i => f i ∈ O
    simpa [hI, hJ] using this
  have hsplit : ∑ i ∈ I, f i + ∑ i ∈ J, f i = n := by
    rw [← hs]; exact sum_filter_add_sum_filter_not univ _ _
  let Γ : Multiset ℕ := I.val.map f
  let u : Multiset ℕ := J.val.map z
  have hΓsum : Γ.sum = ∑ i ∈ I, f i := rfl
  have husum : Q * u.sum = ∑ i ∈ J, f i := by
    have : u.sum = ∑ i ∈ J, z i := rfl
    rw [this, mul_sum]
    exact sum_congr rfl fun i hi => (hz i (mem_filter.mp hi).2).2
  have hΓcard : Γ.card = #I := Multiset.card_map _ _
  have hucard : u.card = #J := Multiset.card_map _ _
  have hΓmem : ∀ c ∈ Γ, c ∈ O ∧ c ≠ b := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hc
    exact ⟨(mem_filter.mp (mem_def.mpr hi)).2, fun h => (hf i).2 (by simp [h])⟩
  have humem : ∀ x ∈ u, x ∈ X := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    exact (hz i (mem_filter.mp (mem_def.mpr hi)).2).1
  have hmain : Q * u.sum + Γ.sum = n := by rw [husum, hΓsum, add_comm]; exact hsplit
  rcases Nat.lt_or_ge Γ.card 3 with h3 | h3
  · interval_cases hc : Γ.card
    · -- no old element: `b` would be `0` modulo `Q`
      have h0 : Γ = 0 := Multiset.card_eq_zero.mp hc
      rw [h0, Multiset.sum_zero, add_zero, hn] at hmain
      have hd : Q ∣ b := (Nat.dvd_add_right (Dvd.intro N rfl)).mp (hmain ▸ Dvd.intro u.sum rfl)
      exact absurd (Nat.le_of_dvd hb hd) (by omega)
    · obtain ⟨c, hcΓ⟩ := Multiset.card_eq_one.mp hc
      have hcm := hΓmem c (by rw [hcΓ]; exact Multiset.mem_singleton_self c)
      rw [hcΓ, Multiset.sum_singleton, hn] at hmain
      have hmod : c ≡ b [MOD Q] := by
        have := congrArg (· % Q) hmain
        simpa [Nat.ModEq, Nat.mul_add_mod] using this
      exact hcm.2 (hcl c hcm.1 hmod)
    · obtain ⟨c₁, c₂, hcΓ⟩ := Multiset.card_eq_two.mp hc
      have h1 := hΓmem c₁ (by rw [hcΓ]; simp)
      have h2 := hΓmem c₂ (by rw [hcΓ]; simp)
      have hu16 : u.card = 16 := by omega
      have hu0 : u ≠ 0 := fun h => by rw [h] at hu16; simp at hu16
      refine (hFF u hu0 humem).2 hu16 (hH u.sum c₁ h1.1 c₂ h2.1 h1.2 h2.2 ?_)
      rw [hcΓ] at hmain
      simpa [add_assoc] using hmain
  · by_cases hu0 : u = 0
    · have hle : Γ.sum ≤ Γ.card • v := Multiset.sum_le_card_nsmul Γ v fun c hc => hO c (hΓmem c hc).1
      rw [hu0, Multiset.sum_zero, mul_zero, zero_add] at hmain
      rw [smul_eq_mul] at hle
      have : Γ.card * v ≤ 18 * v := Nat.mul_le_mul_right v (by omega)
      omega
    · exact (hFF u hu0 humem).1 (by omega) (hTa u.sum Γ (by omega) hΓmem hmain)

/-- The exact targets of 16 units, and their number. -/
lemma stage_H (Q n b : ℕ) (hQ : 0 < Q) (O : Finset ℕ) :
    ∃ H : Finset ℕ, #H ≤ #O * #O ∧
      ∀ y, y ∈ H ↔ ∃ c₁ ∈ O, ∃ c₂ ∈ O, c₁ ≠ b ∧ c₂ ≠ b ∧ Q * y + c₁ + c₂ = n := by
  classical
  refine ⟨((O ×ˢ O).filter fun p => p.1 ≠ b ∧ p.2 ≠ b ∧ ∃ y, Q * y + p.1 + p.2 = n).image
    fun p => (n - p.1 - p.2) / Q, ?_, ?_⟩
  · refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
    rw [card_product]
  · intro y
    simp only [mem_image, mem_filter, mem_product, Prod.exists]
    constructor
    · rintro ⟨c₁, c₂, ⟨⟨h1, h2⟩, hb1, hb2, y', hy'⟩, rfl⟩
      have e : (n - c₁ - c₂) / Q = y' := by
        rw [show n - c₁ - c₂ = Q * y' by omega]; exact Nat.mul_div_cancel_left y' hQ
      exact ⟨c₁, h1, c₂, h2, hb1, hb2, by rw [e]; exact hy'⟩
    · rintro ⟨c₁, h1, c₂, h2, hb1, hb2, h⟩
      refine ⟨c₁, c₂, ⟨⟨h1, h2⟩, hb1, hb2, y, h⟩, ?_⟩
      rw [show n - c₁ - c₂ = Q * y by omega]; exact Nat.mul_div_cancel_left y hQ

/-- The targets of fewer units, and their number. -/
lemma stage_Ta (Q n b : ℕ) (hQ : 0 < Q) (O : Finset ℕ) (h0 : 0 ∈ O) :
    ∃ Ta : Finset ℕ, #Ta ≤ #O ^ 18 ∧
      (∀ (y : ℕ) (Γ : Multiset ℕ), Γ.card ≤ 18 → (∀ c ∈ Γ, c ∈ O ∧ c ≠ b) →
        Q * y + Γ.sum = n → y ∈ Ta) ∧
      ∀ y ∈ Ta, ∃ t, (∃ g : Fin 18 → ℕ, (∀ i, g i ∈ O) ∧ ∑ i, g i = t) ∧ y = (n - t) / Q := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin 18 => O).image fun g => (n - ∑ i, g i) / Q, ?_, ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  · intro y Γ hc hΓ h
    obtain ⟨g, hg⟩ := exists_fin 18 (Γ + Multiset.replicate (18 - Γ.card) 0)
      (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)
    have hsum : ∑ i, g i = Γ.sum := by
      have : ∑ i, g i = ((univ : Finset (Fin 18)).val.map g).sum := rfl
      rw [this, hg]; simp
    refine mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · have : g i ∈ Γ + Multiset.replicate (18 - Γ.card) 0 := by
        rw [← hg]; exact Multiset.mem_map_of_mem g (mem_univ i)
      rcases Multiset.mem_add.mp this with h1 | h1
      · exact (hΓ _ h1).1
      · rw [Multiset.eq_of_mem_replicate h1]; exact h0
    · rw [hsum, show n - Γ.sum = Q * y by omega]; exact Nat.mul_div_cancel_left y hQ
  · intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
    exact ⟨∑ i, g i, ⟨g, Fintype.mem_piFinset.mp hg, rfl⟩, rfl⟩

/-- Step 4, type 1: for `c ≠ b` a value `κ` with heads `b, y, y'`. -/
lemma stage_group1 {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) {n N : ℕ} (hn : n = s.Q * N + s.b)
    (hbig : 4 * s.v ≤ n) {c : ℕ} (hc : c ∈ s.O) :
    ∃ κ y y', y ∈ s.O ∧ y' ∈ s.O ∧ y ≠ s.b ∧ y' ≠ s.b ∧
      s.Q * κ + (s.b + c + y + y') = n ∧ 4 * y ≤ s.v ∧ 4 * y' ≤ s.v := by
  have hQ : 0 < s.Q := by have := hs.Q_ge; omega
  obtain ⟨y, hy, y', hy', hyb, hyb', hmod, h4, h4'⟩ := stage_heads hs (s.Q * c - c)
  have hcv := hs.sub c hc
  have hbv := hs.sub s.b hs.b_mem
  have hle : s.b + c + y + y' ≤ n := by omega
  have hdvd : s.Q ∣ c + (y + y') := by
    have hcQ : c ≤ s.Q * c := Nat.le_mul_of_pos_left c hQ
    have h1 : c + (y + y') ≡ c + (s.Q * c - c) [MOD s.Q] := hmod.add_left c
    rw [show c + (s.Q * c - c) = s.Q * c by omega] at h1
    exact (Nat.modEq_zero_iff_dvd.mp (h1.trans (by simp [Nat.ModEq])))
  obtain ⟨e, he⟩ := hdvd
  have heN : e ≤ N := by
    have : s.Q * e ≤ s.Q * N := by omega
    exact Nat.le_of_mul_le_mul_left this hQ
  refine ⟨N - e, y, y', hy, hy', hyb, hyb', ?_, h4, h4'⟩
  have : s.Q * (N - e) + s.Q * e = s.Q * N := by rw [← Nat.mul_add, Nat.sub_add_cancel heN]
  omega

/-- Step 4, type 2: for `c₁ + c₂ ≡ b` a value `κ` with heads `y, y'` (and `0`). -/
lemma stage_group2 {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) {n N : ℕ} (hn : n = s.Q * N + s.b)
    (hbig : 4 * s.v ≤ n) {c₁ c₂ : ℕ} (hc₁ : c₁ ∈ s.O) (hc₂ : c₂ ∈ s.O)
    (hcc : ∃ y, s.Q * y + c₁ + c₂ = n) :
    ∃ κ y y', y ∈ s.O ∧ y' ∈ s.O ∧ y ≠ s.b ∧ y' ≠ s.b ∧
      s.Q * κ + (c₁ + c₂ + y + y') = n + s.b ∧ 4 * y ≤ s.v ∧ 4 * y' ≤ s.v := by
  have hQ : 0 < s.Q := by have := hs.Q_ge; omega
  obtain ⟨w, hw⟩ := hcc
  obtain ⟨y, hy, y', hy', hyb, hyb', hmod, h4, h4'⟩ := stage_heads hs s.b
  have h1v := hs.sub c₁ hc₁
  have h2v := hs.sub c₂ hc₂
  have hbQ := hs.b_lt
  -- `y + y' = b + Q * e` or `y + y' ≤ b` with the same residue
  have hge : s.b ≤ y + y' := by
    by_contra hlt
    have := Nat.ModEq.eq_of_lt_of_lt hmod (by omega) hbQ
    omega
  obtain ⟨e, he⟩ : s.Q ∣ (y + y') - s.b := (Nat.modEq_iff_dvd' hge).mp hmod.symm
  have hew : e ≤ w := by
    have : s.Q * e ≤ s.Q * w := by omega
    exact Nat.le_of_mul_le_mul_left this hQ
  refine ⟨w - e, y, y', hy, hy', hyb, hyb', ?_, h4, h4'⟩
  have : s.Q * (w - e) + s.Q * e = s.Q * w := by rw [← Nat.mul_add, Nat.sub_add_cancel hew]
  omega

end Erdos881No

end
