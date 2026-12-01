module

public import Erdos881.Core_PLANT_defs
public import Erdos881.Core_PLANT_p3core
/-! # PLANT part 3: the 18-sum event -/

public section

open Finset

namespace Erdos881No

lemma p3_lab_cast (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (γ : ↥Ka) (j : Fin 13) :
    PLANT_lab Ka z (γ, j.castSucc) = z (γ, j) := by
  first
    | exact dif_pos (show ((j.castSucc : Fin 14) : ℕ) < 13 from j.2)
    | simp [PLANT_lab]

lemma p3_lab_last (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (γ : ↥Ka) :
    PLANT_lab Ka z (γ, Fin.last 13) = (γ : ℕ) - ∑ j, z (γ, j) := by
  first
    | exact dif_neg (show ¬ ((Fin.last 13 : Fin 14) : ℕ) < 13 from Nat.lt_irrefl 13)
    | simp [PLANT_lab]

lemma p3_lo (i : ℕ) : lo i = (2 ^ i) ^ 94 := by
  rw [lo, ← pow_mul, show 47 * i = i * 47 from Nat.mul_comm _ _,
    show i * 94 = 2 * (i * 47) by ring, pow_mul 2 2]
  norm_num

lemma p3_K (i : ℕ) : 64 ^ i = (2 ^ i) ^ 6 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem PLANT_p3 : PLANT_P3Stmt := by
  intro Q Q' b b' n i O Xs Ka hQ hC hbO hb0 hbQ hnb hcls hXs hno hKa hJ
  classical
  obtain ⟨J, hJdef⟩ : ∃ J : ↥Ka × Fin 13 → Finset ℕ, J = fun _ => PLANT_J Q Q' b' i := ⟨_, rfl⟩
  have hΩ : PLANT_Ω Q Q' b' i Ka = Fintype.piFinset J := by
    rw [hJdef, PLANT_Ω]
  have hlo0 : 0 < lo i := by
    rw [lo]
    positivity
  have hD0 : 0 < #(PLANT_J Q Q' b' i) := by omega
  have hD : ∀ a, #(PLANT_J Q Q' b' i) ≤ #(J a) := fun a => by rw [hJdef]
  have hzle : ∀ z ∈ Fintype.piFinset J, ∀ a, z a ≤ 4 * lo i + lo i / 2 := by
    intro z hz a
    have h1 := Fintype.mem_piFinset.mp hz a
    rw [hJdef] at h1
    have h2 : z a ∈ PLANT_J Q Q' b' i := h1
    rw [PLANT_J] at h2
    exact (mem_Ioc.mp (mem_filter.mp h2).1).2
  have hsumle : ∀ z ∈ Fintype.piFinset J, ∀ γ : ↥Ka, ∑ j, z (γ, j) ≤ (γ : ℕ) := by
    intro z hz γ
    have h1 : ∑ j : Fin 13, z (γ, j) ≤ ∑ _j : Fin 13, (4 * lo i + lo i / 2) :=
      sum_le_sum fun j _ => hzle z hz (γ, j)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 := (hKa γ γ.2).1
    omega
  obtain ⟨val, hval⟩ : ∃ val : (↥Ka × Fin 13 → ℕ) → ↥Ka × Fin 14 → ℕ,
      ∀ z l, val z l = Q * PLANT_lab Ka z l := ⟨_, fun _ _ => rfl⟩
  have hv : ∀ z ∈ Fintype.piFinset J, ∀ (γ : ↥Ka) (j : Fin 13),
      val z (γ, j.castSucc) = Q * z (γ, j) := fun z _ γ j => by
    rw [hval, p3_lab_cast]
  have hlast : ∀ z ∈ Fintype.piFinset J, ∀ γ : ↥Ka,
      val z (γ, Fin.last 13) + Q * ∑ j, z (γ, j) = Q * (γ : ℕ) := fun z hz γ => by
    rw [hval, p3_lab_last, ← Nat.mul_add, Nat.sub_add_cancel (hsumle z hz γ)]
  have hgrp : ∀ z ∈ Fintype.piFinset J, ∀ γ : ↥Ka, ∑ j, val z (γ, j) = Q * (γ : ℕ) := by
    intro z hz γ
    rw [Fin.sum_univ_castSucc, ← hlast z hz γ, mul_sum, Nat.add_comm]
    congr 1
    exact sum_congr rfl fun j _ => hv z hz γ j
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset (↥Ka × Fin 13 → ℕ), ∀ z, z ∈ Bad ↔
      z ∈ Fintype.piFinset J ∧
      ∃ (c1 : Fin 18 → Option O) (c2 : Fin 15 → Option Xs) (c3 : Fin 16 → Option (↥Ka × Fin 14)),
      (∃ γ, ∃ j : Fin 13,
        #{i | c3 i = some (γ, j.castSucc)} ≠ #{i | c3 i = some (γ, Fin.last 13)}) ∧
      ∑ i, p3ow (fun o : O => (o : ℕ)) (c1 i) + Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (c2 i) +
        ∑ i, p3ow (val z) (c3 i) = n :=
    ⟨(Fintype.piFinset J).filter _, fun z => mem_filter⟩
  refine ⟨Bad, ?_, ?_⟩
  · have h := p3_count (Q := Q) (n := n) (O := O) (Xs := Xs) hQ J hD (fun γ : ↥Ka => (γ : ℕ)) val
      hv hlast Bad fun z hz => (hBad z).mp hz
    rw [Fintype.card_coe, ← hΩ] at h
    refine bel_scale hD0 h (le_trans (Nat.mul_le_mul_right _ (by norm_num : 8 ≤ 16)) ?_)
    refine p3_num (A := 2 ^ i) hC ?_ ?_
    · rw [← p3_K]
      exact hXs
    · rw [← p3_lo]
      exact hJ
  · intro z hzΩ hzB hsum
    rw [hΩ] at hzΩ
    obtain ⟨f, hf, hfs⟩ := hsum
    refine hzB ((hBad z).mpr ⟨hzΩ, ?_⟩)
    refine p3_code hb0 hbQ hnb hcls hno (fun γ : ↥Ka => (γ : ℕ))
      (fun γ g hg => (hKa γ γ.2).2.2 g hg) (val z) (fun l => ?_) (hgrp z hzΩ) f
      (fun k h => (hf k).2 (Set.mem_singleton_iff.mpr h)) (fun k => ?_) hfs
    · rw [hval]
      exact Dvd.intro _ rfl
    · have h1 : f k ∈ O ∪ (Xs ∪ PLANT_P Ka z).image (Q * ·) := mem_coe.mp (hf k).1
      rcases mem_union.mp h1 with h2 | h2
      · exact Or.inl (mem_union_left _ h2)
      · obtain ⟨x, hx, hxe⟩ := mem_image.mp h2
        rcases mem_union.mp hx with h3 | h3
        · exact Or.inl (mem_union_right _ (mem_image.mpr ⟨x, h3, hxe⟩))
        · rw [PLANT_P] at h3
          obtain ⟨l, -, hl⟩ := mem_image.mp h3
          refine Or.inr ⟨l, ?_⟩
          rw [hval, hl]
          exact hxe.symm

end Erdos881No

end
