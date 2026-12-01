module

public import Erdos881.Core_PLANT_defs
/-!
# PLANT part 2
Labels `(γ, j)`, `j < 14`; the last label of a group is `κ γ - ∑ j < 13, z (γ, j)`.
A code has at most ten label atoms, so a nonzero net count is not constant on some group.
-/

public section

open Finset

namespace Erdos881No

/-- A nonzero net count of at most ten atoms is not constant on some group of 14 labels. -/
lemma PLANT_p2_nonconst {Γ : Type*} [Fintype Γ] (c c' : Γ × Fin 14 → ℕ)
    (hc : ∑ l, c l ≤ 5) (hc' : ∑ l, c' l ≤ 5) (hne : ∃ l, c l ≠ c' l) :
    ∃ (γ : Γ) (j : Fin 13), (c (γ, j.castSucc) : ℤ) - c' (γ, j.castSucc) ≠
      (c (γ, Fin.last 13) : ℤ) - c' (γ, Fin.last 13) := by
  obtain ⟨⟨γ, j0⟩, h0⟩ := hne
  by_contra hcon
  have hcon' : ∀ j : Fin 13, (c (γ, j.castSucc) : ℤ) - c' (γ, j.castSucc) =
      (c (γ, Fin.last 13) : ℤ) - c' (γ, Fin.last 13) := fun j => by
    by_contra hj
    exact hcon ⟨γ, j, hj⟩
  have hall : ∀ j : Fin 14, (c (γ, j) : ℤ) - c' (γ, j) =
      (c (γ, Fin.last 13) : ℤ) - c' (γ, Fin.last 13) := fun j =>
    Fin.lastCases (motive := fun j => (c (γ, j) : ℤ) - c' (γ, j) =
      (c (γ, Fin.last 13) : ℤ) - c' (γ, Fin.last 13)) rfl hcon' j
  have hpos : ∀ j : Fin 14, 1 ≤ c (γ, j) + c' (γ, j) := by
    intro j
    by_contra hlt
    have a := hall j
    have b := hall j0
    apply h0
    omega
  have h14 : 14 ≤ ∑ j : Fin 14, (c (γ, j) + c' (γ, j)) := by
    calc 14 = ∑ _j : Fin 14, 1 := by simp
      _ ≤ ∑ j : Fin 14, (c (γ, j) + c' (γ, j)) := sum_le_sum fun j _ => hpos j
  have hle : ∀ d : Γ × Fin 14 → ℕ, ∑ j : Fin 14, d (γ, j) ≤ ∑ l, d l := by
    intro d
    rw [Fintype.sum_prod_type]
    exact single_le_sum (f := fun g => ∑ j, d (g, j)) (fun _ _ => Nat.zero_le _) (mem_univ γ)
  rw [sum_add_distrib] at h14
  have e1 := hle c
  have e2 := hle c'
  omega

section atoms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Old : Finset ℕ}

lemma PLANT_p2_atomVal_eq (val : ι → ℕ) (x : Option (Old ⊕ ι)) :
    atomVal val x = atomVal (fun _ : ι => 0) x +
      ∑ l, (if x = some (Sum.inr l) then 1 else 0) * val l := by
  rcases x with _ | (x | l0)
  · simp [atomVal]
  · simp [atomVal]
  · simp [atomVal]

lemma PLANT_p2_atomVal_sum {m : ℕ} (val : ι → ℕ) (p : Fin m → Option (Old ⊕ ι)) :
    ∑ i, atomVal val (p i) = ∑ i, atomVal (fun _ : ι => 0) (p i) +
      ∑ l, #{i | p i = some (Sum.inr l)} * val l := by
  rw [sum_congr rfl fun i _ => PLANT_p2_atomVal_eq val (p i), sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [card_filter, sum_mul]

lemma PLANT_p2_cnt_le {m : ℕ} (p : Fin m → Option (Old ⊕ ι)) :
    ∑ l, #{i | p i = some (Sum.inr l)} ≤ m := by
  have h1 : ∑ l, #{i | p i = some (Sum.inr l)} =
      ∑ i, ∑ l, if p i = some (Sum.inr l) then 1 else 0 := by
    simp only [card_filter]
    exact sum_comm
  have h2 : ∀ x : Option (Old ⊕ ι), (∑ l, if x = some (Sum.inr l) then 1 else 0) ≤ 1 := by
    intro x
    rcases x with _ | (x | l0) <;> simp
  rw [h1]
  calc ∑ i, ∑ l, (if p i = some (Sum.inr l) then 1 else 0) ≤ ∑ _i : Fin m, 1 :=
        sum_le_sum fun i _ => h2 (p i)
    _ = m := by simp

end atoms

/-- The net form after substitution of the last label of each group. -/
lemma PLANT_p2_form {Γ : Type*} [Fintype Γ] {Q : ℕ} (κ : Γ → ℕ) (z : Γ × Fin 13 → ℕ)
    (v : Γ × Fin 14 → ℕ) (hv : ∀ γ (j : Fin 13), v (γ, j.castSucc) = Q * z (γ, j))
    (hlast : ∀ γ, v (γ, Fin.last 13) + Q * ∑ j, z (γ, j) = Q * κ γ) (d : Γ × Fin 14 → ℤ) :
    ∑ l, d l * (v l : ℤ) =
      ∑ a : Γ × Fin 13, (Q : ℤ) * (d (a.1, a.2.castSucc) - d (a.1, Fin.last 13)) * (z a : ℤ) +
        ∑ γ, d (γ, Fin.last 13) * ((Q : ℤ) * (κ γ : ℤ)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun γ _ => ?_
  have h1 : (v (γ, Fin.last 13) : ℤ) = (Q : ℤ) * κ γ - Q * ∑ j, (z (γ, j) : ℤ) := by
    have h' : ((v (γ, Fin.last 13) + Q * ∑ j, z (γ, j) : ℕ) : ℤ) = ((Q * κ γ : ℕ) : ℤ) := by
      rw [hlast γ]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum] at h'
    linarith
  have h2 : ∑ j : Fin 13, d (γ, j.castSucc) * (v (γ, j.castSucc) : ℤ) =
      ∑ j : Fin 13, (Q : ℤ) * d (γ, j.castSucc) * (z (γ, j) : ℤ) :=
    sum_congr rfl fun j _ => by
      rw [hv γ j]
      push_cast
      ring
  have h3 : ∑ j : Fin 13, (Q : ℤ) * (d (γ, j.castSucc) - d (γ, Fin.last 13)) * (z (γ, j) : ℤ) =
      ∑ j : Fin 13, (Q : ℤ) * d (γ, j.castSucc) * (z (γ, j) : ℤ) -
        d (γ, Fin.last 13) * ((Q : ℤ) * ∑ j, (z (γ, j) : ℤ)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  dsimp only
  rw [Fin.sum_univ_castSucc, h1, h2, h3]
  ring

/-- The labelings spoiled by a code that breaks B5 are few. -/
theorem PLANT_p2_bad_B5 {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {Old : Finset ℕ}
    (J : Γ × Fin 13 → Finset ℕ) {D : ℕ} (hD : ∀ a, D ≤ #(J a)) {Q : ℕ} (hQ : 0 < Q)
    (κ : Γ → ℕ) (val : (Γ × Fin 13 → ℕ) → Γ × Fin 14 → ℕ)
    (hv : ∀ z ∈ Fintype.piFinset J, ∀ γ (j : Fin 13), val z (γ, j.castSucc) = Q * z (γ, j))
    (hlast : ∀ z ∈ Fintype.piFinset J, ∀ γ,
      val z (γ, Fin.last 13) + Q * ∑ j, z (γ, j) = Q * κ γ)
    (Bad : Finset (Γ × Fin 13 → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧
      ∃ p p' : Fin 5 → Option (Old ⊕ (Γ × Fin 14)),
        (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
          ∑ i, atomVal (val z) (p i) = ∑ i, atomVal (val z) (p' i)) :
    #Bad * D ≤ (#Old + 14 * Fintype.card Γ + 1) ^ 10 * #(Fintype.piFinset J) := by
  classical
  have hcard : Fintype.card ((Fin 5 → Option (Old ⊕ (Γ × Fin 14))) ×
      (Fin 5 → Option (Old ⊕ (Γ × Fin 14)))) = (#Old + 14 * Fintype.card Γ + 1) ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_sum, Fintype.card_coe]
    rw [← pow_add, mul_comm (Fintype.card Γ) 14]
  set P : (Fin 5 → Option (Old ⊕ (Γ × Fin 14))) × (Fin 5 → Option (Old ⊕ (Γ × Fin 14))) →
      (Γ × Fin 13 → ℕ) → Prop := fun c z =>
    (∃ l, #{i | c.1 i = some (Sum.inr l)} ≠ #{i | c.2 i = some (Sum.inr l)}) ∧
      ∑ i, atomVal (val z) (c.1 i) = ∑ i, atomVal (val z) (c.2 i) with hPdef
  have hcode : ∀ c, #(Bad.filter (P c)) * D ≤ #(Fintype.piFinset J) := by
    rintro ⟨p, p'⟩
    rcases (Bad.filter (P (p, p'))).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0]
      simp
    have hne : ∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)} :=
      (mem_filter.mp hz₀).2.1
    obtain ⟨γ, j, hj⟩ := PLANT_p2_nonconst (fun l => #{i | p i = some (Sum.inr l)})
      (fun l => #{i | p' i = some (Sum.inr l)}) (PLANT_p2_cnt_le p) (PLANT_p2_cnt_le p') hne
    set d : Γ × Fin 14 → ℤ := fun l =>
      (#{i | p i = some (Sum.inr l)} : ℤ) - (#{i | p' i = some (Sum.inr l)} : ℤ) with hd
    refine (Nat.mul_le_mul ?_ (hD (γ, j))).trans (card_linear_mul_le J
      (fun a => (Q : ℤ) * (d (a.1, a.2.castSucc) - d (a.1, Fin.last 13))) (a := (γ, j)) ?_
      (((∑ i, atomVal (fun _ : Γ × Fin 14 => 0) (p' i) : ℕ) : ℤ) -
        ((∑ i, atomVal (fun _ : Γ × Fin 14 => 0) (p i) : ℕ) : ℤ) -
        ∑ g, d (g, Fin.last 13) * ((Q : ℤ) * (κ g : ℤ))))
    · refine card_le_card fun z hz => ?_
      obtain ⟨hzB, -, hz2⟩ := mem_filter.mp hz
      have hzJ := (hBad z hzB).1
      refine mem_filter.mpr ⟨hzJ, ?_⟩
      have hz3 : ∑ i, atomVal (val z) (p i) = ∑ i, atomVal (val z) (p' i) := hz2
      rw [PLANT_p2_atomVal_sum (val z) p, PLANT_p2_atomVal_sum (val z) p'] at hz3
      have e : ((∑ i, atomVal (fun _ : Γ × Fin 14 => 0) (p i) : ℕ) : ℤ) +
          ∑ l, (#{i | p i = some (Sum.inr l)} : ℤ) * (val z l : ℤ) =
          ((∑ i, atomVal (fun _ : Γ × Fin 14 => 0) (p' i) : ℕ) : ℤ) +
          ∑ l, (#{i | p' i = some (Sum.inr l)} : ℤ) * (val z l : ℤ) := by
        exact_mod_cast hz3
      have e2 : ∑ l, d l * (val z l : ℤ) =
          ∑ l, (#{i | p i = some (Sum.inr l)} : ℤ) * (val z l : ℤ) -
          ∑ l, (#{i | p' i = some (Sum.inr l)} : ℤ) * (val z l : ℤ) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [hd]
        ring
      have e3 := PLANT_p2_form κ z (val z) (hv z hzJ) (hlast z hzJ) d
      linarith
    · exact mul_ne_zero (by exact_mod_cast hQ.ne') (sub_ne_zero.mpr hj)
  have h1 : Bad ⊆ univ.biUnion fun c => Bad.filter (P c) := fun z hz => by
    obtain ⟨-, p, p', h2⟩ := hBad z hz
    exact mem_biUnion.mpr ⟨(p, p'), mem_univ _, mem_filter.mpr ⟨hz, h2⟩⟩
  rw [← hcard]
  calc #Bad * D ≤ (∑ c, #(Bad.filter (P c))) * D :=
        Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
    _ = ∑ c, #(Bad.filter (P c)) * D := sum_mul _ _ _
    _ ≤ ∑ _c : (Fin 5 → Option (Old ⊕ (Γ × Fin 14))) × (Fin 5 → Option (Old ⊕ (Γ × Fin 14))),
        #(Fintype.piFinset J) := sum_le_sum fun c _ => hcode c
    _ = Fintype.card ((Fin 5 → Option (Old ⊕ (Γ × Fin 14))) ×
        (Fin 5 → Option (Old ⊕ (Γ × Fin 14)))) * #(Fintype.piFinset J) := by
          rw [sum_const, card_univ, smul_eq_mul]

/-- The numbers of part 2. -/
lemma PLANT_p2_num {A o x s : ℕ} (hA : 2 ^ 256 ≤ A) (ho : o ≤ A) (hs : s ≤ A)
    (hx : x ≤ 3200 * A ^ 6) : 32 * (o + x + 14 * s + 1) ^ 10 ≤ A ^ 94 := by
  have h1 : 1 ≤ A := le_trans (Nat.one_le_two_pow) hA
  have h6 : A ≤ A ^ 6 := Nat.le_self_pow (by norm_num) A
  have hb : o + x + 14 * s + 1 ≤ 4096 * A ^ 6 := by
    generalize A ^ 6 = B at *
    omega
  have h125 : (2 : ℕ) ^ 125 ≤ A :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hA
  calc 32 * (o + x + 14 * s + 1) ^ 10 ≤ 32 * (4096 * A ^ 6) ^ 10 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 10)
    _ = 2 ^ 125 * A ^ 60 := by ring
    _ ≤ A * A ^ 60 := Nat.mul_le_mul_right _ h125
    _ = A ^ 61 := by ring
    _ ≤ A ^ 94 := Nat.pow_le_pow_right h1 (by norm_num)

lemma PLANT_p2_lo (i : ℕ) : lo i = (2 ^ i) ^ 94 := by
  unfold lo
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
  congr 1
  ring

lemma PLANT_p2_64 (i : ℕ) : (64 : ℕ) ^ i = (2 ^ i) ^ 6 := by
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_mul, mul_comm]

lemma PLANT_p2_lab_castSucc (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (κ : ↥Ka) (j : Fin 13) :
    PLANT_lab Ka z (κ, j.castSucc) = z (κ, j) := by
  simp [PLANT_lab]

lemma PLANT_p2_lab_last (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (κ : ↥Ka) :
    PLANT_lab Ka z (κ, Fin.last 13) = (κ : ℕ) - ∑ j, z (κ, j) := by
  simp [PLANT_lab]

/-- The thirteen free labels of a group sum to at most `κ`. -/
lemma PLANT_p2_sum_le {Q Q' b' i : ℕ} {Ka : Finset ℕ}
    (hK : ∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i) {z : ↥Ka × Fin 13 → ℕ}
    (hz : z ∈ PLANT_Ω Q Q' b' i Ka) (κ : ↥Ka) : ∑ j, z (κ, j) ≤ (κ : ℕ) := by
  have hz' : ∀ a, z a ∈ PLANT_J Q Q' b' i := fun a => (Fintype.mem_piFinset.mp hz) a
  have h1 : ∀ j : Fin 13, z (κ, j) ≤ 4 * lo i + lo i / 2 := fun j => by
    have h := hz' (κ, j)
    unfold PLANT_J at h
    exact (mem_Ioc.mp (mem_filter.mp h).1).2
  have h2 : ∑ j : Fin 13, z (κ, j) ≤ ∑ _j : Fin 13, (4 * lo i + lo i / 2) :=
    sum_le_sum fun j _ => h1 j
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 := (hK κ κ.2).1
  omega

/-- PLANT, part 2. -/
theorem PLANT_p2 : PLANT_P2Stmt := by
  classical
  intro Q Q' b' i O Xs Ka hQ hC hXs hB hK hJ
  have hAll : 1 ≤ (1 + #O) ^ 18 * (1 + #Ka) ^ 16 :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hA : 2 ^ 256 ≤ 2 ^ i := by
    have a1 : C1 ≤ 2 ^ i := (Nat.le_mul_of_pos_right C1 hAll).trans hC
    exact a1
  have hprod : (1 + #O) ^ 18 * (1 + #Ka) ^ 16 ≤ 2 ^ i :=
    (Nat.le_mul_of_pos_left _ (by unfold C1; positivity)).trans hC
  have hO : #O ≤ 2 ^ i := by
    have a1 : 1 + #O ≤ (1 + #O) ^ 18 := Nat.le_self_pow (by norm_num) _
    have a2 : (1 + #O) ^ 18 ≤ (1 + #O) ^ 18 * (1 + #Ka) ^ 16 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact (Nat.le_add_left _ _).trans (a1.trans (a2.trans hprod))
  have hKa : #Ka ≤ 2 ^ i := by
    have a1 : 1 + #Ka ≤ (1 + #Ka) ^ 16 := Nat.le_self_pow (by norm_num) _
    have a2 : (1 + #Ka) ^ 16 ≤ (1 + #O) ^ 18 * (1 + #Ka) ^ 16 :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_add_left _ _).trans (a1.trans (a2.trans hprod))
  have hXs' : #Xs ≤ 3200 * (2 ^ i) ^ 6 := by rw [← PLANT_p2_64]; exact hXs
  have hOld : #(oldU Q O Xs) ≤ #O + #Xs := by
    have a1 : #(oldU Q O Xs) ≤ #O + #(Xs.image (Q * ·)) := card_union_le _ _
    exact a1.trans (Nat.add_le_add_left card_image_le _)
  have hnum : 32 * (#O + #Xs + 14 * #Ka + 1) ^ 10 ≤ lo i := by
    rw [PLANT_p2_lo]
    exact PLANT_p2_num hA hO hKa hXs'
  have hD : 8 * (#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 ≤ #(PLANT_J Q Q' b' i) := by
    have a1 : (#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 ≤
        (#O + #Xs + 14 * #Ka + 1) ^ 10 := by
      refine Nat.pow_le_pow_left ?_ 10
      rw [Fintype.card_coe]
      omega
    have a2 := hJ
    have a3 := hnum
    generalize (#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 = N1 at *
    generalize (#O + #Xs + 14 * #Ka + 1) ^ 10 = N2 at *
    omega
  set val : (↥Ka × Fin 13 → ℕ) → ↥Ka × Fin 14 → ℕ := fun z l => Q * PLANT_lab Ka z l with hval
  set Bad : Finset (↥Ka × Fin 13 → ℕ) := (PLANT_Ω Q Q' b' i Ka).filter fun z =>
    ∃ p p' : Fin 5 → Option (↥(oldU Q O Xs) ⊕ (↥Ka × Fin 14)),
      (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
        ∑ i, atomVal (val z) (p i) = ∑ i, atomVal (val z) (p' i) with hBadDef
  have hcount : #Bad * #(PLANT_J Q Q' b' i) ≤
      (#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 * #(PLANT_Ω Q Q' b' i Ka) := by
    refine PLANT_p2_bad_B5 (Γ := ↥Ka) (Old := oldU Q O Xs)
      (fun _ : ↥Ka × Fin 13 => PLANT_J Q Q' b' i) (D := #(PLANT_J Q Q' b' i))
      (fun _ => le_rfl) hQ (fun κ : ↥Ka => (κ : ℕ)) val ?_ ?_ Bad ?_
    · intro z _ κ j
      change Q * PLANT_lab Ka z (κ, j.castSucc) = Q * z (κ, j)
      rw [PLANT_p2_lab_castSucc]
    · intro z hz κ
      have hz' : z ∈ PLANT_Ω Q Q' b' i Ka := hz
      have h := PLANT_p2_sum_le hK hz' κ
      change Q * PLANT_lab Ka z (κ, Fin.last 13) + Q * ∑ j, z (κ, j) = Q * (κ : ℕ)
      rw [PLANT_p2_lab_last, ← mul_add, Nat.sub_add_cancel h]
    · intro z hz
      rw [hBadDef] at hz
      exact mem_filter.mp hz
  have hJpos : 0 < #(PLANT_J Q Q' b' i) := by
    have a1 : 1 ≤ lo i := by
      unfold lo
      exact Nat.one_le_pow _ _ (by norm_num)
    omega
  refine ⟨Bad, ?_, ?_⟩
  · refine Nat.le_of_mul_le_mul_right ?_ hJpos
    calc 8 * #Bad * #(PLANT_J Q Q' b' i) = 8 * (#Bad * #(PLANT_J Q Q' b' i)) := by ring
      _ ≤ 8 * ((#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 * #(PLANT_Ω Q Q' b' i Ka)) :=
          Nat.mul_le_mul_left _ hcount
      _ = 8 * (#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 * #(PLANT_Ω Q Q' b' i Ka) := by
          ring
      _ ≤ #(PLANT_J Q Q' b' i) * #(PLANT_Ω Q Q' b' i Ka) := Nat.mul_le_mul_right _ hD
      _ = #(PLANT_Ω Q Q' b' i Ka) * #(PLANT_J Q Q' b' i) := by ring
  · intro z hz hzB
    have hcodes : B5 ((oldU Q O Xs : Set ℕ) ∪ Set.range (val z)) := by
      refine B5_of_codes (oldU Q O Xs) hB (val z) fun p p' hne heq => hzB ?_
      rw [hBadDef]
      exact mem_filter.mpr ⟨hz, p, p', hne, heq⟩
    refine hcodes.mono fun x hx => ?_
    rcases mem_union.mp (mem_coe.mp hx) with hx | hx
    · exact Or.inl (mem_coe.mpr (mem_union_left _ hx))
    · obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
      rcases mem_union.mp hg with hg | hg
      · exact Or.inl (mem_coe.mpr (mem_union_right _ (mem_image_of_mem (Q * ·) hg)))
      · unfold PLANT_P at hg
        obtain ⟨p, -, rfl⟩ := mem_image.mp hg
        exact Or.inr ⟨p, rfl⟩

end Erdos881No

end
