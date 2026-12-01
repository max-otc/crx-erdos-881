module

public import Erdos881.Core_PLANT_defs
public import Erdos881.Core_PLANT_p2
public import Erdos881.Core_PLANT_p3
/-!
# PLANT: part 1 and the assembly

`PLANT_p1`: `PLANT_J` holds at least `lo / 4` values, and label 13 of every group is allowed
outside a bad set of at most `#Ω / 8` (L3 per group). `PLANT_of_parts` picks a labeling outside
the three bad sets of parts 1, 2, 3 and plants `P = PLANT_P Ka z`.
-/

public section

open Finset

namespace Erdos881No

lemma PLANT_mem_J {Q Q' b' i z : ℕ} :
    z ∈ PLANT_J Q Q' b' i ↔ (4 * lo i < z ∧ z ≤ 4 * lo i + lo i / 2) ∧ Al Q Q' b' z := by
  unfold PLANT_J Al
  rw [mem_filter, mem_Ioc]

lemma PLANT_mem_Ω {Q Q' b' i : ℕ} {Ka : Finset ℕ} {z : ↥Ka × Fin 13 → ℕ} :
    z ∈ PLANT_Ω Q Q' b' i Ka ↔ ∀ p, z p ∈ PLANT_J Q Q' b' i := by
  unfold PLANT_Ω
  exact Fintype.mem_piFinset

lemma PLANT_mem_P {Ka : Finset ℕ} {z : ↥Ka × Fin 13 → ℕ} {x : ℕ} :
    x ∈ PLANT_P Ka z ↔ ∃ q, PLANT_lab Ka z q = x := by
  unfold PLANT_P
  simp

lemma PLANT_sum_bounds {Q Q' b' i : ℕ} {Ka : Finset ℕ} {z : ↥Ka × Fin 13 → ℕ}
    (hz : z ∈ PLANT_Ω Q Q' b' i Ka) (κ : ↥Ka) :
    52 * lo i < ∑ j, z (κ, j) ∧ 2 * ∑ j, z (κ, j) ≤ 117 * lo i := by
  have h : ∀ j, 4 * lo i < z (κ, j) ∧ z (κ, j) ≤ 4 * lo i + lo i / 2 := fun j =>
    (PLANT_mem_J.mp (PLANT_mem_Ω.mp hz (κ, j))).1
  have h1 : ∑ _j : Fin 13, 4 * lo i < ∑ j, z (κ, j) :=
    sum_lt_sum_of_nonempty univ_nonempty fun j _ => (h j).1
  have h2 : ∑ j, z (κ, j) ≤ ∑ _j : Fin 13, (4 * lo i + lo i / 2) :=
    sum_le_sum fun j _ => (h j).2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
  constructor <;> omega

lemma PLANT_lab_cast (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (κ : ↥Ka) (j : Fin 13) :
    PLANT_lab Ka z (κ, j.castSucc) = z (κ, j) := by
  unfold PLANT_lab
  first
  | exact dif_pos j.isLt
  | simp

lemma PLANT_lab_last (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (κ : ↥Ka) :
    PLANT_lab Ka z (κ, Fin.last 13) = (κ : ℕ) - ∑ j, z (κ, j) := by
  unfold PLANT_lab
  first
  | exact dif_neg (by simp)
  | simp

lemma PLANT_lab_range {Q Q' b' i : ℕ} {Ka : Finset ℕ} {z : ↥Ka × Fin 13 → ℕ}
    (hz : z ∈ PLANT_Ω Q Q' b' i Ka)
    (hκ : ∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i) (hlo : 0 < lo i)
    (q : ↥Ka × Fin 14) :
    4 * lo i < PLANT_lab Ka z q ∧ PLANT_lab Ka z q ≤ 13 * lo i := by
  unfold PLANT_lab
  split_ifs with h
  · have h1 := (PLANT_mem_J.mp (PLANT_mem_Ω.mp hz (q.1, ⟨q.2, h⟩))).1
    omega
  · have h1 := PLANT_sum_bounds hz q.1
    have h2 := hκ q.1.1 q.1.2
    omega

/-! ## Residue classes in an interval (copies of `bel_class_card`, `bel_al_card`) -/

lemma PLANT_dvd {Q Q' x y : ℕ} (hcop : Nat.Coprime Q Q') (h : Q * x ≡ Q * y [MOD Q']) :
    (Q' : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
  have h1 : x ≡ y [MOD Q'] := Nat.ModEq.cancel_left_of_coprime hcop.symm h
  exact Nat.modEq_iff_dvd.mp h1.symm

lemma PLANT_class_card (a b q' : ℕ) (hq : 0 < q') (t₀ : ℕ) :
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

lemma PLANT_al_card {Q Q' b' a b : ℕ} (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q')
    (hab : 4 ≤ b - a) (S : Finset ℕ) (hS : ∀ z, z ∈ S ↔ (a < z ∧ z ≤ b) ∧ Al Q Q' b' z) :
    b - a ≤ 2 * #S := by
  have hcompl : #(Ioc a b \ S) ≤ (b - a) / Q' + 1 := by
    rcases (Ioc a b \ S).eq_empty_or_nonempty with h0 | ⟨z0, hz0⟩
    · rw [h0]; simp
    · refine (card_le_card fun z hz => ?_).trans (PLANT_class_card a b Q' (by omega) z0)
      have key : ∀ x ∈ Ioc a b \ S, Q * x ≡ b' [MOD Q'] := fun x hx => by
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
        by_contra hne
        exact h2 ((hS x).mpr ⟨mem_Ioc.mp h1, hne⟩)
      exact mem_filter.mpr ⟨(mem_sdiff.mp hz).1, PLANT_dvd hcop ((key z hz).trans (key z0 hz0).symm)⟩
  have hsub : S ⊆ Ioc a b := fun z hz => mem_Ioc.mpr ((hS z).mp hz).1
  have hc : #(Ioc a b \ S) + #S = b - a := by
    rw [card_sdiff_add_card_eq_card hsub, Nat.card_Ioc]
  have hdiv : (b - a) / Q' ≤ (b - a) / 1024 := Nat.div_le_div_left hQ' (by norm_num)
  omega

/-! ## Part 1 -/

/-- L3 for one group: label 13 of group `κ` is not allowed for few labelings. -/
lemma PLANT_al_count {Q Q' b' i : ℕ} {Ka : Finset ℕ} (hcop : Nat.Coprime Q Q') (hQ' : 0 < Q')
    (hκ : ∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i) (κ : ↥Ka) :
    #((PLANT_Ω Q Q' b' i Ka).filter fun z => Q * ((κ : ℕ) - ∑ j, z (κ, j)) ≡ b' [MOD Q']) *
      #(PLANT_J Q Q' b' i) ≤ (lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka) := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hc : ∀ t₀ : ℕ, #((PLANT_J Q Q' b' i).filter fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤
      lo i / 2 / Q' + 1 := fun t₀ => by
    have h := PLANT_class_card (4 * lo i) (4 * lo i + lo i / 2) Q' hQ' t₀
    rw [Nat.add_sub_cancel_left] at h
    refine le_trans (card_le_card fun t ht => ?_) h
    rw [mem_filter] at ht ⊢
    exact ⟨mem_Ioc.mpr (PLANT_mem_J.mp ht.1).1, ht.2⟩
  have hL3 := card_congr_mul_le (fun _ : ↥Ka × Fin 13 => PLANT_J Q Q' b' i)
    (fun p => if p.1 = κ then (1 : ℤ) else 0) (a := (κ, 0)) (Or.inl (by simp)) Q'
    (lo i / 2 / Q' + 1) (((κ : ℕ) : ℤ) - u * (b' : ℤ)) hc
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun z hz => ?_)) hL3
  rw [mem_filter] at hz ⊢
  obtain ⟨hzΩ, hmod⟩ := hz
  refine ⟨hzΩ, ?_⟩
  have hS := PLANT_sum_bounds hzΩ κ
  have hκ1 := (hκ κ.1 κ.2).1
  have hle : ∑ j, z (κ, j) ≤ (κ : ℕ) := by omega
  have hd := Nat.modEq_iff_dvd.mp hmod
  rw [Nat.cast_mul, Nat.cast_sub hle] at hd
  have hα : ∑ p : ↥Ka × Fin 13, (if p.1 = κ then (1 : ℤ) else 0) * (z p : ℤ) =
      ((∑ j, z (κ, j) : ℕ) : ℤ) := by
    rw [Fintype.sum_prod_type, Nat.cast_sum, sum_eq_single κ]
    · simp
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (mem_univ κ) h
  show (Q' : ℤ) ∣ ∑ p : ↥Ka × Fin 13, (if p.1 = κ then (1 : ℤ) else 0) * (z p : ℤ) -
    (((κ : ℕ) : ℤ) - u * (b' : ℤ))
  rw [hα]
  have e : ((∑ j, z (κ, j) : ℕ) : ℤ) - (((κ : ℕ) : ℤ) - u * (b' : ℤ)) =
      u * ((b' : ℤ) - (Q : ℤ) * (((κ : ℕ) : ℤ) - ((∑ j, z (κ, j) : ℕ) : ℤ))) -
        (Q' : ℤ) * (v * (((κ : ℕ) : ℤ) - ((∑ j, z (κ, j) : ℕ) : ℤ))) := by
    linear_combination (((κ : ℕ) : ℤ) - ((∑ j, z (κ, j) : ℕ) : ℤ)) * huv
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)

theorem PLANT_p1 : PLANT_P1Stmt := by
  intro Q Q' b' i Ka hQ hcop hQ' hKa hC1 hκ
  have hC : C1 = 2 ^ 256 := rfl
  rw [hC] at hC1
  have h2i : 0 < 2 ^ i := by positivity
  have hKa2 : #Ka < 2 ^ i :=
    lt_of_lt_of_le (by omega) (le_trans (Nat.le_mul_of_pos_left (1 + #Ka)
      (show 0 < 2 ^ 256 by positivity)) hC1)
  have hi : 256 ≤ i :=
    (Nat.pow_le_pow_iff_right (by norm_num)).1
      (le_trans (Nat.le_mul_of_pos_right (2 ^ 256) (by omega)) hC1)
  have hL : lo i = 2 ^ (94 * i) := by
    unfold lo
    rw [show 94 * i = 2 * (47 * i) by ring, pow_mul (2 : ℕ) 2 (47 * i)]
    first
    | rfl
    | norm_num
  have hLeven : 2 * (lo i / 2) = lo i := by
    rw [hL]
    exact Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  have hbig : 128 * 2 ^ i ≤ lo i := by
    rw [hL]
    calc 128 * 2 ^ i = 2 ^ (i + 7) := by ring
      _ ≤ 2 ^ (94 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJ : lo i ≤ 4 * #(PLANT_J Q Q' b' i) := by
    have h := PLANT_al_card (a := 4 * lo i) (b := 4 * lo i + lo i / 2) hcop hQ' (by omega)
      (PLANT_J Q Q' b' i) fun z => PLANT_mem_J
    omega
  have hJpos : 0 < #(PLANT_J Q Q' b' i) := by omega
  let Bk : ↥Ka → Finset (↥Ka × Fin 13 → ℕ) := fun κ =>
    (PLANT_Ω Q Q' b' i Ka).filter fun z => Q * ((κ : ℕ) - ∑ j, z (κ, j)) ≡ b' [MOD Q']
  refine ⟨hJ, univ.biUnion Bk, ?_, ?_⟩
  · have hcount : #(univ.biUnion Bk) * #(PLANT_J Q Q' b' i) ≤
        #Ka * ((lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka)) :=
      calc #(univ.biUnion Bk) * #(PLANT_J Q Q' b' i)
          ≤ (∑ κ, #(Bk κ)) * #(PLANT_J Q Q' b' i) := Nat.mul_le_mul_right _ card_biUnion_le
        _ = ∑ κ, #(Bk κ) * #(PLANT_J Q Q' b' i) := sum_mul _ _ _
        _ ≤ ∑ _κ : ↥Ka, (lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka) :=
          sum_le_sum fun κ _ => PLANT_al_count hcop (by omega) hκ κ
        _ = #Ka * ((lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka)) := by
          rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
    have hA1 : lo i / 2 / Q' * Q' ≤ lo i / 2 := Nat.div_mul_le_self _ _
    have hA2 : 64 * #Ka * (lo i / 2 / Q') ≤ Q' * (lo i / 2 / Q') := Nat.mul_le_mul_right _ hKa
    have hcJ : 8 * #Ka * (lo i / 2 / Q' + 1) ≤ #(PLANT_J Q Q' b' i) := by
      first
      | linarith
      | nlinarith
    refine Nat.le_of_mul_le_mul_right (c := #(PLANT_J Q Q' b' i)) ?_ hJpos
    calc 8 * #(univ.biUnion Bk) * #(PLANT_J Q Q' b' i)
        = 8 * (#(univ.biUnion Bk) * #(PLANT_J Q Q' b' i)) := by ring
      _ ≤ 8 * (#Ka * ((lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka))) :=
        Nat.mul_le_mul_left _ hcount
      _ = 8 * #Ka * (lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka) := by ring
      _ ≤ #(PLANT_J Q Q' b' i) * #(PLANT_Ω Q Q' b' i Ka) := Nat.mul_le_mul_right _ hcJ
      _ = #(PLANT_Ω Q Q' b' i Ka) * #(PLANT_J Q Q' b' i) := mul_comm _ _
  · intro z hz hzB p
    unfold PLANT_lab Al
    split_ifs with h
    · exact (PLANT_mem_J.mp (PLANT_mem_Ω.mp hz (p.1, ⟨p.2, h⟩))).2
    · intro hmod
      exact hzB (mem_biUnion.mpr ⟨p.1, mem_univ _, mem_filter.mpr ⟨hz, hmod⟩⟩)

/-! ## Assembly -/

theorem PLANT_of_parts (h2 : PLANT_P2Stmt) (h3 : PLANT_P3Stmt) : PLANTStmt := by
  intro Q Q' b b' v n i O Xs Ka hQ hcop hQ' hKa hC1 hOv hbO hb0 hbQ hnb huniq hB5 hXs hn hR4
  have hκ : ∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i := fun κ h =>
    ⟨(hR4 κ h).1, (hR4 κ h).2.1⟩
  have hC1' : C1 * (1 + #Ka) ≤ 2 ^ i := by
    refine le_trans (Nat.mul_le_mul_left _ ?_) hC1
    calc 1 + #Ka ≤ (1 + #Ka) ^ 16 := Nat.le_self_pow (by norm_num) _
      _ ≤ (1 + #O) ^ 18 * (1 + #Ka) ^ 16 := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨hJ, B1, hB1, hgood1⟩ := PLANT_p1 Q Q' b' i Ka hQ hcop hQ' hKa hC1' hκ
  obtain ⟨B2, hB2, hgood2⟩ := h2 Q Q' b' i O Xs Ka hQ hC1 hXs hB5 hκ hJ
  obtain ⟨B3, hB3, hgood3⟩ := h3 Q Q' b b' n i O Xs Ka hQ hC1 hbO hb0 hbQ hnb huniq hXs hn hR4 hJ
  have hlo : 0 < lo i := by unfold lo; positivity
  have hJpos : 0 < #(PLANT_J Q Q' b' i) := by omega
  obtain ⟨j0, hj0⟩ := card_pos.mp hJpos
  have hz0 : (fun _ : ↥Ka × Fin 13 => j0) ∈ PLANT_Ω Q Q' b' i Ka := PLANT_mem_Ω.mpr fun _ => hj0
  have hΩpos : 0 < #(PLANT_Ω Q Q' b' i Ka) := card_pos.mpr ⟨_, hz0⟩
  obtain ⟨z, hzΩ, hz1, hz2, hz3⟩ :
      ∃ z ∈ PLANT_Ω Q Q' b' i Ka, z ∉ B1 ∧ z ∉ B2 ∧ z ∉ B3 := by
    by_contra hcon
    have hsub : PLANT_Ω Q Q' b' i Ka ⊆ B1 ∪ B2 ∪ B3 := fun z hz => by
      by_contra hn
      simp only [mem_union, not_or] at hn
      exact hcon ⟨z, hz, hn.1.1, hn.1.2, hn.2⟩
    have h0 := card_le_card hsub
    have h1 := card_union_le (B1 ∪ B2) B3
    have h2 := card_union_le B1 B2
    omega
  refine ⟨PLANT_P Ka z, ?_, ?_, ?_, hgood2 z hzΩ hz2, hgood3 z hzΩ hz3⟩
  · intro x hx
    obtain ⟨q, rfl⟩ := PLANT_mem_P.mp hx
    exact ⟨(PLANT_lab_range hzΩ hκ hlo q).1, (PLANT_lab_range hzΩ hκ hlo q).2,
      hgood1 z hzΩ hz1 q⟩
  · calc #(PLANT_P Ka z) ≤ #(univ : Finset (↥Ka × Fin 14)) := card_image_le
      _ = 14 * #Ka := by
        rw [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
  · intro κ hκm
    refine ⟨fun j => PLANT_lab Ka z (⟨κ, hκm⟩, j), fun j => ?_, ?_⟩
    · exact mem_coe.mpr (PLANT_mem_P.mpr ⟨_, rfl⟩)
    · rw [Fin.sum_univ_castSucc]
      simp only [PLANT_lab_cast, PLANT_lab_last, Subtype.coe_mk]
      have h1 := PLANT_sum_bounds hzΩ ⟨κ, hκm⟩
      have h2 := hκ κ hκm
      omega

theorem PLANT : PLANTStmt := PLANT_of_parts PLANT_p2 PLANT_p3

end Erdos881No

end
