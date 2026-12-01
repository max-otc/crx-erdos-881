module

public import Erdos881.Core_stageC
/-! # Node stage_step, part 4: numeric facts -/

public section

open Finset

namespace Erdos881No

lemma stage_pow256 (i : ℕ) : 256 ^ i = 4 ^ i * 64 ^ i := by rw [← Nat.mul_pow]

lemma stage_pow4 (i : ℕ) : (4 ^ i) ^ 4 = 256 ^ i := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma stage_lt_pow {c : ℕ} (hc : 1 < c) (i : ℕ) : i < c ^ i := Nat.lt_pow_self hc

lemma stage_KE {m : ℕ} (hm : 256 ≤ m) : 256 * 64 ^ m ≤ 256 ^ m := by
  rw [stage_pow256]
  refine Nat.mul_le_mul_right _ ?_
  calc 256 = 4 ^ 4 := by norm_num
    _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma stage_card_oldU (Q : ℕ) (Old X : Finset ℕ) : #(oldU Q Old X) ≤ #Old + #X :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

lemma stage_num1 {a x m ia : ℕ} (h4 : 4 * a ≤ 256 ^ ia) (hia : ia ≤ m) (hm : 256 ≤ m)
    (hx : x ≤ 1600 * 64 ^ m) : 2 * (a + x) ≤ (4 ^ (m + 1)) ^ 4 := by
  rw [stage_pow4, pow_succ]
  have h1 := stage_KE hm
  have h2 : 256 ^ ia ≤ 256 ^ m := Nat.pow_le_pow_right (by norm_num) hia
  omega

lemma stage_num2 {a x₁ x₂ t m ia : ℕ} (h4 : 4 * a ≤ 256 ^ ia) (hia : ia ≤ m) (hm : 256 ≤ m)
    (hx₁ : x₁ ≤ 1600 * 64 ^ m) (hx₂ : x₂ ≤ 1520 * 64 ^ (m + 1)) (ht : t ≤ 2 ^ (m + 1)) :
    4 * (a + x₁ + x₂ + t) ≤ 256 ^ (m + 1 + 1) := by
  have h1 := stage_KE hm
  have h2 : 256 ^ ia ≤ 256 ^ m := Nat.pow_le_pow_right (by norm_num) hia
  have h3 : 2 ^ m ≤ 256 ^ m := Nat.pow_le_pow_left (by norm_num) m
  rw [pow_succ] at hx₂ ht
  rw [pow_succ, pow_succ]
  omega

lemma stage_num3 {a ia v : ℕ} (ha : 1 ≤ a) (h4 : 4 * a ≤ 256 ^ ia) (hia : 256 ≤ ia)
    (hv : lo ia ≤ v) : 64 * (a + a * a) ≤ v := by
  have h1 : 4 * a * (4 * a) ≤ 256 ^ ia * 256 ^ ia := Nat.mul_le_mul h4 h4
  have e1 : 4 * a * (4 * a) = 16 * (a * a) := by ring
  have h2 : a ≤ a * a := Nat.le_mul_of_pos_left a (by omega)
  have e2 : 256 ^ ia * 256 ^ ia = 4 ^ (8 * ia) := by
    rw [← Nat.mul_pow, pow_mul]
    norm_num
  have h3 : 16 * 4 ^ (8 * ia) ≤ lo ia := by
    unfold lo
    calc 16 * 4 ^ (8 * ia) = 4 ^ (8 * ia + 2) := by rw [pow_add]; ring
      _ ≤ 4 ^ (47 * ia) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma hi_unfold (i : ℕ) : hi i = 4 ^ 47 * lo i := rfl

lemma stage_lo_shift (j d : ℕ) : lo (j + d) = lo j * 4 ^ (47 * d) := by
  unfold lo
  rw [Nat.mul_add, pow_add]

lemma stage_le6 {a c q y : ℕ} (h : a < 4 * (q * (c * y))) : a ≤ 6 * c * (q * y) := by
  have e : 4 * (q * (c * y)) = 4 * (c * (q * y)) := by ring
  have e' : 6 * c * (q * y) = 6 * (c * (q * y)) := by ring
  rw [e']
  rw [e] at h
  omega

lemma stage_cancel {c p q x y : ℕ} (hp : 0 < p) (h : 3 * (p * (c * x)) < 4 * (q * (c * y))) :
    x ≤ 2 * q * y := by
  have e1 : 3 * (p * (c * x)) = c * (3 * (p * x)) := by ring
  have e2 : 4 * (q * (c * y)) = c * (4 * (q * y)) := by ring
  rw [e1, e2] at h
  have h1 : 3 * (p * x) < 4 * (q * y) := Nat.lt_of_mul_lt_mul_left h
  have h2 : x ≤ p * x := Nat.le_mul_of_pos_left _ hp
  have e3 : 2 * q * y = 2 * (q * y) := by ring
  rw [e3]
  omega

lemma stage_pow_ratio {q i j : ℕ} (hq : 0 < q) (hc : lo i ≤ 2 * q * lo j) :
    256 ^ i ≤ 2 * q * 256 ^ j := by
  rcases le_total i j with h | h
  · exact (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.le_mul_of_pos_left _ (by omega))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : 4 ^ (47 * d) ≤ 2 * q := by
      rw [stage_lo_shift, Nat.mul_comm (2 * q) (lo j)] at hc
      exact Nat.le_of_mul_le_mul_left hc (lo_pos j)
    have h2 : 256 ^ d ≤ 4 ^ (47 * d) := by
      have e : 256 ^ d = 4 ^ (4 * d) := by rw [pow_mul]; norm_num
      rw [e]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add, Nat.mul_comm (256 ^ j) (256 ^ d)]
    exact Nat.mul_le_mul_right _ (h2.trans h1)

/-- The level of the new state. -/
lemma stage_level {Q Q' i₂ : ℕ} (hQ : 0 < Q) (hQ' : 0 < Q') (hi4 : 4 * Q' ≤ i₂) :
    ∃ j, 4 * (Q' * lo j) ≤ 3 * (Q * hi i₂) ∧ 3 * (Q * hi i₂) ≤ 6 * 4 ^ 47 * (Q' * lo j) ∧
      256 ^ i₂ ≤ 2 * Q' * 256 ^ j := by
  classical
  have hex : ∃ j, 3 * (Q * hi i₂) < 4 * (Q' * lo j) := by
    refine ⟨3 * (Q * hi i₂), ?_⟩
    have h1 : 3 * (Q * hi i₂) < 2 ^ (3 * (Q * hi i₂)) := stage_lt_pow (by norm_num) _
    have h2 := two_pow_le_lo (3 * (Q * hi i₂))
    have h3 : lo (3 * (Q * hi i₂)) ≤ Q' * lo (3 * (Q * hi i₂)) := Nat.le_mul_of_pos_left _ hQ'
    omega
  obtain ⟨t, ht, hmin⟩ : ∃ t, 3 * (Q * hi i₂) < 4 * (Q' * lo t) ∧
      ∀ t' < t, ¬ 3 * (Q * hi i₂) < 4 * (Q' * lo t') :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t' h => Nat.find_min hex h⟩
  have hbig : 4 * Q' ≤ 3 * (Q * hi i₂) := by
    have h1 : i₂ < 2 ^ i₂ := stage_lt_pow (by norm_num) _
    have h2 := two_pow_le_lo i₂
    have h3 : lo i₂ ≤ hi i₂ := by rw [hi_eq]; exact lo_mono (Nat.le_succ i₂)
    have h4 : hi i₂ ≤ Q * hi i₂ := Nat.le_mul_of_pos_left _ hQ
    omega
  have ht0 : t ≠ 0 := by
    rintro rfl
    have : lo 0 = 1 := by simp [lo]
    rw [this] at ht
    omega
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have hj := not_lt.mp (hmin j (Nat.lt_succ_self j))
  have hs : lo (j + 1) = 4 ^ 47 * lo j := by rw [← hi_eq, hi]
  rw [hs] at ht
  refine ⟨j, hj, stage_le6 ht, stage_pow_ratio hQ' (stage_cancel (c := 4 ^ 47) hQ ?_)⟩
  rw [← hi_unfold]
  exact ht

/-- The size of the new set against the new level, and the new level is large. -/
lemma stage_num4 {e x i₁ i₂ j Q' : ℕ} (hQ' : 0 < Q') (he : 4 * e ≤ 256 ^ (i₁ + 1))
    (hx : x ≤ 1600 * 64 ^ i₂) (h : 256 ^ i₂ ≤ 2 * Q' * 256 ^ j)
    (hle₂ : i₁ + 1 + 25600 * Q' ≤ i₂) (hi₁ : 256 ≤ i₁) : 4 * (e + x) ≤ 256 ^ j ∧ 256 ≤ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i₁ + 1 ≤ i₂ by omega)
  have hd : 25600 * Q' ≤ d := by omega
  constructor
  · have h1 : 4 * Q' ≤ 256 ^ d := by
      have := stage_lt_pow (c := 256) (by norm_num) d
      omega
    have h2 : 25600 * Q' ≤ 4 ^ (i₁ + 1 + d) := by
      have := stage_lt_pow (c := 4) (by norm_num) (i₁ + 1 + d)
      omega
    have h3 : 256 ^ (i₁ + 1) * (4 * Q') ≤ 256 ^ (i₁ + 1 + d) := by
      rw [pow_add 256 (i₁ + 1) d]; exact Nat.mul_le_mul_left _ h1
    have h4 : 25600 * Q' * 64 ^ (i₁ + 1 + d) ≤ 256 ^ (i₁ + 1 + d) := by
      rw [stage_pow256]; exact Nat.mul_le_mul_right _ h2
    have h5 : 4 * e * (4 * Q') ≤ 256 ^ (i₁ + 1) * (4 * Q') := Nat.mul_le_mul_right _ he
    have h6 : 4 * x * (4 * Q') ≤ 25600 * Q' * 64 ^ (i₁ + 1 + d) := by
      calc 4 * x * (4 * Q') = 16 * Q' * x := by ring
        _ ≤ 16 * Q' * (1600 * 64 ^ (i₁ + 1 + d)) := Nat.mul_le_mul_left _ hx
        _ = 25600 * Q' * 64 ^ (i₁ + 1 + d) := by ring
    have h7 : 4 * (e + x) * (4 * Q') ≤ 2 * 256 ^ (i₁ + 1 + d) := by
      have e0 : 4 * (e + x) * (4 * Q') = 4 * e * (4 * Q') + 4 * x * (4 * Q') := by ring
      omega
    have h8 : 4 * (e + x) * (4 * Q') ≤ 256 ^ j * (4 * Q') := by
      have e1 : 2 * (2 * Q' * 256 ^ j) = 256 ^ j * (4 * Q') := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h8 (by omega)
  · by_contra hj
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show j ≤ i₁ + 1 + d by omega)
    rw [hc, pow_add, mul_comm] at h
    have h1 : 256 ^ c ≤ 2 * Q' := Nat.le_of_mul_le_mul_right h (by positivity)
    have h2 := stage_lt_pow (c := 256) (by norm_num) c
    omega

end Erdos881No

end
