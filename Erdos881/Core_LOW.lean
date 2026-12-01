module

public import Erdos881.Core17
/-!
# LOW: a run of levels with no forbidden targets

`LOW_run` applies `LEV` once per level `ia, ia + 1, …, ia + d` with `H = Ta = G = ∅`,
feeding `oldU Q Old X` of the levels done so far as the next `Old`.
-/

public section

open Finset

namespace Erdos881No

lemma LOW_hi_eq_lo_succ (i : ℕ) : hi i = lo (i + 1) := by
  unfold hi lo
  rw [show 47 * (i + 1) = 47 + 47 * i by ring, pow_add]

lemma LOW_lo_mono {i j : ℕ} (h : i ≤ j) : lo i ≤ lo j := by
  unfold lo
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma LOW_hi_mono {i j : ℕ} (h : i ≤ j) : hi i ≤ hi j := by
  unfold hi
  exact Nat.mul_le_mul_left _ (LOW_lo_mono h)

lemma LOW_oldU_union (Q : ℕ) (Old X Y : Finset ℕ) :
    oldU Q Old (X ∪ Y) = oldU Q (oldU Q Old X) Y := by
  simp [oldU, image_union, union_assoc]

lemma LOW_card_oldU (Q : ℕ) (Old X : Finset ℕ) : #(oldU Q Old X) ≤ #Old + #X := by
  unfold oldU
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

lemma LOW_pow4 (i : ℕ) : (4 ^ i) ^ 4 = 256 ^ i := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma LOW_forbFree_empty (G : Finset ℕ) : ForbFree ∅ ∅ G := by
  unfold ForbFree
  intro s _ _
  simp

/-- Levels `ia` to `ia + d`, with the geometric size bound `63 * #X ≤ 1520 * 64 ^ (ia + d + 1)`. -/
theorem LOW_run (h : LEVStmt) (Q Q' b' ia : ℕ) (Old : Finset ℕ)
    (hQ : 1 ≤ Q) (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q') (hC : C1 ≤ 2 ^ ia)
    (hB : B5 (Old : Set ℕ)) (hO : 4 * #Old ≤ 256 ^ ia) :
    ∀ d : ℕ, ∃ X : Finset ℕ, (∀ z ∈ X, lo ia < 64 * z ∧ z ≤ hi (ia + d) ∧ Al Q Q' b' z) ∧
      63 * #X ≤ 1520 * 64 ^ (ia + d + 1) ∧ B5 (oldU Q Old X : Set ℕ) ∧
      ∀ u, lo ia ≤ u → u ≤ hi (ia + d) → IsSum 16 (X : Set ℕ) u := by
  unfold LEVStmt at h
  have hc1 : 128 ≤ C1 := by unfold C1; norm_num
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    obtain ⟨X, hz, hc, hb, -, hcov⟩ := h Q Q' b' ia 0 ∅ ∅ Old ∅ hQ hcop hQ'
      (by simpa using hC) (by simp) (by simp) (by simp) hB (by rw [LOW_pow4]; omega) (by simp)
      (LOW_forbFree_empty ∅)
    refine ⟨X, hz, ?_, hb, fun u h1 h2 => hcov u h1 h2 (by simp)⟩
    rw [pow_succ]
    omega
  | succ d ih =>
    obtain ⟨X, hz, hc, hb, hcov⟩ := ih
    have e : ia + (d + 1) = ia + d + 1 := by omega
    rw [e]
    have hia : ia ≤ ia + d + 1 := by omega
    have hCi : C1 ≤ 2 ^ (ia + d + 1) := hC.trans (Nat.pow_le_pow_right (by norm_num) hia)
    have h24 : 2 ^ (ia + d + 1) ≤ 4 ^ (ia + d + 1) := Nat.pow_le_pow_left (by norm_num) _
    have h4 : 128 ≤ 4 ^ (ia + d + 1) := by omega
    have h5 : 128 * 64 ^ (ia + d + 1) ≤ 256 ^ (ia + d + 1) := by
      calc 128 * 64 ^ (ia + d + 1) ≤ 4 ^ (ia + d + 1) * 64 ^ (ia + d + 1) :=
            Nat.mul_le_mul_right _ h4
        _ = 256 ^ (ia + d + 1) := by rw [← mul_pow]; norm_num
    have h256 : 256 ^ ia ≤ 256 ^ (ia + d + 1) := Nat.pow_le_pow_right (by norm_num) hia
    have hcard := LOW_card_oldU Q Old X
    have hOld' : 2 * #(oldU Q Old X) ≤ (4 ^ (ia + d + 1)) ^ 4 := by
      rw [LOW_pow4]
      omega
    obtain ⟨Y, hzY, hcY, hbY, -, hcovY⟩ := h Q Q' b' (ia + d + 1) 0 ∅ ∅ (oldU Q Old X) ∅ hQ hcop
      hQ' (by simpa using hCi) (by simp) (by simp) (by simp) hb hOld' (by simp)
      (LOW_forbFree_empty ∅)
    refine ⟨X ∪ Y, ?_, ?_, ?_, ?_⟩
    · intro z hz'
      rcases mem_union.mp hz' with hzX | hzY'
      · obtain ⟨a1, a2, a3⟩ := hz z hzX
        exact ⟨a1, a2.trans (LOW_hi_mono (by omega)), a3⟩
      · obtain ⟨a1, a2, a3⟩ := hzY z hzY'
        exact ⟨(LOW_lo_mono hia).trans_lt a1, a2, a3⟩
    · have hu := card_union_le X Y
      rw [pow_succ]
      omega
    · rw [LOW_oldU_union]
      exact hbY
    · intro u h1 h2
      by_cases hu : u ≤ hi (ia + d)
      · exact IsSum.mono (coe_subset.mpr subset_union_left) (hcov u h1 hu)
      · have hlo : lo (ia + d + 1) ≤ u := by
          rw [← LOW_hi_eq_lo_succ]
          omega
        exact IsSum.mono (coe_subset.mpr subset_union_right) (hcovY u hlo h2 (by simp))

theorem LOW (h : LEVStmt) : LOWStmt := by
  unfold LOWStmt
  intro Q Q' b' ia ib Old hQ hcop hQ' hC hab hB hO
  obtain ⟨X, hz, hc, hb, hcov⟩ := LOW_run h Q Q' b' ia Old hQ hcop hQ' hC hB hO (ib - ia)
  have e : ia + (ib - ia) = ib := by omega
  rw [e] at hz hc hcov
  refine ⟨X, hz, ?_, hb, hcov⟩
  rw [pow_succ] at hc
  omega

end Erdos881No

end
