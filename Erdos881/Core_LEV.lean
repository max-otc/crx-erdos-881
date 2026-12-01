module

public import Erdos881.Core17
/-!
# LEV: one level from 95 phases

`LEV_iterate_phase` runs `N` phases in a row; `LEV` is `N = 95` at level `i`
(`A = 2 ^ i`, `T ^ 4 = (4 ^ i) ^ 4`, `K = 64 ^ i`).
-/

public section

namespace Erdos881No

open Finset

/-- `N` phases in a row. -/
theorem LEV_iterate_phase {R : ℕ → Prop} {Free : Finset ℕ → Prop} {Q A c cO cG N : ℕ}
    {Old G U₀ : Finset ℕ}
    (phase : ∀ Old' G' U : Finset ℕ, (∀ g ∈ G', Q * g ∈ Old') → B5 (Old' : Set ℕ) →
      #Old' ≤ cO → #G' ≤ cG → Free G' → U ⊆ U₀ →
      ∃ V W : Finset ℕ, (∀ z ∈ V, R z) ∧ #V ≤ c ∧ B5 (oldU Q Old' V : Set ℕ) ∧ Free (G' ∪ V) ∧
        W ⊆ U ∧ A * #W ≤ #U ∧ ∀ u ∈ U, u ∉ W → IsSum 16 (V : Set ℕ) u)
    (hGO : ∀ g ∈ G, Q * g ∈ Old) (hB : B5 (Old : Set ℕ)) (hO : #Old + N * c ≤ cO)
    (hF : Free G) (hG : #G + N * c ≤ cG) :
    ∀ j ≤ N, ∃ X W : Finset ℕ, (∀ z ∈ X, R z) ∧ #X ≤ j * c ∧ B5 (oldU Q Old X : Set ℕ) ∧
      Free (G ∪ X) ∧ W ⊆ U₀ ∧ A ^ j * #W ≤ #U₀ ∧
      ∀ u ∈ U₀, u ∉ W → IsSum 16 (X : Set ℕ) u := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨∅, U₀, by simp, by simp, ?_, by simpa using hF, subset_rfl, by simp, ?_⟩
    · have e : oldU Q Old ∅ = Old := by simp [oldU]
      rw [e]
      exact hB
    · intro u hu hu'
      exact absurd hu hu'
  | succ j ih =>
    intro hj
    obtain ⟨X, W, hXR, hXc, hXB, hXF, hWU, hWc, hXs⟩ := ih (Nat.le_of_succ_le hj)
    have hXN : #X ≤ N * c := hXc.trans (Nat.mul_le_mul_right c (Nat.le_of_succ_le hj))
    have h1 : ∀ g ∈ G ∪ X, Q * g ∈ oldU Q Old X := by
      intro g hg
      rcases mem_union.1 hg with hg | hg
      · exact mem_union_left _ (hGO g hg)
      · exact mem_union_right _ (mem_image_of_mem (Q * ·) hg)
    have h2 : #(oldU Q Old X) ≤ cO := by
      have a1 : #(oldU Q Old X) ≤ #Old + #(X.image (Q * ·)) := card_union_le _ _
      have a2 : #(X.image (Q * ·)) ≤ #X := card_image_le
      exact (a1.trans (Nat.add_le_add_left (a2.trans hXN) _)).trans hO
    have h3 : #(G ∪ X) ≤ cG :=
      ((card_union_le _ _).trans (Nat.add_le_add_left hXN _)).trans hG
    obtain ⟨V, W', hVR, hVc, hVB, hVF, hW', hW'c, hVs⟩ :=
      phase (oldU Q Old X) (G ∪ X) W h1 hXB h2 h3 hXF hWU
    refine ⟨X ∪ V, W', ?_, ?_, ?_, ?_, hW'.trans hWU, ?_, ?_⟩
    · intro z hz
      rcases mem_union.1 hz with hz | hz
      · exact hXR z hz
      · exact hVR z hz
    · calc #(X ∪ V) ≤ #X + #V := card_union_le _ _
        _ ≤ j * c + c := Nat.add_le_add hXc hVc
        _ = (j + 1) * c := by ring
    · have e : oldU Q Old (X ∪ V) = oldU Q (oldU Q Old X) V := by
        simp only [oldU, image_union, union_assoc]
      rw [e]
      exact hVB
    · rw [← union_assoc]
      exact hVF
    · calc A ^ (j + 1) * #W' = A ^ j * (A * #W') := by ring
        _ ≤ A ^ j * #W := Nat.mul_le_mul_left _ hW'c
        _ ≤ #U₀ := hWc
    · intro u hu hu'
      by_cases huW : u ∈ W
      · exact IsSum.mono (by rw [coe_union]; exact Set.subset_union_right) (hVs u huW hu')
      · exact IsSum.mono (by rw [coe_union]; exact Set.subset_union_left) (hXs u hu huW)

/-- LEV: 95 phases at level `i`. -/
theorem LEV (h : BELStmt) : LEVStmt := by
  intro Q Q' b' i S0 H Ta Old G hQ hcop hQ' hC hH hTa hGO hB hO hG hF
  have hi256 : 256 ≤ i := by
    have a1 : C1 ≤ 2 ^ i := (Nat.le_mul_of_pos_right C1 (Nat.succ_pos S0)).trans hC
    have a2 : (2 : ℕ) ^ 256 ≤ 2 ^ i := a1
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 a2
  have hP : 3040 * 64 ^ i ≤ (4 ^ i) ^ 4 := by
    have e : ((4 : ℕ) ^ i) ^ 4 = 4 ^ i * 64 ^ i := by
      have e1 : (64 : ℕ) ^ i = (4 ^ i) ^ 3 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [e1]
      ring
    have h4 : (3040 : ℕ) ≤ 4 ^ i :=
      le_trans (by norm_num : (3040 : ℕ) ≤ 4 ^ 6)
        (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hi256))
    rw [e]
    exact Nat.mul_le_mul_right _ h4
  have hloT : 1 ≤ lo i := by
    unfold lo
    exact Nat.one_le_pow _ _ (by norm_num)
  have hO1 : #Old + 95 * (16 * 64 ^ i) ≤ (4 ^ i) ^ 4 := by
    first | omega | linarith
  have hG1 : #G + 95 * (16 * 64 ^ i) ≤ 3040 * 64 ^ i := by
    first | omega | linarith
  obtain ⟨X, W, hXR, hXc, hXB, hXF, -, hWc, hXs⟩ :=
    LEV_iterate_phase (R := fun z => lo i < 64 * z ∧ z ≤ hi i ∧ Al Q Q' b' z)
      (Free := ForbFree H Ta) (Q := Q) (A := 2 ^ i) (c := 16 * 64 ^ i) (cO := (4 ^ i) ^ 4)
      (cG := 3040 * 64 ^ i) (N := 95) (Old := Old) (G := G) (U₀ := Icc (lo i) (hi i) \ H)
      (fun Old' G' U h1 h2 h3 h4 h5 h6 =>
        h Q Q' b' i S0 H Ta Old' G' U hQ hcop hQ' hC hH hTa h1 h2 h3 h4 h5 (fun u hu => by
          have hu' := h6 hu
          rw [mem_sdiff, mem_Icc] at hu'
          exact ⟨hu'.1.1, hu'.1.2, hu'.2⟩))
      hGO hB hO1 hF hG1 95 le_rfl
  refine ⟨X, hXR, hXc.trans (by first | omega | linarith), hXB, hXF, ?_⟩
  have hW : W = ∅ := by
    by_contra hne
    have hpos : 0 < #W := card_pos.2 (nonempty_iff_ne_empty.2 hne)
    have hU : #(Icc (lo i) (hi i) \ H) ≤ hi i := by
      calc #(Icc (lo i) (hi i) \ H) ≤ #(Icc (lo i) (hi i)) := card_le_card sdiff_subset
        _ = hi i + 1 - lo i := Nat.card_Icc _ _
        _ ≤ hi i + 1 - 1 := Nat.sub_le_sub_left hloT _
        _ = hi i := Nat.add_sub_cancel _ _
    have hlt : hi i < (2 ^ i) ^ 95 := by
      have e1 : hi i = 2 ^ (94 * (i + 1)) := by
        have e0 : hi i = 4 ^ (47 * (i + 1)) := by
          unfold hi lo
          rw [← pow_add]
          congr 1
          ring
        rw [e0, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        ring
      rw [e1, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hge : (2 ^ i) ^ 95 ≤ (2 ^ i) ^ 95 * #W := Nat.le_mul_of_pos_right _ hpos
    exact absurd (hge.trans (hWc.trans hU)) (not_le.2 hlt)
  intro u h1 h2 hu
  exact hXs u (mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hu⟩) (by simp [hW])

end Erdos881No

end
