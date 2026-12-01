module

public import Erdos881.Core17
/-! # Node `start_state`: translators and the start -/

public section

open Finset

namespace Erdos881No

/-- One round of translators: a new element in every class of `R`, above `N`, and B5 is kept. -/
theorem start_state_exists_translators_round {Old : Finset ℕ} (hOld : B5 (Old : Set ℕ)) {Q : ℕ} (hQ : 0 < Q)
    (N : ℕ) (R : Finset ℕ) :
    ∃ Tr : Finset ℕ, (∀ r ∈ R, ∃ g ∈ Tr, g % Q = r % Q) ∧ (∀ x ∈ Tr, N < x) ∧
      (∀ x ∈ Tr, ∃ r ∈ R, x % Q = r % Q) ∧ #Tr ≤ #R ∧
      B5 ((Old : Set ℕ) ∪ (Tr : Set ℕ)) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp, by simp, by simpa using hOld⟩
  | insert r R hr ih =>
    obtain ⟨Tr, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ (Old : Set ℕ) ∪ (Tr : Set ℕ), x ≤ M := by
      refine ⟨(Old ∪ Tr).sup id, fun x hx => ?_⟩
      have hx' : x ∈ Old ∪ Tr := by
        rcases hx with hx | hx
        · exact mem_union_left _ (mem_coe.mp hx)
        · exact mem_union_right _ (mem_coe.mp hx)
      exact Finset.le_sup (f := id) hx'
    obtain ⟨w, hw⟩ : ∃ w : ℕ, w = r + Q * (N + 5 * M + 1) := ⟨_, rfl⟩
    have hQ1 : N + 5 * M + 1 ≤ Q * (N + 5 * M + 1) := Nat.le_mul_of_pos_left _ hQ
    have hwN : N + 5 * M + 1 ≤ w := by rw [hw]; exact hQ1.trans (Nat.le_add_left _ _)
    have hwmod : w % Q = r % Q := by rw [hw, Nat.add_mul_mod_self_left]
    refine ⟨insert w Tr, ?_, ?_, ?_, ?_, ?_⟩
    · intro r' hr'
      rcases mem_insert.mp hr' with h | h
      · exact ⟨w, mem_insert_self _ _, by rw [h, hwmod]⟩
      · obtain ⟨g, hg, e⟩ := h1 r' h
        exact ⟨g, mem_insert_of_mem hg, e⟩
    · intro x hx
      rcases mem_insert.mp hx with h | h
      · omega
      · exact h2 x h
    · intro x hx
      rcases mem_insert.mp hx with h | h
      · exact ⟨r, mem_insert_self _ _, by rw [h, hwmod]⟩
      · obtain ⟨r', hr', e⟩ := h3 x h
        exact ⟨r', mem_insert_of_mem hr', e⟩
    · rw [card_insert_of_notMem hr]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right h4 1)
    · rw [coe_insert, Set.union_insert]
      exact h5.insert_large (by omega) fun x hx => by have := hM x hx; omega

/-- Translators: two new elements in every class `r ≠ b` below `Q`, none in the class of `b`. -/
theorem start_state_exists_translators {Old : Finset ℕ} (hOld : B5 (Old : Set ℕ)) {Q : ℕ} (hQ : 0 < Q)
    (b N : ℕ) :
    ∃ Tr : Finset ℕ, (∀ r < Q, r ≠ b → ∃ g ∈ Tr, ∃ g' ∈ Tr, g ≠ g' ∧ g % Q = r ∧ g' % Q = r) ∧
      (∀ x ∈ Tr, N < x) ∧ (∀ x ∈ Tr, x % Q ≠ b) ∧ #Tr ≤ 2 * Q ∧
      B5 ((Old : Set ℕ) ∪ (Tr : Set ℕ)) := by
  classical
  let R : Finset ℕ := (range Q).erase b
  have hR : #R ≤ Q := (card_le_card (erase_subset _ _)).trans (card_range Q).le
  have hRmem : ∀ r, r ∈ R ↔ r ≠ b ∧ r < Q := fun r => by simp only [R, mem_erase, mem_range]
  obtain ⟨T1, a1, a2, a3, a4, a5⟩ := start_state_exists_translators_round hOld hQ N R
  have hOld1 : B5 ((Old ∪ T1 : Finset ℕ) : Set ℕ) := by rw [coe_union]; exact a5
  obtain ⟨T2, c1, c2, c3, c4, c5⟩ := start_state_exists_translators_round hOld1 hQ (max N (T1.sup id)) R
  have hmod : ∀ r, r < Q → r % Q = r := fun r hr => Nat.mod_eq_of_lt hr
  refine ⟨T1 ∪ T2, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr hrb
    obtain ⟨g, hg, e⟩ := a1 r ((hRmem r).mpr ⟨hrb, hr⟩)
    obtain ⟨g', hg', e'⟩ := c1 r ((hRmem r).mpr ⟨hrb, hr⟩)
    refine ⟨g, mem_union_left _ hg, g', mem_union_right _ hg', ?_, e.trans (hmod r hr),
      e'.trans (hmod r hr)⟩
    have h1 : g ≤ T1.sup id := Finset.le_sup (f := id) hg
    have h2 := c2 g' hg'
    have h3 := (le_max_right N (T1.sup id))
    exact (h1.trans_lt (h3.trans_lt h2)).ne
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact a2 x h
    · exact (le_max_left _ _).trans_lt (c2 x h)
  · intro x hx
    obtain ⟨r, hrR, e⟩ : ∃ r ∈ R, x % Q = r % Q := by
      rcases mem_union.mp hx with h | h
      · exact a3 x h
      · exact c3 x h
    obtain ⟨hrb, hrQ⟩ := (hRmem r).mp hrR
    rw [e, hmod r hrQ]
    exact hrb
  · calc #(T1 ∪ T2) ≤ #T1 + #T2 := card_union_le _ _
      _ ≤ 2 * Q := by omega
  · have hset : (Old : Set ℕ) ∪ ((T1 ∪ T2 : Finset ℕ) : Set ℕ) =
        ((Old ∪ T1 : Finset ℕ) : Set ℕ) ∪ (T2 : Set ℕ) := by
      rw [coe_union, coe_union, Set.union_assoc]
    rw [hset]
    exact c5

/-- `{0, 1}` is B5. -/
theorem start_state_B5_zero_one : B5 (({0, 1} : Finset ℕ) : Set ℕ) := by
  have key : ∀ s : Multiset ℕ, (∀ x ∈ s, x ∈ (({0, 1} : Finset ℕ) : Set ℕ) ∧ x ≠ 0) →
      s = Multiset.replicate s.card 1 := by
    intro s hs
    refine Multiset.eq_replicate_card.mpr fun x hx => ?_
    obtain ⟨h1, h2⟩ := hs x hx
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1.resolve_left h2
  intro s t hs ht _ _ hst
  have es := key s hs
  have et := key t ht
  have hc : s.card = t.card := by
    have h1 : s.sum = s.card := by
      conv_lhs => rw [es]
      simp
    have h2 : t.sum = t.card := by
      conv_lhs => rw [et]
      simp
    omega
  exact es.trans ((congrArg (Multiset.replicate · 1) hc).trans et.symm)

lemma start_state_isSum_succ {h n : ℕ} {S : Set ℕ} (h0 : 0 ∈ S) (hs : IsSum h S n) :
    IsSum (h + 1) S n := by
  obtain ⟨f, hf, hn⟩ := hs
  refine ⟨Fin.cons (α := fun _ => ℕ) 0 f, fun i => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · simpa using hf j
  · rw [Fin.sum_univ_succ]
    simpa using hn

lemma start_state_hi_eq (i : ℕ) : hi i = 4 ^ (47 * i + 47) := by
  unfold hi lo
  rw [← pow_add, Nat.add_comm]

lemma start_state_lo_le (i : ℕ) : 4 * (1024 * lo i) ≤ 3 * hi i := by
  have h1 : 4 * (1024 * lo i) = 4096 * lo i := by ring
  have h2 : 3 * hi i = 3 * 4 ^ 47 * lo i := by unfold hi; ring
  rw [h1, h2]
  exact Nat.mul_le_mul_right _ (by norm_num)

lemma start_state_v_le (i : ℕ) : 3 * hi i ≤ 6 * 4 ^ 47 * (1024 * lo i) := by
  have h1 : 3 * hi i = 3 * 4 ^ 47 * lo i := by unfold hi; ring
  have h2 : 6 * 4 ^ 47 * (1024 * lo i) = 6 * 4 ^ 47 * 1024 * lo i := by ring
  rw [h1, h2]
  exact Nat.mul_le_mul_right _ (by norm_num)

lemma start_state_card {i m : ℕ} (hi7 : 7 ≤ i) (hm : m ≤ 2050 + 1600 * 64 ^ i) : 4 * m ≤ 256 ^ i := by
  have h1 : (256 : ℕ) ^ i = 4 ^ i * 64 ^ i := by
    rw [show (256 : ℕ) = 4 * 64 from rfl, mul_pow]
  have h2 : (16384 : ℕ) ≤ 4 ^ i :=
    le_trans (by norm_num : (16384 : ℕ) ≤ 4 ^ 7) (Nat.pow_le_pow_right (by norm_num) hi7)
  have h3 : 0 < (64 : ℕ) ^ i := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have h4 : 16384 * (64 : ℕ) ^ i ≤ 4 ^ i * 64 ^ i := Nat.mul_le_mul_right _ h2
  calc 4 * m ≤ 4 * (2050 + 1600 * 64 ^ i) := Nat.mul_le_mul_left 4 hm
    _ ≤ 16384 * 64 ^ i := by omega
    _ ≤ 4 ^ i * 64 ^ i := h4
    _ = 256 ^ i := h1.symm

lemma start_state_four_mul_le_hi {x i : ℕ} (h : x ≤ i) : 4 * x ≤ hi i := by
  have h1 : x < 4 ^ x := Nat.lt_pow_self (by norm_num)
  have h2 : (4 : ℕ) ^ (x + 1) ≤ 4 ^ (47 * i + 47) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (4 : ℕ) ^ (x + 1) = 4 * 4 ^ x := by rw [pow_succ, Nat.mul_comm]
  rw [start_state_hi_eq]
  rw [h3] at h2
  exact le_trans (Nat.mul_le_mul_left 4 h1.le) h2

theorem start_state (hLow : LOWStmt) : StartStmt := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i0 : ℕ, 256 ≤ i0 := ⟨256, le_rfl⟩
  obtain ⟨Tr, rich, gt1, cls, cTr, b5Tr⟩ :=
    start_state_exists_translators (Old := {0, 1}) start_state_B5_zero_one (Q := 1024) (by norm_num) 1 1
  obtain ⟨Old, hOld⟩ : ∃ Old : Finset ℕ, Old = {0, 1} ∪ Tr := ⟨_, rfl⟩
  have b5Old : B5 (Old : Set ℕ) := by rw [hOld, coe_union]; exact b5Tr
  have cOld : #Old ≤ 2050 := by
    have h1 : #Old ≤ #({0, 1} : Finset ℕ) + #Tr := by rw [hOld]; exact card_union_le _ _
    have h2 : #({0, 1} : Finset ℕ) ≤ 2 := card_le_two
    omega
  have hC1 : ∀ i, 256 ≤ i → C1 ≤ 2 ^ i := fun i hi => by
    unfold C1
    exact Nat.pow_le_pow_right (by norm_num) hi
  have h256 : 4 * #Old ≤ 256 ^ i0 := by
    have h1 : (256 : ℕ) ^ 2 ≤ 256 ^ i0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (256 : ℕ) ^ 2 = 65536 := by norm_num
    omega
  obtain ⟨ib, hib⟩ : ∃ ib : ℕ, ib = Tr.sup id + i0 := ⟨_, rfl⟩
  have hib0 : i0 ≤ ib := by omega
  have hTrib : ∀ x ∈ Tr, x ≤ ib := fun x hx => by
    have h1 : x ≤ Tr.sup id := Finset.le_sup (f := id) hx
    omega
  obtain ⟨X, hX, cX, b5X, covX⟩ := hLow 1 1024 1 i0 ib Old le_rfl (by norm_num)
    le_rfl (hC1 i0 hi0) hib0 b5Old h256
  obtain ⟨O, hO⟩ : ∃ O : Finset ℕ, O = oldU 1 Old X := ⟨_, rfl⟩
  have memO : ∀ x, x ∈ O ↔ (x = 0 ∨ x = 1) ∨ x ∈ Tr ∨ x ∈ X := by
    intro x
    rw [hO, oldU, hOld]
    simp only [mem_union, mem_insert, mem_singleton, mem_image, Nat.one_mul, exists_eq_right,
      or_assoc]
  have h0 : 0 ∈ O := (memO 0).mpr (Or.inl (Or.inl rfl))
  have h1 : 1 ∈ O := (memO 1).mpr (Or.inl (Or.inr rfl))
  have hXO : (X : Set ℕ) ⊆ (O : Set ℕ) := fun x hx =>
    mem_coe.mpr ((memO x).mpr (Or.inr (Or.inr (mem_coe.mp hx))))
  have hsub : ∀ x ∈ O, x ≤ hi ib := by
    intro x hx
    have small : ∀ y, y ≤ ib → y ≤ hi ib := fun y hy => by
      have := start_state_four_mul_le_hi hy
      omega
    rcases (memO x).mp hx with (h | h) | h | h
    · exact small x (by omega)
    · exact small x (by omega)
    · exact small x (hTrib x h)
    · exact (hX x h).2.1
  have hcard : #O ≤ 2050 + 1600 * 64 ^ ib := by
    have e1 : #O ≤ #Old + #(X.image (1 * ·)) := by rw [hO]; exact card_union_le _ _
    have e2 : #(X.image (1 * ·)) ≤ #X := card_image_le
    omega
  have hcls : ∀ x ∈ O, x ≡ 1 [MOD 1024] → x = 1 := by
    intro x hx hmod
    rcases (memO x).mp hx with (h | h) | h | h
    · exfalso
      have h2 : x % 1024 = 1 % 1024 := hmod
      omega
    · exact h
    · exfalso
      have h2 : x % 1024 = 1 % 1024 := hmod
      have h3 := cls x h
      omega
    · exfalso
      have hal := (hX x h).2.2
      unfold Al at hal
      rw [Nat.one_mul] at hal
      exact hal hmod
  have hib7 : 7 ≤ ib := by omega
  refine ⟨lo i0, ⟨O, hi ib, 1, 1024, ib⟩, ?_⟩
  exact
    { zero := h0
      sub := hsub
      b5 := by rw [hO]; exact b5X
      cover := fun g hg hg' => start_state_isSum_succ (mem_coe.mpr h0) ((covX g hg hg').mono hXO)
      b_mem := h1
      b_pos := Nat.one_pos
      b_lt := by norm_num
      b_class := hcls
      rich := fun r hr hrb => by
        obtain ⟨g, hg, g', hg', hne, e, e'⟩ := rich r hr hrb
        exact ⟨g, (memO g).mpr (Or.inr (Or.inl hg)), g', (memO g').mpr (Or.inr (Or.inl hg')), hne,
          e, e', start_state_four_mul_le_hi (hTrib g hg), start_state_four_mul_le_hi (hTrib g' hg')⟩
      Q_ge := le_rfl
      lo_le := start_state_lo_le ib
      v_le := start_state_v_le ib
      card := start_state_card hib7 hcard
      C1_le := hC1 ib (by omega) }

end Erdos881No

end
