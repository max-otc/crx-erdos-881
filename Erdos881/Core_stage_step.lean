module

public import Erdos881.Core_stageE
/-! # Node stage_step: the theorem -/

public section

open Finset

namespace Erdos881No

lemma stage_pick (i a c d e : ℕ) :
    ∃ j, i ≤ j ∧ a ≤ 2 ^ j ∧ c ≤ 2 ^ j ∧ d ≤ 2 ^ j ∧ e ≤ 2 ^ j := by
  have h := stage_lt_pow (c := 2) (by norm_num) (i + a + c + d + e)
  exact ⟨i + a + c + d + e, by omega, by omega, by omega, by omega, by omega⟩

lemma hi_mono {i j : ℕ} (h : i ≤ j) : hi i ≤ hi j := by
  rw [hi_eq, hi_eq]; exact lo_mono (by omega)

theorem stage_step (hLEV : LEVStmt) (hLOW : LOWStmt) (hPL : PLANTStmt) : StageStmt := by
  classical
  intro T0 s hs b' hb' hb'0
  -- sizes
  have hQ1024 := hs.Q_ge
  have hQ : 0 < s.Q := by omega
  have hbQ := hs.b_lt
  have hb0 := hs.b_pos
  have hbv := hs.sub s.b hs.b_mem
  have hia : 256 ≤ s.ia := by
    have h := hs.C1_le
    unfold C1 at h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h
  have hia_lo : s.ia < lo s.ia :=
    (stage_lt_pow (by norm_num) s.ia).trans_le (two_pow_le_lo s.ia)
  have hQlo : s.Q * 3 ≤ s.Q * lo s.ia := Nat.mul_le_mul_left _ (by omega)
  have hlov : 1024 * lo s.ia ≤ s.Q * lo s.ia := Nat.mul_le_mul_right _ hQ1024
  have hlo_le := hs.lo_le
  have hb4 : 4 * s.b ≤ s.v := by omega
  have hvlo : lo s.ia ≤ s.v := by omega
  obtain ⟨Q', hQ'def⟩ : ∃ Q', Q' = s.v * s.Q + 1 := ⟨_, rfl⟩
  have hvQ : s.v ≤ s.v * s.Q := Nat.le_mul_of_pos_right _ hQ
  have hvQ' : s.v < Q' := by omega
  have hQ'1024 : 1024 ≤ Q' := by omega
  have hQ'pos : 0 < Q' := by omega
  have hcop : Nat.Coprime s.Q Q' := by
    apply Nat.isCoprime_iff_coprime.mp
    exact ⟨-(s.v : ℤ), 1, by rw [hQ'def]; push_cast; ring⟩
  have hb'v := hs.sub b' hb'
  have hb'Q' : b' < Q' := by omega
  have hO1 : 1 ≤ #s.O := card_pos.mpr ⟨0, hs.zero⟩
  -- the level of the target
  obtain ⟨i₁, hi₁, hE1, hE2, hE3, hE4⟩ := stage_pick (s.ia + 1)
    (C1 * ((1 + #s.O) ^ 18 * (1 + (#s.O + #s.O * #s.O)) ^ 16)) (C1 * ((1 + #s.O) ^ 18 + 1))
    (100 * s.v) (14 * (#s.O + #s.O * #s.O) + 2 * Q')
  obtain ⟨m, rfl⟩ : ∃ m, i₁ = m + 1 := ⟨i₁ - 1, by omega⟩
  have hm : s.ia ≤ m := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = lo (m + 1) := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL]; exact lo_pos _
  have hvL : 100 * s.v ≤ L := by rw [hL]; exact hE3.trans (two_pow_le_lo _)
  have hQL : L ≤ s.Q * L := Nat.le_mul_of_pos_left _ hQ
  obtain ⟨n, hn⟩ : ∃ n, n = s.Q * (64 * L) + s.b := ⟨_, rfl⟩
  have hn' : n = 64 * (s.Q * L) + s.b := by rw [hn]; ring
  have hhim : hi m = L := by rw [hi_eq, hL]
  -- levels below
  obtain ⟨X₁, hX₁, hX₁c, hX₁B, hX₁cov⟩ :=
    hLOW s.Q Q' b' s.ia m s.O hQ hcop hQ'1024 hs.C1_le hm hs.b5 hs.card
  have hX₁' : ∀ z ∈ X₁, z ≤ L := fun z hz => by rw [← hhim]; exact (hX₁ z hz).2.1
  -- targets
  obtain ⟨H, hHc, hH⟩ := stage_H s.Q n s.b hQ s.O
  obtain ⟨Ta, hTac, hTa, hTa'⟩ := stage_Ta s.Q n s.b hQ s.O hs.zero
  have hFF1 : ForbFree H Ta X₁ := by
    refine stage_forbFree hs hn hLpos hvL hX₁' (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨c₁, h1, c₂, h2, -, -, h⟩ := (hH y).mp hy
      exact ⟨c₁, h1, c₂, h2, h⟩
    · obtain ⟨t, ⟨g, hg, rfl⟩, rfl⟩ := hTa' y hy
      exact ⟨g, hg, rfl⟩
  -- the level itself
  have hHc' : #H ≤ (1 + #s.O) ^ 18 := by
    refine hHc.trans ?_
    calc #s.O * #s.O ≤ (1 + #s.O) * (1 + #s.O) := Nat.mul_le_mul (by omega) (by omega)
      _ = (1 + #s.O) ^ 2 := by ring
      _ ≤ (1 + #s.O) ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hTac' : #Ta ≤ (1 + #s.O) ^ 18 := hTac.trans (Nat.pow_le_pow_left (by omega) 18)
  have hc1 : #(oldU s.Q s.O X₁) ≤ #s.O + #X₁ := stage_card_oldU _ _ _
  have hcOld : 2 * #(oldU s.Q s.O X₁) ≤ (4 ^ (m + 1)) ^ 4 :=
    le_trans (Nat.mul_le_mul_left 2 hc1) (stage_num1 hs.card hm (by omega) hX₁c)
  have hcG : #X₁ ≤ 1520 * 64 ^ (m + 1) := by rw [pow_succ]; omega
  obtain ⟨X₂, hX₂, hX₂c, hX₂B, hFF, hX₂cov⟩ :=
    hLEV s.Q Q' b' (m + 1) ((1 + #s.O) ^ 18) H Ta (oldU s.Q s.O X₁) X₁ hQ hcop hQ'1024 hE2
      hHc' hTac' (fun g hg => stage_mem_oldU.mpr (Or.inr ⟨g, hg, rfl⟩)) hX₁B hcOld hcG hFF1
  rw [← stage_oldU_union] at hX₂B
  have hpriv0 : ¬ IsSum 18 ((oldU s.Q s.O (X₁ ∪ X₂) : Set ℕ) \ {s.b}) n :=
    stage_private hb0 hbQ hn hs.b_class hs.sub (by omega) hFF
      (fun y c₁ h1 c₂ h2 hb1 hb2 e => (hH y).mpr ⟨c₁, h1, c₂, h2, hb1, hb2, e⟩) hTa
  -- groups
  have hbig : 4 * s.v ≤ n := by omega
  have g1 : ∀ c, ∃ κ y y', c ∈ s.O → (y ∈ s.O ∧ y' ∈ s.O ∧ y ≠ s.b ∧ y' ≠ s.b ∧
      s.Q * κ + (s.b + c + y + y') = n ∧ 4 * y ≤ s.v ∧ 4 * y' ≤ s.v) := by
    intro c
    by_cases hc : c ∈ s.O
    · obtain ⟨κ, y, y', h⟩ := stage_group1 hs hn hbig hc
      exact ⟨κ, y, y', fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hc⟩
  choose κ₁ y₁ y₁' hg1 using g1
  have g2 : ∀ c₁ c₂, ∃ κ y y', (c₁ ∈ s.O ∧ c₂ ∈ s.O ∧ ∃ w, s.Q * w + c₁ + c₂ = n) →
      (y ∈ s.O ∧ y' ∈ s.O ∧ y ≠ s.b ∧ y' ≠ s.b ∧
        s.Q * κ + (c₁ + c₂ + y + y') = n + s.b ∧ 4 * y ≤ s.v ∧ 4 * y' ≤ s.v) := by
    intro c₁ c₂
    by_cases hc : c₁ ∈ s.O ∧ c₂ ∈ s.O ∧ ∃ w, s.Q * w + c₁ + c₂ = n
    · obtain ⟨κ, y, y', h⟩ := stage_group2 hs hn hbig hc.1 hc.2.1 hc.2.2
      exact ⟨κ, y, y', fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hc⟩
  choose κ₂ y₂ y₂' hg2 using g2
  obtain ⟨Ka, hKa⟩ : ∃ Ka : Finset ℕ, Ka = s.O.image κ₁ ∪
      (((s.O.erase s.b) ×ˢ (s.O.erase s.b)).filter
        fun p => ∃ w, s.Q * w + p.1 + p.2 = n).image fun p => κ₂ p.1 p.2 := ⟨_, rfl⟩
  have hKac : #Ka ≤ #s.O + #s.O * #s.O := by
    rw [hKa]
    refine (card_union_le _ _).trans (Nat.add_le_add card_image_le
      (card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)))
    rw [card_product]
    exact Nat.mul_le_mul (card_le_card (erase_subset _ _)) (card_le_card (erase_subset _ _))
  have hmemO : ∀ x ∈ s.O, x ∈ (oldU s.Q s.O (X₁ ∪ X₂) : Set ℕ) :=
    fun x hx => mem_coe.mpr (stage_mem_oldU.mpr (Or.inl hx))
  have nb : ∀ x, x ≠ s.b → x ∉ ({s.b} : Set ℕ) := fun x hx h => hx (by simpa using h)
  have hKaR : ∀ κ ∈ Ka, 127 * lo (m + 1) ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo (m + 1) ∧
      ∀ f : Fin 4 → ℕ, (∀ j, f j ∈ (oldU s.Q s.O (X₁ ∪ X₂) : Set ℕ) \ {s.b}) →
        ∑ j, f j + s.Q * κ ≠ n := by
    rw [← hL]
    intro κ hκ
    have bound : 127 * (s.Q * L) ≤ 2 * (s.Q * κ) → 2 * (s.Q * κ) ≤ 129 * (s.Q * L) →
        127 * L ≤ 2 * κ ∧ 2 * κ ≤ 129 * L := by
      intro h1 h2
      constructor
      · refine Nat.le_of_mul_le_mul_left (?_ : s.Q * (127 * L) ≤ s.Q * (2 * κ)) hQ
        calc s.Q * (127 * L) = 127 * (s.Q * L) := by ring
          _ ≤ 2 * (s.Q * κ) := h1
          _ = s.Q * (2 * κ) := by ring
      · refine Nat.le_of_mul_le_mul_left (?_ : s.Q * (2 * κ) ≤ s.Q * (129 * L)) hQ
        calc s.Q * (2 * κ) = 2 * (s.Q * κ) := by ring
          _ ≤ 129 * (s.Q * L) := h2
          _ = s.Q * (129 * L) := by ring
    rw [hKa] at hκ
    rcases mem_union.mp hκ with h | h
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp h
      obtain ⟨hy, hy', hyb, hyb', e, h4, h4'⟩ := hg1 c hc
      have hcv := hs.sub c hc
      obtain ⟨b1, b2⟩ := bound (by omega) (by omega)
      refine ⟨b1, b2, fun f hf hsum => ?_⟩
      exact stage_R4_type1 hX₂B hb0.ne' (hmemO _ hs.b_mem) (hmemO _ hc) (hmemO _ hy)
        (hmemO _ hy') f hf (by omega)
    · obtain ⟨⟨c₁, c₂⟩, hp, hκe⟩ := mem_image.mp h
      have hκe' : κ = κ₂ c₁ c₂ := hκe.symm
      subst hκe'
      simp only [mem_filter, mem_product, mem_erase] at hp
      obtain ⟨⟨⟨hb1, h1⟩, hb2, h2⟩, hex⟩ := hp
      obtain ⟨hy, hy', hyb, hyb', e, h4, h4'⟩ := hg2 c₁ c₂ ⟨h1, h2, hex⟩
      have h1v := hs.sub c₁ h1
      have h2v := hs.sub c₂ h2
      obtain ⟨b1, b2⟩ := bound (by omega) (by omega)
      refine ⟨b1, b2, fun f hf hsum => ?_⟩
      exact stage_R4_type2 hX₂B hb0.ne' (hmemO _ hs.b_mem) ⟨hmemO _ h1, nb _ hb1⟩
        ⟨hmemO _ h2, nb _ hb2⟩ ⟨hmemO _ hy, nb _ hyb⟩ ⟨hmemO _ hy', nb _ hyb'⟩ f
        (fun j => (hf j).1) (by omega)
  -- planting
  have h64 : 64 * #Ka ≤ Q' := by
    have := stage_num3 hO1 hs.card hia hvlo
    omega
  have hE1' : C1 * ((1 + #s.O) ^ 18 * (1 + #Ka) ^ 16) ≤ 2 ^ (m + 1) :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) 16))) hE1
  have hnmod : n ≡ s.b [MOD s.Q] := by rw [hn]; simp [Nat.ModEq, Nat.mul_add_mod]
  have hc12 : #(X₁ ∪ X₂) ≤ 3200 * 64 ^ (m + 1) := by
    have := card_union_le X₁ X₂
    omega
  obtain ⟨P, hP, hPc, hPsum, hPB, hPn⟩ :=
    hPL s.Q Q' s.b b' s.v n (m + 1) s.O (X₁ ∪ X₂) Ka hQ hcop hQ'1024 h64 hE1' hs.sub hs.b_mem
      hb0 hbQ hnmod hs.b_class hX₂B hc12 hpriv0 hKaR
  -- translators
  obtain ⟨Tr, hTrB, hTrc, hTr, hTrr⟩ := stage_translators Q' hQ'pos
    (oldU s.Q s.O (X₁ ∪ X₂ ∪ P)) hPB n ((range Q').erase b')
    (fun r hr => mem_range.mp (mem_of_mem_erase hr))
  have hRc : #((range Q').erase b') ≤ Q' :=
    (card_le_card (erase_subset _ _)).trans (card_range Q').le
  have hcOld3 : 4 * #(oldU s.Q s.O (X₁ ∪ X₂ ∪ P) ∪ Tr) ≤ 256 ^ (m + 1 + 1) := by
    have h1 := card_union_le (oldU s.Q s.O (X₁ ∪ X₂ ∪ P)) Tr
    have h2 := stage_card_oldU s.Q s.O (X₁ ∪ X₂ ∪ P)
    have h3 := card_union_le (X₁ ∪ X₂) P
    have h4 := card_union_le X₁ X₂
    have h5 : #P + #Tr ≤ 2 ^ (m + 1) := by omega
    have h6 := stage_num2 hs.card hm (by omega) hX₁c hX₂c h5
    omega
  -- levels above
  obtain ⟨i₂, hi₂⟩ : ∃ i₂, i₂ = m + 1 + 1 + 25600 * Q' + kap * n + 4 * Tr.sup id + 1 := ⟨_, rfl⟩
  have hi₂v : i₂ < s.Q * hi i₂ := by
    have h1 : i₂ < 2 ^ i₂ := stage_lt_pow (by norm_num) _
    have h2 := two_pow_le_lo i₂
    have h3 : lo i₂ ≤ hi i₂ := by rw [hi_eq]; exact lo_mono (Nat.le_succ i₂)
    have h4 : hi i₂ ≤ s.Q * hi i₂ := Nat.le_mul_of_pos_left _ hQ
    omega
  obtain ⟨X₃, hX₃, hX₃c, hX₃B, hX₃cov⟩ :=
    hLOW s.Q Q' b' (m + 1 + 1) i₂ (oldU s.Q s.O (X₁ ∪ X₂ ∪ P) ∪ Tr) hQ hcop hQ'1024
      (hs.C1_le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega) hTrB hcOld3
  obtain ⟨ia', hA1, hA2, hA3⟩ := stage_level (Q := s.Q) (Q' := Q') (i₂ := i₂) hQ hQ'pos (by omega)
  obtain ⟨hcard', hia'⟩ := stage_num4 (i₁ := m + 1) hQ'pos hcOld3 hX₃c hA3 (by omega) (by omega)
  have hnX₃ : ∀ z ∈ X₃, n < s.Q * z := by
    intro z hz
    have h1 := (hX₃ z hz).1
    have h2 : lo (m + 1 + 1) = 4 ^ 47 * L := by rw [← hi_eq, hi, hL]
    have h4 : 4160 * L ≤ 4 ^ 47 * L := Nat.mul_le_mul_right _ (by norm_num)
    have h3 : 65 * L ≤ z := by
      rw [h2] at h1
      have := lt_of_le_of_lt h4 h1
      omega
    have h5 : s.Q * (65 * L) ≤ s.Q * z := Nat.mul_le_mul_left _ h3
    have h6 : s.Q * (65 * L) = 65 * (s.Q * L) := by ring
    omega
  -- the new set
  obtain ⟨O', hO'⟩ : ∃ O', O' = oldU s.Q (oldU s.Q s.O (X₁ ∪ X₂ ∪ P) ∪ Tr) X₃ := ⟨_, rfl⟩
  have hmemO' : ∀ x, x ∈ O' ↔
      x ∈ s.O ∨ (∃ z ∈ X₁ ∪ X₂ ∪ P ∪ X₃, s.Q * z = x) ∨ x ∈ Tr := by
    intro x
    rw [hO']
    constructor
    · intro hx
      rcases stage_mem_oldU.mp hx with hx | ⟨z, hz, e⟩
      · rcases mem_union.mp hx with hx | hx
        · rcases stage_mem_oldU.mp hx with hx | ⟨z, hz, e⟩
          · exact Or.inl hx
          · exact Or.inr (Or.inl ⟨z, mem_union_left _ hz, e⟩)
        · exact Or.inr (Or.inr hx)
      · exact Or.inr (Or.inl ⟨z, mem_union_right _ hz, e⟩)
    · rintro (hx | ⟨z, hz, e⟩ | hx)
      · exact stage_mem_oldU.mpr (Or.inl (mem_union_left _ (stage_mem_oldU.mpr (Or.inl hx))))
      · rcases mem_union.mp hz with hz | hz
        · exact stage_mem_oldU.mpr
            (Or.inl (mem_union_left _ (stage_mem_oldU.mpr (Or.inr ⟨z, hz, e⟩))))
        · exact stage_mem_oldU.mpr (Or.inr ⟨z, hz, e⟩)
      · exact stage_mem_oldU.mpr (Or.inl (mem_union_right _ hx))
  have hunit : ∀ z ∈ X₁ ∪ X₂ ∪ P ∪ X₃, lo s.ia < 64 * z ∧ z ≤ hi i₂ ∧ Al s.Q Q' b' z := by
    intro z hz
    simp only [mem_union] at hz
    rcases hz with ((h | h) | h) | h
    · obtain ⟨a1, a2, a3⟩ := hX₁ z h
      exact ⟨a1, a2.trans (hi_mono (by omega)), a3⟩
    · obtain ⟨a1, a2, a3⟩ := hX₂ z h
      exact ⟨(lo_mono (by omega)).trans_lt a1, a2.trans (hi_mono (by omega)), a3⟩
    · obtain ⟨a1, a2, a3⟩ := hP z h
      have h1 : lo s.ia ≤ lo (m + 1) := lo_mono (by omega)
      have h2 : 13 * lo (m + 1) ≤ hi (m + 1) := by
        unfold hi
        exact Nat.mul_le_mul_right _ (by norm_num)
      exact ⟨by omega, (a2.trans h2).trans (hi_mono (by omega)), a3⟩
    · obtain ⟨a1, a2, a3⟩ := hX₃ z h
      exact ⟨(lo_mono (by omega)).trans_lt a1, a2, a3⟩
  have hvn : s.v ≤ n := by omega
  have hOO' : ∀ x ∈ s.O, x ∈ O' := fun x hx => (hmemO' x).mpr (Or.inl hx)
  have hsup : ∀ x ∈ Tr, x ≤ Tr.sup id := fun x hx => le_sup (f := id) hx
  have hkn : kap * n < s.Q * hi i₂ := by omega
  refine ⟨n, ⟨O', s.Q * hi i₂, b', Q', ia'⟩, ?_, hvn, rfl, hOO', ?_, hkn, ?_⟩
  · exact
    { zero := hOO' 0 hs.zero
      sub := by
        intro x hx
        rcases (hmemO' x).mp hx with h | ⟨z, hz, rfl⟩ | h
        · have := hs.sub x h
          show x ≤ s.Q * hi i₂
          omega
        · exact Nat.mul_le_mul_left _ (hunit z hz).2.1
        · have := hsup x h
          show x ≤ s.Q * hi i₂
          omega
      b5 := by
        show B5 (O' : Set ℕ)
        rw [hO']
        exact hX₃B
      cover := by
        intro g hg hg'
        show IsSum 17 (O' : Set ℕ) g
        rcases Nat.lt_or_ge s.v g with h | h
        · refine stage_cover hs (n := n) (i₂ := i₂) (H := H) (P := P) (X := X₁ ∪ X₂ ∪ X₃)
            (fun x hx => mem_coe.mpr (hOO' x hx)) (fun z hz => ?_) (fun z hz => ?_) hb4 hH
            (fun y h1 h2 h3 => ?_) (fun c hc _ => ?_) (fun c₁ h1 c₂ h2 hb1 hb2 hex => ?_) h hg'
          · refine mem_coe.mpr ((hmemO' _).mpr (Or.inr (Or.inl ⟨z, ?_, rfl⟩)))
            simp only [mem_union] at hz ⊢
            rcases hz with (h | h) | h
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inr h
          · refine mem_coe.mpr ((hmemO' _).mpr (Or.inr (Or.inl ⟨z, ?_, rfl⟩)))
            simp only [mem_union]
            exact Or.inl (Or.inr hz)
          · refine stage_units (i₁ := m + 1) (fun u hu hu' => hX₁cov u hu ?_) hX₂cov hX₃cov h1 h2 h3
            rw [hhim, hL]; exact hu'
          · obtain ⟨hy, hy', -, -, e, -, -⟩ := hg1 c hc
            refine ⟨κ₁ c, y₁ c, y₁' c, hy, hy', e, hPsum _ ?_⟩
            rw [hKa]
            exact mem_union_left _ (mem_image_of_mem _ hc)
          · obtain ⟨hy, hy', -, -, e, -, -⟩ := hg2 c₁ c₂ ⟨h1, h2, hex⟩
            refine ⟨κ₂ c₁ c₂, y₂ c₁ c₂, y₂' c₁ c₂, hy, hy', e, hPsum _ ?_⟩
            rw [hKa]
            refine mem_union_right _ (mem_image.mpr ⟨(c₁, c₂), ?_, rfl⟩)
            simp only [mem_filter, mem_product, mem_erase]
            exact ⟨⟨⟨hb1, h1⟩, hb2, h2⟩, hex⟩
        · exact (hs.cover g hg h).mono fun x hx => mem_coe.mpr (hOO' x (mem_coe.mp hx))
      b_mem := hOO' b' hb'
      b_pos := Nat.pos_of_ne_zero hb'0
      b_lt := hb'Q'
      b_class := by
        intro x hx hmod
        refine stage_class hs.sub hvQ' hb' (fun z hz => (hunit z hz).2.2)
          (fun x hx => (mem_erase.mp (hTr x hx).2).1) x ((hmemO' x).mp hx) hmod
      rich := by
        intro r hr hne
        obtain ⟨x, hx, y, hy, hxy, hxr, hyr⟩ := hTrr r (mem_erase.mpr ⟨hne, mem_range.mpr hr⟩)
        have h1 := hsup x hx
        have h2 := hsup y hy
        refine ⟨x, (hmemO' x).mpr (Or.inr (Or.inr hx)), y, (hmemO' y).mpr (Or.inr (Or.inr hy)),
          hxy, hxr, hyr, ?_, ?_⟩
        · show 4 * x ≤ s.Q * hi i₂
          omega
        · show 4 * y ≤ s.Q * hi i₂
          omega
      Q_ge := hQ'1024
      lo_le := hA1
      v_le := hA2
      card := by
        show 4 * #O' ≤ 256 ^ ia'
        have := stage_card_oldU s.Q (oldU s.Q s.O (X₁ ∪ X₂ ∪ P) ∪ Tr) X₃
        rw [hO']
        omega
      C1_le := by
        show C1 ≤ 2 ^ ia'
        unfold C1
        exact Nat.pow_le_pow_right (by norm_num) hia' }
  · intro x hx hx'
    rcases (hmemO' x).mp hx with h | ⟨z, hz, rfl⟩ | h
    · exact absurd h hx'
    · exact stage_new_large hs (hunit z hz).1
    · have h1 := (hTr x h).1
      have h2 : x ≤ kap * x := Nat.le_mul_of_pos_left _ (by simp [kap])
      omega
  · refine stage_restrict (Old := oldU s.Q s.O (X₁ ∪ X₂ ∪ P)) (X := X₃) (Tr := Tr) (Q := s.Q)
      (fun x hx => ?_) (fun x hx => (hTr x hx).1) hnX₃ hPn
    have hx' : x ∈ oldU s.Q (oldU s.Q s.O (X₁ ∪ X₂ ∪ P) ∪ Tr) X₃ := by
      rw [← hO']; exact hx
    rcases stage_mem_oldU.mp hx' with h | h
    · rcases mem_union.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end Erdos881No

end
