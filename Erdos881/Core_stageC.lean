module

public import Erdos881.Core_stageB
/-! # Node stage_step, part 3: sums of sums, level arithmetic, coverage (section 5, step 7) -/

public section

open Finset

namespace Erdos881No

lemma IsSum.add {a c x y : ℕ} {S : Set ℕ} (hx : IsSum a S x) (hy : IsSum c S y) :
    IsSum (a + c) S (x + y) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  refine ⟨Fin.append f g, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hf j
    · rw [Fin.append_right]; exact hg j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

lemma IsSum.one {x : ℕ} {S : Set ℕ} (hx : x ∈ S) : IsSum 1 S x :=
  ⟨fun _ => x, fun _ => hx, by simp⟩

lemma IsSum.scale {h y Q : ℕ} {X S : Set ℕ} (hy : IsSum h X y) (hX : ∀ z ∈ X, Q * z ∈ S) :
    IsSum h S (Q * y) := by
  obtain ⟨f, hf, rfl⟩ := hy
  exact ⟨fun i => Q * f i, fun i => hX _ (hf i), by rw [mul_sum]⟩

lemma lo_pos (i : ℕ) : 0 < lo i := by unfold lo; positivity

lemma hi_eq (i : ℕ) : hi i = lo (i + 1) := by
  unfold hi lo
  rw [← pow_add]
  congr 1
  ring

lemma lo_mono {i j : ℕ} (h : i ≤ j) : lo i ≤ lo j := by
  unfold lo
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma two_pow_le_lo (i : ℕ) : 2 ^ i ≤ lo i := by
  unfold lo
  calc 2 ^ i ≤ 4 ^ i := Nat.pow_le_pow_left (by norm_num) i
    _ ≤ 4 ^ (47 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Level coverage glues: three runs of units cover every `y` outside `H`. -/
lemma stage_units {ia i₁ i₂ y : ℕ} {H X₁ X₂ X₃ : Finset ℕ}
    (h1 : ∀ u, lo ia ≤ u → u ≤ lo i₁ → IsSum 16 (X₁ : Set ℕ) u)
    (h2 : ∀ u, lo i₁ ≤ u → u ≤ hi i₁ → u ∉ H → IsSum 16 (X₂ : Set ℕ) u)
    (h3 : ∀ u, lo (i₁ + 1) ≤ u → u ≤ hi i₂ → IsSum 16 (X₃ : Set ℕ) u)
    (hy : lo ia ≤ y) (hy' : y ≤ hi i₂) (hH : y ∉ H) :
    IsSum 16 ((X₁ ∪ X₂ ∪ X₃ : Finset ℕ) : Set ℕ) y := by
  rcases Nat.lt_or_ge (lo i₁) y with ha | ha
  · rcases Nat.lt_or_ge y (lo (i₁ + 1)) with hb | hb
    · refine (h2 y ha.le (by rw [hi_eq]; exact hb.le) hH).mono ?_
      intro x hx
      simp only [coe_union, Set.mem_union]
      exact Or.inl (Or.inr hx)
    · refine (h3 y hb hy').mono ?_
      intro x hx
      simp only [coe_union, Set.mem_union]
      exact Or.inr hx
  · refine (h1 y hy ha).mono ?_
    intro x hx
    simp only [coe_union, Set.mem_union]
    exact Or.inl (Or.inl hx)

/-- Coverage of `(v, Q * hi i₂]` at order 17, from units outside `H` and the two kinds of group. -/
lemma stage_cover {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) {n i₂ : ℕ} {H P X : Finset ℕ} {S : Set ℕ}
    (hOS : ∀ x ∈ s.O, x ∈ S) (hXS : ∀ z ∈ X, s.Q * z ∈ S) (hPS : ∀ z ∈ P, s.Q * z ∈ S)
    (hb4 : 4 * s.b ≤ s.v)
    (hH : ∀ y, y ∈ H ↔ ∃ c₁ ∈ s.O, ∃ c₂ ∈ s.O, c₁ ≠ s.b ∧ c₂ ≠ s.b ∧ s.Q * y + c₁ + c₂ = n)
    (hX : ∀ y, lo s.ia ≤ y → y ≤ hi i₂ → y ∉ H → IsSum 16 (X : Set ℕ) y)
    (hG1 : ∀ c ∈ s.O, c ≠ s.b → ∃ κ y y', y ∈ s.O ∧ y' ∈ s.O ∧ s.Q * κ + (s.b + c + y + y') = n ∧
      IsSum 14 (P : Set ℕ) κ)
    (hG2 : ∀ c₁ ∈ s.O, ∀ c₂ ∈ s.O, c₁ ≠ s.b → c₂ ≠ s.b →
      (∃ y, s.Q * y + c₁ + c₂ = n) → ∃ κ y y', y ∈ s.O ∧ y' ∈ s.O ∧
      s.Q * κ + (c₁ + c₂ + y + y') = n + s.b ∧ IsSum 14 (P : Set ℕ) κ)
    {g : ℕ} (hg : s.v < g) (hg' : g ≤ s.Q * hi i₂) : IsSum 17 S g := by
  have hQ : 0 < s.Q := by have := hs.Q_ge; omega
  -- the unit quotient of `g - c`
  have quot : ∀ c, c % s.Q = g % s.Q → 4 * c ≤ s.v → ∃ y, s.Q * y + c = g ∧ lo s.ia ≤ y ∧ y ≤ hi i₂ := by
    intro c hc h4
    have hcg : c ≤ g := by omega
    obtain ⟨y, hy⟩ : s.Q ∣ g - c := (Nat.modEq_iff_dvd' hcg).mp hc
    have hyg : s.Q * y + c = g := by omega
    refine ⟨y, hyg, ?_, ?_⟩
    · have h1 := hs.lo_le
      have h2 : s.Q * lo s.ia ≤ s.Q * y := by omega
      exact Nat.le_of_mul_le_mul_left h2 hQ
    · exact Nat.le_of_mul_le_mul_left (by omega : s.Q * y ≤ s.Q * hi i₂) hQ
  -- a unit outside `H` finishes
  have fin : ∀ c y, c ∈ s.O → s.Q * y + c = g → lo s.ia ≤ y → y ≤ hi i₂ → y ∉ H → IsSum 17 S g := by
    intro c y hc hyg hl hh hyH
    rw [← hyg]
    exact ((hX y hl hh hyH).scale hXS).add (IsSum.one (hOS c hc))
  -- type 1: `g + c = n`
  have type1 : ∀ c ∈ s.O, c ≠ s.b → g + c = n → IsSum 17 S g := by
    intro c hc hcb hgc
    obtain ⟨κ, y, y', hy, hy', hk, hP⟩ := hG1 c hc hcb
    have e : g = s.Q * κ + (s.b + y + y') := by omega
    rw [e]
    exact (hP.scale hPS).add (((IsSum.one (hOS _ hs.b_mem)).add (IsSum.one (hOS _ hy))).add
      (IsSum.one (hOS _ hy')))
  by_cases hr : g % s.Q = s.b
  · -- the class of `b`
    obtain ⟨y, hyg, hl, hh⟩ := quot s.b (by rw [Nat.mod_eq_of_lt hs.b_lt, hr]) hb4
    by_cases hyH : y ∈ H
    · obtain ⟨c₁, h1, c₂, h2, hb1, hb2, h⟩ := (hH y).mp hyH
      obtain ⟨κ, w, w', hw, hw', hk, hP⟩ := hG2 c₁ h1 c₂ h2 hb1 hb2 ⟨y, h⟩
      have e : g = s.Q * κ + (w + w' + 0) := by omega
      rw [e]
      exact (hP.scale hPS).add (((IsSum.one (hOS _ hw)).add (IsSum.one (hOS _ hw'))).add
        (IsSum.one (hOS _ hs.zero)))
    · exact fin s.b y hs.b_mem hyg hl hh hyH
  · obtain ⟨c, hc, c', hc', hne, hcr, hcr', h4, h4'⟩ := hs.rich (g % s.Q) (Nat.mod_lt _ hQ) hr
    obtain ⟨y, hyg, hl, hh⟩ := quot c hcr h4
    obtain ⟨y', hyg', hl', hh'⟩ := quot c' hcr' h4'
    by_cases hyH : y ∈ H
    · by_cases hyH' : y' ∈ H
      · obtain ⟨c₁, h1, c₂, h2, hb1, hb2, e1⟩ := (hH y).mp hyH
        obtain ⟨c₃, h3, c₄, h4c, hb3, hb4c, e2⟩ := (hH y').mp hyH'
        have hsum : c₁ + c₂ + c' = c₃ + c₄ + c := by omega
        have mem3 : ∀ p q r : ℕ, p ∈ s.O → q ∈ s.O → r ∈ s.O →
            ∀ x ∈ ({p, q, r} : Multiset ℕ), x ∈ (s.O : Set ℕ) := by
          intro p q r hp hq hr x hx
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have msum : ({c₁, c₂, c'} : Multiset ℕ).sum = ({c₃, c₄, c} : Multiset ℕ).sum := by
          simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
          omega
        by_cases hc0 : c = 0
        · have hc'0 : c' ≠ 0 := fun h => hne (by rw [hc0, h])
          have hm : c' ∈ ({c₃, c₄, c} : Multiset ℕ) :=
            hs.b5.mem_of_sum_eq hc'0 (mem3 _ _ _ h1 h2 hc') (mem3 _ _ _ h3 h4c hc) (by simp)
              (by simp) msum (by simp)
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with e | e | e
          · exact type1 c₄ h4c hb4c (by omega)
          · exact type1 c₃ h3 hb3 (by omega)
          · exact absurd e.symm hne
        · have hm : c ∈ ({c₁, c₂, c'} : Multiset ℕ) :=
            hs.b5.mem_of_sum_eq hc0 (mem3 _ _ _ h3 h4c hc) (mem3 _ _ _ h1 h2 hc') (by simp)
              (by simp) msum.symm (by simp)
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with e | e | e
          · exact type1 c₂ h2 hb2 (by omega)
          · exact type1 c₁ h1 hb1 (by omega)
          · exact absurd e hne
      · exact fin c' y' hc' hyg' hl' hh' hyH'
    · exact fin c y hc hyg hl hh hyH

end Erdos881No

end
