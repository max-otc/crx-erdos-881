module

public import Erdos881.Core_stageC
/-! # Node stage_step, part 5: ForbFree of the low units, new elements, the class of `b'`, the
privacy restriction -/

public section

open Finset

namespace Erdos881No

/-- A target `y` with `Q y + t = n`, `t ≤ 18 v`, is above `16 L`. -/
lemma stageE_target_large {Q b n v L y t : ℕ} (hn : n = Q * (64 * L) + b)
    (hv : 18 * v < Q * (48 * L)) (ht : t ≤ 18 * v) (h : Q * y + t = n) : 16 * L < y := by
  have e : Q * (64 * L) = Q * (16 * L) + Q * (48 * L) := by ring
  by_contra hle
  have h1 : Q * y ≤ Q * (16 * L) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The same for `y = (n - t) / Q`. -/
lemma stageE_target_large' {Q b n v L y t : ℕ} (hQ : 0 < Q) (hn : n = Q * (64 * L) + b)
    (hL : 0 < L) (hv : 18 * v < Q * (48 * L)) (ht : t ≤ 18 * v) (h : y = (n - t) / Q) :
    15 * L < y := by
  have e : Q * (64 * L) = Q * (16 * L) + Q * (48 * L) := by ring
  have h1 : 16 * L ≤ y := by
    rw [h, Nat.le_div_iff_mul_le hQ, Nat.mul_comm]
    omega
  omega

/-- Step 2: units up to `L` meet no target. -/
lemma stage_forbFree {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) {L n : ℕ} {H Ta X : Finset ℕ}
    (hn : n = s.Q * (64 * L) + s.b) (hL : 0 < L) (hvL : 100 * s.v ≤ L) (hX : ∀ z ∈ X, z ≤ L)
    (hH : ∀ y ∈ H, ∃ c₁ ∈ s.O, ∃ c₂ ∈ s.O, s.Q * y + c₁ + c₂ = n)
    (hTa : ∀ y ∈ Ta, ∃ g : Fin 18 → ℕ, (∀ i, g i ∈ s.O) ∧ y = (n - ∑ i, g i) / s.Q) :
    ForbFree H Ta X := by
  have hQ : 0 < s.Q := by have := hs.Q_ge; omega
  have hv : 18 * s.v < s.Q * (48 * L) := by
    have h1 : 48 * L ≤ s.Q * (48 * L) := Nat.le_mul_of_pos_left _ hQ
    omega
  have hH' : ∀ y ∈ H, 16 * L < y := by
    intro y hy
    obtain ⟨c₁, h1, c₂, h2, e⟩ := hH y hy
    have e1 := hs.sub c₁ h1
    have e2 := hs.sub c₂ h2
    exact stageE_target_large (t := c₁ + c₂) hn hv (by omega) (by omega)
  have hTa' : ∀ y ∈ Ta, 15 * L < y := by
    intro y hy
    obtain ⟨g, hg, e⟩ := hTa y hy
    have hle : ∑ i, g i ≤ 18 * s.v := by
      calc ∑ i, g i ≤ ∑ _i : Fin 18, s.v := sum_le_sum fun i _ => hs.sub (g i) (hg i)
        _ = 18 * s.v := by simp
    exact stageE_target_large' hQ hn hL hv hle e
  intro m _ hm
  have hsum : m.sum ≤ m.card * L := by
    have h := Multiset.sum_le_card_nsmul m L fun x hx => hX x (hm x hx)
    rwa [smul_eq_mul] at h
  refine ⟨fun hc hmem => ?_, fun hc hmem => ?_⟩
  · have h1 := hTa' _ hmem
    have h2 : m.card * L ≤ 15 * L := Nat.mul_le_mul_right _ (by omega)
    omega
  · have h1 := hH' _ hmem
    rw [hc] at hsum
    omega

/-- A new unit is above `v / kap`. -/
lemma stage_new_large {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) {z : ℕ} (hz : lo s.ia < 64 * z) :
    s.v < kap * (s.Q * z) := by
  have hQ : 0 < s.Q := by have := hs.Q_ge; omega
  have hv := hs.v_le
  have h2 : s.Q * lo s.ia < s.Q * (64 * z) := Nat.mul_lt_mul_of_pos_left hz hQ
  have h3 : 2 * 4 ^ 47 * (s.Q * lo s.ia) < 2 * 4 ^ 47 * (s.Q * (64 * z)) :=
    Nat.mul_lt_mul_of_pos_left h2 (by positivity)
  have e1 : kap * (s.Q * z) = 2 * 4 ^ 47 * (s.Q * (64 * z)) := by unfold kap; ring
  have e2 : 6 * 4 ^ 47 * (s.Q * lo s.ia) = 3 * (2 * 4 ^ 47 * (s.Q * lo s.ia)) := by ring
  rw [e1]
  rw [e2] at hv
  omega

/-- The class of `b'` in the new state. -/
lemma stage_class {Q Q' b' v : ℕ} {O Y Tr : Finset ℕ} (hOv : ∀ x ∈ O, x ≤ v) (hv : v < Q')
    (hb' : b' ∈ O) (hAl : ∀ z ∈ Y, Al Q Q' b' z) (hTr : ∀ x ∈ Tr, x % Q' ≠ b') :
    ∀ x, (x ∈ O ∨ (∃ z ∈ Y, Q * z = x) ∨ x ∈ Tr) → x ≡ b' [MOD Q'] → x = b' := by
  intro x hx hmod
  have hbm : b' % Q' = b' := Nat.mod_eq_of_lt ((hOv b' hb').trans_lt hv)
  have hm : x % Q' = b' % Q' := hmod
  rcases hx with h | ⟨z, hz, e⟩ | h
  · rwa [Nat.mod_eq_of_lt ((hOv x h).trans_lt hv), hbm] at hm
  · have hal := hAl z hz
    unfold Al at hal
    rw [e] at hal
    exact absurd hmod hal
  · exact absurd (hm.trans hbm) (hTr x h)

/-- Elements of the new state up to `n` are old ones, so privacy restricts. -/
lemma stage_restrict {Q n b : ℕ} {Old X Tr : Finset ℕ} {O' : Finset ℕ}
    (hO' : ∀ x ∈ O', x ∈ Old ∨ x ∈ Tr ∨ ∃ z ∈ X, Q * z = x) (hTr : ∀ x ∈ Tr, n < x)
    (hX : ∀ z ∈ X, n < Q * z) (hp : ¬ IsSum 18 ((Old : Set ℕ) \ {b}) n) :
    ¬ IsSum 18 ({x | x ∈ O' ∧ x ≤ n} \ {b}) n := by
  intro h
  refine hp (h.mono fun x hx => ⟨?_, hx.2⟩)
  obtain ⟨hxO, hxn⟩ := hx.1
  rcases hO' x hxO with h1 | h1 | ⟨z, hz, e⟩
  · exact mem_coe.mpr h1
  · exact absurd (hTr x h1) (by omega)
  · exact absurd (hX z hz) (by omega)

end Erdos881No

end
