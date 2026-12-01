module

public import Mathlib

/-!
# Erdős Problem 881: definitions

The same definitions as in `Challenge.lean`, with the two basic facts the proof uses.
-/

@[expose] public section

open Filter

namespace Erdos881

/-- `A` is an asymptotic additive basis of order `k`: every sufficiently large natural number is a
sum of exactly `k` elements of `A`, repetition allowed. -/
def IsAsymptoticAddBasisOfOrder (A : Set ℕ) (k : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ f : Fin k → ℕ, (∀ i, f i ∈ A) ∧ ∑ i, f i = n

/-- `A` is an asymptotic additive basis of order `k`, and `A \ B` is not one for any infinite
`B ⊆ A`. -/
def IsMinimalAsymptoticAddBasisOfOrder (k : ℕ) (A : Set ℕ) : Prop :=
  IsAsymptoticAddBasisOfOrder A k ∧
    ∀ ⦃B : Set ℕ⦄, B ⊆ A → B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) k

/-- The question of Erdős Problem 881. -/
def Question : Prop :=
  ∀ (k : ℕ) (A : Set ℕ), IsMinimalAsymptoticAddBasisOfOrder k A →
    ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1)

lemma isAsymptoticAddBasisOfOrder_iff_sum_atTop {A : Set ℕ} {k : ℕ} :
    IsAsymptoticAddBasisOfOrder A k ↔
      ∀ᶠ n in atTop, ∃ f : Fin k → ℕ, (∀ i, f i ∈ A) ∧ ∑ i, f i = n :=
  Iff.rfl

lemma IsAsymptoticAddBasisOfOrder.succ {A : Set ℕ} {k : ℕ}
    (h : IsAsymptoticAddBasisOfOrder A k) : IsAsymptoticAddBasisOfOrder A (k + 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨a, ha⟩ : ∃ a, a ∈ A := by
    obtain ⟨f, hf, hs⟩ := hN (N + 1) (Nat.le_succ N)
    cases k with
    | zero => simp at hs
    | succ k => exact ⟨f 0, hf 0⟩
  refine eventually_atTop.mpr ⟨N + a, fun n hn => ?_⟩
  obtain ⟨f, hf, hs⟩ := hN (n - a) (by omega)
  refine ⟨Fin.cons a f, fun i => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa using hf j
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hs]
    omega

lemma IsAsymptoticAddBasisOfOrder.mono {A : Set ℕ} {k m : ℕ} (hkm : k ≤ m)
    (h : IsAsymptoticAddBasisOfOrder A k) : IsAsymptoticAddBasisOfOrder A m := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact ih.succ

end Erdos881

end
