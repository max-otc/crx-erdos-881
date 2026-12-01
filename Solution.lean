module

public import Erdos881.Core_BEL
public import Erdos881.Core_LEV
public import Erdos881.Core_LOW
public import Erdos881.Core_PLANT
public import Erdos881.Core_stage_step
public import Erdos881.Core_start_state

/-! # Erdős Problem 881: the proofs of the two theorems of `Challenge.lean` -/

public section

namespace Erdos881

theorem erdos_881_disproof :
    ¬ ∀ (k : ℕ) (A : Set ℕ), IsMinimalAsymptoticAddBasisOfOrder k A →
      ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) :=
  Erdos881No.not_erdos_881_of_nodes Erdos881No.BEL Erdos881No.LEV Erdos881No.LOW
    Erdos881No.PLANT Erdos881No.stage_step Erdos881No.start_state

theorem erdos_881_counterexample :
    ∃ A : Set ℕ, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder 17 A ∧
      ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) 18 := by
  obtain ⟨A, T, h0, hcov, t, ht, hpriv⟩ := Erdos881No.residueTrap17_of_nodes
    (Erdos881No.start_state (Erdos881No.LOW (Erdos881No.LEV Erdos881No.BEL)))
    (Erdos881No.stage_step (Erdos881No.LEV Erdos881No.BEL)
      (Erdos881No.LOW (Erdos881No.LEV Erdos881No.BEL)) Erdos881No.PLANT)
  have hno : ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) 18 :=
    fun B hBA hB => Erdos881No.not_basis_of_private ht hpriv hBA hB
  exact ⟨A, h0, ⟨Filter.eventually_atTop.mpr ⟨T, fun n hn => hcov n hn⟩,
    fun B hBA hB hC => hno B hBA hB (hC.mono (Nat.le_succ 17))⟩, hno⟩

end Erdos881

end
