module

public import Erdos881.Core17
/-!
# PLANT: labels and the three part statements

Labels `z (κ, j)`, `j < 13`, range over `PLANT_J`; label 13 of group `κ` is `κ - ∑ j, z (κ, j)`.
`PLANT_P Ka z` is the set of all 14 · #Ka label values.
* `PLANT_P1Stmt`: `#J ≥ lo / 4`, and the labels are allowed outside a bad set of at most `#Ω / 8`.
* `PLANT_P2Stmt`: `B5 (O ∪ Q • Xs ∪ Q • P)` outside a bad set of at most `#Ω / 8`.
* `PLANT_P3Stmt`: no 18-sum of `n` in `(O ∪ Q • Xs ∪ Q • P) \ {b}` outside a bad set of at most `#Ω / 8`.
-/

public section

open Finset

namespace Erdos881No

/-- The range of the free labels: `4 lo < z ≤ 4 lo + lo / 2`, `z` allowed. -/
@[expose] def PLANT_J (Q Q' b' i : ℕ) : Finset ℕ :=
  (Ioc (4 * lo i) (4 * lo i + lo i / 2)).filter fun z => ¬ Q * z ≡ b' [MOD Q']

/-- All labelings of the free labels. -/
@[expose] def PLANT_Ω (Q Q' b' i : ℕ) (Ka : Finset ℕ) : Finset (↥Ka × Fin 13 → ℕ) :=
  Fintype.piFinset fun _ => PLANT_J Q Q' b' i

/-- Label `j` of group `κ`: free for `j < 13`; label 13 is `κ` minus the 13 free labels. -/
@[expose] def PLANT_lab (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (p : ↥Ka × Fin 14) : ℕ :=
  if h : (p.2 : ℕ) < 13 then z (p.1, ⟨p.2, h⟩) else (p.1 : ℕ) - ∑ j, z (p.1, j)

/-- The planted set: all label values. -/
@[expose] def PLANT_P (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) : Finset ℕ :=
  univ.image (PLANT_lab Ka z)

/-- Part 1: the size of `PLANT_J`, and the allowed event for label 13. -/
@[expose] def PLANT_P1Stmt : Prop :=
  ∀ (Q Q' b' i : ℕ) (Ka : Finset ℕ),
    1 ≤ Q → Nat.Coprime Q Q' → 1024 ≤ Q' → 64 * #Ka ≤ Q' → C1 * (1 + #Ka) ≤ 2 ^ i →
    (∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i) →
    lo i ≤ 4 * #(PLANT_J Q Q' b' i) ∧
    ∃ Bad : Finset (↥Ka × Fin 13 → ℕ), 8 * #Bad ≤ #(PLANT_Ω Q Q' b' i Ka) ∧
      ∀ z ∈ PLANT_Ω Q Q' b' i Ka, z ∉ Bad → ∀ p, Al Q Q' b' (PLANT_lab Ka z p)

/-- Part 2: the B5 event. -/
@[expose] def PLANT_P2Stmt : Prop :=
  ∀ (Q Q' b' i : ℕ) (O Xs Ka : Finset ℕ),
    1 ≤ Q → C1 * ((1 + #O) ^ 18 * (1 + #Ka) ^ 16) ≤ 2 ^ i → #Xs ≤ 3200 * 64 ^ i →
    B5 (oldU Q O Xs : Set ℕ) → (∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i) →
    lo i ≤ 4 * #(PLANT_J Q Q' b' i) →
    ∃ Bad : Finset (↥Ka × Fin 13 → ℕ), 8 * #Bad ≤ #(PLANT_Ω Q Q' b' i Ka) ∧
      ∀ z ∈ PLANT_Ω Q Q' b' i Ka, z ∉ Bad → B5 (oldU Q O (Xs ∪ PLANT_P Ka z) : Set ℕ)

/-- Part 3: the 18-sum event. -/
@[expose] def PLANT_P3Stmt : Prop :=
  ∀ (Q Q' b b' n i : ℕ) (O Xs Ka : Finset ℕ),
    1 ≤ Q → C1 * ((1 + #O) ^ 18 * (1 + #Ka) ^ 16) ≤ 2 ^ i →
    b ∈ O → 0 < b → b < Q → n ≡ b [MOD Q] → (∀ x ∈ O, x ≡ b [MOD Q] → x = b) →
    #Xs ≤ 3200 * 64 ^ i → ¬ IsSum 18 ((oldU Q O Xs : Set ℕ) \ {b}) n →
    (∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i ∧
      ∀ f : Fin 4 → ℕ, (∀ j, f j ∈ (oldU Q O Xs : Set ℕ) \ {b}) → ∑ j, f j + Q * κ ≠ n) →
    lo i ≤ 4 * #(PLANT_J Q Q' b' i) →
    ∃ Bad : Finset (↥Ka × Fin 13 → ℕ), 8 * #Bad ≤ #(PLANT_Ω Q Q' b' i Ka) ∧
      ∀ z ∈ PLANT_Ω Q Q' b' i Ka, z ∉ Bad →
        ¬ IsSum 18 ((oldU Q O (Xs ∪ PLANT_P Ka z) : Set ℕ) \ {b}) n

end Erdos881No

end
