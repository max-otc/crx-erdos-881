module

public import Erdos881.Recursion
public import Erdos881.LabelCount
public import Erdos881.B5
/-!
# Erdős 881 at k = 17: node statements and assembly

Each node is a `Prop`. A node file proves
* `theorem BEL : BELStmt`
* `theorem LEV (h : BELStmt) : LEVStmt`
* `theorem LOW (h : LEVStmt) : LOWStmt`
* `theorem PLANT : PLANTStmt`
* `theorem stage_step (h1 : LEVStmt) (h2 : LOWStmt) (h3 : PLANTStmt) : StageStmt`
* `theorem start_state (h : LOWStmt) : StartStmt`
The assembly `residueTrap17_of_nodes` uses only `StageStmt` and `StartStmt`.
-/

public section

open Finset

namespace Erdos881No

/-- `lo i = T ^ 47`, `T = 4 ^ i`. -/
@[expose] def lo (i : ℕ) : ℕ := 4 ^ (47 * i)

/-- `hi i = lo (i + 1)`. -/
@[expose] def hi (i : ℕ) : ℕ := 4 ^ 47 * lo i

@[expose] def kap : ℕ := 128 * 4 ^ 47

@[expose] def C1 : ℕ := 2 ^ 256

/-- `z` is allowed: `Q * z` avoids the class of `b'` modulo `Q'`. -/
@[expose] def Al (Q Q' b' z : ℕ) : Prop := ¬ Q * z ≡ b' [MOD Q']

/-- No nonempty multiset of fewer than 16 elements of `G` sums into `Ta`, none of 16 into `H`. -/
@[expose] def ForbFree (H Ta G : Finset ℕ) : Prop :=
  ∀ s : Multiset ℕ, s ≠ 0 → (∀ x ∈ s, x ∈ G) →
    (s.card < 16 → s.sum ∉ Ta) ∧ (s.card = 16 → s.sum ∉ H)

/-- The set `Old ∪ Q • X`. -/
@[expose] def oldU (Q : ℕ) (Old X : Finset ℕ) : Finset ℕ := Old ∪ X.image (Q * ·)

/-- Section 2: one phase at level `i`. -/
@[expose] def BELStmt : Prop :=
  ∀ (Q Q' b' i S0 : ℕ) (H Ta Old G U : Finset ℕ),
    1 ≤ Q → Nat.Coprime Q Q' → 1024 ≤ Q' → C1 * (S0 + 1) ≤ 2 ^ i →
    #H ≤ S0 → #Ta ≤ S0 → (∀ g ∈ G, Q * g ∈ Old) → B5 (Old : Set ℕ) → #Old ≤ (4 ^ i) ^ 4 →
    #G ≤ 3040 * 64 ^ i → ForbFree H Ta G → (∀ u ∈ U, lo i ≤ u ∧ u ≤ hi i ∧ u ∉ H) →
    ∃ V Bad : Finset ℕ, (∀ z ∈ V, lo i < 64 * z ∧ z ≤ hi i ∧ Al Q Q' b' z) ∧ #V ≤ 16 * 64 ^ i ∧
      B5 (oldU Q Old V : Set ℕ) ∧ ForbFree H Ta (G ∪ V) ∧ Bad ⊆ U ∧ 2 ^ i * #Bad ≤ #U ∧
      ∀ u ∈ U, u ∉ Bad → IsSum 16 (V : Set ℕ) u

/-- Section 3, LEV: one level. -/
@[expose] def LEVStmt : Prop :=
  ∀ (Q Q' b' i S0 : ℕ) (H Ta Old G : Finset ℕ),
    1 ≤ Q → Nat.Coprime Q Q' → 1024 ≤ Q' → C1 * (S0 + 1) ≤ 2 ^ i →
    #H ≤ S0 → #Ta ≤ S0 → (∀ g ∈ G, Q * g ∈ Old) → B5 (Old : Set ℕ) → 2 * #Old ≤ (4 ^ i) ^ 4 →
    #G ≤ 1520 * 64 ^ i → ForbFree H Ta G →
    ∃ X : Finset ℕ, (∀ z ∈ X, lo i < 64 * z ∧ z ≤ hi i ∧ Al Q Q' b' z) ∧ #X ≤ 1520 * 64 ^ i ∧
      B5 (oldU Q Old X : Set ℕ) ∧ ForbFree H Ta (G ∪ X) ∧
      ∀ u, lo i ≤ u → u ≤ hi i → u ∉ H → IsSum 16 (X : Set ℕ) u

/-- Section 3, LOW: a run of levels with no forbidden targets. -/
@[expose] def LOWStmt : Prop :=
  ∀ (Q Q' b' ia ib : ℕ) (Old : Finset ℕ),
    1 ≤ Q → Nat.Coprime Q Q' → 1024 ≤ Q' → C1 ≤ 2 ^ ia → ia ≤ ib →
    B5 (Old : Set ℕ) → 4 * #Old ≤ 256 ^ ia →
    ∃ X : Finset ℕ, (∀ z ∈ X, lo ia < 64 * z ∧ z ≤ hi ib ∧ Al Q Q' b' z) ∧
      #X ≤ 1600 * 64 ^ ib ∧ B5 (oldU Q Old X : Set ℕ) ∧
      ∀ u, lo ia ≤ u → u ≤ hi ib → IsSum 16 (X : Set ℕ) u

/-- Section 4: planting. `Ka` is the set of the values `κ_γ`. -/
@[expose] def PLANTStmt : Prop :=
  ∀ (Q Q' b b' v n i : ℕ) (O Xs Ka : Finset ℕ),
    1 ≤ Q → Nat.Coprime Q Q' → 1024 ≤ Q' → 64 * #Ka ≤ Q' →
    C1 * ((1 + #O) ^ 18 * (1 + #Ka) ^ 16) ≤ 2 ^ i →
    (∀ x ∈ O, x ≤ v) → b ∈ O → 0 < b → b < Q → n ≡ b [MOD Q] →
    (∀ x ∈ O, x ≡ b [MOD Q] → x = b) → B5 (oldU Q O Xs : Set ℕ) → #Xs ≤ 3200 * 64 ^ i →
    ¬ IsSum 18 ((oldU Q O Xs : Set ℕ) \ {b}) n →
    (∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i ∧
      ∀ f : Fin 4 → ℕ, (∀ j, f j ∈ (oldU Q O Xs : Set ℕ) \ {b}) → ∑ j, f j + Q * κ ≠ n) →
    ∃ P : Finset ℕ, (∀ z ∈ P, 4 * lo i < z ∧ z ≤ 13 * lo i ∧ Al Q Q' b' z) ∧ #P ≤ 14 * #Ka ∧
      (∀ κ ∈ Ka, IsSum 14 (P : Set ℕ) κ) ∧ B5 (oldU Q O (Xs ∪ P) : Set ℕ) ∧
      ¬ IsSum 18 ((oldU Q O (Xs ∪ P) : Set ℕ) \ {b}) n

structure St17 where
  O : Finset ℕ
  v : ℕ
  b : ℕ
  Q : ℕ
  ia : ℕ

/-- Section 5: the state. -/
structure IsSt17 (T0 : ℕ) (s : St17) : Prop where
  zero : 0 ∈ s.O
  sub : ∀ x ∈ s.O, x ≤ s.v
  b5 : B5 (s.O : Set ℕ)
  cover : ∀ g, T0 ≤ g → g ≤ s.v → IsSum 17 (s.O : Set ℕ) g
  b_mem : s.b ∈ s.O
  b_pos : 0 < s.b
  b_lt : s.b < s.Q
  b_class : ∀ x ∈ s.O, x ≡ s.b [MOD s.Q] → x = s.b
  rich : ∀ r < s.Q, r ≠ s.b → ∃ c ∈ s.O, ∃ c' ∈ s.O, c ≠ c' ∧ c % s.Q = r ∧ c' % s.Q = r ∧
    4 * c ≤ s.v ∧ 4 * c' ≤ s.v
  Q_ge : 1024 ≤ s.Q
  lo_le : 4 * (s.Q * lo s.ia) ≤ 3 * s.v
  v_le : 3 * s.v ≤ 6 * 4 ^ 47 * (s.Q * lo s.ia)
  card : 4 * #s.O ≤ 256 ^ s.ia
  C1_le : C1 ≤ 2 ^ s.ia

/-- Section 5, one stage. -/
@[expose] def StageStmt : Prop :=
  ∀ (T0 : ℕ) (s : St17), IsSt17 T0 s → ∀ b' ∈ s.O, b' ≠ 0 →
    ∃ (n : ℕ) (s' : St17), IsSt17 T0 s' ∧ s.v ≤ n ∧ s'.b = b' ∧ s.O ⊆ s'.O ∧
      (∀ x ∈ s'.O, x ∉ s.O → s.v < kap * x) ∧ kap * n < s'.v ∧
      ¬ IsSum 18 ({x | x ∈ s'.O ∧ x ≤ n} \ {s.b}) n

/-- Section 5 step 8, the start. -/
@[expose] def StartStmt : Prop := ∃ (T0 : ℕ) (s : St17), IsSt17 T0 s

/-- Assembly. -/
theorem residueTrap17_of_nodes (hstart : StartStmt) (hstage : StageStmt) : ResidueTrap 17 := by
  obtain ⟨T0, s₀, hs₀⟩ := hstart
  refine residueTrap_of_stage (k := 17) (κ := kap) (T₀ := T0) (IsSt17 T0)
    (fun s => (s.O : Set ℕ)) St17.v St17.b (by simp [kap]) ?_ ?_ ?_ ?_ ⟨s₀, hs₀⟩ ?_
  · intro s hs; exact mem_coe.mpr hs.zero
  · intro s hs; exact mem_coe.mpr hs.b_mem
  · intro s hs; exact hs.b_pos.ne'
  · intro s hs; exact hs.cover
  · intro s hs b' hb' h0
    obtain ⟨n, s', hs', hn, hb, hO, hnew, hlt, hpr⟩ := hstage T0 s hs b' (mem_coe.mp hb') h0
    exact ⟨n, s', hs', hn, hb, coe_subset.mpr hO, fun x hx hx' =>
      hnew x (mem_coe.mp hx) fun h => hx' (mem_coe.mpr h), hlt, hpr⟩

/-- The final theorem, from the six nodes. -/
theorem not_erdos_881_of_nodes (hB : BELStmt) (hLev : BELStmt → LEVStmt)
    (hLow : LEVStmt → LOWStmt) (hP : PLANTStmt)
    (hStage : LEVStmt → LOWStmt → PLANTStmt → StageStmt) (hStart : LOWStmt → StartStmt) :
    ¬ Erdos881.Question :=
  have hV := hLev hB
  have hW := hLow hV
  not_erdos_881_of_residueTrap (residueTrap17_of_nodes (hStart hW) (hStage hV hW hP))

end Erdos881No

end
