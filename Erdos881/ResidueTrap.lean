module

public import Erdos881.Defs
/-!
# Erdős 881: the residue-trap theorem implies the negation of `Erdos881.erdos_881`

`IsSum h S n`: `n` is a sum of exactly `h` elements of `S`.
`ResidueTrap k` is the theorem P(k).
-/

public section

open Set Filter

namespace Erdos881No

/-- `n` is a sum of exactly `h` elements of `S`. -/
@[expose] def IsSum (h : ℕ) (S : Set ℕ) (n : ℕ) : Prop :=
  ∃ f : Fin h → ℕ, (∀ i, f i ∈ S) ∧ ∑ i, f i = n

lemma IsSum.mono {h n : ℕ} {S S' : Set ℕ} (hSS : S ⊆ S') (hs : IsSum h S n) : IsSum h S' n := by
  obtain ⟨f, hf, hn⟩ := hs
  exact ⟨f, fun i => hSS (hf i), hn⟩

/-- P(k). -/
@[expose] def ResidueTrap (k : ℕ) : Prop :=
  ∃ (A : Set ℕ) (T : ℕ), 0 ∈ A ∧ (∀ n, T ≤ n → IsSum k A n) ∧
    ∃ t : ℕ → ℕ, Set.InjOn t {a | a ∈ A ∧ a ≠ 0} ∧
      ∀ a ∈ A, a ≠ 0 → ¬ IsSum (k + 1) (A \ {a}) (t a)

/-- An infinite deletion loses infinitely many private targets. -/
lemma not_basis_of_private {h : ℕ} {A : Set ℕ} {t : ℕ → ℕ}
    (ht : Set.InjOn t {a | a ∈ A ∧ a ≠ 0})
    (hpriv : ∀ a ∈ A, a ≠ 0 → ¬ IsSum h (A \ {a}) (t a))
    {B : Set ℕ} (hBA : B ⊆ A) (hB : B.Infinite) :
    ¬ Erdos881.IsAsymptoticAddBasisOfOrder (A \ B) h := by
  intro hbas
  have hsum := Erdos881.isAsymptoticAddBasisOfOrder_iff_sum_atTop.mp hbas
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsum
  have hB0 : (B \ {0}).Infinite := hB.sdiff (Set.finite_singleton 0)
  have hsub : B \ {0} ⊆ {a | a ∈ A ∧ a ≠ 0} := by
    intro x hx
    exact ⟨hBA hx.1, fun h0 => hx.2 (by simp [h0])⟩
  have hinj : Set.InjOn t (B \ {0}) := ht.mono hsub
  obtain ⟨_, ⟨b, hb, rfl⟩, hlarge⟩ := (hB0.image hinj).exists_gt N
  obtain ⟨f, hf, hs⟩ := hN (t b) hlarge.le
  refine hpriv b (hBA hb.1) (fun h0 => hb.2 (by simp [h0])) ⟨f, fun i => ⟨(hf i).1, ?_⟩, hs⟩
  intro hi
  have hib : f i = b := by simpa using hi
  exact (hf i).2 (hib ▸ hb.1)

/-- P(k) refutes the Formal Conjectures statement. -/
theorem not_erdos_881_of_residueTrap {k : ℕ} (hk : ResidueTrap k) :
    ¬ Erdos881.Question := by
  obtain ⟨A, T, -, hcov, t, ht, hpriv⟩ := hk
  intro H
  have hno := fun (B : Set ℕ) (hBA : B ⊆ A) (hB : B.Infinite) =>
    not_basis_of_private ht hpriv hBA hB
  have hbasis : Erdos881.IsAsymptoticAddBasisOfOrder A k :=
    Erdos881.isAsymptoticAddBasisOfOrder_iff_sum_atTop.mpr
      (Filter.eventually_atTop.mpr ⟨T, fun n hn => hcov n hn⟩)
  have hmin : Erdos881.IsMinimalAsymptoticAddBasisOfOrder k A :=
    ⟨hbasis, fun B hBA hB hC => hno B hBA hB (hC.mono (Nat.le_succ k))⟩
  obtain ⟨B, hBA, hB, hC⟩ := H k A hmin
  exact hno B hBA hB hC

/-- The explicit negation. -/
theorem explicit_negation_of_residueTrap {k : ℕ} (hk : ResidueTrap k) :
    ∃ (k : ℕ) (A : Set ℕ), Erdos881.IsMinimalAsymptoticAddBasisOfOrder k A ∧
      ∀ B ⊆ A, B.Infinite → ¬ Erdos881.IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by
  by_contra hcon
  push Not at hcon
  exact not_erdos_881_of_residueTrap hk fun k A hA =>
    let ⟨B, h1, h2, h3⟩ := hcon k A hA
    ⟨B, h1, h2, h3⟩

/-! ## Section 1: states, extension step, extension step implies P(k) -/

/-- Exactly-4-sums of `S` determine the multiset (`S` contains 0). -/
@[expose] def IsB4 (S : Set ℕ) : Prop :=
  ∀ s t : Multiset ℕ, s.card = 4 → t.card = 4 → (∀ x ∈ s, x ∈ S) → (∀ x ∈ t, x ∈ S) →
    s.sum = t.sum → s = t

/-- The exponent `a = (1 + 1/(8m))/m`, `m = k - 1`. -/
@[expose] noncomputable def expo (k : ℕ) : ℝ := (1 + 1 / (8 * ((k : ℝ) - 1))) / ((k : ℝ) - 1)

structure St where
  O : Set ℕ
  v : ℕ
  b : ℕ
  Q : ℕ

/-- (S1)-(S4). -/
structure IsState (k T : ℕ) (s : St) : Prop where
  sub : ∀ x ∈ s.O, x ≤ s.v
  zero : 0 ∈ s.O
  b4 : IsB4 s.O
  card : (s.O.ncard : ℝ) ≤ (s.v : ℝ) ^ (2 * expo k)
  cover : ∀ n, T ≤ n → n ≤ s.v → IsSum k s.O n
  prime : s.Q.Prime
  v_eq : s.v = s.Q ^ (4 * (k - 1))
  b_mem : s.b ∈ s.O
  b_pos : 0 < s.b
  b_lt : s.b < s.Q
  b_le : 4 * s.b ≤ s.v
  b_class : ∀ x ∈ s.O, x % s.Q = s.b % s.Q → x = s.b
  zero_class : ∀ x ∈ s.O, x % s.Q = 0 → x = 0
  rich : ∀ r < s.Q, r ≠ 0 → r ≠ s.b → ∃ x ∈ s.O, ∃ y ∈ s.O, x ≠ y ∧
    4 * x ≤ s.v ∧ 4 * y ≤ s.v ∧ x % s.Q = r ∧ y % s.Q = r

/-- The extension step. -/
@[expose] def ExtensionStep (k : ℕ) : Prop :=
  ∃ v₀ : ℕ, ∀ (T : ℕ) (s : St), IsState k T s → v₀ ≤ s.v →
    ∀ b' ∈ s.O, b' ≠ 0 → 4 * b' ≤ s.v →
      ∃ (n : ℕ) (s' : St), IsState k T s' ∧ s.v ^ (100 * (k - 1)) ≤ n ∧ s'.b = b' ∧
        s.O ⊆ s'.O ∧ (∀ x ∈ s'.O, x ∉ s.O → s.v < 4 * k * x) ∧ 4 * k * n < s'.v ∧
        ¬ IsSum (k + 1) ({x | x ∈ s'.O ∧ x ≤ n} \ {s.b}) n

/-- The initial state. -/
@[expose] def InitialState (k : ℕ) : Prop :=
  ∀ v₀ : ℕ, ∃ (T : ℕ) (s : St), IsState k T s ∧ v₀ ≤ s.v

theorem residueTrap_of_extension {k : ℕ} (hk : 2 ≤ k) (hI : InitialState k)
    (hE : ExtensionStep k) : ResidueTrap k := by
  classical
  obtain ⟨v₀, hext⟩ := hE
  obtain ⟨T, s₀, hs₀, hv₀⟩ := hI v₀
  have key : ∀ (j : ℕ) (s : {s : St // IsState k T s ∧ v₀ ≤ s.v}),
      ∃ p : ℕ × {s : St // IsState k T s ∧ v₀ ≤ s.v},
        s.1.v ≤ p.1 ∧ (j ∈ s.1.O → j ≠ 0 → 4 * j ≤ s.1.v → p.2.1.b = j) ∧
        s.1.O ⊆ p.2.1.O ∧ (∀ x ∈ p.2.1.O, x ∉ s.1.O → s.1.v < 4 * k * x) ∧
        4 * k * p.1 < p.2.1.v ∧
        ¬ IsSum (k + 1) ({x | x ∈ p.2.1.O ∧ x ≤ p.1} \ {s.1.b}) p.1 := by
    rintro j ⟨s, hs, hv⟩
    have main : ∀ b' ∈ s.O, b' ≠ 0 → 4 * b' ≤ s.v →
        ∃ p : ℕ × {s : St // IsState k T s ∧ v₀ ≤ s.v},
          s.v ≤ p.1 ∧ p.2.1.b = b' ∧
          s.O ⊆ p.2.1.O ∧ (∀ x ∈ p.2.1.O, x ∉ s.O → s.v < 4 * k * x) ∧
          4 * k * p.1 < p.2.1.v ∧
          ¬ IsSum (k + 1) ({x | x ∈ p.2.1.O ∧ x ≤ p.1} \ {s.b}) p.1 := by
      intro b' hb' h0 h4
      obtain ⟨n, s', hs', hn, hb, hsub, hnew, hlt, hpr⟩ := hext T s hs hv b' hb' h0 h4
      have hvn : s.v ≤ n := le_trans (Nat.le_self_pow (by omega) s.v) hn
      have hnk : n ≤ 4 * k * n := Nat.le_mul_of_pos_left n (by omega)
      exact ⟨(n, ⟨s', hs', by omega⟩), hvn, hb, hsub, hnew, hlt, hpr⟩
    by_cases hj : j ∈ s.O ∧ j ≠ 0 ∧ 4 * j ≤ s.v
    · obtain ⟨p, h1, h2, h3⟩ := main j hj.1 hj.2.1 hj.2.2
      exact ⟨p, h1, fun _ _ _ => h2, h3⟩
    · obtain ⟨p, h1, -, h3⟩ := main s.b hs.b_mem (Nat.pos_iff_ne_zero.mp hs.b_pos) hs.b_le
      exact ⟨p, h1, fun a b c => absurd ⟨a, b, c⟩ hj, h3⟩
  choose F hF using key
  let sq : ℕ → {s : St // IsState k T s ∧ v₀ ≤ s.v} := fun j =>
    Nat.rec (motive := fun _ => {s : St // IsState k T s ∧ v₀ ≤ s.v}) ⟨s₀, hs₀, hv₀⟩
      (fun i s => (F (Nat.unpair i).1 s).2) j
  let N : ℕ → ℕ := fun j => (F (Nat.unpair j).1 (sq j)).1
  have hsq : ∀ j, sq (j + 1) = (F (Nat.unpair j).1 (sq j)).2 := fun j => rfl
  have hvN : ∀ j, (sq j).1.v ≤ N j := fun j => (hF (Nat.unpair j).1 (sq j)).1
  have hbj : ∀ j, (Nat.unpair j).1 ∈ (sq j).1.O → (Nat.unpair j).1 ≠ 0 →
      4 * (Nat.unpair j).1 ≤ (sq j).1.v → (sq (j + 1)).1.b = (Nat.unpair j).1 :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.1
  have hO : ∀ j, (sq j).1.O ⊆ (sq (j + 1)).1.O :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.1
  have hnew : ∀ j, ∀ x ∈ (sq (j + 1)).1.O, x ∉ (sq j).1.O → (sq j).1.v < 4 * k * x :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.1
  have hNv : ∀ j, 4 * k * N j < (sq (j + 1)).1.v :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.2.1
  have hpr : ∀ j, ¬ IsSum (k + 1) ({x | x ∈ (sq (j + 1)).1.O ∧ x ≤ N j} \ {(sq j).1.b}) (N j) :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.2.2
  have hk4 : ∀ x : ℕ, x ≤ 4 * k * x := fun x => Nat.le_mul_of_pos_left x (by omega)
  have hvlt : ∀ j, (sq j).1.v < (sq (j + 1)).1.v := fun j =>
    lt_of_le_of_lt ((hvN j).trans (hk4 (N j))) (hNv j)
  have hvmono : StrictMono fun j => (sq j).1.v := strictMono_nat_of_lt_succ hvlt
  have hNmono : StrictMono N := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (lt_of_le_of_lt (hk4 (N j)) (hNv j)) (hvN (j + 1))
  have hOmono : Monotone fun j => (sq j).1.O := monotone_nat_of_le_succ hO
  -- an element of a later stage that is absent at stage `i` is large
  have hlate : ∀ i d x, x ∈ (sq (i + d)).1.O → x ∉ (sq i).1.O → (sq i).1.v < 4 * k * x := by
    intro i d
    induction d with
    | zero => intro x hx hx'; exact absurd hx hx'
    | succ d ih =>
      intro x hx hx'
      by_cases h : x ∈ (sq (i + d)).1.O
      · exact ih x h hx'
      · exact lt_of_le_of_lt (hvmono.monotone (Nat.le_add_right i d)) (hnew (i + d) x hx h)
  have hstay : ∀ i j x, x ∈ (sq j).1.O → 4 * k * x ≤ (sq i).1.v → x ∈ (sq i).1.O := by
    intro i j x hx hle
    by_contra hxi
    rcases le_total j i with hji | hij
    · exact hxi (hOmono hji hx)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact absurd (hlate i d x hx hxi) (not_lt.mpr hle)
  let A : Set ℕ := {x | ∃ j, x ∈ (sq j).1.O}
  -- every nonzero element of `A` is the special element of some stage
  have hserve : ∀ a, a ∈ A ∧ a ≠ 0 → ∃ j, (sq j).1.b = a := by
    rintro a ⟨⟨i, hi⟩, h0⟩
    let j := Nat.pair a (max i (4 * a))
    have hja : (Nat.unpair j).1 = a := by simp [j]
    have hij : max i (4 * a) ≤ j := Nat.right_le_pair a _
    have hav : 4 * a ≤ (sq j).1.v :=
      ((le_max_right i (4 * a)).trans hij).trans (hvmono.le_apply (x := j))
    have hmem : a ∈ (sq j).1.O := hOmono ((le_max_left i (4 * a)).trans hij) hi
    refine ⟨j + 1, ?_⟩
    have := hbj j (by rw [hja]; exact hmem) (by rw [hja]; exact h0) (by rw [hja]; exact hav)
    rw [this, hja]
  have hpriv : ∀ j, ¬ IsSum (k + 1) (A \ {(sq j).1.b}) (N j) := by
    rintro j ⟨f, hf, hs⟩
    refine hpr j ⟨f, fun i => ⟨⟨?_, ?_⟩, (hf i).2⟩, hs⟩
    · obtain ⟨l, hl⟩ := (hf i).1
      have hle : f i ≤ N j := hs ▸ Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      exact hstay (j + 1) l (f i) hl
        ((Nat.mul_le_mul_left (4 * k) hle).trans (hNv j).le)
    · exact hs ▸ Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let J : ℕ → ℕ := fun a => if h : ∃ j, (sq j).1.b = a then Nat.find h else 0
  have hJ : ∀ a, (∃ j, (sq j).1.b = a) → (sq (J a)).1.b = a := by
    intro a h
    have : J a = Nat.find h := by simp only [J, dif_pos h]
    rw [this]
    exact Nat.find_spec h
  refine ⟨A, T, ⟨0, (sq 0).2.1.zero⟩, ?_, fun a => N (J a), ?_, ?_⟩
  · intro n hn
    exact ((sq n).2.1.cover n hn (hvmono.le_apply (x := n))).mono fun x hx => ⟨n, hx⟩
  · intro a ha a' ha' heq
    have hJJ : J a = J a' := hNmono.injective heq
    rw [← hJ a (hserve a ha), ← hJ a' (hserve a' ha'), hJJ]
  · intro a ha h0
    have h := hpriv (J a)
    rwa [hJ a (hserve a ⟨ha, h0⟩)] at h

end Erdos881No

end
