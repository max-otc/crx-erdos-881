module

public import Erdos881.ResidueTrap
/-! # Recursion, for an abstract state predicate -/

public section

open Set Filter

namespace Erdos881No

theorem residueTrap_of_stage {k κ T₀ : ℕ} {σ : Type*} (P : σ → Prop) (O : σ → Set ℕ)
    (v b : σ → ℕ) (hκ : 1 ≤ κ)
    (hzero : ∀ s, P s → 0 ∈ O s)
    (hbmem : ∀ s, P s → b s ∈ O s) (hbpos : ∀ s, P s → b s ≠ 0)
    (hcover : ∀ s, P s → ∀ g, T₀ ≤ g → g ≤ v s → IsSum k (O s) g)
    (hstart : ∃ s, P s)
    (hstage : ∀ s, P s → ∀ b' ∈ O s, b' ≠ 0 → ∃ (n : ℕ) (s' : σ), P s' ∧ v s ≤ n ∧ b s' = b' ∧
      O s ⊆ O s' ∧ (∀ x ∈ O s', x ∉ O s → v s < κ * x) ∧ κ * n < v s' ∧
      ¬ IsSum (k + 1) ({x | x ∈ O s' ∧ x ≤ n} \ {b s}) n) : ResidueTrap k := by
  classical
  obtain ⟨s₀, hs₀⟩ := hstart
  have key : ∀ (j : ℕ) (s : {s : σ // P s}), ∃ p : ℕ × {s : σ // P s},
      v s.1 ≤ p.1 ∧ (j ∈ O s.1 → j ≠ 0 → b p.2.1 = j) ∧ O s.1 ⊆ O p.2.1 ∧
      (∀ x ∈ O p.2.1, x ∉ O s.1 → v s.1 < κ * x) ∧ κ * p.1 < v p.2.1 ∧
      ¬ IsSum (k + 1) ({x | x ∈ O p.2.1 ∧ x ≤ p.1} \ {b s.1}) p.1 := by
    rintro j ⟨s, hs⟩
    by_cases hj : j ∈ O s ∧ j ≠ 0
    · obtain ⟨n, s', hs', hn, hb, h⟩ := hstage s hs j hj.1 hj.2
      exact ⟨(n, ⟨s', hs'⟩), hn, fun _ _ => hb, h⟩
    · obtain ⟨n, s', hs', hn, -, h⟩ := hstage s hs (b s) (hbmem s hs) (hbpos s hs)
      exact ⟨(n, ⟨s', hs'⟩), hn, fun h1 h2 => absurd ⟨h1, h2⟩ hj, h⟩
  choose F hF using key
  let sq : ℕ → {s : σ // P s} := fun j =>
    Nat.rec (motive := fun _ => {s : σ // P s}) ⟨s₀, hs₀⟩ (fun i s => (F (Nat.unpair i).1 s).2) j
  let N : ℕ → ℕ := fun j => (F (Nat.unpair j).1 (sq j)).1
  have hvN : ∀ j, v (sq j).1 ≤ N j := fun j => (hF (Nat.unpair j).1 (sq j)).1
  have hbj : ∀ j, (Nat.unpair j).1 ∈ O (sq j).1 → (Nat.unpair j).1 ≠ 0 →
      b (sq (j + 1)).1 = (Nat.unpair j).1 := fun j => (hF (Nat.unpair j).1 (sq j)).2.1
  have hO : ∀ j, O (sq j).1 ⊆ O (sq (j + 1)).1 := fun j => (hF (Nat.unpair j).1 (sq j)).2.2.1
  have hnew : ∀ j, ∀ x ∈ O (sq (j + 1)).1, x ∉ O (sq j).1 → v (sq j).1 < κ * x :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.1
  have hNv : ∀ j, κ * N j < v (sq (j + 1)).1 := fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.2.1
  have hpr : ∀ j, ¬ IsSum (k + 1) ({x | x ∈ O (sq (j + 1)).1 ∧ x ≤ N j} \ {b (sq j).1}) (N j) :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.2.2
  have hκ4 : ∀ x : ℕ, x ≤ κ * x := fun x => Nat.le_mul_of_pos_left x (by omega)
  have hvlt : ∀ j, v (sq j).1 < v (sq (j + 1)).1 := fun j =>
    lt_of_le_of_lt ((hvN j).trans (hκ4 (N j))) (hNv j)
  have hvmono : StrictMono fun j => v (sq j).1 := strictMono_nat_of_lt_succ hvlt
  have hNmono : StrictMono N := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (lt_of_le_of_lt (hκ4 (N j)) (hNv j)) (hvN (j + 1))
  have hOmono : Monotone fun j => O (sq j).1 := monotone_nat_of_le_succ hO
  have hlate : ∀ i d x, x ∈ O (sq (i + d)).1 → x ∉ O (sq i).1 → v (sq i).1 < κ * x := by
    intro i d
    induction d with
    | zero => intro x hx hx'; exact absurd hx hx'
    | succ d ih =>
      intro x hx hx'
      by_cases h : x ∈ O (sq (i + d)).1
      · exact ih x h hx'
      · exact lt_of_le_of_lt (hvmono.monotone (Nat.le_add_right i d)) (hnew (i + d) x hx h)
  have hstay : ∀ i j x, x ∈ O (sq j).1 → κ * x ≤ v (sq i).1 → x ∈ O (sq i).1 := by
    intro i j x hx hle
    by_contra hxi
    rcases le_total j i with hji | hij
    · exact hxi (hOmono hji hx)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact absurd (hlate i d x hx hxi) (not_lt.mpr hle)
  let A : Set ℕ := {x | ∃ j, x ∈ O (sq j).1}
  have hserve : ∀ a, a ∈ A ∧ a ≠ 0 → ∃ j, b (sq j).1 = a := by
    rintro a ⟨⟨i, hi⟩, h0⟩
    have hja : (Nat.unpair (Nat.pair a i)).1 = a := by simp
    have hmem : a ∈ O (sq (Nat.pair a i)).1 := hOmono (Nat.right_le_pair a i) hi
    refine ⟨Nat.pair a i + 1, ?_⟩
    rw [hbj (Nat.pair a i) (by rw [hja]; exact hmem) (by rw [hja]; exact h0), hja]
  have hpriv : ∀ j, ¬ IsSum (k + 1) (A \ {b (sq j).1}) (N j) := by
    rintro j ⟨f, hf, hs⟩
    have hle : ∀ i, f i ≤ N j := fun i => hs ▸ Finset.single_le_sum (f := f)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    refine hpr j ⟨f, fun i => ⟨⟨?_, hle i⟩, (hf i).2⟩, hs⟩
    obtain ⟨l, hl⟩ := (hf i).1
    exact hstay (j + 1) l (f i) hl ((Nat.mul_le_mul_left κ (hle i)).trans (hNv j).le)
  let J : ℕ → ℕ := fun a => if h : ∃ j, b (sq j).1 = a then Nat.find h else 0
  have hJ : ∀ a, (∃ j, b (sq j).1 = a) → b (sq (J a)).1 = a := by
    intro a h
    have : J a = Nat.find h := by simp only [J, dif_pos h]
    rw [this]
    exact Nat.find_spec h
  refine ⟨A, T₀, ⟨0, hzero _ (sq 0).2⟩, ?_, fun a => N (J a), ?_, ?_⟩
  · intro n hn
    exact (hcover _ (sq n).2 n hn (hvmono.le_apply (x := n))).mono fun x hx => ⟨n, hx⟩
  · intro a ha a' ha' heq
    have hJJ : J a = J a' := hNmono.injective heq
    rw [← hJ a (hserve a ha), ← hJ a' (hserve a' ha'), hJJ]
  · intro a ha h0
    have h := hpriv (J a)
    rwa [hJ a (hserve a ⟨ha, h0⟩)] at h

end Erdos881No

end
