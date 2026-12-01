module

public import Erdos881.Core17
/-! # Node stage_step, part 1: the pieces -/

public section

open Finset

namespace Erdos881No

lemma stage_mem_oldU {Q x : ℕ} {Old X : Finset ℕ} :
    x ∈ oldU Q Old X ↔ x ∈ Old ∨ ∃ z ∈ X, Q * z = x := by
  simp [oldU]

lemma stage_oldU_union (Q : ℕ) (Old X Y : Finset ℕ) :
    oldU Q Old (X ∪ Y) = oldU Q (oldU Q Old X) Y := by
  simp [oldU, image_union, union_assoc]

/-- B5 passes a nonzero element from one side of an equality of sums to the other. -/
lemma B5.mem_of_sum_eq {S : Set ℕ} (hS : B5 S) {b : ℕ} (hb0 : b ≠ 0) {s t : Multiset ℕ}
    (hs : ∀ x ∈ s, x ∈ S) (ht : ∀ x ∈ t, x ∈ S) (hcs : s.card ≤ 5) (hct : t.card ≤ 5)
    (hst : s.sum = t.sum) (hb : b ∈ s) : b ∈ t := by
  have drop : ∀ u : Multiset ℕ, (u.filter (· ≠ 0)).sum = u.sum := by
    intro u
    have h := sum_eq_count_add 0 u
    simpa using h.symm
  have key : s.filter (· ≠ 0) = t.filter (· ≠ 0) := by
    refine hS _ _ (fun x hx => ?_) (fun x hx => ?_)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hcs)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hct) ?_
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨hs x h1, h2⟩
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨ht x h1, h2⟩
    · rw [drop, drop, hst]
  have hb' : b ∈ t.filter (· ≠ 0) := key ▸ Multiset.mem_filter.mpr ⟨hb, hb0⟩
  exact (Multiset.mem_filter.mp hb').1

/-- Type 1 groups satisfy (R4). -/
lemma stage_R4_type1 {S : Set ℕ} (hS : B5 S) {b c y y' : ℕ} (hb0 : b ≠ 0) (hb : b ∈ S)
    (hc : c ∈ S) (hy : y ∈ S) (hy' : y' ∈ S) (f : Fin 4 → ℕ) (hf : ∀ j, f j ∈ S \ {b}) :
    ∑ j, f j ≠ b + c + y + y' := by
  intro h
  have hmem : b ∈ (univ : Finset (Fin 4)).val.map f := by
    refine hS.mem_of_sum_eq (s := {b, c, y, y'}) hb0 ?_ ?_ (by simp) (by simp) ?_ (by simp)
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx
      exact (hf j).1
    · have e : ((univ : Finset (Fin 4)).val.map f).sum = ∑ j, f j := rfl
      rw [e, h]
      simp [add_assoc]
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
  exact (hf j).2 (by simp [hj])

/-- Type 2 groups satisfy (R4). -/
lemma stage_R4_type2 {S : Set ℕ} (hS : B5 S) {b c c' y y' : ℕ} (hb0 : b ≠ 0) (hb : b ∈ S)
    (hc : c ∈ S \ {b}) (hc' : c' ∈ S \ {b}) (hy : y ∈ S \ {b}) (hy' : y' ∈ S \ {b})
    (f : Fin 4 → ℕ) (hf : ∀ j, f j ∈ S) : ∑ j, f j + b ≠ c + c' + y + y' := by
  intro h
  have hmem : b ∈ ({c, c', y, y'} : Multiset ℕ) := by
    refine hS.mem_of_sum_eq (s := b ::ₘ (univ : Finset (Fin 4)).val.map f) hb0 ?_ ?_
      (by simp) (by simp) ?_ (Multiset.mem_cons_self _ _)
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hb
      · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx
        exact hf j
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hc.1
      · exact hc'.1
      · exact hy.1
      · exact hy'.1
    · have e : ((univ : Finset (Fin 4)).val.map f).sum = ∑ j, f j := rfl
      rw [Multiset.sum_cons, e, add_comm b, h]
      simp [add_assoc]
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h1 | h1 | h1 | h1
  · exact hc.2 (by simp [h1])
  · exact hc'.2 (by simp [h1])
  · exact hy.2 (by simp [h1])
  · exact hy'.2 (by simp [h1])

/-- Two small elements of `O` other than `b` with a given sum modulo `Q`. -/
lemma stage_heads {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) (r : ℕ) :
    ∃ y ∈ s.O, ∃ y' ∈ s.O, y ≠ s.b ∧ y' ≠ s.b ∧ y + y' ≡ r [MOD s.Q] ∧
      4 * y ≤ s.v ∧ 4 * y' ≤ s.v := by
  have hQ := hs.Q_ge
  have hbQ := hs.b_lt
  -- pick `r1 ∈ {0, 1, 2}` with `r1 ≠ b` and the complementary residue different from `b`
  let co : ℕ → ℕ := fun r1 => (r + (s.Q - r1)) % s.Q
  have hco : ∀ r1, r1 ≤ 2 → r1 + co r1 ≡ r [MOD s.Q] := by
    intro r1 h1
    have e1 : r1 + (r + (s.Q - r1)) = r + s.Q := by omega
    calc r1 + co r1 ≡ r1 + (r + (s.Q - r1)) [MOD s.Q] := (Nat.mod_modEq _ _).add_left r1
      _ = r + s.Q := e1
      _ ≡ r [MOD s.Q] := by simp [Nat.ModEq]
  have hinj : ∀ r1 r2, r1 ≤ 2 → r2 ≤ 2 → co r1 = s.b → co r2 = s.b → r1 = r2 := by
    intro r1 r2 h1 h2 e1 e2
    have m1 := hco r1 h1
    have m2 := hco r2 h2
    rw [e1] at m1
    rw [e2] at m2
    have m3 : r1 ≡ r2 [MOD s.Q] := Nat.ModEq.add_right_cancel' s.b (m1.trans m2.symm)
    exact Nat.ModEq.eq_of_lt_of_lt m3 (by omega) (by omega)
  have hpick : ∃ r1, r1 ≤ 2 ∧ r1 ≠ s.b ∧ co r1 ≠ s.b := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0 (by omega)
    have h1 := hcon 1 (by omega)
    have h2 := hcon 2 (by omega)
    have e01 := hinj 0 1 (by omega) (by omega)
    have e02 := hinj 0 2 (by omega) (by omega)
    have e12 := hinj 1 2 (by omega) (by omega)
    by_cases b0 : 0 = s.b
    · exact absurd (e12 (h1 (by omega)) (h2 (by omega))) (by omega)
    · by_cases b1 : 1 = s.b
      · exact absurd (e02 (h0 b0) (h2 (by omega))) (by omega)
      · exact absurd (e01 (h0 b0) (h1 b1)) (by omega)
  obtain ⟨r1, hr1, hne, hcne⟩ := hpick
  obtain ⟨y, hy, -, -, -, hym, -, hy4, -⟩ := hs.rich r1 (by omega) hne
  obtain ⟨y', hy', -, -, -, hym', -, hy4', -⟩ :=
    hs.rich (co r1) (Nat.mod_lt _ (by omega)) hcne
  refine ⟨y, hy, y', hy', ?_, ?_, ?_, hy4, hy4'⟩
  · rintro rfl
    exact hne (by rw [← hym, Nat.mod_eq_of_lt hbQ])
  · rintro rfl
    exact hcne (by rw [← hym', Nat.mod_eq_of_lt hbQ])
  · refine Nat.ModEq.trans ?_ (hco r1 hr1)
    refine Nat.ModEq.add ?_ ?_
    · rw [← hym]; exact (Nat.mod_modEq _ _).symm
    · rw [← hym']; exact (Nat.mod_modEq _ _).symm

/-- Step 5: translators. -/
lemma stage_translators (q : ℕ) (hq : 0 < q) (Old : Finset ℕ) (hOld : B5 (Old : Set ℕ)) (M : ℕ)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r < q) :
    ∃ Tr : Finset ℕ, B5 ((Old ∪ Tr : Finset ℕ) : Set ℕ) ∧ #Tr ≤ 2 * #R ∧
      (∀ x ∈ Tr, M < x ∧ x % q ∈ R) ∧
      ∀ r ∈ R, ∃ x ∈ Tr, ∃ y ∈ Tr, x ≠ y ∧ x % q = r ∧ y % q = r := by
  induction R using Finset.induction_on with
  | empty => exact ⟨∅, by simpa using hOld, by simp, by simp, by simp⟩
  | insert r R hr ih =>
    obtain ⟨Tr, hB, hc, hT, hP⟩ := ih fun r' h => hR r' (mem_insert_of_mem h)
    have hrq : r < q := hR r (mem_insert_self r R)
    -- one new element, five times larger than everything so far
    have add_one : ∀ S : Finset ℕ, B5 (S : Set ℕ) →
        ∃ x, M < x ∧ x % q = r ∧ (∀ z ∈ S, 5 * z < x) ∧ B5 ((insert x S : Finset ℕ) : Set ℕ) := by
      intro S hS
      let L := M + 5 * S.sup id + 1
      refine ⟨q * L + r, ?_, ?_, ?_, ?_⟩
      · have : L ≤ q * L := Nat.le_mul_of_pos_left L hq
        omega
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrq]
      · intro z hz
        have h1 : z ≤ S.sup id := le_sup (f := id) hz
        have : L ≤ q * L := Nat.le_mul_of_pos_left L hq
        omega
      · rw [coe_insert]
        refine hS.insert_large ?_ ?_
        · have : L ≤ q * L := Nat.le_mul_of_pos_left L hq
          omega
        · intro z hz
          have h1 : z ≤ S.sup id := le_sup (f := id) (mem_coe.mp hz)
          have : L ≤ q * L := Nat.le_mul_of_pos_left L hq
          omega
    obtain ⟨x, hxM, hxr, hxS, hxB⟩ := add_one (Old ∪ Tr) hB
    obtain ⟨y, hyM, hyr, hyS, hyB⟩ := add_one (insert x (Old ∪ Tr)) hxB
    have hxy : x ≠ y := by
      have := hyS x (mem_insert_self _ _)
      omega
    refine ⟨insert y (insert x Tr), ?_, ?_, ?_, ?_⟩
    · have e : Old ∪ insert y (insert x Tr) = insert y (insert x (Old ∪ Tr)) := by
        rw [union_insert, union_insert]
      rw [e]; exact hyB
    · have h1 := card_insert_le y (insert x Tr)
      have h2 := card_insert_le x Tr
      rw [card_insert_of_notMem hr]
      omega
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨hyM, hyr ▸ mem_insert_self _ _⟩
      · rcases mem_insert.mp hz with rfl | hz
        · exact ⟨hxM, hxr ▸ mem_insert_self _ _⟩
        · exact ⟨(hT z hz).1, mem_insert_of_mem (hT z hz).2⟩
    · intro r' hr'
      rcases mem_insert.mp hr' with rfl | hr'
      · exact ⟨x, mem_insert_of_mem (mem_insert_self _ _), y, mem_insert_self _ _, hxy, hxr, hyr⟩
      · obtain ⟨x', hx', y', hy', h⟩ := hP r' hr'
        exact ⟨x', mem_insert_of_mem (mem_insert_of_mem hx'), y',
          mem_insert_of_mem (mem_insert_of_mem hy'), h⟩

end Erdos881No

end
