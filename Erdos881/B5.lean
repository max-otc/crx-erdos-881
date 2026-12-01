module

public import Mathlib

/-! # B5 sets: L6 and "a large element keeps B5" -/

public section

namespace Erdos881No

open Finset

/-- Sums of at most five nonzero elements of `S` determine the multiset. -/
@[expose] def B5 (S : Set ℕ) : Prop :=
  ∀ s t : Multiset ℕ, (∀ x ∈ s, x ∈ S ∧ x ≠ 0) → (∀ x ∈ t, x ∈ S ∧ x ≠ 0) →
    s.card ≤ 5 → t.card ≤ 5 → s.sum = t.sum → s = t

lemma B5.mono {S S' : Set ℕ} (h : B5 S') (hSS : S ⊆ S') : B5 S := fun s t hs ht =>
  h s t (fun x hx => ⟨hSS (hs x hx).1, (hs x hx).2⟩) (fun x hx => ⟨hSS (ht x hx).1, (ht x hx).2⟩)

lemma sum_lt_of_small {w : ℕ} (hw : 0 < w) {s : Multiset ℕ} (hs : ∀ x ∈ s, 5 * x < w)
    (hc : s.card ≤ 5) : s.sum < w := by
  have h1 : s.sum ≤ s.card • ((w - 1) / 5) :=
    Multiset.sum_le_card_nsmul s _ fun x hx => by have := hs x hx; omega
  have h2 : s.card • ((w - 1) / 5) ≤ 5 * ((w - 1) / 5) := by
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hc
  omega

/-- The part of a multiset equal to `w`, and the rest. -/
lemma sum_eq_count_add (w : ℕ) (s : Multiset ℕ) :
    s.sum = s.count w * w + (s.filter (· ≠ w)).sum := by
  conv_lhs => rw [← Multiset.filter_add_not (· = w) s]
  rw [Multiset.sum_add, Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul]

/-- A new element larger than five times every old one keeps B5. -/
theorem B5.insert_large {S : Set ℕ} {w : ℕ} (hS : B5 S) (hw0 : 0 < w)
    (hw : ∀ x ∈ S, 5 * x < w) : B5 (insert w S) := by
  have small : ∀ s : Multiset ℕ, (∀ x ∈ s, x ∈ insert w S ∧ x ≠ 0) → s.card ≤ 5 →
      (∀ x ∈ s.filter (· ≠ w), x ∈ S ∧ x ≠ 0) ∧ (s.filter (· ≠ w)).card ≤ 5 ∧
        (s.filter (· ≠ w)).sum < w := by
    intro s hs hc
    have h1 : ∀ x ∈ s.filter (· ≠ w), x ∈ S ∧ x ≠ 0 := fun x hx => by
      obtain ⟨hxs, hxw⟩ := Multiset.mem_filter.mp hx
      exact ⟨(hs x hxs).1.resolve_left hxw, (hs x hxs).2⟩
    have h2 : (s.filter (· ≠ w)).card ≤ 5 :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans hc
    exact ⟨h1, h2, sum_lt_of_small hw0 (fun x hx => hw x (h1 x hx).1) h2⟩
  intro s t hs ht hcs hct hst
  obtain ⟨hs1, hs2, hs3⟩ := small s hs hcs
  obtain ⟨ht1, ht2, ht3⟩ := small t ht hct
  rw [sum_eq_count_add w s, sum_eq_count_add w t] at hst
  have hcount : s.count w = t.count w := by
    rcases lt_trichotomy (s.count w) (t.count w) with h | h | h
    · have : (s.count w + 1) * w ≤ t.count w * w := Nat.mul_le_mul_right w h
      have e : (s.count w + 1) * w = s.count w * w + w := by ring
      omega
    · exact h
    · have : (t.count w + 1) * w ≤ s.count w * w := Nat.mul_le_mul_right w h
      have e : (t.count w + 1) * w = t.count w * w + w := by ring
      omega
  have hrest : s.filter (· ≠ w) = t.filter (· ≠ w) :=
    hS _ _ hs1 ht1 hs2 ht2 (by rw [hcount] at hst; omega)
  rw [← Multiset.filter_add_not (· = w) s, ← Multiset.filter_add_not (· = w) t,
    Multiset.filter_eq', Multiset.filter_eq', hcount]
  exact congrArg _ hrest

/-- The value of an atom: nothing, an old element, or a label. -/
@[expose] def atomVal {Λ : Type*} {Old : Finset ℕ} (val : Λ → ℕ) : Option (Old ⊕ Λ) → ℕ
  | none => 0
  | some (Sum.inl x) => x
  | some (Sum.inr l) => val l

lemma exists_fin (m : ℕ) (u : Multiset ℕ) (h : u.card = m) :
    ∃ a : Fin m → ℕ, (univ : Finset (Fin m)).val.map a = u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  have hl : l.length = m := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

/-- A multiset of at most five naturals, padded with zeros to a function on `Fin 5`. -/
lemma exists_fin5 (s : Multiset ℕ) (hs : s.card ≤ 5) :
    ∃ a : Fin 5 → ℕ, (univ : Finset (Fin 5)).val.map a = s + Multiset.replicate (5 - s.card) 0 :=
  exists_fin 5 _ (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)

/-- L6: B5 from codes. -/
theorem B5_of_codes {Λ : Type*} [DecidableEq Λ] (Old : Finset ℕ) (hOld : B5 (Old : Set ℕ))
    (val : Λ → ℕ)
    (h : ∀ p p' : Fin 5 → Option (Old ⊕ Λ),
      (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) →
        ∑ i, atomVal val (p i) ≠ ∑ i, atomVal val (p' i)) :
    B5 ((Old : Set ℕ) ∪ Set.range val) := by
  classical
  -- one fixed atom for each value
  let lift : ℕ → Option (Old ⊕ Λ) := fun x =>
    if hx : x ∈ Old then some (Sum.inl ⟨x, hx⟩)
    else if hr : ∃ l, val l = x then (if x = 0 then none else some (Sum.inr hr.choose)) else none
  have hlift0 : 0 ∉ Old → lift 0 = none := fun h0 => by
    simp only [lift, dif_neg h0]; split_ifs <;> rfl
  have hval : ∀ x, (x ∈ (Old : Set ℕ) ∪ Set.range val ∨ x = 0) → atomVal val (lift x) = x := by
    intro x hx
    by_cases hxO : x ∈ Old
    · simp [lift, hxO, atomVal]
    · by_cases h0 : x = 0
      · subst h0; rw [hlift0 hxO]; rfl
      · have hr : ∃ l, val l = x := by
          rcases hx with (hx | hx) | hx
          · exact absurd (mem_coe.mp hx) hxO
          · exact hx
          · exact absurd hx h0
        simp only [lift, dif_neg hxO, dif_pos hr, if_neg h0, atomVal]
        exact hr.choose_spec
  -- the atom of a new value determines the value
  have hnew : ∀ x, x ∉ Old → x ≠ 0 → (∃ l, val l = x) →
      ∃ l, lift x = some (Sum.inr l) ∧ ∀ y, lift y = some (Sum.inr l) ↔ y = x := by
    intro x hxO h0 hr
    have hx : lift x = some (Sum.inr hr.choose) := by
      simp only [lift, dif_neg hxO, dif_pos hr, if_neg h0]
    refine ⟨hr.choose, hx, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hx⟩⟩
    have hyO : y ∉ Old := fun hyO => by simp [lift, hyO] at hy
    have hyr : ∃ l, val l = y := by
      by_contra hyr
      simp [lift, hyO, hyr] at hy
    have hy0 : y ≠ 0 := fun hy0 => by simp [lift, hyO, hyr, hy0] at hy
    have hy' : hyr.choose = hr.choose := by
      simpa only [lift, dif_neg hyO, dif_pos hyr, if_neg hy0, Option.some.injEq,
        Sum.inr.injEq] using hy
    rw [← hyr.choose_spec, hy', hr.choose_spec]
  intro s t hs ht hcs hct hst
  obtain ⟨a, ha⟩ := exists_fin5 s hcs
  obtain ⟨c, hc⟩ := exists_fin5 t hct
  -- every entry of the padded function has a value
  have mem_of : ∀ (u : Multiset ℕ) (f : Fin 5 → ℕ),
      (∀ x ∈ u, x ∈ (Old : Set ℕ) ∪ Set.range val ∧ x ≠ 0) →
      (univ : Finset (Fin 5)).val.map f = u + Multiset.replicate (5 - u.card) 0 →
      ∀ i, f i ∈ (Old : Set ℕ) ∪ Set.range val ∨ f i = 0 := by
    intro u f hu hf i
    have : f i ∈ u + Multiset.replicate (5 - u.card) 0 := by
      rw [← hf]; exact Multiset.mem_map_of_mem f (mem_univ i)
    rcases Multiset.mem_add.mp this with h1 | h1
    · exact Or.inl (hu _ h1).1
    · exact Or.inr (Multiset.eq_of_mem_replicate h1)
  have sum_of : ∀ (u : Multiset ℕ) (f : Fin 5 → ℕ),
      (univ : Finset (Fin 5)).val.map f = u + Multiset.replicate (5 - u.card) 0 →
      ∑ i, f i = u.sum := by
    intro u f hf
    have : ∑ i, f i = ((univ : Finset (Fin 5)).val.map f).sum := rfl
    rw [this, hf]; simp
  have count_of : ∀ (u : Multiset ℕ) (f : Fin 5 → ℕ),
      (univ : Finset (Fin 5)).val.map f = u + Multiset.replicate (5 - u.card) 0 →
      ∀ x, x ≠ 0 → #{i | f i = x} = u.count x := by
    intro u f hf x hx
    have h1 : ((univ : Finset (Fin 5)).val.map f).count x = u.count x := by
      rw [hf, Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hx), add_zero]
    rw [← h1, Multiset.count_map, card_def, filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ => eq_comm
  have hsum : ∑ i, atomVal val (lift (a i)) = ∑ i, atomVal val (lift (c i)) := by
    rw [sum_congr rfl fun i _ => hval _ (mem_of s a hs ha i),
      sum_congr rfl fun i _ => hval _ (mem_of t c ht hc i), sum_of s a ha, sum_of t c hc, hst]
  have hcounts : ∀ x, x ∉ Old → x ≠ 0 → s.count x = t.count x := by
    intro x hxO h0
    by_cases hr : ∃ l, val l = x
    · obtain ⟨l, -, hl⟩ := hnew x hxO h0 hr
      by_contra hne
      refine h (fun i => lift (a i)) (fun i => lift (c i)) ⟨l, ?_⟩ hsum
      simp only [hl]
      rw [count_of s a ha x h0, count_of t c hc x h0]
      exact hne
    · have hxs : x ∉ s := fun hx => by
        rcases (hs x hx).1 with h1 | h1
        · exact hxO (mem_coe.mp h1)
        · exact hr h1
      have hxt : x ∉ t := fun hx => by
        rcases (ht x hx).1 with h1 | h1
        · exact hxO (mem_coe.mp h1)
        · exact hr h1
      rw [Multiset.count_eq_zero_of_notMem hxs, Multiset.count_eq_zero_of_notMem hxt]
  have hnewpart : s.filter (· ∉ Old) = t.filter (· ∉ Old) := by
    ext x
    simp only [Multiset.count_filter]
    by_cases hxO : x ∈ Old
    · simp [hxO]
    · simp only [hxO, not_false_eq_true, if_true]
      by_cases h0 : x = 0
      · subst h0
        rw [Multiset.count_eq_zero_of_notMem fun hx => (hs 0 hx).2 rfl,
          Multiset.count_eq_zero_of_notMem fun hx => (ht 0 hx).2 rfl]
      · exact hcounts x hxO h0
  have es := Multiset.filter_add_not (· ∈ Old) s
  have et := Multiset.filter_add_not (· ∈ Old) t
  have hold : s.filter (· ∈ Old) = t.filter (· ∈ Old) := by
    refine hOld _ _ (fun x hx => ?_) (fun x hx => ?_)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hcs)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hct) ?_
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨mem_coe.mpr h2, (hs x h1).2⟩
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨mem_coe.mpr h2, (ht x h1).2⟩
    · have e1 := congrArg Multiset.sum es
      have e2 := congrArg Multiset.sum et
      rw [Multiset.sum_add] at e1 e2
      rw [hnewpart] at e1
      omega
  rw [← es, ← et, hold, hnewpart]

end Erdos881No

end
