/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.SpacingGraph
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

open Finset Polynomial SimpleGraph
open scoped Classical

namespace DaisyRips

/-- Two distinct positions are adjacent if one clockwise gap is at most p. -/
def circularSpacingGraph (p n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((j - i).val ≤ p ∨ (i - j).val ≤ p)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

theorem circularSpacingGraph_one (n : ℕ) : circularSpacingGraph 1 n = SimpleGraph.cycleGraph n := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    ext i j
    rw [SimpleGraph.cycleGraph_adj']
    change i ≠ j ∧ (((j - i).val ≤ 1) ∨ (i - j).val ≤ 1) ↔ _
    have hpos (a b : Fin (n + 1)) (h : a ≠ b) : 0 < (a - b).val := by
      by_contra! hz
      have he : a - b = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      exact h (sub_eq_zero.mp he)
    constructor
    · rintro ⟨hne, ha⟩
      rcases ha with ha | ha
      · exact Or.inr (by have := hpos j i hne.symm; omega)
      · exact Or.inl (by have := hpos i j hne; omega)
    · intro h
      have hne : i ≠ j := by
        intro he
        subst j
        simp at h
      exact ⟨hne, h.symm.imp (by omega) (by omega)⟩

private theorem val_sub_of_le {N : ℕ} (a b : Fin N) (h : a.val ≤ b.val) :
    (b - a).val = b.val - a.val := by
  rw [Fin.val_sub, show N - a.val + b.val = N + (b.val - a.val) by omega]
  simp [Nat.mod_eq_of_lt (by omega : b.val - a.val < N)]

private theorem val_sub_of_lt {N : ℕ} (a b : Fin N) (h : a.val < b.val) :
    (a - b).val = N - (b.val - a.val) := by
  rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
  omega

/-- For ordered positions, the two forward gaps are the linear gap and its complement. -/
theorem circularSpacingGraph_adj_of_le {p N : ℕ} {a b : Fin N} (h : a.val ≤ b.val) :
    (circularSpacingGraph p N).Adj a b ↔
      a ≠ b ∧ (b.val ≤ a.val + p ∨ N + a.val ≤ b.val + p) := by
  by_cases hab : a = b
  · subst b
    simp [circularSpacingGraph]
  have hlt : a.val < b.val := by
    have hne : a.val ≠ b.val := by exact fun he => hab (Fin.ext he)
    omega
  change a ≠ b ∧ ((b - a).val ≤ p ∨ (a - b).val ≤ p) ↔ _
  rw [val_sub_of_le a b h, val_sub_of_lt a b hlt]
  omega

private def circularRotation (p n : ℕ) (r : Fin (n + 1)) :
    circularSpacingGraph p (n + 1) ≃g circularSpacingGraph p (n + 1) :=
  ⟨Equiv.addRight r, by
    intro a b
    change (a + r ≠ b + r ∧
      (((b + r) - (a + r)).val ≤ p ∨ ((a + r) - (b + r)).val ≤ p)) ↔ _
    have hba : b + r - (a + r) = b - a := by abel
    have hab : a + r - (b + r) = a - b := by abel
    rw [hba, hab]
    simp [circularSpacingGraph]⟩

private theorem circular_outside_zero (p n : ℕ) (i : Fin (n + 1)) :
    i ∈ graphOutsideClosedNeighborhood (circularSpacingGraph p (n + 1)) 0 ↔
      p + 1 ≤ i.val ∧ i.val + p ≤ n := by
  change (i ≠ 0 ∧ ¬(circularSpacingGraph p (n + 1)).Adj 0 i) ↔ _
  rw [circularSpacingGraph_adj_of_le (by simp)]
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, zero_add]
  omega

private def circularOutsideZeroIso (p n : ℕ) :
    spacingGraph p (n - 2 * p) ≃g
      (circularSpacingGraph p (n + 1)).induce
        (graphOutsideClosedNeighborhood (circularSpacingGraph p (n + 1)) 0) := by
  let s := graphOutsideClosedNeighborhood (circularSpacingGraph p (n + 1)) 0
  let e : Fin (n - 2 * p) ≃ s :=
    { toFun := fun i =>
        ⟨⟨p + 1 + i.val, by have := i.isLt; omega⟩,
          (circular_outside_zero p n _).mpr (by have := i.isLt; dsimp; omega)⟩
      invFun := fun j => ⟨j.val.val - (p + 1),
        by have := (circular_outside_zero p n _).mp j.prop; omega⟩
      left_inv := fun i => Fin.ext (by simp)
      right_inv := fun j => Subtype.ext (Fin.ext (by
        have h := (circular_outside_zero p n _).mp j.prop
        change p + 1 + (j.val.val - (p + 1)) = j.val.val
        omega)) }
  refine ⟨e, ?_⟩
  intro a b
  change (circularSpacingGraph p (n + 1)).Adj (e a).val (e b).val ↔
    (spacingGraph p (n - 2 * p)).Adj a b
  have he (i : Fin (n - 2 * p)) : (e i).val.val = p + 1 + i.val := rfl
  wlog h : a.val ≤ b.val generalizing a b
  · have hs := this (a := b) (b := a) (by omega)
    exact ⟨fun ha => (hs.mp ha.symm).symm, fun ha => (hs.mpr ha.symm).symm⟩
  rw [circularSpacingGraph_adj_of_le (by rw [he, he]; omega)]
  change _ ↔ a ≠ b ∧ a.val ≤ b.val + p ∧ b.val ≤ a.val + p
  simp only [ne_eq, Fin.ext_iff, he]
  have hb := b.isLt
  omega

private def circularOutsideIso (p n : ℕ) (v : Fin (n + 1)) :
    spacingGraph p (n - 2 * p) ≃g
      (circularSpacingGraph p (n + 1)).induce
        (graphOutsideClosedNeighborhood (circularSpacingGraph p (n + 1)) v) := by
  let e := circularRotation p n v
  apply (circularOutsideZeroIso p n).trans
  apply e.induce
  have hmem (i : Fin (n + 1)) :
      e i ∈ graphOutsideClosedNeighborhood (circularSpacingGraph p (n + 1)) v ↔
        i ∈ graphOutsideClosedNeighborhood (circularSpacingGraph p (n + 1)) 0 := by
    have hv : e 0 = v := by change (0 : Fin (n + 1)) + v = _; simp
    change (e i ≠ v ∧ ¬(circularSpacingGraph p (n + 1)).Adj v (e i)) ↔
      (i ≠ 0 ∧ ¬(circularSpacingGraph p (n + 1)).Adj 0 i)
    rw [← hv, e.injective.ne_iff, e.map_rel_iff]
  refine ⟨fun i hi => (hmem i).mpr hi, e.injective.injOn, ?_⟩
  intro j hj
  exact ⟨e.symm j, (hmem (e.symm j)).mp (by simpa using hj), e.apply_symm_apply j⟩

/-- Ordinary Lucas supports are the independent sets for p=1. -/
noncomputable def circularSpacingEnumerator (p n : ℕ) : Polynomial ℚ :=
  faceEnumerator (graphIndependenceFamily (circularSpacingGraph p n))

theorem circularSpacingEnumerator_derivative (p n : ℕ) :
    (circularSpacingEnumerator p (n + 1)).derivative = C (n + 1 : ℚ) * spacingEnumerator p (n - 2*p) := by
  unfold circularSpacingEnumerator
  rw [graphIndependencePolynomial_derivative]
  have he (v : Fin (n + 1)) :
      faceEnumerator (graphIndependenceFamily ((circularSpacingGraph p (n + 1)).induce
        (graphOutsideClosedNeighborhood (circularSpacingGraph p (n + 1)) v))) =
        spacingEnumerator p (n - 2*p) :=
    (graphIndependencePolynomial_eq_of_iso (circularOutsideIso p n v)).symm
  simp_rw [he]
  simp [nsmul_eq_mul]

theorem circularSpacingEnumerator_eval_zero (p n : ℕ) :
    (circularSpacingEnumerator p n).eval 0 = 1 := by
  rw [circularSpacingEnumerator, faceEnumerator_eval_zero]
  have h : (∅ : Finset (Fin n)) ∈ graphIndependenceFamily (circularSpacingGraph p n) := by
    simp [graphIndependenceFamily]
  rw [ite_eq_left h]

theorem circularSpacingEnumerator_zero (p : ℕ) : circularSpacingEnumerator p 0 = 1 := by
  have he : circularSpacingGraph p 0 = spacingGraph p 0 := Subsingleton.elim _ _
  rw [circularSpacingEnumerator, he, ← spacingEnumerator, spacingEnumerator_zero]

theorem circularSpacingEnumerator_coeff_one (p n : ℕ) :
    (circularSpacingEnumerator p n).coeff 1 = n := by
  cases n with
  | zero => simp [circularSpacingEnumerator_zero, coeff_one]
  | succ n =>
    have he := congrArg (fun P : Polynomial ℚ => P.coeff 0) (circularSpacingEnumerator_derivative p n)
    rw [coeff_derivative, coeff_C_mul, spacingEnumerator_coeff] at he
    simpa using he

/-- Count a marked occupied position and remove its closed neighborhood. -/
theorem circularSpacingEnumerator_coeff_mul {p n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    (circularSpacingEnumerator p n).coeff k * (k : ℚ) =
      (n : ℚ) * (((n - p * k - 1).choose (k - 1)) : ℚ) := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      have he := congrArg (fun P : Polynomial ℚ => P.coeff k)
        (circularSpacingEnumerator_derivative p n)
      rw [coeff_derivative, coeff_C_mul, spacingEnumerator_coeff] at he
      simp only [Nat.cast_succ, Nat.succ_sub_one]
      have h : n - 2 * p - p * (k - 1) = n + 1 - p * (k + 1) - 1 := by
        have hmul : p * (k + 1) = 2 * p + p * (k - 1) := by
          have hkk : k + 1 = (k - 1) + 2 := by omega
          rw [hkk, Nat.mul_add]
          ring
        rw [hmul, Nat.sub_sub n]
        omega
      rwa [← h]

theorem circularSpacingEnumerator_coeff {p n k : ℕ} (hk : 1 ≤ k)
    (hbound : k ≤ n / (p + 1)) :
    (circularSpacingEnumerator p n).coeff k =
      (n : ℚ) / ((n - p * k : ℕ) : ℚ) * ((n - p * k).choose k : ℚ) := by
  have hmul : k * (p + 1) ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hbound
  have hexpand : k * (p + 1) = p * k + k := by ring
  have hn : 0 < n := by omega
  have ht : k ≤ n - p * k := by omega
  have ht₀ : (0 : ℚ) < ((n - p * k : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < n - p * k)
  have hk₀ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  by_cases h : k = 1
  · subst k
    rw [circularSpacingEnumerator_coeff_one, Nat.choose_one_right]
    field_simp [ht₀.ne']
  have hc : ((n - p * k).choose k : ℚ) * (k : ℚ) =
      ((n - p * k : ℕ) : ℚ) * ((n - p * k - 1).choose (k - 1) : ℚ) := by
    have hh := Nat.choose_mul (n := n - p * k) (s := 1) hk
    simp only [Nat.choose_one_right] at hh
    exact_mod_cast hh
  calc
    _ = (n : ℚ) * ((n - p * k - 1).choose (k - 1) : ℚ) / (k : ℚ) :=
      (eq_div_iff hk₀.ne').mpr (circularSpacingEnumerator_coeff_mul hn (by omega))
    _ = _ := by
      field_simp [hk₀.ne', ht₀.ne']
      linear_combination -hc

private theorem circularSpacingEnumerator_coeff_zero_of_large {p n k : ℕ} (hn : 0 < n)
    (hk : 2 ≤ k) (hlarge : n / (p + 1) < k) :
    (circularSpacingEnumerator p n).coeff k = 0 := by
  have hmul : n < k * (p + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp hlarge
  have hexpand : k * (p + 1) = p * k + k := by ring
  have hc := circularSpacingEnumerator_coeff_mul (p := p) hn hk
  rw [Nat.choose_eq_zero_of_lt (by omega : n - p * k - 1 < k - 1), Nat.cast_zero, mul_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_right (by exact_mod_cast (by omega : k ≠ 0))

/-- The binomial sum for the circular `p`-cube's sphere count. -/
theorem circularSpacingSphereCount_eq_sum (p n : ℕ) (hn : 0 < n) :
    (explicitGlobalSphereCount (graphIndependenceFamily (circularSpacingGraph p n)) : ℚ) =
      ∑ k ∈ Finset.Icc 3 (n / (p + 1)),
        ((n : ℚ) / ((n - p * k : ℕ) : ℚ)) * ((n - p * k).choose k : ℚ) *
          ((k.choose 3 + (k - 1).choose 3 : ℕ) : ℚ) := by
  let D := graphIndependenceFamily (circularSpacingGraph p n)
  let A := D.toFinset.filter (fun S => 3 ≤ S.card)
  let w (k : ℕ) : ℚ := ((k.choose 3 + (k - 1).choose 3 : ℕ) : ℚ)
  have hmap : ∀ S ∈ A, S.card ∈ Finset.Icc 3 (n / (p + 1)) := by
    intro S hS
    obtain ⟨hS, hlo⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_Icc.mpr ⟨hlo, ?_⟩
    by_contra! hhi
    have hzero := circularSpacingEnumerator_coeff_zero_of_large (p := p) hn (by omega) hhi
    rw [circularSpacingEnumerator, faceEnumerator_coeff_card] at hzero
    have hm : S ∈ D.toFinset.filter (fun T => T.card = S.card) :=
      Finset.mem_filter.mpr ⟨hS, rfl⟩
    exact (Finset.card_pos.mpr ⟨S, hm⟩).ne' (by exact_mod_cast hzero)
  rw [explicitGlobalSphereCount_graphIndependenceFamily, faceSizeSphereCount, Nat.cast_sum]
  change (∑ S ∈ D.toFinset, w S.card) = _
  have htrim : (∑ S ∈ D.toFinset, w S.card) = ∑ S ∈ A, w S.card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : 3 ≤ S.card
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      simp only [w, Nat.choose_eq_zero_of_lt (by omega : S.card < 3),
        Nat.choose_eq_zero_of_lt (by omega : S.card - 1 < 3), Nat.add_zero, Nat.cast_zero]
  rw [htrim, ← Finset.sum_fiberwise_of_maps_to' hmap w]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk₀, hkb⟩ := Finset.mem_Icc.mp hk
  have hA : A.filter (fun S => S.card = k) = D.toFinset.filter (fun S => S.card = k) := by
    ext S
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hS, _⟩, rfl⟩
      exact ⟨hS, rfl⟩
    · rintro ⟨hS, rfl⟩
      exact ⟨⟨hS, hk₀⟩, rfl⟩
  rw [hA, Finset.sum_const, nsmul_eq_mul, ← faceEnumerator_coeff_card]
  exact congrArg (· * w k) (circularSpacingEnumerator_coeff (by omega) hkb)

open _root_.ContinuousMap in
theorem circularSpacingSphereModel (p n : ℕ) :
    Nonempty
      (geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily (circularSpacingGraph p n))) ≃ₕ
        SphereBouquetThree (explicitGlobalSphereCount (graphIndependenceFamily (circularSpacingGraph p n)))) := by
  apply scaleTwoRips_countedSphereModel (graphIndependenceFamily_downClosed _)
  exact ⟨∅, by simp [graphIndependenceFamily]⟩

end DaisyRips
