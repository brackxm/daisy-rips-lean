/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.EqualityIso

open Finset
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- Reindex a sum by the actual fiber cardinalities of any finite type map. -/
theorem finset_sum_weight_types {ι : Type*} (U : Finset ι) (a : ι → ℕ) (V : Finset ℕ)
    (ha : ∀ x ∈ U, a x ∈ V) (f : ℕ → ℚ) :
    (∑ x ∈ U, f (a x)) = ∑ j ∈ V, (weightedTypeCount U a j : ℚ) * f j := by
  rw [← Finset.sum_fiberwise_of_maps_to ha]
  apply Finset.sum_congr rfl
  intro j _
  have he : (∑ x ∈ U.filter (fun x => a x = j), f (a x)) =
      ∑ x ∈ U.filter (fun x => a x = j), f j :=
    Finset.sum_congr rfl (fun x hx => congrArg f (Finset.mem_filter.mp hx).2)
  rw [he]
  simp only [Finset.sum_const, nsmul_eq_mul, weightedTypeCount]

/-- Rational unordered-pair value of a type profile. The ordered product sum
subtracts the diagonal before division by two. -/
def weightedTypePairSum (n ell : ℕ) (V : Finset ℕ) (w : ℕ → ℕ) : ℚ :=
  ((∑ i ∈ V, (w i : ℚ) * ∑ j ∈ V, (w j : ℚ) * weightedPointPairValue n ell i j) -
    ∑ i ∈ V, (w i : ℚ) * weightedPointPairValue n ell i i) / 2

theorem weightedPairValue_sum_types {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (U : Finset ι) (a : ι → ℕ) (V : Finset ℕ) (ha : ∀ x ∈ U, a x ∈ V) :
    (∑ T ∈ U.powersetCard 2, matroidWeightedLineValue n ell T a) =
      weightedTypePairSum n ell V (weightedTypeCount U a) := by
  have he := finset_pair_sum_twice U (fun T => matroidWeightedLineValue n ell T a)
  have hp : (∑ P ∈ (U ×ˢ U).filter (fun P => P.1 ≠ P.2),
      matroidWeightedLineValue n ell {P.1,P.2} a) =
      ∑ P ∈ (U ×ˢ U).filter (fun P => P.1 ≠ P.2), weightedPointPairValue n ell (a P.1) (a P.2) :=
    Finset.sum_congr rfl (fun P hP => matroidWeightedLineValue_pair n ell _ _ (Finset.mem_filter.mp hP).2 a)
  rw [hp] at he
  have hoff : (∑ P ∈ (U ×ˢ U).filter (fun P => P.1 ≠ P.2), weightedPointPairValue n ell (a P.1) (a P.2)) =
      (∑ x ∈ U, ∑ y ∈ U, weightedPointPairValue n ell (a x) (a y)) -
        ∑ x ∈ U, weightedPointPairValue n ell (a x) (a x) := by
    rw [Finset.sum_filter, Finset.sum_product, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hf : U.filter (fun y => x ≠ y) = U.erase x := by ext y; simp [ne_comm, and_comm]
    rw [← Finset.sum_filter, hf]
    exact eq_sub_iff_add_eq.mpr (Finset.sum_erase_add U _ hx)
  rw [hoff] at he
  have hrows : (∑ x ∈ U, ∑ y ∈ U, weightedPointPairValue n ell (a x) (a y)) =
      ∑ x ∈ U, ∑ j ∈ V, (weightedTypeCount U a j : ℚ) * weightedPointPairValue n ell (a x) j :=
    Finset.sum_congr rfl (fun x _ => finset_sum_weight_types U a V ha _)
  rw [hrows] at he
  have houter := finset_sum_weight_types U a V ha (fun i =>
    ∑ j ∈ V, (weightedTypeCount U a j : ℚ) * weightedPointPairValue n ell i j)
  have hdiag := finset_sum_weight_types U a V ha (fun i => weightedPointPairValue n ell i i)
  rw [houter, hdiag] at he
  unfold weightedTypePairSum
  linarith

/-- A line value expressed by actual type counts and actual total mass. -/
def weightedProfileLineDelta (n ell mass : ℕ) (V : Finset ℕ) (w : ℕ → ℕ) : ℚ :=
  (∑ i ∈ V, (w i : ℚ) * matroidPointDifference n ell i) - matroidPointDifference n ell mass +
    (2 : ℚ)^ell * ((2 : ℚ)^mass - 1 - ∑ i ∈ V, (w i : ℚ) * ((2 : ℚ)^i - 1)) *
      ((n-ell-mass-1).choose 3 : ℚ) - weightedTypePairSum n ell V w

theorem weightedLineDelta_profile {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (U : Finset ι) (a : ι → ℕ) (V : Finset ℕ) (ha : ∀ x ∈ U, a x ∈ V) :
    matroidWeightedLineDelta n ell U a =
      weightedProfileLineDelta n ell (∑ x ∈ U, a x) V (weightedTypeCount U a) := by
  rw [matroidWeightedLineDelta, matroidWeightedLineValue, weightedPairValue_sum_types n ell U a V ha]
  have hpoint := finset_sum_weight_types U a V ha (matroidPointDifference n ell)
  have hpow := finset_sum_weight_types U a V ha (fun i => (2 : ℚ)^i - 1)
  rw [hpoint, hpow]
  rfl

theorem weightedProfileMass_eq {ι : Type*} (U : Finset ι) (a : ι → ℕ) (V : Finset ℕ)
    (ha : ∀ x ∈ U, a x ∈ V) :
    (∑ x ∈ U, a x) = ∑ j ∈ V, weightedTypeCount U a j * j := by
  exact_mod_cast (finset_sum_weight_types U a V ha (fun j => (j : ℚ)))

theorem weightedProfileCard_eq {ι : Type*} (U : Finset ι) (a : ι → ℕ) (V : Finset ℕ)
    (ha : ∀ x ∈ U, a x ∈ V) : U.card = ∑ j ∈ V, weightedTypeCount U a j := by
  have h := finset_sum_weight_types U a V ha (fun _ => (1 : ℚ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- One type count vanishes exactly when it occurs nowhere in the set. -/
theorem weightedTypeCount_eq_zero_iff {ι : Type*} (U : Finset ι) (a : ι → ℕ) (j : ℕ) :
    weightedTypeCount U a j = 0 ↔ ∀ x ∈ U, a x ≠ j := by
  simp [weightedTypeCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]

/-- A generic actual pair baseline obtained by finite type decomposition. -/
def corankThreeTypedPairBaseline (n ell : ℕ) (V : Finset ℕ) (w : ℕ → ℕ) : ℚ :=
  matroidBooleanBeta n - matroidFlatContribution n ell -
    (∑ i ∈ V, (w i : ℚ) * matroidPointDifference n ell i) + weightedTypePairSum n ell V w

theorem matroidPairBaseline_types {α : Type*} [Fintype α]
    (M : Matroid α) (V : Finset ℕ)
    (hV : ∀ P ∈ matroidRankFlatFinsets M✶ 1, (matroidParallelClassOfFlat M✶ P).card ∈ V) :
    matroidPairBaseline M = corankThreeTypedPairBaseline M.E.toFinset.card M✶.loops.toFinset.card
      V (matroidClassTypeCount M✶) := by
  rw [matroidPairBaseline, finset_sum_weight_types _ _ V hV, weightedPairValue_sum_types _ _ _ _ V hV]
  rfl

end
end DaisyRips
