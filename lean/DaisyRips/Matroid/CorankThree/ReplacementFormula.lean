/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.WeightedLineReplacement

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private theorem sum_pair_incidence {ι : Type*} [DecidableEq ι] (U : Finset ι) (f : ι → ℚ) :
    (∑ T ∈ U.powersetCard 2, ∑ i ∈ T, f i) =
      ((U.card - 1 : ℕ) : ℚ) * ∑ i ∈ U, f i := by
  calc
    _ = ∑ T ∈ U.powersetCard 2, ∑ i ∈ U, if i ∈ T then f i else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hT).1]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h := Finset.card_filter_powersetCard_subset ({i} : Finset ι) U 2
        (Finset.singleton_subset_iff.mpr hi) (by simp)
      simpa only [Finset.singleton_subset_iff, Finset.card_singleton, Nat.reduceSub,
        Nat.choose_one_right] using congrArg (fun c : ℕ => (c : ℚ) * f i) h

private theorem pair_sigma_eq_prod {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (a : ι → ℕ) (hT : T.card = 2) :
    (2 : ℚ) ^ (∑ i ∈ T, a i) - 1 - (∑ i ∈ T, ((2 : ℚ) ^ a i - 1)) =
      ∏ i ∈ T, ((2 : ℚ) ^ a i - 1) := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hT
  simp only [Finset.sum_pair hij, Finset.prod_pair hij, pow_add]
  ring

/-- The expanded weighted line replacement formula. Each pair is a
two-element subset of the line, so no ordering on its points is needed. -/
theorem matroidWeightedLineDelta_eq_expanded {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (U : Finset ι) (a : ι → ℕ) (hU : 2 ≤ U.card) :
    let F (t : ℕ) := matroidFlatContribution n t
    let s (T : Finset ι) := ∑ i ∈ T, a i
    matroidWeightedLineDelta n ell U a =
      -F (ell + s U) + (∑ T ∈ U.powersetCard 2, F (ell + s T)) -
        ((U.card - 2 : ℕ) : ℚ) * (∑ i ∈ U, F (ell + a i)) +
        ((U.card - 1).choose 2 : ℚ) * F ell +
        (2 : ℚ)^ell * (
          ((2 : ℚ)^(s U) - 1 - ∑ i ∈ U, ((2 : ℚ)^a i - 1)) *
            ((n - ell - s U - 1).choose 3 : ℚ) -
          ∑ T ∈ U.powersetCard 2, (∏ i ∈ T, ((2 : ℚ)^a i - 1)) *
            ((n - ell - s T - 1).choose 3 : ℚ)) := by
  let F (t : ℕ) := matroidFlatContribution n t
  let s (T : Finset ι) := ∑ i ∈ T, a i
  have hp (T : Finset ι) (hT : T ∈ U.powersetCard 2) :
      matroidWeightedLineValue n ell T a =
        (∑ i ∈ T, F (ell + a i)) - F (ell + s T) - F ell +
        (2 : ℚ)^ell * ((∏ i ∈ T, ((2 : ℚ)^a i - 1)) *
          ((n - ell - s T - 1).choose 3 : ℚ)) := by
    have hc := (Finset.mem_powersetCard.mp hT).2
    unfold matroidWeightedLineValue matroidPointDifference
    rw [pair_sigma_eq_prod T a hc, Finset.sum_sub_distrib, Finset.sum_const, hc]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, F, s]
    ring
  have hc : U.card.choose 2 = (U.card - 1).choose 2 + (U.card - 1) := by
    have hh := Nat.choose_succ_succ (U.card - 1) 1
    change (U.card - 1 + 1).choose 2 = (U.card - 1).choose 1 + (U.card - 1).choose 2 at hh
    rw [show U.card - 1 + 1 = U.card by omega, Nat.choose_one_right] at hh
    omega
  dsimp only
  unfold matroidWeightedLineDelta
  rw [Finset.sum_congr rfl hp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard, ← Finset.mul_sum]
  rw [sum_pair_incidence U (fun i => F (ell + a i)), hc]
  unfold matroidWeightedLineValue matroidPointDifference
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_add, F, s]
  rw [Nat.cast_sub (by omega : 1 ≤ U.card), Nat.cast_sub hU]
  push_cast
  ring

end
end DaisyRips
