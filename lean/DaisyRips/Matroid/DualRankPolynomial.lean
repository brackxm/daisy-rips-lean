/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.DualRank
import DaisyRips.Combinatorics.SphereCountPolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Actual ground subsets classified by their actual dual rank. -/
def matroidDualRankLayerFinsets {α : Type*} [Fintype α] (M : Matroid α) (j : ℕ) :
    Finset (Finset α) :=
  M.E.toFinset.powerset.filter (fun S => matroidFinsetRank M✶ S = j)

theorem mem_matroidDualRankLayerFinsets {α : Type*} [Fintype α]
    (M : Matroid α) (j : ℕ) (S : Finset α) :
    S ∈ matroidDualRankLayerFinsets M j ↔
      S ⊆ M.E.toFinset ∧ matroidFinsetRank M✶ S = j := by
  simp only [matroidDualRankLayerFinsets, Finset.mem_filter, Finset.mem_powerset]

def matroidDualRankLayerCount {α : Type*} [Fintype α] (M : Matroid α) (j : ℕ) : ℕ :=
  (matroidDualRankLayerFinsets M j).card

/-- The weighted complement sum retains the size of every actual subset. -/
def matroidDualComplementRankLayer {α : Type*} [Fintype α] (M : Matroid α) (j : ℕ) :
    Polynomial ℚ :=
  ∑ S ∈ matroidDualRankLayerFinsets M j, (Polynomial.X : Polynomial ℚ) ^
    (M.E.toFinset.card - S.card)

theorem matroidDualComplementRankLayer_eval_one {α : Type*} [Fintype α]
    (M : Matroid α) (j : ℕ) :
    (matroidDualComplementRankLayer M j).eval 1 = (matroidDualRankLayerCount M j : ℚ) := by
  simp [matroidDualComplementRankLayer, matroidDualRankLayerCount, Polynomial.eval_finsetSum]

/-- Complementation identifies actual primal independence with the full-rank
dual stratum while preserving the complete independence enumerator. -/
theorem matroidIndependencePolynomial_eq_dual_top_layer {α : Type*} [Fintype α]
    (M : Matroid α) :
    faceEnumerator (matroidIndependenceFamily M) =
      matroidDualComplementRankLayer M M✶.eRank.toNat := by
  unfold faceEnumerator matroidDualComplementRankLayer
  refine Finset.sum_nbij' (fun S => M.E.toFinset \ S)
    (fun S => M.E.toFinset \ S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hI : S ∈ matroidIndependenceFamily M := Set.mem_toFinset.mp hS
    have hsE : S ⊆ M.E.toFinset := fun a ha => Set.mem_toFinset.mpr (hI.subset_ground ha)
    apply (mem_matroidDualRankLayerFinsets M _ _).mpr
    exact ⟨Finset.sdiff_subset, (matroidIndep_iff_dual_complement_rank M S hsE).mp hI⟩
  · intro S hS
    obtain ⟨hsE, hr⟩ := (mem_matroidDualRankLayerFinsets M _ S).mp hS
    apply Set.mem_toFinset.mpr
    apply (matroidIndep_iff_dual_complement_rank M (M.E.toFinset \ S) Finset.sdiff_subset).mpr
    rwa [Finset.sdiff_sdiff_eq_self hsE]
  · intro S hS
    have hI : S ∈ matroidIndependenceFamily M := Set.mem_toFinset.mp hS
    apply Finset.sdiff_sdiff_eq_self
    intro a ha
    exact Set.mem_toFinset.mpr (hI.subset_ground ha)
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self ((mem_matroidDualRankLayerFinsets M _ S).mp hS).1
  · intro S hS
    have hI : S ∈ matroidIndependenceFamily M := Set.mem_toFinset.mp hS
    have hcard := Finset.card_sdiff_add_card_eq_card
      (show S ⊆ M.E.toFinset from fun a ha => Set.mem_toFinset.mpr (hI.subset_ground ha))
    congr 1
    omega

theorem matroidIndependentSetCount_eq_dual_top_layer {α : Type*} [Fintype α]
    (M : Matroid α) :
    matroidIndependentSetCount M = matroidDualRankLayerCount M M✶.eRank.toNat := by
  have h := congrArg (fun P : Polynomial ℚ => P.eval 1)
    (matroidIndependencePolynomial_eq_dual_top_layer M)
  rw [faceEnumerator_eval_one, matroidDualComplementRankLayer_eval_one] at h
  exact_mod_cast h

theorem matroidDualComplementRankLayer_sum {α : Type*} [Fintype α] (M : Matroid α) :
    (∑ j ∈ Finset.range (M✶.eRank.toNat + 1), matroidDualComplementRankLayer M j) =
      (1 + Polynomial.X : Polynomial ℚ) ^ M.E.toFinset.card := by
  unfold matroidDualComplementRankLayer matroidDualRankLayerFinsets
  rw [Finset.sum_fiberwise_of_maps_to (fun S hS =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (matroidFinsetRank_le_rank M✶ S)))]
  simpa only [one_pow, one_mul] using
    Finset.sum_pow_mul_eq_add_pow (1 : Polynomial ℚ) Polynomial.X M.E.toFinset

/-- Corank two: subtract the actual dual-rank-zero and dual-rank-one strata.
This retains all subset-size information without assuming parallel classes. -/
theorem matroidIndependencePolynomial_dual_rank_two {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) :
    faceEnumerator (matroidIndependenceFamily M) =
      (1 + Polynomial.X : Polynomial ℚ) ^ M.E.toFinset.card -
        matroidDualComplementRankLayer M 0 - matroidDualComplementRankLayer M 1 := by
  have hs := matroidDualComplementRankLayer_sum M
  simp only [hr, ENat.toNat_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  have hi := matroidIndependencePolynomial_eq_dual_top_layer M
  simp only [hr, ENat.toNat_ofNat] at hi
  rw [hi]
  linear_combination hs

/-- Corank three additionally removes the actual dual-rank-two stratum. -/
theorem matroidIndependencePolynomial_dual_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) :
    faceEnumerator (matroidIndependenceFamily M) =
      (1 + Polynomial.X : Polynomial ℚ) ^ M.E.toFinset.card -
        matroidDualComplementRankLayer M 0 - matroidDualComplementRankLayer M 1 -
        matroidDualComplementRankLayer M 2 := by
  have hs := matroidDualComplementRankLayer_sum M
  simp only [hr, ENat.toNat_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  have hi := matroidIndependencePolynomial_eq_dual_top_layer M
  simp only [hr, ENat.toNat_ofNat] at hi
  rw [hi]
  linear_combination hs

/-- Rank-zero subsets are precisely the subsets of the actual dual loops. -/
theorem matroidDualRankLayerFinsets_zero {α : Type*} [Fintype α] (M : Matroid α) :
    matroidDualRankLayerFinsets M 0 = M✶.loops.toFinset.powerset := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hlE : M✶.loops.toFinset ⊆ M.E.toFinset := by
    rw [← hg]
    exact matroidLoopsFinset_subset_ground M✶
  ext S
  rw [mem_matroidDualRankLayerFinsets, Finset.mem_powerset]
  constructor
  · rintro ⟨hSE, h0⟩
    have hloops := (matroidFinsetRank_eq_zero_iff_subset_loops M✶ S (by rwa [hg])).mp h0
    intro a ha
    exact Set.mem_toFinset.mpr (hloops ha)
  · intro hSL
    have hSE := Finset.Subset.trans hSL hlE
    refine ⟨hSE, (matroidFinsetRank_eq_zero_iff_subset_loops M✶ S (by rwa [hg])).mpr ?_⟩
    intro a ha
    exact Set.mem_toFinset.mp (hSL ha)

/-- The actual loop stratum has its full closed weighted polynomial. -/
theorem matroidDualComplementRankLayer_zero {α : Type*} [Fintype α] (M : Matroid α) :
    matroidDualComplementRankLayer M 0 =
      (Polynomial.X : Polynomial ℚ) ^ (M.E.toFinset.card - M✶.loops.toFinset.card) *
        (1 + Polynomial.X) ^ M✶.loops.toFinset.card := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hlE : M✶.loops.toFinset ⊆ M.E.toFinset := by
    rw [← hg]
    exact matroidLoopsFinset_subset_ground M✶
  have hcard := Finset.card_le_card hlE
  unfold matroidDualComplementRankLayer
  rw [matroidDualRankLayerFinsets_zero]
  calc
    _ = ∑ S ∈ M✶.loops.toFinset.powerset,
        (Polynomial.X : Polynomial ℚ) ^ (M.E.toFinset.card - M✶.loops.toFinset.card) *
          Polynomial.X ^ (M✶.loops.toFinset.card - S.card) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hSC := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [← pow_add]
      congr 1
      omega
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [one_pow, one_mul] using
        Finset.sum_pow_mul_eq_add_pow (1 : Polynomial ℚ) Polynomial.X M✶.loops.toFinset

theorem matroidDualRankLayerCount_zero {α : Type*} [Fintype α] (M : Matroid α) :
    matroidDualRankLayerCount M 0 = 2 ^ M✶.loops.toFinset.card := by
  unfold matroidDualRankLayerCount
  rw [matroidDualRankLayerFinsets_zero, Finset.card_powerset]

theorem matroidIndependentSetCount_dual_rank_two {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) :
    (matroidIndependentSetCount M : ℤ) =
      (2 : ℤ) ^ M.E.toFinset.card - (matroidDualRankLayerCount M 0 : ℤ) -
        (matroidDualRankLayerCount M 1 : ℤ) := by
  have h := congrArg (fun P : Polynomial ℚ => P.eval 1)
    (matroidIndependencePolynomial_dual_rank_two M hr)
  simp only [faceEnumerator_eval_one, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    matroidDualComplementRankLayer_eval_one] at h
  norm_num only at h
  exact_mod_cast h

theorem matroidIndependentSetCount_dual_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) :
    (matroidIndependentSetCount M : ℤ) =
      (2 : ℤ) ^ M.E.toFinset.card - (matroidDualRankLayerCount M 0 : ℤ) -
        (matroidDualRankLayerCount M 1 : ℤ) - (matroidDualRankLayerCount M 2 : ℤ) := by
  have h := congrArg (fun P : Polynomial ℚ => P.eval 1)
    (matroidIndependencePolynomial_dual_rank_three M hr)
  simp only [faceEnumerator_eval_one, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    matroidDualComplementRankLayer_eval_one] at h
  norm_num only at h
  exact_mod_cast h

theorem matroidTuttePolynomial_eval_two_one_dual_rank_two {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) :
    MvPolynomial.eval (fun b => cond b (1 : ℤ) 2) (matroidTuttePolynomial M) =
      (2 : ℤ) ^ M.E.toFinset.card - (matroidDualRankLayerCount M 0 : ℤ) -
        (matroidDualRankLayerCount M 1 : ℤ) := by
  rw [matroidTuttePolynomial_eval_two_one]
  exact matroidIndependentSetCount_dual_rank_two M hr

theorem matroidTuttePolynomial_eval_two_one_dual_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) :
    MvPolynomial.eval (fun b => cond b (1 : ℤ) 2) (matroidTuttePolynomial M) =
      (2 : ℤ) ^ M.E.toFinset.card - (matroidDualRankLayerCount M 0 : ℤ) -
        (matroidDualRankLayerCount M 1 : ℤ) - (matroidDualRankLayerCount M 2 : ℤ) := by
  rw [matroidTuttePolynomial_eval_two_one]
  exact matroidIndependentSetCount_dual_rank_three M hr

end

end DaisyRips
