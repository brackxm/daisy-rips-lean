/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.FlatBinomialMoments
import DaisyRips.Matroid.ContractionCorrection

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

theorem faceSphereLinearValue_boolean (n : ℕ) :
    faceSphereLinearValue ((1 + Polynomial.X : Polynomial ℚ) ^ n) = matroidBooleanBeta n - 1 := by
  have h := faceSpherePolynomialValue_boolean n
  rw [faceSpherePolynomialValue_eq_one_add_linear] at h
  linarith

theorem faceSphereLinearValue_flatWeight {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α)) :
    faceSphereLinearValue (matroidFlatWeight N F) =
      matroidFlatContribution N.E.toFinset.card F.card := by
  exact faceSphereLinearValue_flat _ _
    (Finset.card_le_card (matroidFlatFinset_subset_ground N F hF))

theorem faceSphereLinearValue_loopFiber {α : Type*} [Fintype α] (N : Matroid α) :
    faceSphereLinearValue (matroidLoopFiberPolynomial N) =
      matroidFlatContribution N.E.toFinset.card N.loops.toFinset.card := by
  rw [matroidLoopFiberPolynomial_closed]
  exact faceSphereLinearValue_flat _ _ (Finset.card_le_card
    (fun e he => Set.mem_toFinset.mpr (N.loops_subset_ground (Set.mem_toFinset.mp he))))

/-- Applying the linear part of Phi to the genuine compressed independence
polynomial, then restoring its single affine constant, gives the class formula. -/
theorem matroidIndependencePhi_dual_rank_two_additive {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) :
    faceSpherePolynomialValue (faceEnumerator (matroidIndependenceFamily M)) =
      matroidBooleanBeta M.E.toFinset.card -
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        matroidFlatContribution M.E.toFinset.card
          (M✶.loops.toFinset.card + (matroidParallelClassOfFlat M✶ P).card)) +
      (((matroidRankFlatFinsets M✶ 1).card : ℚ) - 1) *
        matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hc : (((matroidRankFlatFinsets M✶ 1).card : Polynomial ℚ) - 1) =
      Polynomial.C (((matroidRankFlatFinsets M✶ 1).card : ℚ) - 1) := by simp
  rw [faceSpherePolynomialValue_eq_one_add_linear,
    matroidIndependencePolynomial_dual_rank_two_compressed M hr, hc, ← Polynomial.smul_eq_C_mul]
  simp only [map_add, map_sub, map_sum, map_smul, smul_eq_mul,
    faceSphereLinearValue_boolean, faceSphereLinearValue_loopFiber, hg]
  have hs : (∑ P ∈ matroidRankFlatFinsets M✶ 1, faceSphereLinearValue (matroidFlatWeight M✶ P)) =
      ∑ P ∈ matroidRankFlatFinsets M✶ 1, matroidFlatContribution M.E.toFinset.card
        (M✶.loops.toFinset.card + (matroidParallelClassOfFlat M✶ P).card) := by
    apply Finset.sum_congr rfl
    intro P hP
    have hPf := ((mem_matroidRankFlatFinsets M✶ 1 P).mp hP).1
    rw [faceSphereLinearValue_flatWeight M✶ P hPf, hg,
      matroidFlat_card_eq_loops_add_nonloop_part M✶ P hPf]
  rw [hs]
  ring

theorem matroidIndependencePhi_dual_rank_three_additive {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) :
    faceSpherePolynomialValue (faceEnumerator (matroidIndependenceFamily M)) =
      matroidBooleanBeta M.E.toFinset.card -
      (∑ H ∈ matroidRankFlatFinsets M✶ 2,
        matroidFlatContribution M.E.toFinset.card
          (M✶.loops.toFinset.card + matroidLineClassMass M✶ H)) +
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        ((matroidPointLineDegree M✶ P : ℚ) - 1) *
          matroidFlatContribution M.E.toFinset.card
            (M✶.loops.toFinset.card + (matroidParallelClassOfFlat M✶ P).card)) -
      matroidFlatIncidenceEta M✶ *
        matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hc (P : Finset α) : ((matroidPointLineDegree M✶ P : Polynomial ℚ) - 1) =
      Polynomial.C ((matroidPointLineDegree M✶ P : ℚ) - 1) := by simp
  rw [faceSpherePolynomialValue_eq_one_add_linear,
    matroidIndependencePolynomial_dual_rank_three_compressed M hr]
  simp_rw [hc]
  simp only [← Polynomial.smul_eq_C_mul, map_add, map_sub, map_sum, map_smul, smul_eq_mul,
    faceSphereLinearValue_boolean, faceSphereLinearValue_loopFiber, hg]
  have hline : (∑ H ∈ matroidRankFlatFinsets M✶ 2, faceSphereLinearValue (matroidFlatWeight M✶ H)) =
      ∑ H ∈ matroidRankFlatFinsets M✶ 2, matroidFlatContribution M.E.toFinset.card
        (M✶.loops.toFinset.card + matroidLineClassMass M✶ H) := by
    apply Finset.sum_congr rfl
    intro H hH
    have hHf := ((mem_matroidRankFlatFinsets M✶ 2 H).mp hH).1
    rw [faceSphereLinearValue_flatWeight M✶ H hHf, hg,
      matroidFlat_card_eq_loops_add_parallelClasses M✶ H hHf]
    rfl
  have hpoint : (∑ P ∈ matroidRankFlatFinsets M✶ 1,
      faceSphereLinearValue ((Polynomial.C (matroidPointLineDegree M✶ P : ℚ) - Polynomial.C 1) *
        matroidFlatWeight M✶ P)) =
      ∑ P ∈ matroidRankFlatFinsets M✶ 1, ((matroidPointLineDegree M✶ P : ℚ) - 1) *
        matroidFlatContribution M.E.toFinset.card
          (M✶.loops.toFinset.card + (matroidParallelClassOfFlat M✶ P).card) := by
    apply Finset.sum_congr rfl
    intro P hP
    have hPf := ((mem_matroidRankFlatFinsets M✶ 1 P).mp hP).1
    rw [← Polynomial.C_sub, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
      faceSphereLinearValue_flatWeight M✶ P hPf, hg,
      matroidFlat_card_eq_loops_add_nonloop_part M✶ P hPf]
  rw [hline, hpoint]
  ring

/-- The exact additive summand for the finite partition problem.
All binomial/subtraction factors are natural counts cast into Q. -/
def matroidPartitionQ (n ell a : ℕ) : ℚ :=
  matroidFlatContribution n ell - matroidFlatContribution n (ell + a) +
    ((2 ^ ell * (2 ^ a - 1) * (n - ell - a - 1).choose 3 : ℕ) : ℚ)

private theorem faceEnumerator_decidableEq_irrel {α : Type*} [Fintype α]
    (D : Set (Finset α)) (d : DecidableEq α) :
    @faceEnumerator α d _ D = @faceEnumerator α (Classical.decEq α) _ D := by
  have hd : d = Classical.decEq α := Subsingleton.elim _ _
  subst d
  rfl

theorem matroidSphereCount_dual_rank_two_partition {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      matroidBooleanBeta M.E.toFinset.card -
        matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card +
      ∑ P ∈ matroidRankFlatFinsets M✶ 1,
        matroidPartitionQ M.E.toFinset.card M✶.loops.toFinset.card
          (matroidParallelClassOfFlat M✶ P).card := by
  rw [matroidSphereCount_dual_rank_two_phi_closed_correction M hr]
  rw [faceEnumerator_decidableEq_irrel, matroidIndependencePhi_dual_rank_two_additive M hr]
  simp only [matroidPartitionQ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum]
  rw [Finset.mul_sum]
  simp only [mul_assoc]
  ring

theorem matroidSphereCount_dual_rank_three_incidence_additive {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      matroidBooleanBeta M.E.toFinset.card -
      (∑ H ∈ matroidRankFlatFinsets M✶ 2,
        matroidFlatContribution M.E.toFinset.card
          (M✶.loops.toFinset.card + matroidLineClassMass M✶ H)) +
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        ((matroidPointLineDegree M✶ P : ℚ) - 1) *
          matroidFlatContribution M.E.toFinset.card
            (M✶.loops.toFinset.card + (matroidParallelClassOfFlat M✶ P).card)) -
      matroidFlatIncidenceEta M✶ *
        matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card +
      ((2 ^ M✶.loops.toFinset.card *
        ∑ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineSigma M✶ H *
          (M.E.toFinset.card - M✶.loops.toFinset.card - matroidLineClassMass M✶ H - 1).choose 3 : ℕ) : ℚ) := by
  rw [matroidSphereCount_dual_rank_three_phi_closed_correction M hr]
  rw [faceEnumerator_decidableEq_irrel, matroidIndependencePhi_dual_rank_three_additive M hr]

theorem matroidScaleTwoRipsIntegralH3_finrank_dual_rank_two_partition
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
      matroidBooleanBeta M.E.toFinset.card -
        matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card +
      ∑ P ∈ matroidRankFlatFinsets M✶ 1,
        matroidPartitionQ M.E.toFinset.card M✶.loops.toFinset.card
          (matroidParallelClassOfFlat M✶ P).card := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_dual_rank_two_partition M hr

theorem matroidScaleTwoRipsIntegralH3_finrank_dual_rank_three_incidence_additive
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
      matroidBooleanBeta M.E.toFinset.card -
      (∑ H ∈ matroidRankFlatFinsets M✶ 2,
        matroidFlatContribution M.E.toFinset.card
          (M✶.loops.toFinset.card + matroidLineClassMass M✶ H)) +
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        ((matroidPointLineDegree M✶ P : ℚ) - 1) *
          matroidFlatContribution M.E.toFinset.card
            (M✶.loops.toFinset.card + (matroidParallelClassOfFlat M✶ P).card)) -
      matroidFlatIncidenceEta M✶ *
        matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card +
      ((2 ^ M✶.loops.toFinset.card *
        ∑ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineSigma M✶ H *
          (M.E.toFinset.card - M✶.loops.toFinset.card - matroidLineClassMass M✶ H - 1).choose 3 : ℕ) : ℚ) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_dual_rank_three_incidence_additive M hr

end

end DaisyRips
