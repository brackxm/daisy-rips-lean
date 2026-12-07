/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.LinePairBudgets

open Finset
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- The signed additive point cost, with the affine constant removed. -/
def matroidPointDifference (n ell a : ℕ) : ℚ :=
  matroidFlatContribution n (ell + a) - matroidFlatContribution n ell

/-- A weighted line contribution, including its genuine circuit correction.
This expression is defined for arbitrary finite weighted point sets. -/
def matroidWeightedLineValue {ι : Type*} (n ell : ℕ) (U : Finset ι) (a : ι → ℕ) : ℚ :=
  (∑ P ∈ U, matroidPointDifference n ell (a P)) -
    matroidPointDifference n ell (∑ P ∈ U, a P) +
    (2 : ℚ) ^ ell * ((2 : ℚ) ^ (∑ P ∈ U, a P) - 1 -
      ∑ P ∈ U, ((2 : ℚ) ^ a P - 1)) *
      (((n - ell - (∑ P ∈ U, a P) - 1).choose 3 : ℕ) : ℚ)

/-- Cost of replacing the pair lines on a point set by that single line. -/
def matroidWeightedLineDelta {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (U : Finset ι) (a : ι → ℕ) : ℚ :=
  matroidWeightedLineValue n ell U a -
    ∑ T ∈ U.powersetCard 2, matroidWeightedLineValue n ell T a

/-- Explicit pair baseline. It need not be realized by a matroid. -/
def matroidPairBaseline {α : Type*} [Fintype α] (M : Matroid α) : ℚ :=
  let N := M✶
  let n := M.E.toFinset.card
  let ell := N.loops.toFinset.card
  let a := fun P => (matroidParallelClassOfFlat N P).card
  matroidBooleanBeta n - matroidFlatContribution n ell -
    (∑ P ∈ matroidRankFlatFinsets N 1, matroidPointDifference n ell (a P)) +
    ∑ T ∈ (matroidRankFlatFinsets N 1).powersetCard 2, matroidWeightedLineValue n ell T a

/-- Actual incidence multiplicities arise by exchanging two finite sums. -/
theorem matroidPointsOnLine_sum {α : Type*} [Fintype α] (N : Matroid α)
    (f : Finset α → ℚ) :
    (∑ H ∈ matroidRankFlatFinsets N 2, ∑ P ∈ matroidPointsOnLine N H, f P) =
      ∑ P ∈ matroidRankFlatFinsets N 1, (matroidPointLineDegree N P : ℚ) * f P := by
  simp_rw [matroidPointsOnLine, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, matroidPointLineDegree]

/-- The rational line factor is derived from the actual natural circuit count. -/
theorem matroidWeightedLineValue_actual {α : Type*} [Fintype α]
    (M : Matroid α) (H : Finset α) (hH : H ∈ matroidRankFlatFinsets M✶ 2) :
    matroidWeightedLineValue M.E.toFinset.card M✶.loops.toFinset.card
      (matroidPointsOnLine M✶ H) (fun P => (matroidParallelClassOfFlat M✶ P).card) =
      (∑ P ∈ matroidPointsOnLine M✶ H,
        matroidPointDifference M.E.toFinset.card M✶.loops.toFinset.card
          (matroidParallelClassOfFlat M✶ P).card) -
      matroidPointDifference M.E.toFinset.card M✶.loops.toFinset.card (matroidLineClassMass M✶ H) +
      ((2 ^ M✶.loops.toFinset.card * matroidLineSigma M✶ H *
        (M.E.toFinset.card - M✶.loops.toFinset.card - matroidLineClassMass M✶ H - 1).choose 3 : ℕ) : ℚ) := by
  have hs := congrArg (fun z : ℤ => (z : ℚ)) (matroidLineSigma_cast M✶ H hH)
  simp only [matroidLineSigmaInt, Int.cast_natCast, Int.cast_sub, Int.cast_pow,
    Int.cast_ofNat, Int.cast_one, Int.cast_sum] at hs
  simp only [matroidWeightedLineValue, matroidPointsOnLine, matroidLineClassMass,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hs]

/-- All-cap regrouping into genuine weighted line contributions. -/
theorem matroidSphereCount_dual_rank_three_line_values {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      matroidBooleanBeta M.E.toFinset.card -
      matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card -
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        matroidPointDifference M.E.toFinset.card M✶.loops.toFinset.card
          (matroidParallelClassOfFlat M✶ P).card) +
      ∑ H ∈ matroidRankFlatFinsets M✶ 2,
        matroidWeightedLineValue M.E.toFinset.card M✶.loops.toFinset.card
          (matroidPointsOnLine M✶ H) (fun P => (matroidParallelClassOfFlat M✶ P).card) := by
  classical
  have hl : (∑ H ∈ matroidRankFlatFinsets M✶ 2,
      matroidWeightedLineValue M.E.toFinset.card M✶.loops.toFinset.card
        (matroidPointsOnLine M✶ H) (fun P => (matroidParallelClassOfFlat M✶ P).card)) =
      ∑ H ∈ matroidRankFlatFinsets M✶ 2,
        ((∑ P ∈ matroidPointsOnLine M✶ H,
          matroidPointDifference M.E.toFinset.card M✶.loops.toFinset.card
            (matroidParallelClassOfFlat M✶ P).card) -
        matroidPointDifference M.E.toFinset.card M✶.loops.toFinset.card (matroidLineClassMass M✶ H) +
        ((2 ^ M✶.loops.toFinset.card * matroidLineSigma M✶ H *
          (M.E.toFinset.card - M✶.loops.toFinset.card - matroidLineClassMass M✶ H - 1).choose 3 : ℕ) : ℚ)) :=
    Finset.sum_congr rfl (fun H hH => matroidWeightedLineValue_actual M H hH)
  rw [matroidSphereCount_dual_rank_three_incidence_additive M hr, hl]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Nat.cast_mul,
    Nat.cast_sum, matroidPointDifference]
  rw [matroidPointsOnLine_sum]
  have hd := matroidPointsOnLine_sum M✶ (fun _ => (1 : ℚ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hd
  simp only [matroidFlatIncidenceEta, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hd]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Exact weighted dual-line replacement on the actual ground. Pair uniqueness,
not a supplied decomposition, accounts for every line interaction. -/
theorem matroidSphereCount_dual_rank_three_weighted_line_replacement {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      matroidPairBaseline M +
      ∑ H ∈ matroidRankFlatFinsets M✶ 2,
        matroidWeightedLineDelta M.E.toFinset.card M✶.loops.toFinset.card
          (matroidPointsOnLine M✶ H) (fun P => (matroidParallelClassOfFlat M✶ P).card) := by
  classical
  have hp := matroidSelectedLinePairs_sum M✶ (matroidRankFlatFinsets M✶ 1)
    (Finset.Subset.refl _) (fun T => matroidWeightedLineValue M.E.toFinset.card
      M✶.loops.toFinset.card T (fun P => (matroidParallelClassOfFlat M✶ P).card))
  simp only [matroidSelectedLinePairs, matroidPointsOnLine_inter] at hp
  rw [matroidSphereCount_dual_rank_three_line_values M hr]
  simp only [matroidPairBaseline, matroidWeightedLineDelta, Finset.sum_sub_distrib]
  rw [hp]
  ring

theorem matroidScaleTwoRipsIntegralH3_finrank_dual_rank_three_weighted_line_replacement
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
      matroidPairBaseline M +
      ∑ H ∈ matroidRankFlatFinsets M✶ 2,
        matroidWeightedLineDelta M.E.toFinset.card M✶.loops.toFinset.card
          (matroidPointsOnLine M✶ H) (fun P => (matroidParallelClassOfFlat M✶ P).card) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_dual_rank_three_weighted_line_replacement M hr

end
end DaisyRips
