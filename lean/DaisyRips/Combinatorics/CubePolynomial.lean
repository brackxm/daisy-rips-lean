/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.CoordinateCubes
import DaisyRips.Homology.BouquetHomologyModels
import Mathlib.Algebra.Polynomial.Coeff

open Finset Set Polynomial
open scoped Classical

namespace DaisyRips

theorem coordinateCubes_card_eq_faceEnumerator_comp_coeff
    {α : Type*} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (k : ℕ) :
    ((coordinateCubes D k).card : ℚ) =
      ((faceEnumerator D).comp (1 + Polynomial.X)).coeff k := by
  rw [coordinateCubes_card hD, Nat.cast_sum]
  simp [faceEnumerator, Polynomial.sum_comp,
    Polynomial.coeff_one_add_X_pow]

theorem factorial_mul_coordinateCubes_card_eq_iterate_derivative
    {α : Type*} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (k : ℕ) :
    (k.factorial : ℚ) * (coordinateCubes D k).card =
      (Polynomial.derivative^[k] (faceEnumerator D)).eval 1 := by
  rw [coordinateCubes_card hD, Nat.cast_sum, Finset.mul_sum,
    faceEnumerator_iterate_derivative_eval_one]
  apply Finset.sum_congr rfl
  intro S _
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- The first four coefficients of the coordinate-cube polynomial give
integral H₃ when the minimal nonfaces have size at most three. -/
theorem scaleTwoRipsIntegralH3_finrank_coordinateCubes
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hmin : MinimalNonfaceSizeBound D 3) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex D))) : ℚ) =
      1 - (coordinateCubes D 0).card + (coordinateCubes D 1).card -
        (coordinateCubes D 2).card + 2 * (coordinateCubes D 3).card := by
  rw [scaleTwoRipsIntegralH3_finrank_polynomial_degree_three hD hne hmin,
    faceSpherePolynomialValue]
  have h0 := factorial_mul_coordinateCubes_card_eq_iterate_derivative hD 0
  have h1 := factorial_mul_coordinateCubes_card_eq_iterate_derivative hD 1
  have h2 := factorial_mul_coordinateCubes_card_eq_iterate_derivative hD 2
  have h3 := factorial_mul_coordinateCubes_card_eq_iterate_derivative hD 3
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h0 h1 h2 h3
  norm_num [Nat.factorial] at h0 h1 h2 h3
  linarith

end DaisyRips
