/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.LadderIndependence
import DaisyRips.Combinatorics.RationalSphereFamilies

open Polynomial Finset
open scoped Classical

namespace DaisyRips

/-- The outer polynomial variable marks the number of rungs. -/
noncomputable def ladderEnumeratorNumerator : Polynomial (Polynomial ℚ) :=
  monomial 0 1 + monomial 1 X

noncomputable def ladderEnumeratorDenominator : Polynomial (Polynomial ℚ) :=
  monomial 0 1 - monomial 1 (1 + X) - monomial 2 X

theorem ladderEnumeratorSeries_mul_denominator :
    (ladderEnumeratorDenominator : PowerSeries (Polynomial ℚ)) *
      PowerSeries.mk (fun n => faceEnumerator (graphIndependenceFamily (ladderGraph n))) =
      (ladderEnumeratorNumerator : PowerSeries (Polynomial ℚ)) := by
  let T (n : ℕ) := faceEnumerator (graphIndependenceFamily (ladderGraph n))
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n ((ladderEnumeratorDenominator : PowerSeries (Polynomial ℚ)) *
    PowerSeries.mk T) = _
  simp only [ladderEnumeratorDenominator, ladderEnumeratorNumerator, Polynomial.coe_sub,
    sub_mul, map_sub, coeff_polynomialMonomial_mul_mk, Polynomial.coeff_coe, coeff_add,
    coeff_monomial_apply,
    Nat.zero_le, ite_true, Nat.sub_zero, one_mul]
  obtain ⟨h0, h1⟩ := ladderEnumerator_initial
  change T 0 = 1 at h0
  change T 1 = 1 + 2 * X at h1
  rcases n with _ | _ | n
  · norm_num [h0]
  · norm_num [h0, h1]
    ring
  · have hrec : T (n + 2) = (1 + X) * T (n + 1) + X * T n :=
      ladderEnumerator_recurrence n
    simp only [show 0 ≠ n + 2 by omega, show 1 ≠ n + 2 by omega,
      show 1 ≤ n + 2 by omega, show 2 ≤ n + 2 by omega,
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
      ite_true, ite_false, add_zero, hrec]
    ring

theorem ladderEnumeratorSeries_eq_quotient :
    PowerSeries.mk (fun n => faceEnumerator (graphIndependenceFamily (ladderGraph n))) =
      (ladderEnumeratorNumerator : PowerSeries (Polynomial ℚ)) *
        PowerSeries.invOfUnit (ladderEnumeratorDenominator : PowerSeries (Polynomial ℚ)) 1 := by
  apply powerSeries_eq_mul_invOfUnit_of_poly ladderEnumeratorSeries_mul_denominator
  simp [ladderEnumeratorDenominator, coeff_monomial]

noncomputable def ladderSphereNumerator : Polynomial ℚ :=
  2 * X ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2)

noncomputable def ladderSphereDenominator : Polynomial ℚ :=
  (1 - X) * (1 - 2 * X - X ^ 2) ^ 4

private theorem ladderEnumeratorDenominator_taylor_zero :
    polynomialTaylorCoeff ladderEnumeratorDenominator 0 = 1 - 2 * X - X ^ 2 := by
  simp only [ladderEnumeratorDenominator, polynomialTaylorCoeff_sub,
    polynomialTaylorCoeff_monomial, taylor_coeff_zero, eval_add, eval_one, eval_X]
  norm_num [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_ofNat C 2]

private theorem ladderSphereNumerator_eq :
    sphereSeriesNumerator ladderEnumeratorNumerator ladderEnumeratorDenominator =
      ladderSphereNumerator := by
  simp only [sphereSeriesNumerator, ladderSphereNumerator, ladderEnumeratorNumerator,
    ladderEnumeratorDenominator, polynomialTaylorCoeff_add, polynomialTaylorCoeff_sub,
    polynomialTaylorCoeff_monomial, map_add, taylor_X, taylor_one, C_1,
    coeff_add, coeff_one, coeff_X]
  norm_num [← Polynomial.C_mul_X_pow_eq_monomial]
  ring

/-- The exact sphere-count generating function for the ladder graph family. -/
theorem ladderSphereSeries_mul_denominator :
    (ladderSphereDenominator : PowerSeries ℚ) *
      PowerSeries.mk (fun n =>
        (explicitGlobalSphereCount (graphIndependenceFamily (ladderGraph n)) : ℚ)) =
      (ladderSphereNumerator : PowerSeries ℚ) := by
  simpa only [ladderEnumeratorDenominator_taylor_zero, ladderSphereDenominator,
    ladderSphereNumerator_eq, explicitGlobalSphereCount_graphIndependence_eq_polynomial] using
      spherePolynomialValueSeries_mul_exact_denominator ladderEnumeratorSeries_mul_denominator

theorem ladderSphereSeries_eq_quotient :
    PowerSeries.mk (fun n =>
      (explicitGlobalSphereCount (graphIndependenceFamily (ladderGraph n)) : ℚ)) =
      (ladderSphereNumerator : PowerSeries ℚ) * (ladderSphereDenominator : PowerSeries ℚ)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr (by
    rw [mul_comm]
    exact ladderSphereSeries_mul_denominator)
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  simp [ladderSphereDenominator]

theorem ladderSphereCount_denominatorRecurrence :
    (⟨9, fun i => -(ladderSphereDenominator.coeff (9 - i))⟩ : LinearRecurrence ℚ).IsSolution
      (fun n => (explicitGlobalSphereCount (graphIndependenceFamily (ladderGraph n)) : ℚ)) := by
  refine isSolution_of_generatingSeries_mul_polynomial_of_degrees
    (by simp [ladderSphereDenominator]) ladderSphereSeries_mul_denominator ?_ ?_
  · unfold ladderSphereNumerator
    compute_degree!
  · unfold ladderSphereDenominator
    compute_degree!

theorem ladderSphereCount_isSolution :
    ∃ E : LinearRecurrence ℚ,
      E.IsSolution (fun n =>
        (explicitGlobalSphereCount (graphIndependenceFamily (ladderGraph n)) : ℚ)) :=
  ⟨_, ladderSphereCount_denominatorRecurrence⟩

theorem ladderSphereCount_firstValues (i : Fin 4) :
    explicitGlobalSphereCount (graphIndependenceFamily (ladderGraph i.val)) =
      (![0, 0, 0, 2] : Fin 4 → ℕ) i := by
  let I (n : ℕ) := faceEnumerator (graphIndependenceFamily (ladderGraph n))
  obtain ⟨h0, h1⟩ := ladderEnumerator_initial
  change I 0 = 1 at h0
  change I 1 = 1 + 2 * X at h1
  have h2 : I 2 = 1 + 4 * X + 2 * X ^ 2 := by
    have hh : I 2 = (1 + X) * I 1 + X * I 0 := ladderEnumerator_recurrence 0
    rw [hh, h0, h1]
    ring
  have h3 : I 3 = 1 + 6 * X + 8 * X ^ 2 + 2 * X ^ 3 := by
    have hh : I 3 = (1 + X) * I 2 + X * I 1 := ladderEnumerator_recurrence 1
    rw [hh, h2, h1]
    ring
  have he := explicitGlobalSphereCount_graphIndependence_eq_polynomial (ladderGraph i.val)
  change _ = faceSpherePolynomialValue (I i.val) at he
  have hfirst : faceSpherePolynomialValue (I i.val) =
      (((![0, 0, 0, 2] : Fin 4 → ℕ) i) : ℚ) := by
    fin_cases i <;>
      norm_num [h0, h1, h2, h3, faceSpherePolynomialValue, Polynomial.derivative_mul]
  exact_mod_cast he.trans hfirst

open _root_.ContinuousMap in
theorem ladderSphereModel (n : ℕ) :
    Nonempty
      (geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily (ladderGraph n))) ≃ₕ
        SphereBouquetThree (explicitGlobalSphereCount (graphIndependenceFamily (ladderGraph n)))) := by
  apply scaleTwoRips_countedSphereModel (graphIndependenceFamily_downClosed _)
  exact ⟨∅, by simp [graphIndependenceFamily]⟩

end DaisyRips
