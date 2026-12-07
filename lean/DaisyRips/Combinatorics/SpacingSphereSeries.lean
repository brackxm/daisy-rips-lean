/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.SpacingGraph
import DaisyRips.Combinatorics.RationalSphereFamilies

open Polynomial Finset
open scoped Classical

namespace DaisyRips

/-- The outer variable keeps track of the length n, the inner variable marks occupied positions. -/
noncomputable def spacingEnumeratorNumerator (p : ℕ) : Polynomial (Polynomial ℚ) :=
  monomial 0 1 + ∑ i ∈ Finset.range p, monomial (i + 1) X

noncomputable def spacingEnumeratorDenominator (p : ℕ) : Polynomial (Polynomial ℚ) :=
  monomial 0 1 - monomial 1 1 - monomial (p + 1) X

theorem spacingEnumeratorNumerator_coeff_zero (p : ℕ) :
    (spacingEnumeratorNumerator p).coeff 0 = 1 := by
  simp [spacingEnumeratorNumerator, coeff_monomial]

theorem spacingEnumeratorNumerator_coeff_succ (p n : ℕ) :
    (spacingEnumeratorNumerator p).coeff (n + 1) = if n < p then X else 0 := by
  simp only [spacingEnumeratorNumerator, coeff_add, coeff_monomial_apply, finsetSum_coeff,
    Nat.zero_ne_add_one, ite_false, zero_add, Nat.add_right_cancel_iff]
  by_cases h : n < p
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr h)]
    · simp
    · intro i _ hi
      rw [ite_eq_right hi]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i hi
    have hh := Finset.mem_range.mp hi
    rw [ite_eq_right (by omega : i ≠ n)]

theorem spacingEnumeratorSeries_mul_denominator (p : ℕ) :
    (spacingEnumeratorDenominator p : PowerSeries (Polynomial ℚ)) *
      PowerSeries.mk (spacingEnumerator p) = (spacingEnumeratorNumerator p : PowerSeries (Polynomial ℚ)) := by
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe]
  simp only [spacingEnumeratorDenominator, Polynomial.coe_sub, sub_mul, map_sub,
    coeff_polynomialMonomial_mul_mk, Nat.zero_le, ite_true, Nat.sub_zero, one_mul]
  cases n with
  | zero =>
    simp [spacingEnumerator_zero, spacingEnumeratorNumerator_coeff_zero]
  | succ n =>
    rw [spacingEnumeratorNumerator_coeff_succ, spacingEnumerator_succ]
    have hsub : n + 1 - (p + 1) = n - p := by omega
    by_cases h : p ≤ n
    · have h' : p + 1 ≤ n + 1 := by omega
      simp only [Nat.le_add_left, Nat.add_sub_cancel,
        h', ite_true, hsub, Nat.not_lt_of_ge h, ite_false]
      ring
    · have hz : n - p = 0 := by omega
      have h' : ¬ p + 1 ≤ n + 1 := by omega
      simp only [ite_eq_left (show 1 ≤ n + 1 by omega), Nat.add_sub_cancel, h', ite_false,
        Nat.lt_of_not_ge h, ite_true, hz, spacingEnumerator_zero, mul_one]
      ring

theorem spacingEnumeratorSeries_eq_quotient (p : ℕ) :
    PowerSeries.mk (spacingEnumerator p) =
      (spacingEnumeratorNumerator p : PowerSeries (Polynomial ℚ)) *
        PowerSeries.invOfUnit (spacingEnumeratorDenominator p : PowerSeries (Polynomial ℚ)) 1 := by
  apply powerSeries_eq_mul_invOfUnit_of_poly (spacingEnumeratorSeries_mul_denominator p)
  simp [spacingEnumeratorDenominator, coeff_monomial]

/-- The sphere numerator for linear p-cubes. -/
noncomputable def spacingSphereNumerator (p : ℕ) : Polynomial ℚ :=
  X ^ (2 * p + 3) * (1 - X + X ^ (p + 1))

noncomputable def spacingSphereDenominator (p : ℕ) : Polynomial ℚ :=
  (1 - X) * (1 - X - X ^ (p + 1)) ^ 4

private noncomputable def spacingPrefixSum (p : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range p, X ^ (i + 1)

private theorem spacingPrefixSum_mul (p : ℕ) :
    (1 - X) * spacingPrefixSum p = X - X ^ (p + 1) := by
  induction p with
  | zero => simp [spacingPrefixSum]
  | succ p ih =>
    have he : spacingPrefixSum (p + 1) = spacingPrefixSum p + X ^ (p + 1) := by
      exact Finset.sum_range_succ _ _
    rw [he, mul_add, ih, show p + 1 + 1 = (p + 1) + 1 by rfl, pow_succ]
    ring

private theorem spacingEnumeratorNumerator_taylor (p : ℕ) :
    (polynomialTaylorCoeff (spacingEnumeratorNumerator p) 0 = 1 + spacingPrefixSum p) ∧
    (polynomialTaylorCoeff (spacingEnumeratorNumerator p) 1 = spacingPrefixSum p) ∧
    (polynomialTaylorCoeff (spacingEnumeratorNumerator p) 2 = 0) ∧
    (polynomialTaylorCoeff (spacingEnumeratorNumerator p) 3 = 0) := by
  simp only [spacingEnumeratorNumerator, spacingPrefixSum, polynomialTaylorCoeff_add,
    polynomialTaylorCoeff_sum, polynomialTaylorCoeff_monomial, taylor_one, taylor_X, C_1,
    coeff_add, coeff_one, coeff_X]
  norm_num [← Polynomial.C_mul_X_pow_eq_monomial]

theorem spacingEnumeratorDenominator_taylor (p : ℕ) :
    (polynomialTaylorCoeff (spacingEnumeratorDenominator p) 0 = 1 - X - X ^ (p + 1)) ∧
    (polynomialTaylorCoeff (spacingEnumeratorDenominator p) 1 = -(X ^ (p + 1))) ∧
    (polynomialTaylorCoeff (spacingEnumeratorDenominator p) 2 = 0) ∧
    (polynomialTaylorCoeff (spacingEnumeratorDenominator p) 3 = 0) := by
  simp only [spacingEnumeratorDenominator, polynomialTaylorCoeff_sub,
    polynomialTaylorCoeff_monomial, taylor_one, taylor_X, C_1, coeff_add, coeff_one, coeff_X]
  norm_num [← Polynomial.C_mul_X_pow_eq_monomial]

private theorem spacingSphereNumerator_eq (p : ℕ) :
    sphereSeriesNumerator (spacingEnumeratorNumerator p) (spacingEnumeratorDenominator p) =
      spacingSphereNumerator p := by
  obtain ⟨hp0, hp1, hp2, hp3⟩ := spacingEnumeratorNumerator_taylor p
  obtain ⟨hq0, hq1, hq2, hq3⟩ := spacingEnumeratorDenominator_taylor p
  simp only [sphereSeriesNumerator, spacingSphereNumerator, hp0, hp1, hp2, hp3,
    hq0, hq1, hq2, hq3]
  let v : Polynomial ℚ := X ^ (p + 1)
  let s := spacingPrefixSum p
  let d : Polynomial ℚ := 1 - X - v
  have hs : (1 - X) * s = X - v := spacingPrefixSum_mul p
  have h₁ : d * s - (-v) * (1 + s) = X := by
    calc
      _ = (1 - X) * s + v := by dsimp only [d]; ring
      _ = _ := by rw [hs]; ring
  have h₀ : (1 - X) * (1 + s) = 1 - v := by
    calc
      _ = (1 - X) + (1 - X) * s := by ring
      _ = _ := by rw [hs]; ring
  have hv : (X : Polynomial ℚ) ^ (2 * p + 3) = X * v ^ 2 := by
    dsimp only [v]
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  change (1 - X - X ^ (p + 1)) * spacingPrefixSum p -
    (-(X ^ (p + 1))) * (1 + spacingPrefixSum p) = X at h₁
  rw [h₁, hv]
  calc
    _ = d ^ 4 - d ^ 3 * ((1 - X) * (1 + s)) +
        (1 - X) * (d ^ 2 * X - d * v * X + 2 * v ^ 2 * X) := by
      dsimp only [d, v, s]
      ring
    _ = _ := by rw [h₀]; dsimp only [d]; ring

/-- The exact sphere-count generating function of all linear p-cubes. -/
theorem spacingSphereSeries_mul_denominator (p : ℕ) :
    (spacingSphereDenominator p : PowerSeries ℚ) *
      PowerSeries.mk (fun n =>
        (explicitGlobalSphereCount (graphIndependenceFamily (spacingGraph p n)) : ℚ)) =
      (spacingSphereNumerator p : PowerSeries ℚ) := by
  simpa only [(spacingEnumeratorDenominator_taylor p).1, spacingSphereDenominator,
    spacingSphereNumerator_eq, explicitGlobalSphereCount_graphIndependence_eq_polynomial,
    spacingEnumerator] using
      spherePolynomialValueSeries_mul_exact_denominator (spacingEnumeratorSeries_mul_denominator p)

theorem spacingSphereSeries_eq_quotient (p : ℕ) :
    PowerSeries.mk (fun n =>
      (explicitGlobalSphereCount (graphIndependenceFamily (spacingGraph p n)) : ℚ)) =
      (spacingSphereNumerator p : PowerSeries ℚ) * (spacingSphereDenominator p : PowerSeries ℚ)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr (by
    rw [mul_comm]
    exact spacingSphereSeries_mul_denominator p)
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  simp [spacingSphereDenominator]

theorem spacingSphereCount_denominatorRecurrence (p : ℕ) :
    (⟨4 * (p + 1) + 1, fun i => -((spacingSphereDenominator p).coeff (4 * (p + 1) + 1 - i))⟩ :
      LinearRecurrence ℚ).IsSolution (fun n =>
        (explicitGlobalSphereCount (graphIndependenceFamily (spacingGraph p n)) : ℚ)) := by
  refine isSolution_of_generatingSeries_mul_polynomial_of_degrees
    (by simp [spacingSphereDenominator]) (spacingSphereSeries_mul_denominator p) ?_ ?_
  · unfold spacingSphereNumerator
    compute_degree!
    omega
  · unfold spacingSphereDenominator
    compute_degree!
    omega

theorem spacingSphereCount_eq_zero_of_lt (p n : ℕ) (h : n < 2 * p + 3) :
    explicitGlobalSphereCount (graphIndependenceFamily (spacingGraph p n)) = 0 := by
  have hK : (n + p) / (p + 1) < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  rw [spacingSphereCount_eq_sum, Finset.Icc_eq_empty_of_lt hK, Finset.sum_empty]

theorem spacingSphereCount_first (p : ℕ) :
    explicitGlobalSphereCount (graphIndependenceFamily (spacingGraph p (2 * p + 3))) = 1 := by
  have hK : (2 * p + 3 + p) / (p + 1) = 3 := by
    rw [show 2 * p + 3 + p = 3 * (p + 1) by omega, Nat.mul_div_cancel _ (by omega)]
  rw [spacingSphereCount_eq_sum, hK, Finset.Icc_self, Finset.sum_singleton]
  norm_num [show 2 * p + 3 - p * 2 = 3 by omega]

/-- The sphere count of the ordinary Fibonacci cube, using the path graph on its coordinates. -/
noncomputable def fibonacciSphereCount (n : ℕ) : ℕ :=
  explicitGlobalSphereCount (graphIndependenceFamily (SimpleGraph.pathGraph n))

theorem fibonacciSphereCount_eq_sum (n : ℕ) :
    fibonacciSphereCount n =
      ∑ k ∈ Finset.Icc 3 ((n + 1) / 2),
        (n + 1 - k).choose k * (k.choose 3 + (k - 1).choose 3) := by
  rw [fibonacciSphereCount, ← spacingGraph_one, spacingSphereCount_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk₀ := (Finset.mem_Icc.mp hk).1
  simp only [one_mul, show n - (k - 1) = n + 1 - k by omega]

theorem fibonacciSphereCount_initial (n : ℕ) (h : n < 5) : fibonacciSphereCount n = 0 := by
  simpa only [spacingGraph_one, fibonacciSphereCount] using spacingSphereCount_eq_zero_of_lt 1 n h

theorem fibonacciSphereCount_five : fibonacciSphereCount 5 = 1 := by
  simpa only [spacingGraph_one, fibonacciSphereCount] using spacingSphereCount_first 1

theorem fibonacciEnumeratorSeries_eq_quotient :
    PowerSeries.mk (fun n => faceEnumerator (graphIndependenceFamily (SimpleGraph.pathGraph n))) =
      ((monomial 0 1 + monomial 1 X : Polynomial (Polynomial ℚ)) :
        PowerSeries (Polynomial ℚ)) *
        PowerSeries.invOfUnit
          ((monomial 0 1 - monomial 1 1 - monomial 2 X : Polynomial (Polynomial ℚ)) :
            PowerSeries (Polynomial ℚ)) 1 := by
  have h : spacingEnumerator 1 =
      (fun n => faceEnumerator (graphIndependenceFamily (SimpleGraph.pathGraph n))) := by
    funext n
    rw [spacingEnumerator, spacingGraph_one]
  rw [← h]
  simpa only [spacingEnumeratorNumerator, Finset.sum_range_one, spacingEnumeratorDenominator,
    Nat.zero_add, Nat.reduceAdd] using spacingEnumeratorSeries_eq_quotient 1

theorem fibonacciSphereSeries_eq_quotient :
    PowerSeries.mk (fun n => (fibonacciSphereCount n : ℚ)) =
      ((X ^ 5 * (1 - X + X ^ 2) : Polynomial ℚ) : PowerSeries ℚ) *
      (((1 - X) * (1 - X - X ^ 2) ^ 4 : Polynomial ℚ) : PowerSeries ℚ)⁻¹ := by
  simpa only [spacingGraph_one, fibonacciSphereCount, spacingSphereNumerator,
    spacingSphereDenominator] using spacingSphereSeries_eq_quotient 1

private theorem fibonacciDenominator_eq :
    spacingSphereDenominator 1 =
      1 - C 5 * X + C 6 * X^2 + C 6 * X^3 - C 13 * X^4 - C 3 * X^5 +
        C 10 * X^6 + C 2 * X^7 - C 3 * X^8 - X^9 := by
  simp only [spacingSphereDenominator, map_ofNat]
  ring

/-- The order-nine recurrence obtained by expanding the common Fibonacci
and Lucas denominator. -/
theorem spacingSphereDenominator_one_recurrence {b : ℕ → ℚ}
    (h : (⟨9, fun i => -((spacingSphereDenominator 1).coeff (9-i))⟩ :
      LinearRecurrence ℚ).IsSolution b) (n : ℕ) :
    b (n + 9) = 5 * b (n + 8) - 6 * b (n + 7) - 6 * b (n + 6) +
      13 * b (n + 5) + 3 * b (n + 4) - 10 * b (n + 3) -
      2 * b (n + 2) + 3 * b (n + 1) + b n := by
  have he := h n
  change b (n + 9) =
    ∑ i : Fin 9, -((spacingSphereDenominator 1).coeff (9 - i.val)) * b (n + i.val) at he
  rw [he, fibonacciDenominator_eq]
  norm_num [Fin.sum_univ_succ, coeff_add, coeff_sub, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow]
  ring

/-- The expanded sphere-count recurrence with backward indices written as `n + k`. -/
theorem fibonacciSphereCount_recurrence (n : ℕ) :
    let b (i : ℕ) := (fibonacciSphereCount i : ℚ)
    b (n + 9) = 5 * b (n + 8) - 6 * b (n + 7) - 6 * b (n + 6) +
      13 * b (n + 5) + 3 * b (n + 4) - 10 * b (n + 3) -
      2 * b (n + 2) + 3 * b (n + 1) + b n := by
  exact spacingSphereDenominator_one_recurrence (b := fun i => (fibonacciSphereCount i : ℚ))
    (by simpa only [fibonacciSphereCount, spacingGraph_one] using spacingSphereCount_denominatorRecurrence 1) n

open _root_.ContinuousMap in
theorem fibonacciSphereModel (n : ℕ) :
    Nonempty
      (geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily (SimpleGraph.pathGraph n))) ≃ₕ
        SphereBouquetThree (fibonacciSphereCount n)) := by
  apply scaleTwoRips_countedSphereModel (graphIndependenceFamily_downClosed _)
  exact ⟨∅, by simp [graphIndependenceFamily]⟩

end DaisyRips
