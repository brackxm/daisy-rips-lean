/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.CircularSpacingGraph
import DaisyRips.Combinatorics.SpacingSphereSeries
import Mathlib.RingTheory.PowerSeries.Derivative

open Polynomial Finset
open scoped Classical

namespace DaisyRips

private abbrev BivariateSeries := PowerSeries (Polynomial ℚ)

local notation "x" => (PowerSeries.X : BivariateSeries)
local notation "z" => PowerSeries.C (Polynomial.X : Polynomial ℚ)

private noncomputable def markingDerivative (F : BivariateSeries) : BivariateSeries :=
  PowerSeries.mk fun n => (PowerSeries.coeff n F).derivative

private theorem markingDerivative_mul (F H : BivariateSeries) :
    markingDerivative (F * H) = markingDerivative F * H + F * markingDerivative H := by
  apply PowerSeries.ext
  intro n
  simp only [markingDerivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Polynomial.derivative_sum, Polynomial.derivative_mul, map_add, Finset.sum_add_distrib]

private theorem markingDerivative_sub (F H : BivariateSeries) :
    markingDerivative (F - H) = markingDerivative F - markingDerivative H := by
  ext n
  simp [markingDerivative]

private theorem markingDerivative_add (F H : BivariateSeries) :
    markingDerivative (F + H) = markingDerivative F + markingDerivative H := by
  ext n
  simp [markingDerivative]

private theorem markingDerivative_C (a : Polynomial ℚ) :
    markingDerivative (PowerSeries.C a) = PowerSeries.C a.derivative := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [markingDerivative, PowerSeries.coeff_C, hn]

private theorem markingDerivative_X_pow (k : ℕ) : markingDerivative (x ^ k) = 0 := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = k <;> simp [markingDerivative, PowerSeries.coeff_X_pow, hn]

private theorem markingDerivative_z : markingDerivative z = 1 := by
  rw [markingDerivative_C, Polynomial.derivative_X, map_one]

private theorem markingSeries_ext {F H : BivariateSeries}
    (hd : markingDerivative F = markingDerivative H)
    (h0 : PowerSeries.map (Polynomial.evalRingHom 0) F =
      PowerSeries.map (Polynomial.evalRingHom 0) H) : F = H := by
  apply PowerSeries.ext
  intro n
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  cases k with
  | zero =>
    have he := congrArg (PowerSeries.coeff n) h0
    simpa only [PowerSeries.coeff_map, coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero] using he
  | succ k =>
    have he := congrArg (fun P : Polynomial ℚ => P.coeff k)
      (congrArg (PowerSeries.coeff n) hd)
    simp only [markingDerivative, PowerSeries.coeff_mk, Polynomial.coeff_derivative] at he
    exact mul_right_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero k)) he

/-- Multiply the derivative in the length variable by x, to mark a position. -/
private noncomputable def lengthDerivative (F : BivariateSeries) : BivariateSeries :=
  x * PowerSeries.derivative F

private theorem lengthDerivative_mul (F H : BivariateSeries) :
    lengthDerivative (F * H) = lengthDerivative F * H + F * lengthDerivative H := by
  simp only [lengthDerivative, Derivation.leibniz, smul_eq_mul]
  ring

private theorem lengthDerivative_sub (F H : BivariateSeries) :
    lengthDerivative (F - H) = lengthDerivative F - lengthDerivative H := by
  simp [lengthDerivative, mul_sub]

private theorem coeff_lengthDerivative (F : BivariateSeries) (n : ℕ) :
    PowerSeries.coeff n (lengthDerivative F) = PowerSeries.coeff n F * n := by
  cases n with
  | zero => simp [lengthDerivative]
  | succ n => simp [lengthDerivative, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]

private theorem lengthDerivative_X_pow (k : ℕ) :
    lengthDerivative (x ^ k) = (k : BivariateSeries) * x ^ k := by
  cases k with
  | zero => simp [lengthDerivative]
  | succ k =>
    simp only [lengthDerivative, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
    rw [show (k + 1) - 1 = k by omega, pow_succ']
    ring

private noncomputable def prefixSeries (p : ℕ) : BivariateSeries :=
  PowerSeries.mk fun n => if 0 < n ∧ n ≤ p then 1 else 0

private theorem prefixSeries_telescopes (p : ℕ) :
    (1 - x) * prefixSeries p = x - x ^ (p + 1) := by
  apply PowerSeries.ext
  intro n
  simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  cases n with
  | zero => simp [prefixSeries]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [prefixSeries, PowerSeries.coeff_mk]
    simp only [Nat.succ_pos, true_and, Nat.add_right_cancel_iff, Nat.reduceEqDiff]
    by_cases h0 : n = 0
    · subst n
      by_cases hp : p = 0
      · simp [hp]
      · simp [Ne.symm hp, show 1 ≤ p by omega]
    · have hp : 0 < n := by omega
      rcases lt_trichotomy n p with h | rfl | h
      · simp [h0, hp, h.ne, h.le, show n + 1 ≤ p by omega]
      · simp [h0, hp]
      · simp [h0, hp, h.ne', show ¬ n ≤ p by omega, show ¬ n + 1 ≤ p by omega]

private theorem spacing_denominator_coe (p : ℕ) :
    (spacingEnumeratorDenominator p : BivariateSeries) = 1 - x - z * x ^ (p + 1) := by
  simp [spacingEnumeratorDenominator, ← Polynomial.C_mul_X_pow_eq_monomial]

private theorem spacing_numerator_coe (p : ℕ) :
    (spacingEnumeratorNumerator p : BivariateSeries) = 1 + z * prefixSeries p := by
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe]
  cases n with
  | zero => simp [spacingEnumeratorNumerator_coeff_zero, prefixSeries]
  | succ n =>
    rw [spacingEnumeratorNumerator_coeff_succ]
    simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, zero_add,
      PowerSeries.coeff_C_mul, prefixSeries, PowerSeries.coeff_mk, Nat.zero_lt_succ,
      true_and, Nat.succ_le_iff, mul_ite, mul_one, mul_zero]

private noncomputable def circularNeighborhoodSeries (p : ℕ) : BivariateSeries :=
  PowerSeries.mk fun n => if n = 0 then 0 else spacingEnumerator p (n - (2 * p + 1))

private theorem circularNeighborhoodSeries_shift (p : ℕ) :
    circularNeighborhoodSeries p =
      prefixSeries (2 * p) + x ^ (2 * p + 1) * PowerSeries.mk (spacingEnumerator p) := by
  apply PowerSeries.ext
  intro n
  simp only [circularNeighborhoodSeries, prefixSeries, PowerSeries.coeff_mk, map_add,
    PowerSeries.coeff_X_pow_mul']
  by_cases hn : n = 0
  · subst n
    simp
  by_cases h : 2 * p + 1 ≤ n
  · simp [hn, h, show ¬ n ≤ 2 * p by omega]
  · simp [hn, h, show 0 < n by omega, show n ≤ 2 * p by omega,
      show n - (2 * p + 1) = 0 by omega, spacingEnumerator_zero]

private theorem circularNeighborhoodSeries_mul (p : ℕ) :
    (spacingEnumeratorDenominator p : BivariateSeries) *
      (circularNeighborhoodSeries p - prefixSeries p) = x ^ (p + 1) := by
  let Q : BivariateSeries := spacingEnumeratorDenominator p
  let u := x ^ (2 * p + 1)
  let v := x ^ (p + 1)
  have hQ : Q = 1 - x - z * v := spacing_denominator_coe p
  have huv : x * u = v ^ 2 := by
    dsimp only [u, v]
    rw [← pow_succ', ← pow_mul]
    congr 1
    omega
  have hr : (1 - x) ≠ 0 := by
    intro he
    have hc := congrArg PowerSeries.constantCoeff he
    simp at hc
  change Q * (circularNeighborhoodSeries p - prefixSeries p) = v
  apply mul_left_cancel₀ hr
  have hlin : Q * PowerSeries.mk (spacingEnumerator p) = 1 + z * prefixSeries p :=
    (spacingEnumeratorSeries_mul_denominator p).trans (spacing_numerator_coe p)
  have hlin' : (1 - x) * (1 + z * prefixSeries p) = Q + z * x := by
    calc
      _ = 1 - x + z * ((1 - x) * prefixSeries p) := by ring
      _ = _ := by rw [prefixSeries_telescopes, hQ]; dsimp only [v]; ring
  rw [circularNeighborhoodSeries_shift]
  calc
    _ = Q * ((1 - x) * prefixSeries (2*p) - (1 - x) * prefixSeries p) +
        u * ((1 - x) * (Q * PowerSeries.mk (spacingEnumerator p))) := by dsimp only [u]; ring
    _ = Q * (v - u) + u * (Q + z * x) := by
      rw [prefixSeries_telescopes, prefixSeries_telescopes, hlin, hlin']
      dsimp only [u, v]
      ring
    _ = _ := by
      calc
        _ = Q * v + z * (x * u) := by ring
        _ = _ := by rw [huv, hQ]; ring

/-- Remove the singleton contribution on circles too short for a singleton to
have p zeros before returning to itself. This term has zero sphere weight. -/
noncomputable def normalizedCircularEnumerator (p n : ℕ) : Polynomial ℚ :=
  circularSpacingEnumerator p n - C (if n ≤ p then (n : ℚ) else 0) * X

private theorem normalizedCircularEnumerator_derivative (p : ℕ) :
    markingDerivative (PowerSeries.mk (normalizedCircularEnumerator p)) =
      lengthDerivative (circularNeighborhoodSeries p - prefixSeries p) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_lengthDerivative, map_sub]
  simp only [markingDerivative, PowerSeries.coeff_mk, circularNeighborhoodSeries, prefixSeries,
    normalizedCircularEnumerator, map_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, zero_mul, mul_one, zero_add]
  cases n with
  | zero => simp [circularSpacingEnumerator_zero]
  | succ n =>
    rw [circularSpacingEnumerator_derivative]
    have hsub : n + 1 - (2 * p + 1) = n - 2 * p := by omega
    by_cases h : n + 1 ≤ p
    · simp [h, hsub, Nat.cast_succ, map_natCast, map_add]
      ring
    · simp [h, hsub, Nat.cast_succ, map_natCast, map_add]
      ring

/-- The normalized circular enumerator has numerator 1 + p z x^(p+1). -/
noncomputable def circularEnumeratorNumerator (p : ℕ) : Polynomial (Polynomial ℚ) :=
  monomial 0 1 + monomial (p + 1) (C (p : ℚ) * X)

private theorem circularEnumeratorNumerator_coe (p : ℕ) :
    (circularEnumeratorNumerator p : BivariateSeries) = 1 + p * z * x ^ (p + 1) := by
  have hp : ((p : Polynomial (Polynomial ℚ)) : BivariateSeries) = (p : BivariateSeries) :=
    map_natCast Polynomial.coeToPowerSeries.ringHom p
  simp [circularEnumeratorNumerator, ← Polynomial.C_mul_X_pow_eq_monomial, map_natCast, hp]

private theorem normalizedCircularDerivative_mul (p : ℕ) :
    (spacingEnumeratorDenominator p : BivariateSeries) ^ 2 *
      markingDerivative (PowerSeries.mk (normalizedCircularEnumerator p)) =
        x ^ (p + 1) * (1 + p * (1 - x)) := by
  let Q : BivariateSeries := spacingEnumeratorDenominator p
  let H := circularNeighborhoodSeries p - prefixSeries p
  let v := x ^ (p + 1)
  have hH : Q * H = v := circularNeighborhoodSeries_mul p
  have hQ : Q = 1 - x - z * v := spacing_denominator_coe p
  have hv : lengthDerivative v = (p + 1) * v := by
    dsimp only [v]
    rw [lengthDerivative_X_pow, Nat.cast_add, Nat.cast_one]
  have hQ' : lengthDerivative Q = -x - z * ((p + 1) * v) := by
    rw [hQ, lengthDerivative_sub, lengthDerivative_sub, lengthDerivative_mul, hv]
    simp [lengthDerivative]
  have hD := congrArg lengthDerivative hH
  rw [lengthDerivative_mul, hQ', hv] at hD
  rw [normalizedCircularEnumerator_derivative]
  change Q ^ 2 * lengthDerivative H = v * (1 + p * (1 - x))
  calc
    _ = Q * (lengthDerivative Q * H + Q * lengthDerivative H) -
        lengthDerivative Q * (Q * H) := by ring
    _ = _ := by
      rw [hQ', hD, hH, hQ]
      ring

theorem normalizedCircularEnumeratorSeries_mul_denominator (p : ℕ) :
    (spacingEnumeratorDenominator p : PowerSeries (Polynomial ℚ)) *
      PowerSeries.mk (normalizedCircularEnumerator p) =
      (circularEnumeratorNumerator p : PowerSeries (Polynomial ℚ)) := by
  let Q : BivariateSeries := spacingEnumeratorDenominator p
  let F := PowerSeries.mk (normalizedCircularEnumerator p)
  let N : BivariateSeries := circularEnumeratorNumerator p
  let v := x ^ (p + 1)
  have hQ : Q = 1 - x - z * v := spacing_denominator_coe p
  have hN : N = 1 + p * z * v := circularEnumeratorNumerator_coe p
  have hQc : PowerSeries.constantCoeff Q = ↑(1 : (Polynomial ℚ)ˣ) := by
    rw [hQ]
    simp [v, PowerSeries.constantCoeff_X]
  let R := N * PowerSeries.invOfUnit Q 1
  have hR : Q * R = N := by
    dsimp only [R]
    rw [mul_left_comm, PowerSeries.mul_invOfUnit _ _ hQc, mul_one]
  have hQ' : markingDerivative Q = -v := by
    rw [hQ, markingDerivative_sub, markingDerivative_sub, markingDerivative_mul, markingDerivative_z]
    have h₀ : markingDerivative (1 : BivariateSeries) = 0 := by simpa using markingDerivative_X_pow 0
    have h₁ : markingDerivative x = 0 := by simpa using markingDerivative_X_pow 1
    simp [h₀, h₁, v, markingDerivative_X_pow]
  have hN' : markingDerivative N = p * v := by
    rw [hN, markingDerivative_add, markingDerivative_mul, markingDerivative_mul,
      markingDerivative_z]
    have ha : markingDerivative (p : BivariateSeries) = 0 := by
      rw [← map_natCast PowerSeries.C p, markingDerivative_C, Polynomial.derivative_natCast, map_zero]
    have h₀ : markingDerivative (1 : BivariateSeries) = 0 := by simpa using markingDerivative_X_pow 0
    simp [ha, h₀, v, markingDerivative_X_pow]
  have hD := congrArg markingDerivative hR
  rw [markingDerivative_mul, hQ', hN'] at hD
  have hRD : Q ^ 2 * markingDerivative R = v * (1 + p * (1 - x)) := by
    calc
      _ = Q * (-v * R + Q * markingDerivative R) + v * (Q * R) := by ring
      _ = _ := by rw [hD, hR, hN, hQ]; ring
  have hQne : Q ≠ 0 := by
    intro he
    rw [he, map_zero] at hQc
    simp at hQc
  have hd : markingDerivative F = markingDerivative R :=
    mul_left_cancel₀ (pow_ne_zero 2 hQne) ((normalizedCircularDerivative_mul p).trans hRD.symm)
  let ev := PowerSeries.map (Polynomial.evalRingHom (0 : ℚ))
  have hQev : ev Q = 1 - PowerSeries.X := by
    rw [hQ]
    simp [ev, v, PowerSeries.map_C, PowerSeries.map_X, coe_evalRingHom]
  have hNev : ev N = 1 := by
    rw [hN]
    simp [ev, v, PowerSeries.map_C, PowerSeries.map_X, coe_evalRingHom]
  have hFev : ev F = PowerSeries.mk (fun _ => (1 : ℚ)) := by
    apply PowerSeries.ext
    intro n
    simp [ev, F, normalizedCircularEnumerator, PowerSeries.coeff_map, coe_evalRingHom,
      circularSpacingEnumerator_eval_zero]
  have hev := congrArg ev hR
  rw [map_mul, hQev, hNev] at hev
  have hEne : (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro he
    have hc := congrArg PowerSeries.constantCoeff he
    simp at hc
  have h0 : ev F = ev R := by
    apply mul_left_cancel₀ hEne
    rw [hFev, one_sub_X_mul_constantOneSeries, hev]
  have he : F = R := markingSeries_ext hd h0
  change Q * F = N
  rw [he, hR]

private theorem normalizedCircularEnumerator_sphereValue (p n : ℕ) :
    faceSpherePolynomialValue (normalizedCircularEnumerator p n) =
      faceSpherePolynomialValue (circularSpacingEnumerator p n) := by
  simp [normalizedCircularEnumerator, faceSpherePolynomialValue, Polynomial.derivative_mul]
  ring

noncomputable def circularSpacingSphereNumerator (p : ℕ) : Polynomial ℚ :=
  X ^ (3 * p + 3) * (1 - X + X ^ (p + 1)) * (((p : Polynomial ℚ) + 1) * (1 - X) + X)

private theorem circularEnumeratorNumerator_taylor (p : ℕ) :
    (polynomialTaylorCoeff (circularEnumeratorNumerator p) 0 = 1 + (p : Polynomial ℚ) * X ^ (p + 1)) ∧
    (polynomialTaylorCoeff (circularEnumeratorNumerator p) 1 = (p : Polynomial ℚ) * X ^ (p + 1)) ∧
    (polynomialTaylorCoeff (circularEnumeratorNumerator p) 2 = 0) ∧
    (polynomialTaylorCoeff (circularEnumeratorNumerator p) 3 = 0) := by
  simp only [circularEnumeratorNumerator, polynomialTaylorCoeff_add, polynomialTaylorCoeff_monomial,
    taylor_one, taylor_mul, taylor_C, taylor_X, C_1, mul_add, mul_one, coeff_add, coeff_one,
    coeff_C_mul, coeff_X, coeff_C]
  norm_num [← Polynomial.C_mul_X_pow_eq_monomial, map_natCast]

private theorem circularSpacingSphereNumerator_eq (p : ℕ) :
    sphereSeriesNumerator (circularEnumeratorNumerator p) (spacingEnumeratorDenominator p) =
      circularSpacingSphereNumerator p := by
  obtain ⟨hp0, hp1, hp2, hp3⟩ := circularEnumeratorNumerator_taylor p
  obtain ⟨hq0, hq1, hq2, hq3⟩ := spacingEnumeratorDenominator_taylor p
  simp only [sphereSeriesNumerator, circularSpacingSphereNumerator,
    hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3]
  rw [show 3 * p + 3 = (p + 1) * 3 by omega, pow_mul]
  ring

/-- The exact sphere-count generating function of all circular p-cubes. -/
theorem circularSpacingSphereSeries_mul_denominator (p : ℕ) :
    (spacingSphereDenominator p : PowerSeries ℚ) *
      PowerSeries.mk (fun n =>
        (explicitGlobalSphereCount (graphIndependenceFamily (circularSpacingGraph p n)) : ℚ)) =
      (circularSpacingSphereNumerator p : PowerSeries ℚ) := by
  simpa only [(spacingEnumeratorDenominator_taylor p).1, spacingSphereDenominator,
    circularSpacingSphereNumerator_eq, normalizedCircularEnumerator_sphereValue,
    circularSpacingEnumerator, explicitGlobalSphereCount_graphIndependence_eq_polynomial] using
      spherePolynomialValueSeries_mul_exact_denominator
        (normalizedCircularEnumeratorSeries_mul_denominator p)

theorem circularSpacingSphereSeries_eq_quotient (p : ℕ) :
    PowerSeries.mk (fun n =>
      (explicitGlobalSphereCount (graphIndependenceFamily (circularSpacingGraph p n)) : ℚ)) =
      (circularSpacingSphereNumerator p : PowerSeries ℚ) * (spacingSphereDenominator p : PowerSeries ℚ)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr (by
    rw [mul_comm]
    exact circularSpacingSphereSeries_mul_denominator p)
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  simp [spacingSphereDenominator]

theorem circularSpacingSphereCount_denominatorRecurrence (p : ℕ) :
    (⟨4 * (p + 1) + 1, fun i => -((spacingSphereDenominator p).coeff (4 * (p + 1) + 1 - i))⟩ :
      LinearRecurrence ℚ).IsSolution (fun n =>
        (explicitGlobalSphereCount (graphIndependenceFamily (circularSpacingGraph p (n + 1))) : ℚ)) := by
  let b (n : ℕ) := (explicitGlobalSphereCount (graphIndependenceFamily (circularSpacingGraph p n)) : ℚ)
  let N : Polynomial ℚ :=
    X ^ (3*p + 2) * (1 - X + X^(p+1)) * (((p : Polynomial ℚ) + 1) * (1 - X) + X)
  have hz : b 0 = 0 := by
    dsimp only [b]
    rw [explicitGlobalSphereCount_graphIndependence_eq_polynomial, ← circularSpacingEnumerator,
      circularSpacingEnumerator_zero]
    norm_num [faceSpherePolynomialValue]
  have hshift : PowerSeries.mk b = PowerSeries.X * PowerSeries.mk (fun n => b (n + 1)) := by
    apply PowerSeries.ext
    intro n
    cases n <;> simp [hz, PowerSeries.coeff_succ_X_mul]
  have hN : circularSpacingSphereNumerator p = X * N := by
    unfold circularSpacingSphereNumerator
    rw [show 3*p+3 = (3*p+2)+1 by omega, pow_succ']
    dsimp only [N]
    ring
  have he := circularSpacingSphereSeries_mul_denominator p
  change (spacingSphereDenominator p : PowerSeries ℚ) * PowerSeries.mk b = _ at he
  rw [hshift, hN, Polynomial.coe_mul, Polynomial.coe_X, mul_left_comm] at he
  refine isSolution_of_generatingSeries_mul_polynomial_of_degrees
    (by simp [spacingSphereDenominator]) (PowerSeries.X_mul_injective he) ?_ ?_
  · dsimp only [N]
    compute_degree!
    omega
  · unfold spacingSphereDenominator
    compute_degree!
    omega

noncomputable def lucasSphereCount (n : ℕ) : ℕ :=
  explicitGlobalSphereCount (graphIndependenceFamily (SimpleGraph.cycleGraph n))

theorem lucasIndependentSetCoefficient {n k : ℕ} (hk : 1 ≤ k) (hbound : k ≤ n/2) :
    (faceEnumerator (graphIndependenceFamily (SimpleGraph.cycleGraph n))).coeff k =
      (n : ℚ) / ((n-k : ℕ) : ℚ) * ((n-k).choose k : ℚ) := by
  simpa only [circularSpacingEnumerator, circularSpacingGraph_one, one_mul] using
    circularSpacingEnumerator_coeff (p := 1) hk hbound

theorem lucasSphereCount_eq_sum (n : ℕ) (hn : 0 < n) :
    (lucasSphereCount n : ℚ) = ∑ k ∈ Finset.Icc 3 (n / 2),
      ((n : ℚ) / ((n-k : ℕ) : ℚ)) * ((n-k).choose k : ℚ) *
        ((k.choose 3 + (k-1).choose 3 : ℕ) : ℚ) := by
  simpa only [lucasSphereCount, circularSpacingGraph_one, one_mul] using
    circularSpacingSphereCount_eq_sum 1 n hn

theorem lucasSphereCount_small (n : ℕ) (h : 0 < n) (hn : n ≤ 2) :
    lucasSphereCount n = 0 := by
  have he := lucasSphereCount_eq_sum n h
  rw [Finset.Icc_eq_empty_of_lt (by omega : n / 2 < 3), Finset.sum_empty] at he
  exact_mod_cast he

theorem lucasSphereSeries_eq_quotient :
    PowerSeries.mk (fun n => (lucasSphereCount n : ℚ)) =
      ((X^6 * (2-X) * (1-X+X^2) : Polynomial ℚ) : PowerSeries ℚ) *
        (spacingSphereDenominator 1 : PowerSeries ℚ)⁻¹ := by
  have hN : circularSpacingSphereNumerator 1 = X^6 * (2-X) * (1-X+X^2) := by
    unfold circularSpacingSphereNumerator
    norm_num
    ring
  simpa only [lucasSphereCount, circularSpacingGraph_one, hN] using circularSpacingSphereSeries_eq_quotient 1

/-- The same order-nine denominator recurrence as for Fibonacci cubes applies
starting with the Lucas coefficient of x^10. -/
theorem lucasSphereCount_denominatorRecurrence :
    (⟨9, fun i => -((spacingSphereDenominator 1).coeff (9-i))⟩ :
      LinearRecurrence ℚ).IsSolution (fun n => (lucasSphereCount (n+1) : ℚ)) := by
  simpa only [lucasSphereCount, circularSpacingGraph_one] using
    circularSpacingSphereCount_denominatorRecurrence 1

/-- Lucas sphere counts satisfy the same expanded recurrence as Fibonacci
sphere counts, with its first target at index ten. -/
theorem lucasSphereCount_recurrence (n : ℕ) :
    let b (i : ℕ) := (lucasSphereCount i : ℚ)
    b (n + 10) = 5 * b (n + 9) - 6 * b (n + 8) - 6 * b (n + 7) +
      13 * b (n + 6) + 3 * b (n + 5) - 10 * b (n + 4) -
      2 * b (n + 3) + 3 * b (n + 2) + b (n + 1) := by
  simpa only [Nat.add_assoc] using
    spacingSphereDenominator_one_recurrence lucasSphereCount_denominatorRecurrence n

open _root_.ContinuousMap in
theorem lucasSphereModel (n : ℕ) :
    Nonempty
      (geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily (SimpleGraph.cycleGraph n))) ≃ₕ
        SphereBouquetThree (lucasSphereCount n)) := by
  apply scaleTwoRips_countedSphereModel (graphIndependenceFamily_downClosed _)
  exact ⟨∅, by simp [graphIndependenceFamily]⟩

end DaisyRips
