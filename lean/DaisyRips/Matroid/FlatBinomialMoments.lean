/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.SphereCountPolynomial

open Polynomial
open scoped Classical

namespace DaisyRips

noncomputable section

/-- The linear part of the affine differential face functional. -/
def faceSphereLinearValue : Polynomial ℚ →ₗ[ℚ] ℚ where
  toFun p := -p.eval 1 + p.derivative.eval 1 - p.derivative.derivative.eval 1 / 2 +
    p.derivative.derivative.derivative.eval 1 / 3
  map_add' p q := by
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    ring
  map_smul' a p := by
    simp only [Polynomial.derivative_smul, Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]
    ring

theorem faceSpherePolynomialValue_eq_one_add_linear (p : Polynomial ℚ) :
    faceSpherePolynomialValue p = 1 + faceSphereLinearValue p := by
  simp only [faceSpherePolynomialValue, faceSphereLinearValue, LinearMap.coe_mk,
    AddHom.coe_mk]
  ring

private theorem descFactorial_two_cast (s : ℕ) :
    (s.descFactorial 2 : ℚ) = (s : ℚ) * ((s : ℚ) - 1) := by
  cases s with
  | zero => norm_num [Nat.descFactorial]
  | succ s =>
    simp only [Nat.descFactorial, Nat.add_sub_cancel, Nat.sub_zero, mul_one,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem descFactorial_three_cast (s : ℕ) :
    (s.descFactorial 3 : ℚ) = (s : ℚ) * ((s : ℚ) - 1) * ((s : ℚ) - 2) := by
  cases s with
  | zero => norm_num [Nat.descFactorial]
  | succ s =>
    cases s with
    | zero => norm_num [Nat.descFactorial]
    | succ s =>
      simp only [Nat.descFactorial, Nat.add_sub_cancel,
        Nat.sub_zero, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.reduceSubDiff]
      ring

private theorem monomial_moments (s : ℕ) :
    ((Polynomial.X : Polynomial ℚ) ^ s).eval 1 = 1 ∧
    ((Polynomial.X : Polynomial ℚ) ^ s).derivative.eval 1 = (s : ℚ) ∧
    ((Polynomial.X : Polynomial ℚ) ^ s).derivative.derivative.eval 1 =
      (s : ℚ) * ((s : ℚ) - 1) ∧
    ((Polynomial.X : Polynomial ℚ) ^ s).derivative.derivative.derivative.eval 1 =
      (s : ℚ) * ((s : ℚ) - 1) * ((s : ℚ) - 2) := by
  have h (k : ℕ) : (Polynomial.derivative^[k] ((Polynomial.X : Polynomial ℚ) ^ s)).eval 1 =
      (s.descFactorial k : ℚ) := by
    rw [Polynomial.iterate_derivative_X_pow_eq_C_mul]
    simp
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simpa only [Function.iterate_one, Nat.descFactorial_one] using h 1
  · simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      descFactorial_two_cast] using h 2
  · simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      descFactorial_three_cast] using h 3

private theorem mul_binomial_moments (p : Polynomial ℚ) :
    (p * (1 + Polynomial.X)).eval 1 = 2 * p.eval 1 ∧
    (p * (1 + Polynomial.X)).derivative.eval 1 =
      2 * p.derivative.eval 1 + p.eval 1 ∧
    (p * (1 + Polynomial.X)).derivative.derivative.eval 1 =
      2 * p.derivative.derivative.eval 1 + 2 * p.derivative.eval 1 ∧
    (p * (1 + Polynomial.X)).derivative.derivative.derivative.eval 1 =
      2 * p.derivative.derivative.derivative.eval 1 + 3 * p.derivative.derivative.eval 1 := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_one,
    Polynomial.derivative_X, zero_add, mul_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Exact derivative moments for every natural shift and binomial exponent.
Rational denominators avoid false truncated-power identities at low exponents. -/
theorem shiftedBinomial_derivative_moments (s t : ℕ) :
    ((Polynomial.X : Polynomial ℚ) ^ s * (1 + Polynomial.X) ^ t).eval 1 = (2 : ℚ) ^ t ∧
    ((Polynomial.X : Polynomial ℚ) ^ s * (1 + Polynomial.X) ^ t).derivative.eval 1 =
      (2 : ℚ) ^ t * ((s : ℚ) + (t : ℚ) / 2) ∧
    ((Polynomial.X : Polynomial ℚ) ^ s * (1 + Polynomial.X) ^ t).derivative.derivative.eval 1 =
      (2 : ℚ) ^ t * ((s : ℚ) * ((s : ℚ) - 1) + (s : ℚ) * t +
        (t : ℚ) * ((t : ℚ) - 1) / 4) ∧
    ((Polynomial.X : Polynomial ℚ) ^ s * (1 + Polynomial.X) ^ t).derivative.derivative.derivative.eval 1 =
      (2 : ℚ) ^ t * ((s : ℚ) * ((s : ℚ) - 1) * ((s : ℚ) - 2) +
        3 * (s : ℚ) * ((s : ℚ) - 1) * t / 2 +
        3 * (s : ℚ) * t * ((t : ℚ) - 1) / 4 +
        (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) / 8) := by
  induction t with
  | zero =>
    simpa using monomial_moments s
  | succ t ih =>
    rw [pow_succ, ← mul_assoc]
    obtain ⟨h0, h1, h2, h3⟩ := mul_binomial_moments
      ((Polynomial.X : Polynomial ℚ) ^ s * (1 + Polynomial.X) ^ t)
    obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
    rw [h0, h1, h2, h3, ih0, ih1, ih2, ih3]
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring

theorem faceSphereLinearValue_shiftedBinomial (s t : ℕ) :
    faceSphereLinearValue ((Polynomial.X : Polynomial ℚ) ^ s * (1 + Polynomial.X) ^ t) =
      (2 : ℚ) ^ t / 24 * ((t : ℚ) + 2 * s - 3) *
        ((t : ℚ) ^ 2 + 4 * t * s - 3 * t + 4 * (s : ℚ) ^ 2 - 12 * s + 8) := by
  obtain ⟨h0, h1, h2, h3⟩ := shiftedBinomial_derivative_moments s t
  simp only [faceSphereLinearValue, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h0, h1, h2, h3]
  ring

/-- The full Boolean face contribution as a rational polynomial value. -/
def matroidBooleanBeta (n : ℕ) : ℚ :=
  1 + (2 : ℚ) ^ n / 24 * ((n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 + 17 * n - 24)

/-- The shifted-flat contribution, given by the linear part of `Phi(W) - 1`. -/
def matroidFlatContribution (n t : ℕ) : ℚ :=
  (2 : ℚ) ^ t / 24 * (2 * n - (t : ℚ) - 3) *
    ((t : ℚ) ^ 2 - 4 * t * n + 9 * t + 4 * (n : ℚ) ^ 2 - 12 * n + 8)

theorem faceSpherePolynomialValue_boolean (n : ℕ) :
    faceSpherePolynomialValue ((1 + Polynomial.X : Polynomial ℚ) ^ n) = matroidBooleanBeta n := by
  have h := faceSphereLinearValue_shiftedBinomial 0 n
  simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at h
  rw [faceSpherePolynomialValue_eq_one_add_linear, h]
  unfold matroidBooleanBeta
  ring

theorem faceSphereLinearValue_flat (n t : ℕ) (ht : t ≤ n) :
    faceSphereLinearValue ((Polynomial.X : Polynomial ℚ) ^ (n - t) * (1 + Polynomial.X) ^ t) =
      matroidFlatContribution n t := by
  rw [faceSphereLinearValue_shiftedBinomial, Nat.cast_sub ht]
  unfold matroidFlatContribution
  ring

end

end DaisyRips
