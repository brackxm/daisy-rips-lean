/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.NullityOneSlices
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! The Euler-operator form of the four-slice nullity-one profile formula. -/

open Finset Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- A nullity-one pair contributes only in bidegrees `j < m ≤ |E|`. -/
theorem matroidNullityOneProfileCoeff_eq_zero_of_not_supported {α : Type*} [Fintype α]
    (M : Matroid α) (m j : ℕ) (h : ¬ (j < m ∧ m ≤ M.E.toFinset.card)) :
    matroidNullityOneProfileCoeff M m j = 0 := by
  rw [matroidNullityOneProfileCoeff, matroidNullityOneProfile_eq_sum_pairs, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro B hB
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro A hA
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    mul_one, MvPolynomial.coeff_monomial]
  apply ite_eq_right
  intro he
  have hm := congrArg (fun d : Bool →₀ ℕ => d false) he
  have hj := congrArg (fun d : Bool →₀ ℕ => d true) he
  simp at hm hj
  have hpos : 0 < A.card := by
    have hn := (mem_matroidNullityOneFinsets M A).mp (Finset.mem_filter.mp hA).2
    omega
  have hsub := Finset.card_le_card ((mem_matroidNullityOneFinsets M B).mp hB).1
  have hcard := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
  apply h
  omega

/-- The u-polynomial `[v^j] Ξ_M(u,v)`, with rational coefficients. -/
def matroidNullityOneProfileSlice {α : Type*} [Fintype α] (M : Matroid α) (j : ℕ) :
    Polynomial ℚ :=
  ∑ m ∈ Finset.range (M.E.toFinset.card + 1),
    C (matroidNullityOneProfileCoeff M m j : ℚ) * X ^ m

theorem matroidNullityOneProfileSlice_coeff {α : Type*} [Fintype α]
    (M : Matroid α) (m j : ℕ) :
    (matroidNullityOneProfileSlice M j).coeff m = (matroidNullityOneProfileCoeff M m j : ℚ) := by
  rw [matroidNullityOneProfileSlice, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  by_cases hm : m ≤ M.E.toFinset.card
  · exact ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  · have hzero := matroidNullityOneProfileCoeff_eq_zero_of_not_supported M m j (fun h => hm h.2)
    simp [hzero]

/-- The shifted Euler operator `u d/du - a` on univariate polynomials. -/
def nullityOneEulerShift (a : ℚ) : Polynomial ℚ →+ Polynomial ℚ where
  toFun P := X * P.derivative - C a * P
  map_zero' := by simp
  map_add' P Q := by simp only [derivative_add, mul_add]; abel

private theorem nullityOneEulerShift_monomial (a c : ℚ) (m : ℕ) :
    nullityOneEulerShift a (C c * X ^ m) = C (c * ((m : ℚ) - a)) * X ^ m := by
  change X * derivative (C c * X ^ m) - C a * (C c * X ^ m) = _
  cases m with
  | zero => simp [mul_comm]
  | succ m =>
    rw [derivative_C_mul_X_pow, Nat.succ_sub_one]
    rw [show (X : Polynomial ℚ) * (C (c * (m + 1 : ℕ)) * X ^ m) =
      C (c * (m + 1 : ℕ)) * X ^ (m + 1) by rw [pow_succ]; ring]
    rw [← mul_assoc, ← C_mul, ← sub_mul, ← C_sub]
    congr 2
    ring

private def sliceEulerWeight (m j : ℕ) : ℚ :=
  match j with
  | 0 => ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) / 6
  | 1 => -(((m : ℚ) - 2) * ((m : ℚ) - 3) / 2)
  | 2 => (m : ℚ) - 3
  | _ => -1

private theorem slice_weight_eq (m j : ℕ) (hm : j < m) (hj : j < 4) :
    (matroidNullityOnePairWeight m j : ℚ) = sliceEulerWeight m j := by
  rw [matroidNullityOnePairWeight_eq, ite_eq_left (show j ≤ 3 by omega)]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  interval_cases j
  · simp only [sliceEulerWeight, Nat.sub_zero, pow_zero, one_mul]
    rw [Nat.cast_choose_eq_descPochhammer_div,
      descPochhammer_eval_eq_prod_range, Nat.cast_sub (by omega : 1 ≤ m)]
    norm_num [Finset.prod_range_succ, Nat.factorial_succ]
    ring
  · simp only [sliceEulerWeight, pow_one]
    rw [show m - 1 - 1 = m - 2 by omega, show 3 - 1 = 2 by decide,
      Nat.cast_choose_two, Nat.cast_sub (by omega : 2 ≤ m)]
    push_cast
    ring
  · norm_num [sliceEulerWeight, Nat.choose_one_right,
      show m - 1 - 2 = m - 3 by omega, Nat.cast_sub (by omega : 3 ≤ m)]
  · norm_num [sliceEulerWeight]

/-- The four-slice formula in its Euler-operator form. Applying the shifts
to the actual slices and evaluating at one gives the circuit correction. -/
theorem matroidCircuitThirdDerivative_eq_eulerSlices {α : Type*} [Fintype α]
    (M : Matroid α) :
    let S := matroidNullityOneProfileSlice M
    let E := nullityOneEulerShift
    ((matroidCircuitPolynomial M).map (Nat.castRingHom ℚ)).derivative.derivative.derivative.eval 1 / 6 =
      (E 1 (E 2 (E 3 (S 0)))).eval 1 / 6 -
        (E 2 (E 3 (S 1))).eval 1 / 2 + (E 3 (S 2)).eval 1 - (S 3).eval 1 := by
  let c (m j : ℕ) := (matroidNullityOneProfileCoeff M m j : ℚ)
  let r := Finset.range (M.E.toFinset.card + 1)
  have he (m : ℕ) {j : ℕ} (hj : j < 4) :
      c m j * (matroidNullityOnePairWeight m j : ℚ) = c m j * sliceEulerWeight m j := by
    by_cases hm : j < m
    · rw [slice_weight_eq m j hm hj]
    · have hzero := matroidNullityOneProfileCoeff_eq_zero_of_not_supported M m j (fun h => hm h.1)
      simp [c, hzero]
  have h := congrArg (Int.castRingHom ℚ) (matroidCircuitTaylor_eq_four_nullityOneSlices M)
  simp only [map_sum, map_mul] at h
  have hR :
      ((matroidCircuitPolynomial M).map (Nat.castRingHom ℚ)).derivative.derivative.derivative.eval 1 / 6 =
        ∑ m ∈ r, ∑ j ∈ Finset.range 4, c m j * (matroidNullityOnePairWeight m j : ℚ) := by
    rw [← matroidCircuitCorrection_eq_third_derivative_eval_one, ← matroidCircuitTaylorCoeff_three_eq_correction]
    exact h
  dsimp only
  rw [hR]
  change _ =
    (nullityOneEulerShift 1 (nullityOneEulerShift 2 (nullityOneEulerShift 3
      (matroidNullityOneProfileSlice M 0)))).eval 1 / 6 -
    (nullityOneEulerShift 2 (nullityOneEulerShift 3 (matroidNullityOneProfileSlice M 1))).eval 1 / 2 +
    (nullityOneEulerShift 3 (matroidNullityOneProfileSlice M 2)).eval 1 -
    (matroidNullityOneProfileSlice M 3).eval 1
  simp only [matroidNullityOneProfileSlice, map_sum, nullityOneEulerShift_monomial, eval_finsetSum,
    eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, div_eq_mul_inv, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_congr rfl (fun j hj => he m (Finset.mem_range.mp hj))]
  norm_num [Finset.sum_range_succ, sliceEulerWeight, c]
  ring

end
end DaisyRips
