/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.MinimalNonfaceCounts
import DaisyRips.Combinatorics.SphereCountPolynomialArithmetic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Field

open Finset Set Polynomial
open scoped Classical

namespace DaisyRips

/-- The face enumerator is formed from the actual faces of the family. -/
noncomputable def faceEnumerator {α : Type*} [DecidableEq α] [Fintype α]
    (D : Set (Finset α)) : Polynomial ℚ :=
  ∑ S∈D.toFinset,(Polynomial.X : Polynomial ℚ)^S.card

theorem faceEnumerator_eval_one {α : Type*} [DecidableEq α] [Fintype α]
    (D : Set (Finset α)) : (faceEnumerator D).eval 1=(D.toFinset.card : ℚ) := by
  simp [faceEnumerator,Polynomial.eval_finsetSum]

/-- At zero, precisely the actual empty face contributes. -/
theorem faceEnumerator_eval_zero {α : Type*} [DecidableEq α] [Fintype α]
    (D : Set (Finset α)) :
    (faceEnumerator D).eval 0=if (∅ : Finset α)∈D then 1 else 0 := by
  simp [faceEnumerator,Polynomial.eval_finsetSum,zero_pow_eq,Finset.card_eq_zero]

/-- Every iterated derivative at one is the actual finite sum of falling
factorials of face sizes. This does not define the enumerator by its moments. -/
theorem faceEnumerator_iterate_derivative_eval_one {α : Type*}
    [DecidableEq α] [Fintype α] (D : Set (Finset α)) (k : ℕ) :
    (Polynomial.derivative^[k] (faceEnumerator D)).eval 1=
      ∑ S∈D.toFinset,(S.card.descFactorial k : ℚ) := by
  unfold faceEnumerator
  rw [Polynomial.iterate_derivative_sum,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp

theorem faceEnumerator_derivative_eval_one {α : Type*}
    [DecidableEq α] [Fintype α] (D : Set (Finset α)) :
    (faceEnumerator D).derivative.eval 1=∑ S∈D.toFinset,(S.card : ℚ) := by
  simpa only [Function.iterate_one,Nat.descFactorial_one] using
    faceEnumerator_iterate_derivative_eval_one D 1

theorem faceEnumerator_second_derivative_eval_one {α : Type*}
    [DecidableEq α] [Fintype α] (D : Set (Finset α)) :
    (faceEnumerator D).derivative.derivative.eval 1=
      ∑ S∈D.toFinset,(S.card.descFactorial 2 : ℚ) := by
  simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using
    faceEnumerator_iterate_derivative_eval_one D 2

theorem faceEnumerator_third_derivative_eval_one {α : Type*}
    [DecidableEq α] [Fintype α] (D : Set (Finset α)) :
    (faceEnumerator D).derivative.derivative.derivative.eval 1=
      ∑ S∈D.toFinset,(S.card.descFactorial 3 : ℚ) := by
  simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using
    faceEnumerator_iterate_derivative_eval_one D 3

/-- The differential expression in the sphere-count presentation. -/
noncomputable def faceSpherePolynomialValue (p : Polynomial ℚ) : ℚ :=
  1-p.eval 1+p.derivative.eval 1-p.derivative.derivative.eval 1/2+
    p.derivative.derivative.derivative.eval 1/3

/-- The universal identity keeps track of the empty face explicitly. -/
theorem faceSizeSphereCount_eq_faceSpherePolynomialValue_general {α : Type*}
    [LinearOrder α] [Fintype α] (D : Set (Finset α)) :
    (faceSizeSphereCount D : ℚ)=
      faceSpherePolynomialValue (faceEnumerator D)-1+
        (if (∅ : Finset α)∈D then 1 else 0) := by
  have hzero : (∑ S∈D.toFinset,(if S.card=0 then (1 : ℚ) else 0))=
      if (∅ : Finset α)∈D then 1 else 0 := by
    simp [Finset.card_eq_zero]
  have hweights : (faceSizeSphereCount D : ℚ)=
      ∑ S∈D.toFinset,((if S.card=0 then (1 : ℚ) else 0)-1+(S.card : ℚ)-
        (S.card.descFactorial 2 : ℚ)/2+(S.card.descFactorial 3 : ℚ)/3) := by
    unfold faceSizeSphereCount
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun S _=>sphereCount_weight_descFactorial_all S.card)
  rw [hweights]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div]
  rw [hzero]
  rw [faceSpherePolynomialValue,faceEnumerator_eval_one,
    faceEnumerator_derivative_eval_one,faceEnumerator_second_derivative_eval_one,
    faceEnumerator_third_derivative_eval_one]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  ring

/-- For a family containing the empty face, the differential face-size
formula has constant term one. -/
theorem faceSizeSphereCount_eq_faceSpherePolynomialValue {α : Type*}
    [LinearOrder α] [Fintype α] {D : Set (Finset α)} (hEmpty : (∅ : Finset α)∈D) :
    (faceSizeSphereCount D : ℚ)=faceSpherePolynomialValue (faceEnumerator D) := by
  simpa [hEmpty] using faceSizeSphereCount_eq_faceSpherePolynomialValue_general D

theorem faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed
    {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) :
    (faceSizeSphereCount D : ℚ)=faceSpherePolynomialValue (faceEnumerator D) := by
  obtain ⟨S,hS⟩ := hne
  exact faceSizeSphereCount_eq_faceSpherePolynomialValue (hD hS (Finset.empty_subset S))

/-- For every downset, the polynomial face expression and the independently
counted illegal insertions recover the full eligible-replacement sum. -/
theorem explicitGlobalSphereCount_eq_polynomial_add_illegal_general {α : Type*}
    [LinearOrder α] [Fintype α] {D : Set (Finset α)} (hD : DownClosed D) :
    (explicitGlobalSphereCount D : ℚ)=
      faceSpherePolynomialValue (faceEnumerator D)-1+
        (if (∅ : Finset α)∈D then 1 else 0)+(illegalInsertionWeightedCount D : ℚ) := by
  rw [explicitGlobalSphereCount_eq_faceSize_add_illegal hD,Nat.cast_add,
    faceSizeSphereCount_eq_faceSpherePolynomialValue_general]

theorem explicitGlobalSphereCount_eq_polynomial_add_illegal {α : Type*}
    [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hEmpty : (∅ : Finset α)∈D) :
    (explicitGlobalSphereCount D : ℚ)=
      faceSpherePolynomialValue (faceEnumerator D)+(illegalInsertionWeightedCount D : ℚ) := by
  simpa [hEmpty] using explicitGlobalSphereCount_eq_polynomial_add_illegal_general hD

end DaisyRips
