/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Algebra.LinearRecurrence
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse

open Matrix Polynomial

namespace DaisyRips

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polynomial matrix whose inverse sums the powers of a fixed transition matrix. -/
noncomputable def transitionResolvent (A : Matrix ι ι ℚ) : Matrix ι ι (Polynomial ℚ) :=
  1 - (X : Polynomial ℚ) • A.map C

/-- Each component records the generating series of the corresponding state coordinate. -/
noncomputable def transitionStateSeries (A : Matrix ι ι ℚ) (s : ι → ℚ) :
    ι → PowerSeries ℚ :=
  fun i => PowerSeries.mk fun n => (A ^ n *ᵥ s) i

omit [DecidableEq ι] in
private theorem coeff_mulVec_constant (A : Matrix ι ι ℚ) (v : ι → PowerSeries ℚ)
    (n : ℕ) (i : ι) :
    PowerSeries.coeff n ((A.map PowerSeries.C *ᵥ v) i) =
      (A *ᵥ fun j => PowerSeries.coeff n (v j)) i := by
  simp [Matrix.mulVec, dotProduct, PowerSeries.coeff_C_mul]

theorem transitionResolvent_mul_stateSeries (A : Matrix ι ι ℚ) (s : ι → ℚ) :
    (transitionResolvent A).map Polynomial.coeToPowerSeries.ringHom *ᵥ
      transitionStateSeries A s = PowerSeries.C ∘ s := by
  have he : (transitionResolvent A).map Polynomial.coeToPowerSeries.ringHom =
      1 - (PowerSeries.X : PowerSeries ℚ) • A.map PowerSeries.C := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [transitionResolvent, h, smul_eq_mul] <;> exact mul_comm _ _
  rw [he, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  funext i
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [transitionStateSeries, Pi.smul_apply, smul_eq_mul]
  | succ n =>
    simp [transitionStateSeries, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_succ_X_mul,
      coeff_mulVec_constant, pow_succ', Matrix.mulVec_mulVec]

theorem transitionResolvent_det_eval_zero (A : Matrix ι ι ℚ) :
    (transitionResolvent A).det.eval 0 = 1 := by
  have he : (transitionResolvent A).map (Polynomial.evalRingHom 0) = 1 := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [transitionResolvent, Matrix.one_apply, h, smul_eq_mul]
  change Polynomial.evalRingHom 0 (transitionResolvent A).det = 1
  rw [RingHom.map_det]
  change ((transitionResolvent A).map (Polynomial.evalRingHom 0)).det = 1
  rw [he, Matrix.det_one]

theorem transitionStateSeries_eq_inverse (A : Matrix ι ι ℚ) (s : ι → ℚ) :
    transitionStateSeries A s =
      ((transitionResolvent A).map Polynomial.coeToPowerSeries.ringHom)⁻¹ *ᵥ
        (PowerSeries.C ∘ s) := by
  let R := (transitionResolvent A).map Polynomial.coeToPowerSeries.ringHom
  have hunit : IsUnit R.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (PowerSeries.constantCoeff
      ((Polynomial.coeToPowerSeries.ringHom.mapMatrix) (transitionResolvent A)).det)
    rw [← RingHom.map_det, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, transitionResolvent_det_eval_zero]
    exact isUnit_one
  change _ = R⁻¹ *ᵥ _
  rw [← transitionResolvent_mul_stateSeries A s]
  change _ = R⁻¹ *ᵥ (R *ᵥ _)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

theorem transitionOutputSeries_eq_dotProduct (A : Matrix ι ι ℚ) (c s : ι → ℚ) :
    PowerSeries.mk (fun n => c ⬝ᵥ (A ^ n *ᵥ s)) =
      (PowerSeries.C ∘ c) ⬝ᵥ transitionStateSeries A s := by
  apply PowerSeries.ext
  intro n
  simp [transitionStateSeries, dotProduct, PowerSeries.coeff_C_mul]

set_option maxHeartbeats 800000 in
/-- The output series is a polynomial quotient with denominator det(I - x A). -/
theorem transitionOutputSeries_mul_det (A : Matrix ι ι ℚ) (c s : ι → ℚ) :
    ((transitionResolvent A).det : PowerSeries ℚ) *
      PowerSeries.mk (fun n => c ⬝ᵥ (A ^ n *ᵥ s)) =
      ((C ∘ c) ⬝ᵥ ((transitionResolvent A).adjugate *ᵥ (C ∘ s)) : Polynomial ℚ) := by
  let f : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
  let R := transitionResolvent A
  have hproduct : R.adjugate.map f * R.map f =
      f R.det • (1 : Matrix ι ι (PowerSeries ℚ)) := by
    rw [← Matrix.map_mul, Matrix.adjugate_mul]
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [h, smul_eq_mul]
  have h := congrArg (fun v => R.adjugate.map f *ᵥ v) (transitionResolvent_mul_stateSeries A s)
  change R.adjugate.map f *ᵥ (R.map f *ᵥ transitionStateSeries A s) =
    R.adjugate.map f *ᵥ (PowerSeries.C ∘ s) at h
  rw [Matrix.mulVec_mulVec, hproduct, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  rw [transitionOutputSeries_eq_dotProduct]
  change f R.det • ((PowerSeries.C ∘ c) ⬝ᵥ transitionStateSeries A s) = _
  rw [← dotProduct_smul]
  change (PowerSeries.C ∘ c) ⬝ᵥ (f R.det • transitionStateSeries A s) =
    f ((C ∘ c) ⬝ᵥ (R.adjugate *ᵥ (C ∘ s)))
  rw [h, RingHom.map_dotProduct]
  have hC (v : ι → ℚ) : f ∘ C ∘ v = PowerSeries.C ∘ v := by
    funext i
    exact Polynomial.coe_C (v i)
  rw [hC]
  apply congrArg ((PowerSeries.C ∘ c) ⬝ᵥ ·)
  funext i
  rw [Function.comp_apply, RingHom.map_mulVec, hC]

theorem one_sub_X_mul_constantOneSeries :
    (1 - PowerSeries.X) * PowerSeries.mk (fun _ => (1 : ℚ)) = 1 := by
  apply PowerSeries.ext
  intro n
  cases n <;> simp [sub_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]

theorem constantOneSeries_eq_inv :
    PowerSeries.mk (fun _ => (1 : ℚ)) = ((1 : PowerSeries ℚ) - PowerSeries.X)⁻¹ := by
  let D : PowerSeries ℚ := 1 - PowerSeries.X
  have hD : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [D])
  change PowerSeries.mk (fun _ => (1 : ℚ)) = D⁻¹
  calc
    _ = D⁻¹ * (D * PowerSeries.mk (fun _ => (1 : ℚ))) := by
      rw [← mul_assoc, mul_comm D⁻¹ D, hD, one_mul]
    _ = D⁻¹ := by rw [one_sub_X_mul_constantOneSeries, mul_one]

/-- A coprime denominator divides any other polynomial denominator of the series. -/
theorem reduced_denominator_dvd {S : PowerSeries ℚ} {P Q N D : Polynomial ℚ}
    (hcop : IsCoprime P Q) (hQ : (Q : PowerSeries ℚ) * S = P)
    (hD : (D : PowerSeries ℚ) * S = N) :
    Q ∣ D := by
  apply hcop.symm.dvd_of_dvd_mul_left
  refine ⟨N, (Polynomial.coe_injective ℚ) ?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hQ, ← hD]
  ring

/-- The denominator coefficients give a recurrence at any order at least its degree
and strictly greater than the numerator degree. -/
theorem isSolution_of_generatingSeries_mul_polynomial_of_degrees
    {u : ℕ → ℚ} {P Q : Polynomial ℚ} {d : ℕ}
    (hQ : Q.eval 0 = 1) (h : (Q : PowerSeries ℚ) * PowerSeries.mk u = P)
    (hPd : P.natDegree < d) (hQd : Q.natDegree ≤ d) :
    (⟨d, fun i => -(Q.coeff (d - i))⟩ : LinearRecurrence ℚ).IsSolution u := by
  have hQ0 : Q.coeff 0 = 1 := Q.coeff_zero_eq_eval_zero.trans hQ
  intro n
  have he := congrArg (PowerSeries.coeff (n + d)) h
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at he
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk] at he
  rw [show (n + d).succ = n + (d + 1) by omega, Finset.sum_range_add,
    Finset.sum_range_succ] at he
  have hz : (∑ i ∈ Finset.range n, u i * Q.coeff (n + d - i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [hz, zero_add, Nat.sub_self, hQ0, mul_one] at he
  change u (n + d) = ∑ i : Fin d, -(Q.coeff (d - i)) * u (n + i)
  rw [show u (n + d) = -(∑ i ∈ Finset.range d, u (n + i) * Q.coeff (n + d - (n + i))) by
    linarith only [he]]
  rw [Fin.sum_univ_eq_sum_range (fun i => -(Q.coeff (d - i)) * u (n + i))]
  simp only [neg_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show n + d - (n + i) = d - i by omega, mul_comm]

/-- A polynomial denominator with constant coefficient one yields a homogeneous
constant-coefficient recurrence. The order also accounts for the numerator degree. -/
theorem isSolution_of_generatingSeries_mul_polynomial {u : ℕ → ℚ} {P Q : Polynomial ℚ}
    (hQ : Q.eval 0 = 1) (h : (Q : PowerSeries ℚ) * PowerSeries.mk u = P) :
    ∃ E : LinearRecurrence ℚ, E.IsSolution u := by
  let d := max (P.natDegree + 1) Q.natDegree
  have hPd : P.natDegree < d := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hQd : Q.natDegree ≤ d := le_max_right _ _
  exact ⟨_, isSolution_of_generatingSeries_mul_polynomial_of_degrees hQ h hPd hQd⟩

end DaisyRips
