/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.MatrixGeneratingSeries
import DaisyRips.Topology.PolynomialModels
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.Block

open Matrix Polynomial

namespace DaisyRips

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An affine transition matrix with entries in the polynomial variable marking face size. -/
noncomputable def affineTransition (A B : Matrix ι ι ℚ) : Matrix ι ι (Polynomial ℚ) :=
  A.map C + (X : Polynomial ℚ) • B.map C

/-- The four Taylor coefficients at one evolve by this block lower bidiagonal matrix. -/
def sphereMomentTransition (M B : Matrix ι ι ℚ) : Matrix (Fin 4 × ι) (Fin 4 × ι) ℚ :=
  of fun (k, i) (l, j) =>
    if k = l then M i j else if l.val + 1 = k.val then B i j else 0

/-- Taylor coefficient vectors, ordered from degree zero through degree three. -/
noncomputable def sphereMomentState (v : ι → Polynomial ℚ) : Fin 4 × ι → ℚ :=
  fun (k, i) => (taylor 1 (v i)).coeff k

/-- For a constant initial vector only the degree-zero block is populated. -/
def sphereMomentInitial (s : ι → ℚ) : Fin 4 × ι → ℚ :=
  fun (k, i) => if k = 0 then s i else 0

/-- The linear functional extracting the sphere count minus one from the normalized moments. -/
def sphereMomentOutput (c : ι → ℚ) : Fin 4 × ι → ℚ :=
  fun (k, i) => (![(-1 : ℚ), 1, -1, 2] : Fin 4 → ℚ) k * c i

omit [DecidableEq ι] in
theorem sphereMomentState_mulVec (A B : Matrix ι ι ℚ) (v : ι → Polynomial ℚ) :
    sphereMomentState (affineTransition A B *ᵥ v) =
      sphereMomentTransition (A + B) B *ᵥ sphereMomentState v := by
  funext p
  rcases p with ⟨k, i⟩
  have ht :
      taylor 1 ((affineTransition A B *ᵥ v) i) =
        ∑ j, (C ((A + B) i j) + X * C (B i j)) * taylor 1 (v j) := by
    simp only [Matrix.mulVec, dotProduct, map_sum, taylor_mul, affineTransition,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      map_add, taylor_C, taylor_X, C_1]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (taylor 1 ((affineTransition A B *ᵥ v) i)).coeff (k : ℕ) = _
  rw [ht]
  simp only [finsetSum_coeff, add_mul, mul_assoc, coeff_add, coeff_C_mul, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
  fin_cases k <;>
    simp [sphereMomentTransition, sphereMomentState, coeff_X_mul,
      coeff_C_mul, Finset.sum_add_distrib] <;> exact add_comm _ _

theorem sphereMomentState_pow (A B : Matrix ι ι ℚ) (s : ι → ℚ) (n : ℕ) :
    sphereMomentState ((affineTransition A B) ^ n *ᵥ (C ∘ s)) =
      (sphereMomentTransition (A + B) B) ^ n *ᵥ sphereMomentInitial s := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    funext p
    rcases p with ⟨k, i⟩
    fin_cases k <;> simp [sphereMomentState, sphereMomentInitial, taylor_C, coeff_C]
  | succ n ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      sphereMomentState_mulVec, ih]

private theorem eval_iterate_derivative_eq_factorial_mul (p : Polynomial ℚ) (k : ℕ) :
    ((derivative^[k]) p).eval 1 = (k.factorial : ℚ) * (taylor 1 p).coeff k := by
  rw [taylor_coeff, ← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul]

theorem faceSpherePolynomialValue_eq_taylor (p : Polynomial ℚ) :
    faceSpherePolynomialValue p =
      1 - (taylor 1 p).coeff 0 + (taylor 1 p).coeff 1 -
        (taylor 1 p).coeff 2 + 2 * (taylor 1 p).coeff 3 := by
  have h2 := eval_iterate_derivative_eq_factorial_mul p 2
  have h3 := eval_iterate_derivative_eq_factorial_mul p 3
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.factorial] at h2 h3
  rw [faceSpherePolynomialValue, h2, h3, taylor_coeff_zero, taylor_coeff_one]
  ring

omit [DecidableEq ι] in
theorem faceSpherePolynomialValue_dotProduct (c : ι → ℚ) (v : ι → Polynomial ℚ) :
    faceSpherePolynomialValue ((C ∘ c) ⬝ᵥ v) =
      1 + sphereMomentOutput c ⬝ᵥ sphereMomentState v := by
  have ht (k : Fin 4) :
      (taylor 1 ((C ∘ c) ⬝ᵥ v)).coeff (k : ℕ) =
        ∑ i, c i * (taylor 1 (v i)).coeff (k : ℕ) := by
    simp [dotProduct, taylor_mul, taylor_C, coeff_C_mul]
  rw [faceSpherePolynomialValue_eq_taylor]
  simp only [dotProduct, Function.comp_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
  rw [show (taylor 1 (∑ i, C (c i) * v i)).coeff 0 = _ from ht 0,
    show (taylor 1 (∑ i, C (c i) * v i)).coeff 1 = _ from ht 1,
    show (taylor 1 (∑ i, C (c i) * v i)).coeff 2 = _ from ht 2,
    show (taylor 1 (∑ i, C (c i) * v i)).coeff 3 = _ from ht 3]
  let w : Fin 4 → ℚ := ![-1, 1, -1, 2]
  change _ = 1 +
    ((∑ i, w 0 * c i * (taylor 1 (v i)).coeff 0) +
      (∑ i, w 1 * c i * (taylor 1 (v i)).coeff 1) +
      (∑ i, w 2 * c i * (taylor 1 (v i)).coeff 2) +
      (∑ i, w 3 * c i * (taylor 1 (v i)).coeff 3))
  rw [show w 0 = -1 from rfl, show w 1 = 1 from rfl, show w 2 = -1 from rfl,
    show w 3 = 2 from rfl]
  simp only [show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl,
    show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    one_mul, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem finiteState_faceSpherePolynomialValue (A B : Matrix ι ι ℚ) (c s : ι → ℚ) (n : ℕ) :
    faceSpherePolynomialValue ((C ∘ c) ⬝ᵥ ((affineTransition A B) ^ n *ᵥ (C ∘ s))) =
      1 + sphereMomentOutput c ⬝ᵥ
        ((sphereMomentTransition (A + B) B) ^ n *ᵥ sphereMomentInitial s) := by
  rw [faceSpherePolynomialValue_dotProduct, sphereMomentState_pow]

theorem sphereMomentTransition_resolvent_det (M B : Matrix ι ι ℚ) :
    (transitionResolvent (sphereMomentTransition M B)).det =
      (transitionResolvent M).det ^ 4 := by
  let R := transitionResolvent (sphereMomentTransition M B)
  let block (p : Fin 4 × ι) : (Fin 4)ᵒᵈ := OrderDual.toDual p.1
  have hblock : R.BlockTriangular block := by
    rintro ⟨k, i⟩ ⟨l, j⟩ (h : k < l)
    have hne : k ≠ l := ne_of_lt h
    have hstep : l.val + 1 ≠ k.val := by omega
    simp [R, transitionResolvent, sphereMomentTransition, hne, hstep]
  rw [hblock.det_fintype]
  have hdiag (k : (Fin 4)ᵒᵈ) : (R.toSquareBlock block k).det = (transitionResolvent M).det := by
    let e : ι ≃ {p : Fin 4 × ι // block p = k} :=
      { toFun := fun i => ⟨(OrderDual.ofDual k, i), rfl⟩
        invFun := fun p => p.val.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨j, i⟩, h⟩ => Subtype.ext (Prod.ext (by exact h.symm) rfl) }
    rw [← Matrix.det_reindex_self e.symm]
    congr 1
    apply Matrix.ext
    intro i j
    change R (OrderDual.ofDual k, i) (OrderDual.ofDual k, j) = _
    simp [R, transitionResolvent, sphereMomentTransition, Matrix.one_apply]
  simp [hdiag]

/-- The matrix form of the graph transfer principle, with the actual Rips multiplicity. -/
theorem finiteState_graphSphereCount {V : ℕ → Type*}
    [∀ n, LinearOrder (V n)] [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : Matrix ι ι ℚ) (c s : ι → ℚ)
    (h : ∀ n, faceEnumerator (graphIndependenceFamily (G n)) =
      (C ∘ c) ⬝ᵥ ((affineTransition A B) ^ n *ᵥ (C ∘ s))) (n : ℕ) :
    (explicitGlobalSphereCount (graphIndependenceFamily (G n)) : ℚ) =
      1 + sphereMomentOutput c ⬝ᵥ
        ((sphereMomentTransition (A + B) B) ^ n *ᵥ sphereMomentInitial s) := by
  rw [explicitGlobalSphereCount_graphIndependence_eq_polynomial, h,
    finiteState_faceSpherePolynomialValue]

/-- The factor 1 - x comes from the constant 1 in the sphere-count functional. -/
noncomputable def sphereTransferDenominator (M : Matrix ι ι ℚ) : Polynomial ℚ :=
  (1 - X) * (transitionResolvent M).det ^ 4

theorem sphereTransferDenominator_eval_zero (M : Matrix ι ι ℚ) :
    (sphereTransferDenominator M).eval 0 = 1 := by
  simp [sphereTransferDenominator, transitionResolvent_det_eval_zero]

private theorem graphSphereSeries_eq_one_add_output {V : ℕ → Type*}
    [∀ n, LinearOrder (V n)] [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : Matrix ι ι ℚ) (c s : ι → ℚ)
    (h : ∀ n, faceEnumerator (graphIndependenceFamily (G n)) =
      (C ∘ c) ⬝ᵥ ((affineTransition A B) ^ n *ᵥ (C ∘ s))) :
    PowerSeries.mk (fun n => (explicitGlobalSphereCount (graphIndependenceFamily (G n)) : ℚ)) =
      PowerSeries.mk (fun _ => (1 : ℚ)) +
        PowerSeries.mk (fun n => sphereMomentOutput c ⬝ᵥ
          ((sphereMomentTransition (A + B) B) ^ n *ᵥ sphereMomentInitial s)) := by
  apply PowerSeries.ext
  intro n
  simpa only [map_add, PowerSeries.coeff_mk] using finiteState_graphSphereCount G A B c s h n

/-- The inverse-matrix expression for the generating series of the actual sphere counts. -/
theorem finiteState_graphSphereGeneratingSeries {V : ℕ → Type*}
    [∀ n, LinearOrder (V n)] [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : Matrix ι ι ℚ) (c s : ι → ℚ)
    (h : ∀ n, faceEnumerator (graphIndependenceFamily (G n)) =
      (C ∘ c) ⬝ᵥ ((affineTransition A B) ^ n *ᵥ (C ∘ s))) :
    PowerSeries.mk (fun n => (explicitGlobalSphereCount (graphIndependenceFamily (G n)) : ℚ)) =
      (1 - PowerSeries.X)⁻¹ + (PowerSeries.C ∘ sphereMomentOutput c) ⬝ᵥ
        (((transitionResolvent (sphereMomentTransition (A + B) B)).map
          Polynomial.coeToPowerSeries.ringHom)⁻¹ *ᵥ (PowerSeries.C ∘ sphereMomentInitial s)) := by
  rw [graphSphereSeries_eq_one_add_output G A B c s h, transitionOutputSeries_eq_dotProduct,
    transitionStateSeries_eq_inverse, constantOneSeries_eq_inv]

/-- Multiplication by the explicit degree-four determinant bound gives a polynomial. -/
theorem finiteState_graphSphereGeneratingSeries_mul_denominator {V : ℕ → Type*}
    [∀ n, LinearOrder (V n)] [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : Matrix ι ι ℚ) (c s : ι → ℚ)
    (h : ∀ n, faceEnumerator (graphIndependenceFamily (G n)) =
      (C ∘ c) ⬝ᵥ ((affineTransition A B) ^ n *ᵥ (C ∘ s))) :
    ∃ P : Polynomial ℚ, (sphereTransferDenominator (A + B) : PowerSeries ℚ) *
      PowerSeries.mk (fun n => (explicitGlobalSphereCount (graphIndependenceFamily (G n)) : ℚ)) =
        (P : PowerSeries ℚ) := by
  let T := sphereMomentTransition (A + B) B
  let D := (transitionResolvent T).det
  let N := (C ∘ sphereMomentOutput c) ⬝ᵥ
    ((transitionResolvent T).adjugate *ᵥ (C ∘ sphereMomentInitial s))
  refine ⟨D + (1 - X) * N, ?_⟩
  rw [graphSphereSeries_eq_one_add_output G A B c s h]
  have hD : sphereTransferDenominator (A + B) = (1 - X) * D := by
    rw [sphereTransferDenominator, ← sphereMomentTransition_resolvent_det (A + B) B]
  rw [hD]
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, mul_add]
  let S := PowerSeries.mk (fun n => sphereMomentOutput c ⬝ᵥ (T ^ n *ᵥ sphereMomentInitial s))
  change ((1 - PowerSeries.X) * (D : PowerSeries ℚ)) * PowerSeries.mk (fun _ => 1) +
    ((1 - PowerSeries.X) * (D : PowerSeries ℚ)) * S =
      (D : PowerSeries ℚ) + (1 - PowerSeries.X) * (N : PowerSeries ℚ)
  calc
    _ = (D : PowerSeries ℚ) * ((1 - PowerSeries.X) * PowerSeries.mk (fun _ => 1)) +
        (1 - PowerSeries.X) * ((D : PowerSeries ℚ) * S) := by ring
    _ = _ := by
      rw [one_sub_X_mul_constantOneSeries, mul_one]
      rw [transitionOutputSeries_mul_det T (sphereMomentOutput c) (sphereMomentInitial s)]

/-- Any coprime numerator and denominator for the same series have denominator dividing the bound. -/
theorem finiteState_graphSphereGeneratingSeries_reduced_denominator_dvd {V : ℕ → Type*}
    [∀ n, LinearOrder (V n)] [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : Matrix ι ι ℚ) (c s : ι → ℚ)
    (h : ∀ n, faceEnumerator (graphIndependenceFamily (G n)) =
      (C ∘ c) ⬝ᵥ ((affineTransition A B) ^ n *ᵥ (C ∘ s)))
    {P Q : Polynomial ℚ} (hcop : IsCoprime P Q)
    (hquot : (Q : PowerSeries ℚ) *
      PowerSeries.mk (fun n => (explicitGlobalSphereCount (graphIndependenceFamily (G n)) : ℚ)) =
        (P : PowerSeries ℚ)) :
    Q ∣ sphereTransferDenominator (A + B) := by
  obtain ⟨N, hN⟩ := finiteState_graphSphereGeneratingSeries_mul_denominator G A B c s h
  exact reduced_denominator_dvd hcop hquot hN

/-- The sphere counts satisfy a homogeneous constant-coefficient recurrence. -/
theorem finiteState_graphSphereCount_isSolution {V : ℕ → Type*}
    [∀ n, LinearOrder (V n)] [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : Matrix ι ι ℚ) (c s : ι → ℚ)
    (h : ∀ n, faceEnumerator (graphIndependenceFamily (G n)) =
      (C ∘ c) ⬝ᵥ ((affineTransition A B) ^ n *ᵥ (C ∘ s))) :
    ∃ E : LinearRecurrence ℚ,
      E.IsSolution (fun n => (explicitGlobalSphereCount (graphIndependenceFamily (G n)) : ℚ)) := by
  obtain ⟨P, hP⟩ := finiteState_graphSphereGeneratingSeries_mul_denominator G A B c s h
  exact isSolution_of_generatingSeries_mul_polynomial
    (sphereTransferDenominator_eval_zero (A + B)) hP

end DaisyRips
