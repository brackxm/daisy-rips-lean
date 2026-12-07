/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.SphereCountPolynomial
import DaisyRips.Topology.CountedFiltration

open ContinuousMap

namespace DaisyRips

/-- The derivative face expression plus the actual obstruction histogram
recovers the full natural multiplicity for every nonempty downset. -/
theorem explicitGlobalSphereCount_eq_polynomial_add_obstructions
    {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) :
    (explicitGlobalSphereCount D : ℚ)=faceSpherePolynomialValue (faceEnumerator D)+
      ((∑ a∈Finset.Icc 3 (Fintype.card α),
        (a-1).choose 2*illegalInsertionObstructionCount D a : ℕ) : ℚ) := by
  rw [explicitGlobalSphereCount_eq_faceSize_add_obstructions hD,Nat.cast_add,
    faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed hD hne]

/-- Under the degree-three bound on minimal nonfaces, the differential
face-size formula gives the full sphere count. -/
theorem explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_three
    {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hmin : MinimalNonfaceSizeBound D 3) :
    (explicitGlobalSphereCount D : ℚ)=faceSpherePolynomialValue (faceEnumerator D) := by
  rw [explicitGlobalSphereCount_eq_faceSize_of_minimal_nonfaces_degree_three hD hmin]
  exact faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed hD hne

/-- For degree four, only illegal insertions with exactly three eligible
replacements remain in the differential presentation. -/
theorem explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_four
    {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hmin : MinimalNonfaceSizeBound D 4) :
    (explicitGlobalSphereCount D : ℚ)=faceSpherePolynomialValue (faceEnumerator D)+
      (illegalInsertionObstructionCount D 3 : ℚ) := by
  rw [explicitGlobalSphereCount_eq_degree_four_of_minimal_nonfaces hD hmin,Nat.cast_add,
    faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed hD hne]

/-- For an actual graph-independence family the differential formula has
no correction, with the empty face supplied by the graph itself. -/
theorem explicitGlobalSphereCount_graphIndependence_eq_polynomial
    {α : Type*} [LinearOrder α] [Fintype α] (G : SimpleGraph α) :
    (explicitGlobalSphereCount (graphIndependenceFamily G) : ℚ)=
      faceSpherePolynomialValue (faceEnumerator (graphIndependenceFamily G)) := by
  rw [explicitGlobalSphereCount_graphIndependenceFamily]
  apply faceSizeSphereCount_eq_faceSpherePolynomialValue
  intro x hx
  exact False.elim (by simp at hx)

/-- The rational derivative expression and obstruction correction specify a
natural count which is the multiplicity of an ACTUAL Rips bouquet model.
No new rounding convention or abstract count hypothesis is introduced. -/
theorem scaleTwoRips_polynomialObstructionSphereModel
    {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) :
    ∃ b : ℕ,(b : ℚ)=faceSpherePolynomialValue (faceEnumerator D)+
      ((∑ a∈Finset.Icc 3 (Fintype.card α),
        (a-1).choose 2*illegalInsertionObstructionCount D a : ℕ) : ℚ) ∧
      Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ SphereBouquetThree b) :=
  ⟨explicitGlobalSphereCount D,
    explicitGlobalSphereCount_eq_polynomial_add_obstructions hD hne,
    scaleTwoRips_countedSphereModel hD hne⟩

/-- The degree-three derivative formula is connected to the actual counted
Rips realization, including the zero-sphere-copy/one-point convention. -/
theorem scaleTwoRips_degreeThreePolynomialSphereModel
    {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hmin : MinimalNonfaceSizeBound D 3) :
    ∃ b : ℕ,(b : ℚ)=faceSpherePolynomialValue (faceEnumerator D) ∧
      Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ SphereBouquetThree b) :=
  ⟨faceSizeSphereCount D,faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed hD hne,
    scaleTwoRips_minimalNonfaces_degreeThreeSphereModel hD hne hmin⟩

/-- The degree-four corrected differential count specifies the actual
multiplicity, rather than only a numerical identity. -/
theorem scaleTwoRips_degreeFourPolynomialSphereModel
    {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hmin : MinimalNonfaceSizeBound D 4) :
    ∃ b : ℕ,(b : ℚ)=faceSpherePolynomialValue (faceEnumerator D)+
      (illegalInsertionObstructionCount D 3 : ℚ) ∧
      Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ SphereBouquetThree b) := by
  refine ⟨faceSizeSphereCount D+illegalInsertionObstructionCount D 3,?_,
    scaleTwoRips_minimalNonfaces_degreeFourSphereModel hD hne hmin⟩
  rw [Nat.cast_add,faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed hD hne]

/-- For the actual independence family of any finite graph, the ordinary
face enumerator determines the genuine sphere multiplicity by its first
three derivatives at one. -/
theorem scaleTwoRips_graphIndependencePolynomialSphereModel
    {α : Type*} [LinearOrder α] [Fintype α] (G : SimpleGraph α) :
    ∃ b : ℕ,(b : ℚ)=faceSpherePolynomialValue (faceEnumerator (graphIndependenceFamily G)) ∧
      Nonempty (geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily G)) ≃ₕ
        SphereBouquetThree b) := by
  refine ⟨faceSizeSphereCount (graphIndependenceFamily G),?_,
    scaleTwoRips_graphIndependenceSphereModel G⟩
  apply faceSizeSphereCount_eq_faceSpherePolynomialValue
  intro x hx
  exact False.elim (by simp at hx)

end DaisyRips
