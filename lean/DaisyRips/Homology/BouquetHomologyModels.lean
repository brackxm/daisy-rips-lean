/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.BouquetIntegralHomology
import DaisyRips.Topology.CountedChordalModels

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

namespace DaisyRips

/-- Actual integral singular H3 of the finite-downset Rips realization is
free on exactly its independently proved explicit global sphere count. -/
noncomputable def scaleTwoRipsIntegralH3Iso
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) :
    integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex D)) ≅
      ModuleCat.of ℤ (Fin (explicitGlobalSphereCount D) → ℤ) :=
  (scaleTwoRips_integralSingularHomologyIso hD hne 3).trans
    (sphereBouquetThreeIntegralH3Iso (explicitGlobalSphereCount D))

theorem scaleTwoRipsIntegralH3_rank
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) :
    Module.rank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex D))) = explicitGlobalSphereCount D :=
  (scaleTwoRipsIntegralH3Iso hD hne).toLinearEquiv.rank_eq.trans (by simp)

theorem scaleTwoRipsIntegralH3_finrank
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex D))) = explicitGlobalSphereCount D :=
  (scaleTwoRipsIntegralH3Iso hD hne).toLinearEquiv.finrank_eq.trans (by simp)

open scoped Classical in
/-- The actual integral Betti rank in terms of the single-coordinate deletions
that leave a face. -/
theorem scaleTwoRipsIntegralH3_finrank_faceDeletion
    {α : Type} [DecidableEq α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex D))) =
        (∑ S ∈ D.toFinset, S.card.choose 3) +
          ∑ T : Finset α, ((faceDeletionIndices D T).card - 1).choose 3 := by
  let : LinearOrder α := (Fintype.equivFin α).linearOrder
  exact (scaleTwoRipsIntegralH3_finrank hD hne).trans (explicitGlobalSphereCount_eq_faceDeletion D)

/-- The actual earlier-link realization has free integral H2 on exactly
its independently derived explicit local multiplicity. -/
noncomputable def earlierLinkIntegralH2Iso
    {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D)
    (hne : S.Nonempty) :
    integralSingularHomology 2 (geometricRealization (earlierLinkComplex D S)) ≅
      ModuleCat.of ℤ (Fin (explicitLocalSphereCount D S) → ℤ) :=
  (integralSingularHomologyIso 2 (earlierLink_countedSphereModel hD hS hne).some).trans
    (sphereBouquetTwoIntegralH2Iso (explicitLocalSphereCount D S))

theorem earlierLinkIntegralH2_rank
    {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D)
    (hne : S.Nonempty) :
    Module.rank ℤ (integralSingularHomology 2
      (geometricRealization (earlierLinkComplex D S))) = explicitLocalSphereCount D S :=
  (earlierLinkIntegralH2Iso hD hS hne).toLinearEquiv.rank_eq.trans (by simp)

theorem earlierLinkIntegralH2_finrank
    {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D)
    (hne : S.Nonempty) :
    Module.finrank ℤ (integralSingularHomology 2
      (geometricRealization (earlierLinkComplex D S))) = explicitLocalSphereCount D S :=
  (earlierLinkIntegralH2Iso hD hS hne).toLinearEquiv.finrank_eq.trans (by simp)

/-- Any actual three-sphere-bouquet model of the same space has the same
multiplicity, by actual singular H3 invariance and its computed free rank. -/
theorem sphereBouquetThree_model_count_unique {X : Type} [TopologicalSpace X]
    {b c : ℕ} (e : X ≃ₕ SphereBouquetThree b) (f : X ≃ₕ SphereBouquetThree c) : b=c :=
  sphereBouquetThree_count_eq_of_homotopyEquiv (e.symm.trans f)

theorem sphereBouquetTwo_model_count_unique {X : Type} [TopologicalSpace X]
    {b c : ℕ} (e : X ≃ₕ SphereBouquetTwo b) (f : X ≃ₕ SphereBouquetTwo c) : b=c :=
  sphereBouquetTwo_count_eq_of_homotopyEquiv (e.symm.trans f)

/-- An arbitrary genuine bouquet model of the Rips realization therefore
has exactly the independently computed global multiplicity. -/
theorem scaleTwoRipsSphereModel_count_unique
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) {b : ℕ}
    (e : geometricRealization (scaleTwoRipsComplex D) ≃ₕ SphereBouquetThree b) :
    b = explicitGlobalSphereCount D :=
  sphereBouquetThree_model_count_unique e (scaleTwoRips_countedSphereModel hD hne).some

theorem earlierLinkSphereModel_count_unique
    {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D)
    (hne : S.Nonempty) {b : ℕ}
    (e : geometricRealization (earlierLinkComplex D S) ≃ₕ SphereBouquetTwo b) :
    b = explicitLocalSphereCount D S :=
  sphereBouquetTwo_model_count_unique e (earlierLink_countedSphereModel hD hS hne).some

/-- The independently proved derivative/obstruction formula is now an
identity for the actual integral singular Betti rank, not just a model count. -/
theorem scaleTwoRipsIntegralH3_finrank_polynomial_obstructions
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex D))) : ℚ) =
        faceSpherePolynomialValue (faceEnumerator D) +
          ((∑ a ∈ Finset.Icc 3 (Fintype.card α),
            (a-1).choose 2 * illegalInsertionObstructionCount D a : ℕ) : ℚ) := by
  rw [scaleTwoRipsIntegralH3_finrank hD hne]
  exact explicitGlobalSphereCount_eq_polynomial_add_obstructions hD hne

theorem scaleTwoRipsIntegralH3_finrank_polynomial_degree_three
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hmin : MinimalNonfaceSizeBound D 3) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex D))) : ℚ) =
        faceSpherePolynomialValue (faceEnumerator D) := by
  rw [scaleTwoRipsIntegralH3_finrank hD hne]
  exact explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_three hD hne hmin

theorem scaleTwoRipsIntegralH3_finrank_polynomial_degree_four
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hmin : MinimalNonfaceSizeBound D 4) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex D))) : ℚ) =
        faceSpherePolynomialValue (faceEnumerator D) +
          (illegalInsertionObstructionCount D 3 : ℚ) := by
  rw [scaleTwoRipsIntegralH3_finrank hD hne]
  exact explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_four hD hne hmin

/-- Actual graph-independence Rips realizations satisfy the face-polynomial
Betti formula, with nonempty/downclosed input discharged by the graph itself. -/
theorem graphIndependenceRipsIntegralH3_finrank_polynomial
    {α : Type} [LinearOrder α] [Fintype α] (G : SimpleGraph α) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily G)))) : ℚ) =
        faceSpherePolynomialValue (faceEnumerator (graphIndependenceFamily G)) := by
  have hne : (graphIndependenceFamily G).Nonempty := ⟨∅,by
    intro x hx
    simp at hx⟩
  rw [scaleTwoRipsIntegralH3_finrank (graphIndependenceFamily_downClosed G) hne]
  exact explicitGlobalSphereCount_graphIndependence_eq_polynomial G

end DaisyRips
