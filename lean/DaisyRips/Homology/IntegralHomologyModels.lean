/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SingularHomologyBridge
import DaisyRips.Topology.PolynomialModels
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Subsingleton

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open scoped Classical

namespace DaisyRips

/-- The actual library singular homology object with integral coefficients.
This is not a replacement chain complex or a definition from a sphere count.
Spaces here lie in `Type`; the generic bridge is universe-polymorphic. -/
noncomputable abbrev integralSingularHomology (n : ℕ) (X : Type)
    [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- Genuine integral singular homology is preserved by an actual continuous
homotopy equivalence. -/
noncomputable def integralSingularHomologyIso
    (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
    integralSingularHomology n X ≅ integralSingularHomology n Y :=
  singularHomologyIsoOfHomotopyEquiv (ModuleCat.of ℤ ℤ) n e

/-- This is the module rank of actual integral singular homology, not an
assumed identification with the multiplicity in a bouquet model. -/
theorem integralSingularHomology_rank_eq_of_homotopyEquiv
    (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
    Module.rank ℤ (integralSingularHomology n X) =
      Module.rank ℤ (integralSingularHomology n Y) :=
  (integralSingularHomologyIso n e).toLinearEquiv.rank_eq

/-- H0 of a path-connected space is genuinely the coefficient module ℤ. -/
noncomputable def integralSingularHomologyZeroIsoInt
    (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    integralSingularHomology 0 X ≅ ModuleCat.of ℤ ℤ :=
  singularHomologyZeroIsoOfPathConnected (ModuleCat.of ℤ ℤ) X

theorem integralSingularHomologyZero_rank
    (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Module.rank ℤ (integralSingularHomology 0 X) = 1 := by
  exact (integralSingularHomologyZeroIsoInt X).toLinearEquiv.rank_eq.trans
    (CommSemiring.rank_self ℤ)

theorem integralSingularHomologyZero_finrank
    (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Module.finrank ℤ (integralSingularHomology 0 X) = 1 := by
  exact (integralSingularHomologyZeroIsoInt X).toLinearEquiv.finrank_eq.trans
    (CommSemiring.finrank_self ℤ)

theorem isZero_integralSingularHomology_of_contractible
    (n : ℕ) (X : Type) [TopologicalSpace X] [ContractibleSpace X] (hn : n ≠ 0) :
    IsZero (integralSingularHomology n X) :=
  isZero_singularHomology_of_contractible (ModuleCat.of ℤ ℤ) n X hn

theorem integralSingularHomology_rank_of_contractible
    (n : ℕ) (X : Type) [TopologicalSpace X] [ContractibleSpace X] (hn : n ≠ 0) :
    Module.rank ℤ (integralSingularHomology n X) = 0 := by
  let : Subsingleton (integralSingularHomology n X) :=
    ModuleCat.subsingleton_of_isZero (isZero_integralSingularHomology_of_contractible n X hn)
  exact rank_subsingleton' ℤ _

/-- The genuine counted model yields an actual singular homology isomorphism
in every degree. No positive-degree sphere computation is asserted here. -/
noncomputable def scaleTwoRips_integralSingularHomologyIso
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (n : ℕ) :
    integralSingularHomology n (geometricRealization (scaleTwoRipsComplex D)) ≅
      integralSingularHomology n (SphereBouquetThree (explicitGlobalSphereCount D)) :=
  integralSingularHomologyIso n (scaleTwoRips_countedSphereModel hD hne).some

theorem scaleTwoRips_integralSingularHomology_rank_eq
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (n : ℕ) :
    Module.rank ℤ (integralSingularHomology n (geometricRealization (scaleTwoRipsComplex D))) =
      Module.rank ℤ (integralSingularHomology n
        (SphereBouquetThree (explicitGlobalSphereCount D))) :=
  (scaleTwoRips_integralSingularHomologyIso hD hne n).toLinearEquiv.rank_eq

/-- This H0 computation discharges all topology premises using the actual
nonempty finite-downset model and path connectedness of ordinary bouquets. -/
noncomputable def scaleTwoRips_integralSingularHomologyZeroIsoInt
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) :
    integralSingularHomology 0 (geometricRealization (scaleTwoRipsComplex D)) ≅
      ModuleCat.of ℤ ℤ :=
  (scaleTwoRips_integralSingularHomologyIso hD hne 0) ≪≫
    integralSingularHomologyZeroIsoInt (SphereBouquetThree (explicitGlobalSphereCount D))

theorem scaleTwoRips_integralSingularHomologyZero_rank
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) :
    Module.rank ℤ (integralSingularHomology 0 (geometricRealization (scaleTwoRipsComplex D))) = 1 :=
  (scaleTwoRips_integralSingularHomologyZeroIsoInt hD hne).toLinearEquiv.rank_eq.trans
    (CommSemiring.rank_self ℤ)

theorem scaleTwoRips_integralSingularHomologyZero_finrank
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) :
    Module.finrank ℤ (integralSingularHomology 0
      (geometricRealization (scaleTwoRipsComplex D))) = 1 :=
  (scaleTwoRips_integralSingularHomologyZeroIsoInt hD hne).toLinearEquiv.finrank_eq.trans
    (CommSemiring.finrank_self ℤ)

/-- The zero-count case proves contractibility of the actual Rips space,
rather than assuming a vanishing homology theorem. -/
theorem scaleTwoRips_contractible_of_count_zero
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hzero : explicitGlobalSphereCount D = 0) :
    ContractibleSpace (geometricRealization (scaleTwoRipsComplex D)) := by
  have e := (scaleTwoRips_countedSphereModel hD hne).some
  rw [hzero] at e
  exact e.contractibleSpace

theorem scaleTwoRips_positive_integralSingularHomology_isZero_of_count_zero
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hzero : explicitGlobalSphereCount D = 0)
    (n : ℕ) (hn : n ≠ 0) :
    IsZero (integralSingularHomology n (geometricRealization (scaleTwoRipsComplex D))) := by
  let : ContractibleSpace (geometricRealization (scaleTwoRipsComplex D)) :=
    scaleTwoRips_contractible_of_count_zero hD hne hzero
  exact isZero_integralSingularHomology_of_contractible n _ hn

theorem scaleTwoRips_positive_integralSingularHomology_rank_zero_of_count_zero
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hzero : explicitGlobalSphereCount D = 0)
    (n : ℕ) (hn : n ≠ 0) :
    Module.rank ℤ (integralSingularHomology n
      (geometricRealization (scaleTwoRipsComplex D))) = 0 := by
  let : ContractibleSpace (geometricRealization (scaleTwoRipsComplex D)) :=
    scaleTwoRips_contractible_of_count_zero hD hne hzero
  exact integralSingularHomology_rank_of_contractible n _ hn

/-- The actual earlier-link model also transports genuine integral singular
homology, with its independently proved local sphere count. -/
noncomputable def earlierLink_integralSingularHomologyIso
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)} {S : Finset α}
    (hD : DownClosed D) (hS : S ∈ D) (hSn : S.Nonempty) (n : ℕ) :
    integralSingularHomology n (geometricRealization (earlierLinkComplex D S)) ≅
      integralSingularHomology n (SphereBouquetTwo (explicitLocalSphereCount D S)) :=
  integralSingularHomologyIso n (earlierLink_countedSphereModel hD hS hSn).some

noncomputable def earlierLink_integralSingularHomologyZeroIsoInt
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)} {S : Finset α}
    (hD : DownClosed D) (hS : S ∈ D) (hSn : S.Nonempty) :
    integralSingularHomology 0 (geometricRealization (earlierLinkComplex D S)) ≅
      ModuleCat.of ℤ ℤ :=
  (earlierLink_integralSingularHomologyIso hD hS hSn 0) ≪≫
    integralSingularHomologyZeroIsoInt (SphereBouquetTwo (explicitLocalSphereCount D S))

/-- The polynomial formula can certify actual contractibility in the literal
degree-three minimal-nonface case, and hence vanishing of positive homology. -/
theorem scaleTwoRips_contractible_of_degreeThree_polynomial_zero
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hmin : MinimalNonfaceSizeBound D 3)
    (hphi : faceSpherePolynomialValue (faceEnumerator D) = 0) :
    ContractibleSpace (geometricRealization (scaleTwoRipsComplex D)) := by
  apply scaleTwoRips_contractible_of_count_zero hD hne
  have h := explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_three
    hD hne hmin
  rw [hphi] at h
  exact_mod_cast h

theorem scaleTwoRips_positive_integralSingularHomology_isZero_of_degreeThree_polynomial_zero
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hmin : MinimalNonfaceSizeBound D 3)
    (hphi : faceSpherePolynomialValue (faceEnumerator D) = 0) (n : ℕ) (hn : n ≠ 0) :
    IsZero (integralSingularHomology n (geometricRealization (scaleTwoRipsComplex D))) := by
  let : ContractibleSpace (geometricRealization (scaleTwoRipsComplex D)) :=
    scaleTwoRips_contractible_of_degreeThree_polynomial_zero hD hne hmin hphi
  exact isZero_integralSingularHomology_of_contractible n _ hn

end DaisyRips
