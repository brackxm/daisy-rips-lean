/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.RealizationBouquetComparison
import DaisyRips.Homology.BouquetIntegralHomology

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial

namespace DaisyRips

noncomputable section

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

/-- A contractible intersection has an injective degree-zero map into the
homology of the two cover pieces. The first projection followed by augmentation
is the augmentation of the intersection. -/
theorem integralOpenCoverFirst_zero_mono (X : TopCat.{0}) (U V : Set X)
    [ContractibleSpace ↥(U ∩ V : Set X)] :
    Mono (integralMayerVietorisFirst X U V 0) := by
  let I := TopCat.of ↥(U ∩ V : Set X)
  let a := (TopCat.of U).singularHomology₀ε ℤₘ
  have he : integralMayerVietorisFirst X U V 0 ≫ biprod.fst ≫ a = I.singularHomology₀ε ℤₘ := by
    rw [← Category.assoc, integralMayerVietorisFirst, biprod.lift_fst]
    exact integralH0Augmentation_naturality (integralCoverIntersectionLeft X U V)
  let : PathConnectedSpace I := inferInstanceAs (PathConnectedSpace ↥(U ∩ V : Set X))
  exact mono_of_mono_fac he

/-- An open cover with contractible intersection has additive integral H₁. -/
def integralOpenCoverHomologyOneIso (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ)
    [ContractibleSpace ↥(U ∩ V : Set X)] :
    integralCoverHomology X 1 ≅
      integralCoverHomology (TopCat.of U) 1 ⊞ integralCoverHomology (TopCat.of V) 1 := by
  let : Mono (integralMayerVietorisFirst X U V 0) := integralOpenCoverFirst_zero_mono X U V
  have hδ : integralMayerVietorisConnecting X U V hU hV hc 1 0 rfl = 0 :=
    (cancel_mono (integralMayerVietorisFirst X U V 0)).mp
      ((integralMayerVietorisConnecting_comp_first X U V hU hV hc 1 0 rfl).trans zero_comp.symm)
  let : Mono (integralMayerVietorisSecond X U V 1) :=
    integralOpenCoverSecond_mono X U V hU hV hc 1 (by decide)
  let : Epi (integralMayerVietorisSecond X U V 1) :=
    (integralMayerVietoris_exactAtSpace X U V hU hV hc 1 0 rfl).epi_f hδ
  let : IsIso (integralMayerVietorisSecond X U V 1) := isIso_of_mono_of_epi _
  exact (asIso (integralMayerVietorisSecond X U V 1)).symm

/-- The actual wedge is additive in integral homology in every positive degree. -/
def pointedWedgeIntegralPositiveHomologyAdditivityIso
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (p : X) (q : Y) (CX : PointedOpenContraction p) (CY : PointedOpenContraction q)
    (k : ℕ) (hk : k ≠ 0) :
    integralSingularHomology k (PointedWedge p q) ≅
      (integralSingularHomology k X ⊞ integralSingularHomology k Y) := by
  by_cases hk₂ : 2 ≤ k
  · exact pointedWedgeIntegralHomologyAdditivityIso p q CX CY k hk₂
  have hk₁ : k = 1 := by omega
  subst k
  let U := wedgeOpenLeft p q CY
  let V := wedgeOpenRight p q CX
  let : ContractibleSpace ↥(U ∩ V : Set (PointedWedge p q)) :=
    (wedgePointedOpenContraction p q CX CY).contractibleSpace
  exact integralOpenCoverHomologyOneIso (TopCat.of (PointedWedge p q)) U V
      (wedgeOpenLeft_isOpen p q CY) (wedgeOpenRight_isOpen p q CX) (wedgeOpenCover p q CX CY) ≪≫
    biprod.mapIso (integralSingularHomologyIso 1 (wedgeOpenLeftHomotopyEquiv p q CY))
      (integralSingularHomologyIso 1 (wedgeOpenRightHomotopyEquiv p q CX))

/-- The Euclidean sphere's positive integral homology vanishes outside its
dimension, using the canonical simplex-boundary comparison. -/
theorem euclideanSphereIntegralPositiveHomology_isZero (d k : ℕ) (hk : k ≠ 0) (hkd : k ≠ d) :
    IsZero (integralSingularHomology k (EuclideanSphereModel d)) := by
  have hz : IsZero ((∂Δ[d + 1] : SSet.{0}).homology ℤₘ k) :=
    simplexBoundary_positiveHomology_isZero ℤₘ (d + 1) k hk (by omega)
  let f := homologyMap (simplexBoundaryEuclideanChainComparison d) k
  let : IsIso f := (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    ((simplexBoundaryEuclideanChainComparison_quasiIso d).quasiIsoAt k)
  exact hz.of_iso (asIso f).symm

/-- Every finite Euclidean sphere bouquet has zero positive integral homology
away from the common sphere dimension, including degree one. -/
theorem sphereBouquetIntegralPositiveHomology_isZero (d b k : ℕ) (hk : k ≠ 0) (hkd : k ≠ d) :
    IsZero (integralSingularHomology k (SphereBouquet d b)) := by
  induction b with
  | zero => exact isZero_integralSingularHomology_of_contractible k (SphereBouquet d 0) hk
  | succ b ih =>
    have h := (biprod_isZero_iff _ _).mpr ⟨ih, euclideanSphereIntegralPositiveHomology_isZero d k hk hkd⟩
    exact h.of_iso (pointedWedgeIntegralPositiveHomologyAdditivityIso
      (sphereBouquetBasepoint d b) (euclideanSphereBasepoint d)
      (sphereBouquetPointedOpenContraction d b) (spherePointedOpenContraction d) k hk)

/-- Ordinary integral homology of the simplicial three-sphere bouquet also
vanishes in every positive degree other than three. -/
theorem simplicialThreeBouquet_integralPositiveHomology_isZero (b k : ℕ)
    (hk : k ≠ 0) (hk3 : k ≠ 3) :
    IsZero ((SimplicialThreeBouquet.{0} b).homology ℤₘ k) :=
  (sphereBouquetIntegralPositiveHomology_isZero 3 b k hk hk3).of_iso
    (simplicialThreeBouquetEuclideanHomologyIso b k)

end
end DaisyRips
