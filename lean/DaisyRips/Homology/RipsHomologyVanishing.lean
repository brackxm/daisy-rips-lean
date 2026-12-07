/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.BouquetHomologyVanishing
import DaisyRips.Homology.PrefixRelativeHomology

open AlgebraicTopology CategoryTheory CategoryTheory.Limits ContinuousMap Finset

namespace DaisyRips

noncomputable section

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

/-- The nonempty finite-downset Rips realization has zero positive integral
singular homology off degree three. -/
theorem scaleTwoRips_positive_integralSingularHomology_isZero_off_three
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (k : ℕ) (hk : k ≠ 0) (hk3 : k ≠ 3) :
    IsZero (integralSingularHomology k (geometricRealization (scaleTwoRipsComplex D))) :=
  (sphereBouquetIntegralPositiveHomology_isZero 3 (explicitGlobalSphereCount D) k hk hk3).of_iso
    (scaleTwoRips_integralSingularHomologyIso hD hne k)

/-- The ordinary simplicial Rips model has the same degree-zero coefficient group. -/
def scaleTwoRipsSimplicialH0Iso {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {n : ℕ} (hD : DownClosed D) (hne : D.Nonempty) (e : D ↪ Fin (n + 1)) :
    (abstractComplexSubcomplex (scaleTwoRipsComplex D) e : SSet.{0}).homology ℤₘ 0 ≅ ℤₘ :=
  abstractComplexSingularHomologyIso _ e 0 ≪≫ scaleTwoRips_integralSingularHomologyZeroIsoInt hD hne

/-- Ordinary homology of the simplicial Rips model also vanishes in every
positive degree other than three. -/
theorem scaleTwoRips_positive_integralSimplicialHomology_isZero_off_three
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)} {n : ℕ}
    (hD : DownClosed D) (hne : D.Nonempty) (e : D ↪ Fin (n + 1))
    (k : ℕ) (hk : k ≠ 0) (hk3 : k ≠ 3) :
    IsZero ((abstractComplexSubcomplex (scaleTwoRipsComplex D) e : SSet.{0}).homology ℤₘ k) :=
  (scaleTwoRips_positive_integralSingularHomology_isZero_off_three hD hne k hk hk3).of_iso
    (abstractComplexSingularHomologyIso _ e k)

/-- The actual attaching link at each noninitial stage has zero reduced integral
homology in every positive degree other than two. -/
theorem scaleTwoColexPrefixLink_positive_integralReducedHomology_isZero_off_two
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)} {S : Finset α}
    (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty)
    (k : ℕ) (hk : k ≠ 0) (hk2 : k ≠ 2) :
    IsZero (integralReducedSingularHomology k (geometricRealization
      (vertexLink (scaleTwoRipsComplex (colexPrefix D S)) ⟨S, hS, le_rfl⟩))) := by
  obtain ⟨e⟩ :=
    scaleTwoPrefixLink_countedSphereModel (P := colexPrefix D S) (fun _ => Iff.rfl) hD hS hne
  let x := e.symm (sphereBouquetBasepoint 2 (explicitLocalSphereCount D S))
  exact (sphereBouquetIntegralPositiveHomology_isZero 2 (explicitLocalSphereCount D S) k hk hk2).of_iso
    (integralReducedSingularHomologyPositiveIso k (Nat.pos_of_ne_zero hk) x ≪≫
      integralSingularHomologyIso k e)

private theorem integralH0Augmentation_isIso_of_homotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y] (e : X ≃ₕ Y) :
    IsIso ((TopCat.of X).singularHomology₀ε ℤₘ) := by
  rw [← integralH0Augmentation_naturality (TopCat.ofHom e.toFun)]
  let : IsIso (integralCoverHomologyMap (TopCat.ofHom e.toFun) 0) :=
    (integralSingularHomologyIso 0 e).isIso_hom
  infer_instance

/-- If the two degree-zero augmentations are isomorphisms, the actual
relative integral H₀ is zero. -/
theorem integralRelativeSingularHomology_zero_isZero_of_augmentations (X : TopCat.{0}) (A : Set X)
    (hX : IsIso (X.singularHomology₀ε ℤₘ))
    (hA : IsIso ((TopCat.of A).singularHomology₀ε ℤₘ)) :
    IsZero (integralRelativeSingularHomology X A 0) := by
  let P := singularRelativePair X A
  let t := smallSubsetSpaceInclusion X A
  let a := (singularSubsetIso X A).hom
  let f := SSet.homologyMap (singularSubset X A).ι ℤₘ 0
  let g := SSet.homologyMap a ℤₘ 0
  have hmap : IsIso (integralCoverHomologyMap t 0) :=
    IsIso.of_isIso_fac_right (integralH0Augmentation_naturality t)
  let : IsIso g := ((SSet.homologyFunctor ℤₘ 0).mapIso (singularSubsetIso X A)).isIso_hom
  have he : g ≫ f = integralCoverHomologyMap t 0 := by
    change SSet.homologyMap a ℤₘ 0 ≫ SSet.homologyMap (singularSubset X A).ι ℤₘ 0 = _
    rw [← SSet.homologyMap_comp]
    rfl
  let : IsIso (g ≫ f) := he.symm ▸ hmap
  let : IsIso f := IsIso.of_isIso_comp_left g f
  have hz : P.homologyπ ℤₘ 0 = 0 :=
    (cancel_epi f).mp ((P.homologyMap_hom_homologyπ ℤₘ 0).trans Limits.comp_zero.symm)
  exact IsZero.of_epi_eq_zero (P.homologyπ ℤₘ 0) hz

/-- The actual relative integral singular homology of a noninitial Rips step
vanishes in every degree other than three, including zero. -/
theorem scaleTwoColexPrefixRelativeIntegralHomology_isZero_off_three
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)} {S : Finset α}
    (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) (k : ℕ) (hk3 : k ≠ 3) :
    IsZero ((scaleTwoColexPrefixSingularPair D S).homology ℤₘ k) := by
  let P := colexPrefix D S
  let Q := strictColexPrefix D S
  have hPd := colexPrefix_downClosed hD S
  have hPn : P.Nonempty := ⟨S, hS, le_rfl⟩
  have hQd := strictColexPrefix_downClosed hD S
  have hQn := strictColexPrefix_nonempty hD hS hne
  by_cases hk : k = 0
  · subst k
    let e := abstractComplexRealizedSubspaceHomeomorph (colexPrefixVertexEmbedding D S)
      (colexPrefixVertexEmbedding_faces D S)
    let eP := (scaleTwoRips_countedSphereModel hPd hPn).some
    let eQ := (scaleTwoRips_countedSphereModel hQd hQn).some
    exact integralRelativeSingularHomology_zero_isZero_of_augmentations _ _
      (integralH0Augmentation_isIso_of_homotopyEquiv eP)
      (integralH0Augmentation_isIso_of_homotopyEquiv (e.symm.toHomotopyEquiv.trans eQ))
  · let sp := scaleTwoColexPrefixIntegralHomologySplitting hD hS hne k
    let : Mono sp.s := mono_of_mono_fac sp.s_g
    exact IsZero.of_mono sp.s (scaleTwoRips_positive_integralSingularHomology_isZero_off_three hPd hPn k hk hk3)

/-- The ordinary simplicial pair has zero integral homology in every degree
other than three as well. -/
theorem scaleTwoColexPrefixRelativeSimplicialHomology_isZero_off_three
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)} {S : Finset α} {n : ℕ}
    (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) (e : colexPrefix D S ↪ Fin (n + 1))
    (k : ℕ) (hk3 : k ≠ 3) :
    IsZero ((abstractComplexSimplicialPair (colexPrefixVertexEmbedding D S)
      (colexPrefixVertexEmbedding_faces D S) e).homology ℤₘ k) :=
  (scaleTwoColexPrefixRelativeIntegralHomology_isZero_off_three hD hS hne k hk3).of_iso
    (abstractComplexRelativeSingularHomologyIso (colexPrefixVertexEmbedding D S)
      (colexPrefixVertexEmbedding_faces D S) e k)

end
end DaisyRips
