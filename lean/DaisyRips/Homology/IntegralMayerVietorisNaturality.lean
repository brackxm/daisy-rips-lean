/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.IntegralMayerVietoris
import DaisyRips.Homology.SingularCoverMaps
import Mathlib.Algebra.Homology.HomologySequenceLemmas

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DaisyRips

attribute [local implicit_reducible] AlgebraicTopology.singularChainComplexFunctor
  AlgebraicTopology.singularHomologyFunctor smallSingularCoverChainSequence
  CategoryTheory.CommSq.shortComplex singularSubsetChainIso smallSingularIntersectionChainIso
  smallSingularCoverMiddleIso smallSingularCoverTerminalIso smallSingularSubset

theorem singularCoverIntersectionMap_left {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : Set.MapsTo f.hom U U') (hV : Set.MapsTo f.hom V V') :
    singularCoverIntersectionMap f hU hV ≫ integralCoverIntersectionLeft Y U' V' =
      integralCoverIntersectionLeft X U V ≫ singularCoverSubspaceMap f hU := rfl

theorem singularCoverIntersectionMap_right {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : Set.MapsTo f.hom U U') (hV : Set.MapsTo f.hom V V') :
    singularCoverIntersectionMap f hU hV ≫ integralCoverIntersectionRight Y U' V' =
      integralCoverIntersectionRight X U V ≫ singularCoverSubspaceMap f hV := rfl

/-- An actual continuous map respecting the two cover members induces a
genuine morphism of the proved short exact cover-chain sequences. -/
noncomputable def integralCoverChainSequenceMap {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : Set.MapsTo f.hom U U') (hV : Set.MapsTo f.hom V V') :
    smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V ⟶
      smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) Y U' V' := by
  let F := (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)
  let fi := F.map (singularCoverIntersectionMap f hU hV)
  let fu := F.map (singularCoverSubspaceMap f hU)
  let fv := F.map (singularCoverSubspaceMap f hV)
  let t := smallSingularCoverChainMap (ModuleCat.of ℤ ℤ) f hU hV
  let SX := smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V
  let SY := smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) Y U' V'
  have hl : fi ≫ F.map (integralCoverIntersectionLeft Y U' V') =
      F.map (integralCoverIntersectionLeft X U V) ≫ fu := by
    dsimp only [fi, fu]
    rw [←F.map_comp, ←F.map_comp, singularCoverIntersectionMap_left]
  have hr : fi ≫ F.map (integralCoverIntersectionRight Y U' V') =
      F.map (integralCoverIntersectionRight X U V) ≫ fv := by
    dsimp only [fi, fv]
    rw [←F.map_comp, ←F.map_comp, singularCoverIntersectionMap_right]
  have hu : fu ≫ F.map (smallSubsetSpaceInclusion Y U') =
      F.map (smallSubsetSpaceInclusion X U) ≫ F.map f := by
    dsimp only [fu]
    rw [←F.map_comp, ←F.map_comp, singularCoverSubspaceMap_inclusion]
  have hv : fv ≫ F.map (smallSubsetSpaceInclusion Y V') =
      F.map (smallSubsetSpaceInclusion X V) ≫ F.map f := by
    dsimp only [fv]
    rw [←F.map_comp, ←F.map_comp, singularCoverSubspaceMap_inclusion]
  refine ShortComplex.homMk fi (biprod.map fu fv) t ?_ ?_
  · apply biprod.hom_ext
    · calc
        (fi ≫ SY.f) ≫ biprod.fst = fi ≫ F.map (integralCoverIntersectionLeft Y U' V') := by
          rw [Category.assoc, integralCoverChain_first_fst]; rfl
        _ = F.map (integralCoverIntersectionLeft X U V) ≫ fu := hl
        _ = (SX.f ≫ biprod.map fu fv) ≫ biprod.fst := by
          rw [Category.assoc, biprod.map_fst, ←Category.assoc, integralCoverChain_first_fst]; rfl
    · calc
        (fi ≫ SY.f) ≫ biprod.snd = -(fi ≫ F.map (integralCoverIntersectionRight Y U' V')) := by
          rw [Category.assoc, integralCoverChain_first_snd, Preadditive.comp_neg]; rfl
        _ = -(F.map (integralCoverIntersectionRight X U V) ≫ fv) := congrArg Neg.neg hr
        _ = (SX.f ≫ biprod.map fu fv) ≫ biprod.snd := by
          rw [Category.assoc, biprod.map_snd, ←Category.assoc, integralCoverChain_first_snd,
            Preadditive.neg_comp]; rfl
  · let iY := smallSingularToAll (ModuleCat.of ℤ ℤ) Y U' V'
    let : Mono iY := smallSingularToAll_mono (ModuleCat.of ℤ ℤ) Y U' V'
    apply (cancel_mono iY).1
    apply biprod.hom_ext'
    · calc
        biprod.inl ≫ ((biprod.map fu fv ≫ SY.g) ≫ iY) =
            fu ≫ (biprod.inl ≫ SY.g ≫ iY) := by simp only [Category.assoc, biprod.inl_map_assoc]; rfl
        _ = fu ≫ F.map (smallSubsetSpaceInclusion Y U') := by rw [integralCoverChain_inl_second]; rfl
        _ = F.map (smallSubsetSpaceInclusion X U) ≫ F.map f := hu
        _ = (biprod.inl ≫ SX.g ≫ smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) ≫ F.map f := by
          rw [integralCoverChain_inl_second]; rfl
        _ = biprod.inl ≫ ((SX.g ≫ t) ≫ iY) := by
          simp only [Category.assoc]
          rw [smallSingularCoverChainMap_inclusion]; rfl
    · calc
        biprod.inr ≫ ((biprod.map fu fv ≫ SY.g) ≫ iY) =
            fv ≫ (biprod.inr ≫ SY.g ≫ iY) := by simp only [Category.assoc, biprod.inr_map_assoc]; rfl
        _ = fv ≫ F.map (smallSubsetSpaceInclusion Y V') := by rw [integralCoverChain_inr_second]; rfl
        _ = F.map (smallSubsetSpaceInclusion X V) ≫ F.map f := hv
        _ = (biprod.inr ≫ SX.g ≫ smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) ≫ F.map f := by
          rw [integralCoverChain_inr_second]; rfl
        _ = biprod.inr ≫ ((SX.g ≫ t) ≫ iY) := by
          simp only [Category.assoc]
          rw [smallSingularCoverChainMap_inclusion]; rfl

/-- Naturality of the standard signed intersection map, in actual singular
homology, for every continuous map respecting the subsets. -/
theorem integralMayerVietorisFirst_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : Set.MapsTo f.hom U U') (hV : Set.MapsTo f.hom V V') (n : ℕ) :
    integralMayerVietorisFirst X U V n ≫
        biprod.map (integralCoverHomologyMap (singularCoverSubspaceMap f hU) n)
          (integralCoverHomologyMap (singularCoverSubspaceMap f hV) n) =
      integralCoverHomologyMap (singularCoverIntersectionMap f hU hV) n ≫
        integralMayerVietorisFirst Y U' V' n := by
  let F := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ))
  apply biprod.hom_ext
  · simp only [integralMayerVietorisFirst, Category.assoc, biprod.map_fst,
      biprod.lift_fst_assoc, biprod.lift_fst]
    change F.map (integralCoverIntersectionLeft X U V) ≫
        F.map (singularCoverSubspaceMap f hU) =
      F.map (singularCoverIntersectionMap f hU hV) ≫
        F.map (integralCoverIntersectionLeft Y U' V')
    rw [←F.map_comp, ←F.map_comp, singularCoverIntersectionMap_left]
  · simp only [integralMayerVietorisFirst, Category.assoc, biprod.map_snd,
      biprod.lift_snd_assoc, biprod.lift_snd, Preadditive.neg_comp, Preadditive.comp_neg]
    congr 1
    change F.map (integralCoverIntersectionRight X U V) ≫
        F.map (singularCoverSubspaceMap f hV) =
      F.map (singularCoverIntersectionMap f hU hV) ≫
        F.map (integralCoverIntersectionRight Y U' V')
    rw [←F.map_comp, ←F.map_comp, singularCoverIntersectionMap_right]

/-- Naturality of the actual sum of the cover inclusion maps. -/
theorem integralMayerVietorisSecond_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : Set.MapsTo f.hom U U') (hV : Set.MapsTo f.hom V V') (n : ℕ) :
    integralMayerVietorisSecond X U V n ≫ integralCoverHomologyMap f n =
      biprod.map (integralCoverHomologyMap (singularCoverSubspaceMap f hU) n)
          (integralCoverHomologyMap (singularCoverSubspaceMap f hV) n) ≫
        integralMayerVietorisSecond Y U' V' n := by
  let F := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ))
  apply biprod.hom_ext'
  · simp only [integralMayerVietorisSecond, biprod.inl_desc_assoc,
      biprod.inl_map_assoc, biprod.inl_desc]
    change F.map (smallSubsetSpaceInclusion X U) ≫ F.map f =
      F.map (singularCoverSubspaceMap f hU) ≫ F.map (smallSubsetSpaceInclusion Y U')
    rw [←F.map_comp, ←F.map_comp, singularCoverSubspaceMap_inclusion]
  · simp only [integralMayerVietorisSecond, biprod.inr_desc_assoc,
      biprod.inr_map_assoc, biprod.inr_desc]
    change F.map (smallSubsetSpaceInclusion X V) ≫ F.map f =
      F.map (singularCoverSubspaceMap f hV) ≫ F.map (smallSubsetSpaceInclusion Y V')
    rw [←F.map_comp, ←F.map_comp, singularCoverSubspaceMap_inclusion]

/-- Naturality of the actual connecting map on the genuine small-chain
sequence, induced by its proved morphism of short exact sequences. -/
theorem smallSingularCoverConnecting_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : Set.MapsTo f.hom U U') (hV : Set.MapsTo f.hom V V')
    (n m : ℕ) (h : m + 1 = n) :
    smallSingularCoverConnecting (ModuleCat.of ℤ ℤ) X U V n m h ≫
        HomologicalComplex.homologyMap
          (subdivisionSingularMap (ModuleCat.of ℤ ℤ)
            (singularCoverIntersectionMap f hU hV)) m =
      HomologicalComplex.homologyMap
          (smallSingularCoverChainMap (ModuleCat.of ℤ ℤ) f hU hV) n ≫
        smallSingularCoverConnecting (ModuleCat.of ℤ ℤ) Y U' V' n m h := by
  exact HomologicalComplex.HomologySequence.δ_naturality
    (integralCoverChainSequenceMap f hU hV)
    (smallSingularCoverChainSequence_shortExact (ModuleCat.of ℤ ℤ) X U V)
    (smallSingularCoverChainSequence_shortExact (ModuleCat.of ℤ ℤ) Y U' V') n m h

/-- The all-singular connecting maps commute with actual continuous maps
respecting both members of the open covers. -/
theorem integralMayerVietorisConnecting_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hfU : Set.MapsTo f.hom U U') (hfV : Set.MapsTo f.hom V V')
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hc' : U' ∪ V' = Set.univ)
    (n m : ℕ) (h : m + 1 = n) :
    integralMayerVietorisConnecting X U V hU hV hc n m h ≫
        integralCoverHomologyMap (singularCoverIntersectionMap f hfU hfV) m =
      integralCoverHomologyMap f n ≫
        integralMayerVietorisConnecting Y U' V' hU' hV' hc' n m h := by
  change (smallSingularIntegralHomologyComparisonIso X U V hU hV hc n).inv ≫
      smallSingularCoverConnecting (ModuleCat.of ℤ ℤ) X U V n m h ≫
        HomologicalComplex.homologyMap (subdivisionSingularMap (ModuleCat.of ℤ ℤ)
          (singularCoverIntersectionMap f hfU hfV)) m =
    HomologicalComplex.homologyMap (subdivisionSingularMap (ModuleCat.of ℤ ℤ) f) n ≫
      (smallSingularIntegralHomologyComparisonIso Y U' V' hU' hV' hc' n).inv ≫
        smallSingularCoverConnecting (ModuleCat.of ℤ ℤ) Y U' V' n m h
  rw [smallSingularCoverConnecting_naturality, ←Category.assoc,
    ←smallSingularIntegralComparison_inv_naturality f hfU hfV hU hV hc hU' hV' hc']
  exact Category.assoc _ _ _

end DaisyRips
