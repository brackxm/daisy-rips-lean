/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SmallSingularComparison

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe w v u

namespace DaisyRips

attribute [local implicit_reducible] AlgebraicTopology.singularChainComplexFunctor

/-- The genuine continuous restriction of a continuous map to specified
source and target subspaces. -/
noncomputable def singularCoverSubspaceMap {X Y : TopCat.{w}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (hA : Set.MapsTo f.hom A B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun x => ⟨f.hom x.val, hA x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

noncomputable def singularCoverIntersectionMap {X Y : TopCat.{w}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : Set.MapsTo f.hom U U') (hV : Set.MapsTo f.hom V V') :
    TopCat.of ↥(U ∩ V : Set X) ⟶ TopCat.of ↥(U' ∩ V' : Set Y) :=
  singularCoverSubspaceMap f (fun {_} hx => ⟨hU hx.1, hV hx.2⟩)

theorem singularCoverSubspaceMap_inclusion {X Y : TopCat.{w}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (hA : Set.MapsTo f.hom A B) :
    singularCoverSubspaceMap f hA ≫ smallSubsetSpaceInclusion Y B =
      smallSubsetSpaceInclusion X A ≫ f := by
  rfl

/-- Actual simplicial map between the two genuine small singular
subcomplexes induced by a continuous map respecting the cover sets. -/
noncomputable def smallSingularCoverMap {X Y : TopCat.{w}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : Set.MapsTo f.hom U U') (hV : Set.MapsTo f.hom V V') :
    (smallSingularSubset X U V : SSet.{w}) ⟶ (smallSingularSubset Y U' V' : SSet.{w}) where
  app n := TypeCat.ofHom (fun s => ⟨(TopCat.toSSet.map f).app n s.val, by
    apply (smallSingularSubset_mem Y U' V' n _).mpr
    rcases (smallSingularSubset_mem X U V n s.val).mp s.property with hs | hs
    · left
      intro t
      change f.hom (s.val.down.hom t) ∈ U'
      exact hU (hs t)
    · right
      intro t
      change f.hom (s.val.down.hom t) ∈ V'
      exact hV (hs t)⟩)
  naturality n m g := by ext s; rfl

theorem smallSingularCoverMap_inclusion {X Y : TopCat.{w}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : Set.MapsTo f.hom U U') (hV : Set.MapsTo f.hom V V') :
    smallSingularCoverMap f hU hV ≫ (smallSingularSubset Y U' V').ι =
      (smallSingularSubset X U V).ι ≫ TopCat.toSSet.map f := by
  ext n s
  rfl

theorem smallSingularCoverMap_id (X : TopCat.{w}) (U V : Set X) :
    smallSingularCoverMap (𝟙 X) (Set.mapsTo_id U) (Set.mapsTo_id V) =
      𝟙 (smallSingularSubset X U V : SSet.{w}) := by
  ext n s
  rfl

theorem smallSingularCoverMap_comp {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {U V : Set X} {U' V' : Set Y} {U'' V'' : Set Z}
    (hfU : Set.MapsTo f.hom U U') (hfV : Set.MapsTo f.hom V V')
    (hgU : Set.MapsTo g.hom U' U'') (hgV : Set.MapsTo g.hom V' V'') :
    smallSingularCoverMap (f ≫ g) (hgU.comp hfU) (hgV.comp hfV) =
      smallSingularCoverMap f hfU hfV ≫ smallSingularCoverMap g hgU hgV := by
  ext n s
  rfl

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

noncomputable def smallSingularCoverChainMap {X Y : TopCat.{w}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : Set.MapsTo f.hom U U') (hV : Set.MapsTo f.hom V V') :
    smallSingularChainComplex R X U V ⟶ smallSingularChainComplex R Y U' V' :=
  SSet.chainComplexMap (smallSingularCoverMap f hU hV) R

/-- The genuine small-to-all chain inclusion is natural for actual maps
of covers, independently of openness or the cover condition. -/
theorem smallSingularCoverChainMap_inclusion {X Y : TopCat.{w}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : Set.MapsTo f.hom U U') (hV : Set.MapsTo f.hom V V') :
    smallSingularCoverChainMap R f hU hV ≫ smallSingularToAll R Y U' V' =
      smallSingularToAll R X U V ≫ subdivisionSingularMap R f := by
  change ((SSet.chainComplexFunctor C).obj R).map (smallSingularCoverMap f hU hV) ≫
    ((SSet.chainComplexFunctor C).obj R).map (smallSingularSubset Y U' V').ι = _
  rw [←CategoryTheory.Functor.map_comp, smallSingularCoverMap_inclusion, CategoryTheory.Functor.map_comp]
  rfl

theorem smallSingularCoverChainMap_id (X : TopCat.{w}) (U V : Set X) :
    smallSingularCoverChainMap R (𝟙 X) (Set.mapsTo_id U) (Set.mapsTo_id V) =
      𝟙 (smallSingularChainComplex R X U V) := by
  change ((SSet.chainComplexFunctor C).obj R).map _ = _
  rw [smallSingularCoverMap_id, CategoryTheory.Functor.map_id]

theorem smallSingularCoverChainMap_comp {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {U V : Set X} {U' V' : Set Y} {U'' V'' : Set Z}
    (hfU : Set.MapsTo f.hom U U') (hfV : Set.MapsTo f.hom V V')
    (hgU : Set.MapsTo g.hom U' U'') (hgV : Set.MapsTo g.hom V' V'') :
    smallSingularCoverChainMap R (f ≫ g) (hgU.comp hfU) (hgV.comp hfV) =
      smallSingularCoverChainMap R f hfU hfV ≫ smallSingularCoverChainMap R g hgU hgV := by
  change ((SSet.chainComplexFunctor C).obj R).map _ = _
  rw [smallSingularCoverMap_comp f g hfU hfV hgU hgV, CategoryTheory.Functor.map_comp]
  rfl

/-- The proved comparison isomorphism has the actual inclusion-induced
homology map as its forward map. -/
theorem smallSingularIntegralComparison_hom (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ) (n : ℕ) :
    (smallSingularIntegralHomologyComparisonIso X U V hU hV hc n).hom =
      HomologicalComplex.homologyMap (smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) n := rfl

theorem smallSingularIntegralComparison_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hfU : Set.MapsTo f.hom U U') (hfV : Set.MapsTo f.hom V V')
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hc' : U' ∪ V' = Set.univ) (n : ℕ) :
    HomologicalComplex.homologyMap (smallSingularCoverChainMap (ModuleCat.of ℤ ℤ) f hfU hfV) n ≫
        (smallSingularIntegralHomologyComparisonIso Y U' V' hU' hV' hc' n).hom =
      (smallSingularIntegralHomologyComparisonIso X U V hU hV hc n).hom ≫
        HomologicalComplex.homologyMap (subdivisionSingularMap (ModuleCat.of ℤ ℤ) f) n := by
  rw [smallSingularIntegralComparison_hom, smallSingularIntegralComparison_hom]
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
  change F.map (smallSingularCoverChainMap (ModuleCat.of ℤ ℤ) f hfU hfV) ≫
    F.map (smallSingularToAll (ModuleCat.of ℤ ℤ) Y U' V') =
    F.map (smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) ≫
      F.map (subdivisionSingularMap (ModuleCat.of ℤ ℤ) f)
  rw [←F.map_comp, ←F.map_comp, smallSingularCoverChainMap_inclusion]

theorem smallSingularIntegralComparison_inv_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hfU : Set.MapsTo f.hom U U') (hfV : Set.MapsTo f.hom V V')
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hc' : U' ∪ V' = Set.univ) (n : ℕ) :
    HomologicalComplex.homologyMap (subdivisionSingularMap (ModuleCat.of ℤ ℤ) f) n ≫
        (smallSingularIntegralHomologyComparisonIso Y U' V' hU' hV' hc' n).inv =
      (smallSingularIntegralHomologyComparisonIso X U V hU hV hc n).inv ≫
        HomologicalComplex.homologyMap (smallSingularCoverChainMap (ModuleCat.of ℤ ℤ) f hfU hfV) n := by
  let e : (smallSingularChainComplex (ModuleCat.of ℤ ℤ) X U V).homology n ≅
      (subdivisionSingularChains (ModuleCat.of ℤ ℤ) X).homology n :=
    smallSingularIntegralHomologyComparisonIso X U V hU hV hc n
  let e' : (smallSingularChainComplex (ModuleCat.of ℤ ℤ) Y U' V').homology n ≅
      (subdivisionSingularChains (ModuleCat.of ℤ ℤ) Y).homology n :=
    smallSingularIntegralHomologyComparisonIso Y U' V' hU' hV' hc' n
  have h : HomologicalComplex.homologyMap (smallSingularCoverChainMap (ModuleCat.of ℤ ℤ) f hfU hfV) n ≫
      e'.hom = e.hom ≫ HomologicalComplex.homologyMap (subdivisionSingularMap (ModuleCat.of ℤ ℤ) f) n :=
    smallSingularIntegralComparison_naturality f hfU hfV hU hV hc hU' hV' hc' n
  apply (cancel_epi e.hom).1
  change e.hom ≫ (_ ≫ e'.inv) = e.hom ≫ (e.inv ≫ _)
  rw [←Category.assoc, ←h, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ←Category.assoc, Iso.hom_inv_id, Category.id_comp]

end DaisyRips
