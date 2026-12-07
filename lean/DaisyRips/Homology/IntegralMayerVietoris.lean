/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SmallSingularComparison

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DaisyRips

-- Keep the actual chain and homology aliases transparent while normalizing
-- categorical compositions. This changes no earlier scientific source.
attribute [local implicit_reducible] AlgebraicTopology.singularChainComplexFunctor
  AlgebraicTopology.singularHomologyFunctor
  smallSingularCoverChainSequence
  CategoryTheory.CommSq.shortComplex
  singularSubsetChainIso smallSingularCoverMiddleIso smallSingularCoverTerminalIso
  smallSingularSubset


noncomputable abbrev integralCoverHomology (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X

noncomputable def integralCoverIntersectionLeft (X : TopCat.{0}) (U V : Set X) :
    TopCat.of ↥(U ∩ V : Set X) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x => ⟨x.val, x.property.1⟩,
    continuous_subtype_val.subtype_mk _⟩

noncomputable def integralCoverIntersectionRight (X : TopCat.{0}) (U V : Set X) :
    TopCat.of ↥(U ∩ V : Set X) ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨x.val, x.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩

private theorem integralSubsetChainIso_comp (X : TopCat.{0}) (A : Set X) :
    (singularSubsetChainIso (ModuleCat.of ℤ ℤ) X A).hom ≫
      SSet.chainComplexMap (singularSubset X A).ι (ModuleCat.of ℤ ℤ) =
        subdivisionSingularMap (ModuleCat.of ℤ ℤ) (smallSubsetSpaceInclusion X A) := by
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map
      (singularSubsetIso X A).hom ≫
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map
      (singularSubset X A).ι = _
  rw [←Functor.map_comp]
  congr 1

private theorem integralSubcomplexIso_transport_comp (X : TopCat.{0})
    (A B : (TopCat.toSSet.obj X).Subcomplex) (h : A = B)
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (e : K ≅ (A : SSet).chainComplex (ModuleCat.of ℤ ℤ)) :
    (Eq.mp (congrArg (fun Q : (TopCat.toSSet.obj X).Subcomplex =>
      K ≅ (Q : SSet).chainComplex (ModuleCat.of ℤ ℤ)) h) e).hom ≫
        SSet.chainComplexMap B.ι (ModuleCat.of ℤ ℤ) =
      e.hom ≫ SSet.chainComplexMap A.ι (ModuleCat.of ℤ ℤ) := by
  subst B
  rfl

private theorem integralIntersectionChainIso_comp (X : TopCat.{0}) (U V : Set X) :
    (smallSingularIntersectionChainIso (ModuleCat.of ℤ ℤ) X U V).hom ≫
      SSet.chainComplexMap (singularSubset X U ⊓ singularSubset X V).ι (ModuleCat.of ℤ ℤ) =
        subdivisionSingularMap (ModuleCat.of ℤ ℤ) (smallSubsetSpaceInclusion X (U ∩ V)) := by
  let K := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(U ∩ V : Set X))
  change (Eq.mp (congrArg (fun Q : (TopCat.toSSet.obj X).Subcomplex =>
    K ≅ (Q : SSet).chainComplex (ModuleCat.of ℤ ℤ)) (singularSubset_inter X U V))
      (singularSubsetChainIso (ModuleCat.of ℤ ℤ) X (U ∩ V))).hom ≫ _ = _
  rw [integralSubcomplexIso_transport_comp X (singularSubset X (U ∩ V))
    (singularSubset X U ⊓ singularSubset X V) (singularSubset_inter X U V) K
    (singularSubsetChainIso (ModuleCat.of ℤ ℤ) X (U ∩ V))]
  exact integralSubsetChainIso_comp X (U ∩ V)

private theorem integralSubsetSingularMap_mono (X : TopCat.{0}) (A : Set X) :
    Mono (subdivisionSingularMap (ModuleCat.of ℤ ℤ) (smallSubsetSpaceInclusion X A)) := by
  let : Mono (smallSubsetSpaceInclusion X A) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  change Mono (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map (smallSubsetSpaceInclusion X A))
  infer_instance

private theorem integralIntersection_left_chain (X : TopCat.{0}) (U V : Set X) :
    (smallSingularIntersectionChainIso (ModuleCat.of ℤ ℤ) X U V).hom ≫
      SSet.chainComplexMap (SSet.Subcomplex.homOfLE
        (inf_le_left : singularSubset X U ⊓ singularSubset X V ≤ singularSubset X U))
        (ModuleCat.of ℤ ℤ) ≫ (singularSubsetChainIso (ModuleCat.of ℤ ℤ) X U).inv =
      subdivisionSingularMap (ModuleCat.of ℤ ℤ) (integralCoverIntersectionLeft X U V) := by
  let j := subdivisionSingularMap (ModuleCat.of ℤ ℤ) (smallSubsetSpaceInclusion X U)
  let : Mono j := integralSubsetSingularMap_mono X U
  apply (cancel_mono j).1
  have hu : (singularSubsetChainIso (ModuleCat.of ℤ ℤ) X U).inv ≫ j =
      SSet.chainComplexMap (singularSubset X U).ι (ModuleCat.of ℤ ℤ) := by
    dsimp only [j]
    rw [←integralSubsetChainIso_comp, Iso.inv_hom_id_assoc]
  simp only [Category.assoc]
  rw [hu, ←Functor.map_comp, SSet.Subcomplex.homOfLE_ι,
    integralIntersectionChainIso_comp]
  change _ = ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map (integralCoverIntersectionLeft X U V) ≫
      ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map (smallSubsetSpaceInclusion X U)
  rw [←Functor.map_comp]
  rfl

private theorem integralIntersection_right_chain (X : TopCat.{0}) (U V : Set X) :
    (smallSingularIntersectionChainIso (ModuleCat.of ℤ ℤ) X U V).hom ≫
      SSet.chainComplexMap (SSet.Subcomplex.homOfLE
        (inf_le_right : singularSubset X U ⊓ singularSubset X V ≤ singularSubset X V))
        (ModuleCat.of ℤ ℤ) ≫ (singularSubsetChainIso (ModuleCat.of ℤ ℤ) X V).inv =
      subdivisionSingularMap (ModuleCat.of ℤ ℤ) (integralCoverIntersectionRight X U V) := by
  let j := subdivisionSingularMap (ModuleCat.of ℤ ℤ) (smallSubsetSpaceInclusion X V)
  let : Mono j := integralSubsetSingularMap_mono X V
  apply (cancel_mono j).1
  have hv : (singularSubsetChainIso (ModuleCat.of ℤ ℤ) X V).inv ≫ j =
      SSet.chainComplexMap (singularSubset X V).ι (ModuleCat.of ℤ ℤ) := by
    dsimp only [j]
    rw [←integralSubsetChainIso_comp, Iso.inv_hom_id_assoc]
  simp only [Category.assoc]
  rw [hv, ←Functor.map_comp, SSet.Subcomplex.homOfLE_ι,
    integralIntersectionChainIso_comp]
  change _ = ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map (integralCoverIntersectionRight X U V) ≫
      ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map (smallSubsetSpaceInclusion X V)
  rw [←Functor.map_comp]
  rfl

/-- The genuine intersection chain map has the usual positive left coordinate. -/
theorem integralCoverChain_first_fst (X : TopCat.{0}) (U V : Set X) :
    (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).f ≫ biprod.fst =
      subdivisionSingularMap (ModuleCat.of ℤ ℤ) (integralCoverIntersectionLeft X U V) := by
  simpa only [smallSingularCoverChainSequence, smallSingularCoverMiddleIso,
    smallSingular_chainShortComplex, subcomplexUnion_chainShortComplex, CommSq.shortComplex,
    biprod.mapIso_inv, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc] using
      integralIntersection_left_chain X U V

/-- The genuine intersection chain map has the usual negative right coordinate. -/
theorem integralCoverChain_first_snd (X : TopCat.{0}) (U V : Set X) :
    (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).f ≫ biprod.snd =
      -subdivisionSingularMap (ModuleCat.of ℤ ℤ) (integralCoverIntersectionRight X U V) := by
  simp only [smallSingularCoverChainSequence, smallSingularCoverMiddleIso,
    smallSingular_chainShortComplex, subcomplexUnion_chainShortComplex, CommSq.shortComplex,
    biprod.mapIso_inv, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
    Preadditive.neg_comp, Preadditive.comp_neg]
  exact congrArg Neg.neg (integralIntersection_right_chain X U V)

/-- The left cover-to-all coordinate is induced by the actual subspace inclusion. -/
theorem integralCoverChain_inl_second (X : TopCat.{0}) (U V : Set X) :
    biprod.inl ≫ (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).g ≫
      smallSingularToAll (ModuleCat.of ℤ ℤ) X U V =
        subdivisionSingularMap (ModuleCat.of ℤ ℤ) (smallSubsetSpaceInclusion X U) := by
  simp only [smallSingularCoverChainSequence, smallSingularCoverMiddleIso,
    smallSingularCoverTerminalIso, smallSingular_chainShortComplex,
    subcomplexUnion_chainShortComplex, CommSq.shortComplex, biprod.mapIso_hom,
    Category.assoc, biprod.inl_map_assoc, biprod.inl_desc_assoc, Iso.refl_inv]
  change (singularSubsetChainIso (ModuleCat.of ℤ ℤ) X U).hom ≫
    SSet.chainComplexMap (SSet.Subcomplex.homOfLE le_sup_left) (ModuleCat.of ℤ ℤ) ≫
      SSet.chainComplexMap (smallSingularSubset X U V).ι (ModuleCat.of ℤ ℤ) = _
  rw [←Functor.map_comp]
  change (singularSubsetChainIso (ModuleCat.of ℤ ℤ) X U).hom ≫
    SSet.chainComplexMap (singularSubset X U).ι (ModuleCat.of ℤ ℤ) = _
  exact integralSubsetChainIso_comp X U

/-- The right cover-to-all coordinate is induced by the actual subspace inclusion. -/
theorem integralCoverChain_inr_second (X : TopCat.{0}) (U V : Set X) :
    biprod.inr ≫ (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).g ≫
      smallSingularToAll (ModuleCat.of ℤ ℤ) X U V =
        subdivisionSingularMap (ModuleCat.of ℤ ℤ) (smallSubsetSpaceInclusion X V) := by
  simp only [smallSingularCoverChainSequence, smallSingularCoverMiddleIso,
    smallSingularCoverTerminalIso, smallSingular_chainShortComplex,
    subcomplexUnion_chainShortComplex, CommSq.shortComplex, biprod.mapIso_hom,
    Category.assoc, biprod.inr_map_assoc, biprod.inr_desc_assoc, Iso.refl_inv]
  change (singularSubsetChainIso (ModuleCat.of ℤ ℤ) X V).hom ≫
    SSet.chainComplexMap (SSet.Subcomplex.homOfLE le_sup_right) (ModuleCat.of ℤ ℤ) ≫
      SSet.chainComplexMap (smallSingularSubset X U V).ι (ModuleCat.of ℤ ℤ) = _
  rw [←Functor.map_comp]
  change (singularSubsetChainIso (ModuleCat.of ℤ ℤ) X V).hom ≫
    SSet.chainComplexMap (singularSubset X V).ι (ModuleCat.of ℤ ℤ) = _
  exact integralSubsetChainIso_comp X V

noncomputable abbrev integralCoverHomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    integralCoverHomology X n ⟶ integralCoverHomology Y n :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f

/-- The usual signed intersection map, induced by genuine continuous inclusions. -/
noncomputable def integralMayerVietorisFirst (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    integralCoverHomology (TopCat.of ↥(U ∩ V : Set X)) n ⟶
      integralCoverHomology (TopCat.of U) n ⊞ integralCoverHomology (TopCat.of V) n :=
  biprod.lift (integralCoverHomologyMap (integralCoverIntersectionLeft X U V) n)
    (-integralCoverHomologyMap (integralCoverIntersectionRight X U V) n)

/-- The usual sum of the actual cover-inclusion-induced homology maps. -/
noncomputable def integralMayerVietorisSecond (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    integralCoverHomology (TopCat.of U) n ⊞ integralCoverHomology (TopCat.of V) n ⟶
      integralCoverHomology X n :=
  biprod.desc (integralCoverHomologyMap (smallSubsetSpaceInclusion X U) n)
    (integralCoverHomologyMap (smallSubsetSpaceInclusion X V) n)

theorem integralMayerVietorisFirst_eq_transport (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    integralMayerVietorisFirst X U V n =
      HomologicalComplex.homologyMap (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).f n ≫
        (smallSingularCoverMiddleHomologyIso (ModuleCat.of ℤ ℤ) X U V n).hom := by
  apply biprod.hom_ext
  · simp only [integralMayerVietorisFirst, biprod.lift_fst, Category.assoc,
      smallSingularCoverMiddleHomologyIso, Functor.mapBiprod_hom]
    erw [biprod.lift_fst]
    change integralCoverHomologyMap (integralCoverIntersectionLeft X U V) n =
      HomologicalComplex.homologyMap
        (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).f n ≫
          HomologicalComplex.homologyMap (biprod.fst :
            (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).X₂ ⟶
              ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
                (ModuleCat.of ℤ ℤ)).obj (TopCat.of U)) n
    rw [←HomologicalComplex.homologyMap_comp, integralCoverChain_first_fst]
    rfl
  · simp only [integralMayerVietorisFirst, biprod.lift_snd, Category.assoc,
      smallSingularCoverMiddleHomologyIso, Functor.mapBiprod_hom]
    erw [biprod.lift_snd]
    change -integralCoverHomologyMap (integralCoverIntersectionRight X U V) n =
      HomologicalComplex.homologyMap
        (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).f n ≫
          HomologicalComplex.homologyMap (biprod.snd :
            (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).X₂ ⟶
              ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
                (ModuleCat.of ℤ ℤ)).obj (TopCat.of V)) n
    rw [←HomologicalComplex.homologyMap_comp, integralCoverChain_first_snd,
      HomologicalComplex.homologyMap_neg]
    rfl

theorem integralMayerVietorisSecond_eq_transport (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    integralMayerVietorisSecond X U V n =
      (smallSingularCoverMiddleHomologyIso (ModuleCat.of ℤ ℤ) X U V n).inv ≫
        HomologicalComplex.homologyMap (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).g n ≫
          HomologicalComplex.homologyMap (smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) n := by
  apply biprod.hom_ext'
  · simp only [integralMayerVietorisSecond, biprod.inl_desc,
      smallSingularCoverMiddleHomologyIso, Functor.mapBiprod_inv,
      biprod.inl_desc_assoc]
    change integralCoverHomologyMap (smallSubsetSpaceInclusion X U) n =
      HomologicalComplex.homologyMap (biprod.inl :
        ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of U) ⟶
            (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).X₂) n ≫
              HomologicalComplex.homologyMap
                (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).g n ≫
                  HomologicalComplex.homologyMap
                    (smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) n
    rw [←HomologicalComplex.homologyMap_comp, ←HomologicalComplex.homologyMap_comp,
      integralCoverChain_inl_second]
    rfl
  · simp only [integralMayerVietorisSecond, biprod.inr_desc,
      smallSingularCoverMiddleHomologyIso, Functor.mapBiprod_inv,
      biprod.inr_desc_assoc]
    change integralCoverHomologyMap (smallSubsetSpaceInclusion X V) n =
      HomologicalComplex.homologyMap (biprod.inr :
        ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of V) ⟶
            (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).X₂) n ≫
              HomologicalComplex.homologyMap
                (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).g n ≫
                  HomologicalComplex.homologyMap
                    (smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) n
    rw [←HomologicalComplex.homologyMap_comp, ←HomologicalComplex.homologyMap_comp,
      integralCoverChain_inr_second]
    rfl

theorem integralMayerVietorisFirst_comp_second (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    integralMayerVietorisFirst X U V n ≫ integralMayerVietorisSecond X U V n = 0 := by
  rw [integralMayerVietorisFirst_eq_transport, integralMayerVietorisSecond_eq_transport]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hz : HomologicalComplex.homologyMap
      (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).f n ≫
        HomologicalComplex.homologyMap
          (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).g n = 0 := by
    rw [←HomologicalComplex.homologyMap_comp,
      (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).zero]
    exact HomologicalComplex.homologyMap_zero
      (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).X₁
      (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).X₃ n
  rw [←Category.assoc, hz, zero_comp]

private theorem integralSmallComparison_hom (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    (smallSingularIntegralHomologyComparisonIso X U V hU hV hcover n).hom =
      HomologicalComplex.homologyMap (smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) n := rfl

/-- The genuine connecting morphism into actual intersection homology. -/
noncomputable def integralMayerVietorisConnecting (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (n m : ℕ) (h : m+1=n) :
    integralCoverHomology X n ⟶ integralCoverHomology (TopCat.of ↥(U ∩ V : Set X)) m :=
  (smallSingularIntegralHomologyComparisonIso X U V hU hV hcover n).inv ≫
    smallSingularCoverConnecting (ModuleCat.of ℤ ℤ) X U V n m h

theorem integralMayerVietorisConnecting_comp_first (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (n m : ℕ) (h : m+1=n) :
    integralMayerVietorisConnecting X U V hU hV hcover n m h ≫
      integralMayerVietorisFirst X U V m = 0 := by
  rw [integralMayerVietorisFirst_eq_transport]
  simp only [integralMayerVietorisConnecting, Category.assoc]
  rw [←Category.assoc (smallSingularCoverConnecting (ModuleCat.of ℤ ℤ) X U V n m h)
    (HomologicalComplex.homologyMap
      (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).f m)
    (smallSingularCoverMiddleHomologyIso (ModuleCat.of ℤ ℤ) X U V m).hom,
    smallSingularCoverConnecting_comp, zero_comp, comp_zero]

theorem integralMayerVietorisSecond_comp_connecting (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (n m : ℕ) (h : m+1=n) :
    integralMayerVietorisSecond X U V n ≫
      integralMayerVietorisConnecting X U V hU hV hcover n m h = 0 := by
  rw [integralMayerVietorisSecond_eq_transport]
  simp only [integralMayerVietorisConnecting, Category.assoc]
  rw [←integralSmallComparison_hom X U V hU hV hcover n, Iso.hom_inv_id_assoc,
    comp_smallSingularCoverConnecting, comp_zero]

/-- Exactness at the displayed biproduct of genuine singular homology groups. -/
theorem integralMayerVietoris_exactAtCover (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    (ShortComplex.mk (integralMayerVietorisFirst X U V n)
      (integralMayerVietorisSecond X U V n)
      (integralMayerVietorisFirst_comp_second X U V n)).Exact := by
  let S := smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V
  have hz : HomologicalComplex.homologyMap S.f n ≫ HomologicalComplex.homologyMap S.g n = 0 := by
    simp only [←HomologicalComplex.homologyMap_comp, S.zero, HomologicalComplex.homologyMap_zero]
  let e : ShortComplex.mk (HomologicalComplex.homologyMap S.f n)
      (HomologicalComplex.homologyMap S.g n) hz ≅
        ShortComplex.mk (integralMayerVietorisFirst X U V n)
          (integralMayerVietorisSecond X U V n)
          (integralMayerVietorisFirst_comp_second X U V n) :=
    ShortComplex.isoMk (Iso.refl _)
      (smallSingularCoverMiddleHomologyIso (ModuleCat.of ℤ ℤ) X U V n)
      (smallSingularIntegralHomologyComparisonIso X U V hU hV hcover n)
      (by simpa only [Iso.refl_hom, Category.id_comp] using
        integralMayerVietorisFirst_eq_transport X U V n)
      (by
        dsimp only [S]
        simp only [integralMayerVietorisSecond_eq_transport,
          Iso.hom_inv_id_assoc, integralSmallComparison_hom])
  exact ShortComplex.exact_of_iso e (smallSingularCover_homologyExact (ModuleCat.of ℤ ℤ) X U V n)

/-- Exactness at actual intersection homology, including H0 of the intersection. -/
theorem integralMayerVietoris_exactAtIntersection (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (n m : ℕ) (h : m+1=n) :
    (ShortComplex.mk (integralMayerVietorisConnecting X U V hU hV hcover n m h)
      (integralMayerVietorisFirst X U V m)
      (integralMayerVietorisConnecting_comp_first X U V hU hV hcover n m h)).Exact := by
  let e : ShortComplex.mk (smallSingularCoverConnecting (ModuleCat.of ℤ ℤ) X U V n m h)
      (HomologicalComplex.homologyMap (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).f m)
      (smallSingularCoverConnecting_comp (ModuleCat.of ℤ ℤ) X U V n m h) ≅
        ShortComplex.mk (integralMayerVietorisConnecting X U V hU hV hcover n m h)
          (integralMayerVietorisFirst X U V m)
          (integralMayerVietorisConnecting_comp_first X U V hU hV hcover n m h) :=
    ShortComplex.isoMk (smallSingularIntegralHomologyComparisonIso X U V hU hV hcover n)
      (Iso.refl _) (smallSingularCoverMiddleHomologyIso (ModuleCat.of ℤ ℤ) X U V m)
      (by simp only [integralMayerVietorisConnecting,
        Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id])
      (by simpa only [Iso.refl_hom, Category.id_comp] using
        integralMayerVietorisFirst_eq_transport X U V m)
  exact ShortComplex.exact_of_iso e
    (smallSingularCover_exactAtIntersection (ModuleCat.of ℤ ℤ) X U V n m h)

/-- Exactness at actual singular homology of the ambient space. -/
theorem integralMayerVietoris_exactAtSpace (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (n m : ℕ) (h : m+1=n) :
    (ShortComplex.mk (integralMayerVietorisSecond X U V n)
      (integralMayerVietorisConnecting X U V hU hV hcover n m h)
      (integralMayerVietorisSecond_comp_connecting X U V hU hV hcover n m h)).Exact := by
  let e : ShortComplex.mk
      (HomologicalComplex.homologyMap (smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V).g n)
      (smallSingularCoverConnecting (ModuleCat.of ℤ ℤ) X U V n m h)
      (comp_smallSingularCoverConnecting (ModuleCat.of ℤ ℤ) X U V n m h) ≅
        ShortComplex.mk (integralMayerVietorisSecond X U V n)
          (integralMayerVietorisConnecting X U V hU hV hcover n m h)
          (integralMayerVietorisSecond_comp_connecting X U V hU hV hcover n m h) :=
    ShortComplex.isoMk (smallSingularCoverMiddleHomologyIso (ModuleCat.of ℤ ℤ) X U V n)
      (smallSingularIntegralHomologyComparisonIso X U V hU hV hcover n) (Iso.refl _)
      (by simp only [integralMayerVietorisSecond_eq_transport,
        Iso.hom_inv_id_assoc, integralSmallComparison_hom])
      (by simp only [integralMayerVietorisConnecting,
        Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id])
  exact ShortComplex.exact_of_iso e
    (smallSingularCover_exactAtSmall (ModuleCat.of ℤ ℤ) X U V n m h)

/-- The actual unreduced integral LES terminates with a surjection onto H0(X). -/
theorem integralMayerVietorisSecond_zero_epi (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    Epi (integralMayerVietorisSecond X U V 0) := by
  let S := smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ) X U V
  let : Epi S.g := (smallSingularCoverChainSequence_shortExact (ModuleCat.of ℤ ℤ) X U V).epi_g
  let : Epi (S.g.f 0) := inferInstance
  let : Epi (HomologicalComplex.homologyMap S.g 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by
      intro j hj
      change j+1=0 at hj
      omega)
  let : IsIso (HomologicalComplex.homologyMap
      (smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((smallSingularToAll_integral_quasiIso X U V hU hV hcover).quasiIsoAt 0)
  rw [integralMayerVietorisSecond_eq_transport]
  change Epi ((smallSingularCoverMiddleHomologyIso (ModuleCat.of ℤ ℤ) X U V 0).inv ≫
    HomologicalComplex.homologyMap S.g 0 ≫ HomologicalComplex.homologyMap
      (smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) 0)
  infer_instance

end DaisyRips
