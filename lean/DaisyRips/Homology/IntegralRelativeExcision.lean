/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SingularCoverMaps
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Integral relative singular excision

The small-chain comparison applies on both spaces of a pair. When one
cover member lies in the subspace, a pushout identifies the small relative
chains with the relative chains on the other cover member. Applying the
open-cover result before and after removing a subset proves classical excision.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

namespace DaisyRips

noncomputable section

open SSet.Subcomplex

private abbrev ZCoeff := ModuleCat.of ℤ ℤ

/-- The singular simplicial pair of a space and a subspace, using the
subcomplex of simplices with image in that subspace. -/
abbrev singularRelativePair (X : TopCat.{0}) (A : Set X) : SSetPair.{0} :=
  (singularSubset X A).pair

/-- Integral relative singular chains as the actual relative simplicial chains
of the singular pair. -/
abbrev integralRelativeSingularChains (X : TopCat.{0}) (A : Set X) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularRelativePair X A).chainComplex ZCoeff

/-- Integral relative singular homology of a space and a subspace. -/
abbrev integralRelativeSingularHomology (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    ModuleCat.{0} ℤ :=
  (singularRelativePair X A).homology ZCoeff n

private def singularSubsetMap {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f.hom A B) :
    (singularSubset X A : SSet) ⟶ (singularSubset Y B : SSet) where
  app n := TypeCat.ofHom (fun s => ⟨(TopCat.toSSet.map f).app n s.val, fun t => hf (s.property t)⟩)
  naturality n m g := by ext s; rfl

@[reassoc]
private theorem singularSubsetMap_ι {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f.hom A B) :
    singularSubsetMap f hf ≫ (singularSubset Y B).ι = (singularSubset X A).ι ≫ TopCat.toSSet.map f := rfl

/-- The actual map of singular pairs induced by a continuous map of pairs. -/
def singularRelativePairMap {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f.hom A B) :
    singularRelativePair X A ⟶ singularRelativePair Y B :=
  SSetPair.homMk (singularSubsetMap f hf) (TopCat.toSSet.map f) (singularSubsetMap_ι f hf)

/-- The inclusion of the restricted pair on V into (X,A). -/
abbrev singularRelativeInclusion (X : TopCat.{0}) (A V : Set X) :
    singularRelativePair (TopCat.of V) (Subtype.val ⁻¹' A) ⟶ singularRelativePair X A :=
  singularRelativePairMap (smallSubsetSpaceInclusion X V) (fun _ hx => hx)

theorem singularRelativePairMap_comp {X Y T : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ T)
    {A : Set X} {B : Set Y} {D : Set T}
    (hf : Set.MapsTo f.hom A B) (hg : Set.MapsTo g.hom B D) :
    singularRelativePairMap (f ≫ g) (hg.comp hf) =
      singularRelativePairMap f hf ≫ singularRelativePairMap g hg := by
  ext n s <;> rfl

private theorem singularRange_inclusion (X : TopCat.{0}) (A : Set X) :
    range (TopCat.toSSet.map (smallSubsetSpaceInclusion X A)) = singularSubset X A := by
  have he : TopCat.toSSet.map (smallSubsetSpaceInclusion X A) =
      (singularSubsetIso X A).hom ≫ (singularSubset X A).ι := rfl
  rw [he, range_comp, range_eq_top, image_top]
  ext n s
  change (∃ x : (singularSubset X A).obj n, x.val = s) ↔ _
  exact ⟨fun ⟨x, h⟩ => h ▸ x.property, fun h => ⟨⟨s,h⟩, rfl⟩⟩

private theorem singularInclusion_mono (X : TopCat.{0}) (A : Set X) :
    Mono (TopCat.toSSet.map (smallSubsetSpaceInclusion X A)) := by
  change Mono ((singularSubsetIso X A).hom ≫ (singularSubset X A).ι)
  infer_instance

private theorem image_preimage_eq_inf_range {X Y : SSet.{0}} (B : Y.Subcomplex) (f : X ⟶ Y) :
    (B.preimage f).image f = B ⊓ range f := by
  ext n s
  change (∃ t, f.app n t ∈ B.obj n ∧ f.app n t = s) ↔ s ∈ B.obj n ∧ ∃ t, f.app n t = s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, t, rfl⟩
  · rintro ⟨ht, t, rfl⟩
    exact ⟨t, ht, rfl⟩

private def singularPreimageIso (X : TopCat.{0}) (A : Set X) (B : (TopCat.toSSet.obj X).Subcomplex) :
    (B.preimage (TopCat.toSSet.map (smallSubsetSpaceInclusion X A)) : SSet) ≅
      ((B ⊓ singularSubset X A : (TopCat.toSSet.obj X).Subcomplex) : SSet) := by
  let f := TopCat.toSSet.map (smallSubsetSpaceInclusion X A)
  letI : Mono f := singularInclusion_mono X A
  let D := B.preimage f
  letI : Mono (D.toImage f) := mono_of_mono_fac (D.toImage_ι f)
  letI : IsIso (D.toImage f) := isIso_of_mono_of_epi _
  exact asIso (D.toImage f) ≪≫ SSet.Subcomplex.eqToIso
    ((image_preimage_eq_inf_range B f).trans (congrArg (B ⊓ ·) (singularRange_inclusion X A)))

private theorem singularSubset_preimage_inclusion (X : TopCat.{0}) (A B : Set X) :
    singularSubset (TopCat.of A) (Subtype.val ⁻¹' B) =
      (singularSubset X B).preimage (TopCat.toSSet.map (smallSubsetSpaceInclusion X A)) := by
  ext n s
  rfl

private theorem smallSingularSubset_preimage_inclusion (X : TopCat.{0}) (A U V : Set X) :
    smallSingularSubset (TopCat.of A) (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' V) =
      (smallSingularSubset X U V).preimage (TopCat.toSSet.map (smallSubsetSpaceInclusion X A)) := by
  ext n s
  rfl

/-- The map of short exact chain sequences induced by a map of simplicial pairs. -/
def pairChainsComparison {P Q : SSetPair.{0}} (f : P ⟶ Q) :
    P.chainComplexShortComplex ZCoeff ⟶ Q.chainComplexShortComplex ZCoeff :=
  ShortComplex.homMk (SSet.chainComplexMap f.hom.left ZCoeff)
    (SSet.chainComplexMap f.hom.right ZCoeff) (SSetPair.chainComplexMap f ZCoeff)
    (((SSetPair.chainComplexFunctorLeftToRight (ModuleCat.{0} ℤ)).app ZCoeff).naturality f)
    (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).app ZCoeff).naturality f)

/-- A map of integral simplicial pairs is a relative quasi-isomorphism when
both absolute chain maps are quasi-isomorphisms. -/
theorem pairChainComplexMap_quasiIso {P Q : SSetPair.{0}} (f : P ⟶ Q)
    (hl : QuasiIso (SSet.chainComplexMap f.hom.left ZCoeff))
    (hr : QuasiIso (SSet.chainComplexMap f.hom.right ZCoeff)) :
    QuasiIso (SSetPair.chainComplexMap f ZCoeff) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (pairChainsComparison f)
    (P.shortExact_chainComplexShortComplex ZCoeff) (Q.shortExact_chainComplexShortComplex ZCoeff) hl hr

/-- The chain map of simplicial pairs commutes with the relative quotient. -/
theorem pairChainComplexMap_π {P Q : SSetPair.{0}} (f : P ⟶ Q) :
    SSet.chainComplexMap f.hom.right ZCoeff ≫ Q.chainComplexπ ZCoeff =
      P.chainComplexπ ZCoeff ≫ SSetPair.chainComplexMap f ZCoeff :=
  (pairChainsComparison f).comm₂₃

private def pairChainsCokernelIso (P : SSetPair.{0}) :
    P.chainComplex ZCoeff ≅ cokernel (SSet.chainComplexMap P.hom ZCoeff) :=
  (P.isColimitCokernelCoforkChainComplex ZCoeff).coconePointUniqueUpToIso (colimit.isColimit _)

@[reassoc (attr := simp)]
private theorem pairChainsCokernelIso_π (P : SSetPair.{0}) :
    P.chainComplexπ ZCoeff ≫ (pairChainsCokernelIso P).hom = cokernel.π _ :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (P.isColimitCokernelCoforkChainComplex ZCoeff) (colimit.isColimit _) WalkingParallelPair.one

/-- The singular-subcomplex model is the quotient of the actual singular
chains of X by the actual singular chains of the subspace A. -/
def integralRelativeSingularChainsSubspaceIso (X : TopCat.{0}) (A : Set X) :
    cokernel (subdivisionSingularMap ZCoeff (smallSubsetSpaceInclusion X A)) ≅
      integralRelativeSingularChains X A := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ZCoeff
  let e := singularSubsetChainIso ZCoeff X A
  let i := SSet.chainComplexMap (singularRelativePair X A).hom ZCoeff
  have he : subdivisionSingularMap ZCoeff (smallSubsetSpaceInclusion X A) = e.hom ≫ i := by
    change F.map (TopCat.toSSet.map (smallSubsetSpaceInclusion X A)) =
      F.map (singularSubsetIso X A).hom ≫ F.map (singularSubset X A).ι
    rw [← Functor.map_comp]
    rfl
  exact cokernelIsoOfEq he ≪≫ cokernelEpiComp e.hom i ≪≫
    (pairChainsCokernelIso (singularRelativePair X A)).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem integralRelativeSingularChainsSubspaceIso_π (X : TopCat.{0}) (A : Set X) :
    cokernel.π (subdivisionSingularMap ZCoeff (smallSubsetSpaceInclusion X A)) ≫
      (integralRelativeSingularChainsSubspaceIso X A).hom = (singularRelativePair X A).chainComplexπ ZCoeff := by
  apply (cancel_mono (pairChainsCokernelIso (singularRelativePair X A)).hom).1
  simp only [integralRelativeSingularChainsSubspaceIso, Iso.trans_hom, Category.assoc,
    π_comp_cokernelIsoOfEq_hom_assoc, cokernelEpiComp_hom, cokernel.π_desc_assoc,
    Iso.symm_hom, Iso.inv_hom_id, Category.comp_id, pairChainsCokernelIso_π]

/-- A pushout of simplicial pairs induces an isomorphism of their relative integral chains. -/
theorem pairChainComplexMap_isIso_of_isPushout {P Q : SSetPair.{0}} (f : P ⟶ Q)
    (hf : IsPushout P.hom f.hom.left f.hom.right Q.hom) :
    IsIso (SSetPair.chainComplexMap f ZCoeff) := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ZCoeff
  let : PreservesColimitsOfShape WalkingSpan F := simplicialChains_preservePushouts ZCoeff
  let sq := hf.map F
  let g := cokernel.map _ _ _ _ sq.w
  let : IsIso g := isIso_cokernel_map_of_isPushout sq
  have he : SSetPair.chainComplexMap f ZCoeff ≫ (pairChainsCokernelIso Q).hom =
      (pairChainsCokernelIso P).hom ≫ g := by
    apply (cancel_epi (P.chainComplexπ ZCoeff)).1
    rw [← Category.assoc, ← pairChainComplexMap_π, Category.assoc, pairChainsCokernelIso_π,
      ← Category.assoc, pairChainsCokernelIso_π]
    change F.map f.hom.right ≫ cokernel.π (F.map Q.hom) = cokernel.π (F.map P.hom) ≫ g
    dsimp only [g, cokernel.map]
    rw [cokernel.π_desc]
  let : IsIso (SSetPair.chainComplexMap f ZCoeff ≫ (pairChainsCokernelIso Q).hom) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (pairChainsCokernelIso Q).hom

private def smallRelativePair (X : TopCat.{0}) (A U V : Set X) : SSetPair.{0} :=
  SSetPair.of (homOfLE (inf_le_left :
    smallSingularSubset X U V ⊓ singularSubset X A ≤ smallSingularSubset X U V))

private def smallRelativePairToAll (X : TopCat.{0}) (A U V : Set X) :
    smallRelativePair X A U V ⟶ singularRelativePair X A :=
  SSetPair.homMk (homOfLE (inf_le_right :
    smallSingularSubset X U V ⊓ singularSubset X A ≤ singularSubset X A))
    (smallSingularSubset X U V).ι rfl

private theorem smallRelativePairToAll_quasiIso (X : TopCat.{0}) (A U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ) :
    QuasiIso (SSetPair.chainComplexMap (smallRelativePairToAll X A U V) ZCoeff) := by
  apply pairChainComplexMap_quasiIso
  · let U' : Set A := Subtype.val ⁻¹' U
    let V' : Set A := Subtype.val ⁻¹' V
    let K := smallSingularSubset X U V
    let e : (smallSingularSubset (TopCat.of A) U' V' : SSet) ≅
        ((K ⊓ singularSubset X A : (TopCat.toSSet.obj X).Subcomplex) : SSet) :=
      SSet.Subcomplex.eqToIso (smallSingularSubset_preimage_inclusion X A U V) ≪≫
        singularPreimageIso X A K
    let j := SSet.Subcomplex.homOfLE (inf_le_right : K ⊓ singularSubset X A ≤ singularSubset X A)
    have hcomm : e.hom ≫ j = (smallSingularSubset (TopCat.of A) U' V').ι ≫ (singularSubsetIso X A).hom := by
      ext n s
      rfl
    have hc' : U' ∪ V' = Set.univ := by
      change Subtype.val ⁻¹' U ∪ Subtype.val ⁻¹' V = _
      rw [← Set.preimage_union, hc, Set.preimage_univ]
    let F := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ZCoeff
    let : QuasiIso (F.map (smallSingularSubset (TopCat.of A) U' V').ι) :=
      smallSingularToAll_integral_quasiIso (TopCat.of A) U' V'
        (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) hc'
    change QuasiIso (F.map j)
    rw [← quasiIso_iff_comp_left (F.map e.hom) (F.map j)]
    rw [← Functor.map_comp, hcomm, Functor.map_comp]
    infer_instance
  · exact smallSingularToAll_integral_quasiIso X U V hU hV hc

private def coverRightToSmall (X : TopCat.{0}) (A U V : Set X) :
    singularRelativePair (TopCat.of V) (Subtype.val ⁻¹' A) ⟶ smallRelativePair X A U V := by
  let K := smallSingularSubset X U V
  let T := singularSubset X A
  let V₀ := singularSubset X V
  let e : (singularSubset (TopCat.of V) (Subtype.val ⁻¹' A) : SSet) ≅ ((T ⊓ V₀ : (TopCat.toSSet.obj X).Subcomplex) : SSet) :=
    SSet.Subcomplex.eqToIso (singularSubset_preimage_inclusion X V A) ≪≫ singularPreimageIso X V T
  have hv : V₀ ≤ K := le_sup_right
  have ht : T ⊓ V₀ ≤ K ⊓ T :=
    le_inf (inf_le_right.trans hv) inf_le_left
  refine SSetPair.homMk (e.hom ≫ homOfLE ht) ((singularSubsetIso X V).hom ≫ homOfLE hv) ?_
  ext n s
  rfl

private theorem coverRightToSmall_isPushout (X : TopCat.{0}) (A U V : Set X) (hUA : U ⊆ A) :
    IsPushout (singularRelativePair (TopCat.of V) (Subtype.val ⁻¹' A)).hom
      (coverRightToSmall X A U V).hom.left (coverRightToSmall X A U V).hom.right
      (smallRelativePair X A U V).hom := by
  let K := smallSingularSubset X U V
  let T := singularSubset X A
  let U₀ := singularSubset X U
  let V₀ := singularSubset X V
  have hu : U₀ ≤ K := le_sup_left
  have hv : V₀ ≤ K := le_sup_right
  have hUA' : U₀ ≤ T := singularSubset_mono X hUA
  have hs : V₀ ⊔ (K ⊓ T) = K :=
    le_antisymm (sup_le hv inf_le_left) (sup_le ((le_inf hu hUA').trans le_sup_right) le_sup_left)
  have hi : V₀ ⊓ (K ⊓ T) = T ⊓ V₀ := by
    rw [← inf_assoc, inf_eq_left.mpr hv, inf_comm]
  let sq : BicartSq (T ⊓ V₀) V₀ (K ⊓ T) K := ⟨hs, hi⟩
  let e : (singularSubset (TopCat.of V) (Subtype.val ⁻¹' A) : SSet) ≅ ((T ⊓ V₀ : (TopCat.toSSet.obj X).Subcomplex) : SSet) :=
    SSet.Subcomplex.eqToIso (singularSubset_preimage_inclusion X V A) ≪≫ singularPreimageIso X V T
  apply sq.isPushout.of_iso' e (singularSubsetIso X V) (Iso.refl _) (Iso.refl _)
  · ext n s
    rfl
  · ext n s
    rfl
  · ext n s
    rfl
  · simp only [Iso.refl_hom, Category.id_comp]
    rfl

private theorem coverRightToSmall_comp (X : TopCat.{0}) (A U V : Set X) :
    coverRightToSmall X A U V ≫ smallRelativePairToAll X A U V =
      singularRelativeInclusion X A V := by
  ext n s <;> rfl

/-- If U and V are an open cover and U lies in A, the actual inclusion of
the relative singular pair of V induces a quasi-isomorphism into (X,A). -/
theorem integralRelativeOpenCoverExcision_quasiIso (X : TopCat.{0}) (A U V : Set X)
    (hUA : U ⊆ A) (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ) :
    QuasiIso (SSetPair.chainComplexMap (singularRelativeInclusion X A V) ZCoeff) := by
  rw [← coverRightToSmall_comp X A U V]
  change QuasiIso (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ZCoeff).map _)
  rw [Functor.map_comp]
  let : IsIso (SSetPair.chainComplexMap (coverRightToSmall X A U V) ZCoeff) :=
    pairChainComplexMap_isIso_of_isPushout _ (coverRightToSmall_isPushout X A U V hUA)
  let : QuasiIso (SSetPair.chainComplexMap (smallRelativePairToAll X A U V) ZCoeff) :=
    smallRelativePairToAll_quasiIso X A U V hU hV hc
  infer_instance

/-- Classical excision for the actual integral relative singular chains.
The excised subset need only have closure contained in the interior of A. -/
theorem integralRelativeExcision_quasiIso (X : TopCat.{0}) (A Z : Set X)
    (hZ : closure Z ⊆ interior A) :
    QuasiIso (SSetPair.chainComplexMap (singularRelativeInclusion X A Zᶜ) ZCoeff) := by
  let U := interior A
  let V := (closure Z)ᶜ
  let Y := TopCat.of (Zᶜ : Set X)
  let A' : Set (Zᶜ : Set X) := Subtype.val ⁻¹' A
  let U' : Set (Zᶜ : Set X) := Subtype.val ⁻¹' U
  let V' : Set (Zᶜ : Set X) := Subtype.val ⁻¹' V
  have hc : U ∪ V = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ closure Z
    · exact Or.inl (hZ hx)
    · exact Or.inr hx
  have hc' : U' ∪ V' = Set.univ := by
    change Subtype.val ⁻¹' U ∪ Subtype.val ⁻¹' V = _
    rw [← Set.preimage_union, hc, Set.preimage_univ]
  have hUA : U ⊆ A := interior_subset
  have hU : IsOpen U := isOpen_interior
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hVZ : V ⊆ Zᶜ := fun _ hx hz => hx (subset_closure hz)
  let v : TopCat.of V' ⟶ TopCat.of V :=
    singularCoverSubspaceMap (smallSubsetSpaceInclusion X Zᶜ) (fun _ hx => hx)
  let vInv : TopCat.of V ⟶ TopCat.of V' :=
    TopCat.ofHom ⟨fun x => ⟨⟨x.1, hVZ x.2⟩, x.2⟩,
      (continuous_subtype_val.subtype_mk (fun x : V => hVZ x.2)).subtype_mk (fun x => x.2)⟩
  let e : singularRelativePair (TopCat.of V') (Subtype.val ⁻¹' A') ⟶
      singularRelativePair (TopCat.of V) (Subtype.val ⁻¹' A) :=
    singularRelativePairMap v (fun _ hx => hx)
  let eInv : singularRelativePair (TopCat.of V) (Subtype.val ⁻¹' A) ⟶
      singularRelativePair (TopCat.of V') (Subtype.val ⁻¹' A') :=
    singularRelativePairMap vInv (fun _ hx => hx)
  let : IsIso e := ⟨⟨eInv, by ext n s <;> rfl, by ext n s <;> rfl⟩⟩
  let j := singularRelativeInclusion Y A' V'
  let k := singularRelativeInclusion X A Zᶜ
  let l := singularRelativeInclusion X A V
  have hcomm : j ≫ k = e ≫ l := by
    ext n s <;> rfl
  let F := (SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ZCoeff
  let : QuasiIso (F.map j) :=
    integralRelativeOpenCoverExcision_quasiIso Y A' U' V'
      (Set.preimage_mono hUA) (hU.preimage continuous_subtype_val)
      (hV.preimage continuous_subtype_val) hc'
  let : QuasiIso (F.map l) :=
    integralRelativeOpenCoverExcision_quasiIso X A U V hUA hU hV hc
  change QuasiIso (F.map k)
  rw [← quasiIso_iff_comp_left (F.map j) (F.map k)]
  rw [← F.map_comp, hcomm, F.map_comp]
  infer_instance

/-- The classical excision isomorphism in every degree, with forward map
induced by the actual inclusion of pairs. -/
def integralRelativeExcisionHomologyIso (X : TopCat.{0}) (A Z : Set X)
    (hZ : closure Z ⊆ interior A) (n : ℕ) :
    integralRelativeSingularHomology (TopCat.of (Zᶜ : Set X)) (Subtype.val ⁻¹' A) n ≅
      integralRelativeSingularHomology X A n := by
  letI := integralRelativeExcision_quasiIso X A Z hZ
  exact asIso (SSetPair.homologyMap (singularRelativeInclusion X A Zᶜ) ZCoeff n)

@[simp]
theorem integralRelativeExcisionHomologyIso_hom (X : TopCat.{0}) (A Z : Set X)
    (hZ : closure Z ⊆ interior A) (n : ℕ) :
    (integralRelativeExcisionHomologyIso X A Z hZ n).hom =
      SSetPair.homologyMap (singularRelativeInclusion X A Zᶜ) ZCoeff n := rfl

end
end DaisyRips
