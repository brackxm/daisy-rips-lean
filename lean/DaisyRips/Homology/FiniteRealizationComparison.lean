/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.RealizationCoproductComparison
import DaisyRips.Homology.SimplexBoundaryDeformation
import DaisyRips.Homology.RelativeCellComparison
import DaisyRips.Homology.FiniteRealizationSkeleton
import DaisyRips.Topology.AttachmentOpenParts
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex Convexity Set
open SSet.relativeCellComplexOfMono
open scoped Simplicial ContinuousMap

namespace DaisyRips

noncomputable section

private abbrev ZCoeff := ModuleCat.of ℤ ℤ
private abbrev SimpChains := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ZCoeff
private abbrev SingChains := (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ZCoeff
private abbrev PairChains := (SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ZCoeff

private abbrev attachTop {X B : TopCat.{0}} {A : Set B} (i : C(A, X)) : TopCat.{0} :=
  TopCat.of (AttachmentPushout i (ContinuousMap.subtypeVal A))

private abbrev attachLeft {X B : TopCat.{0}} {A : Set B} (i : C(A, X)) : X ⟶ attachTop i :=
  TopCat.ofHom (attachmentPushoutInl i (ContinuousMap.subtypeVal A))

private abbrev attachRight {X B : TopCat.{0}} {A : Set B} (i : C(A, X)) : B ⟶ attachTop i :=
  TopCat.ofHom (attachmentPushoutInr i (ContinuousMap.subtypeVal A))

private def attachOld {X B : TopCat.{0}} {A : Set B} (i : C(A, X)) : Set (attachTop i) :=
  Set.range (attachLeft i).hom

private theorem attachmentRight_mapsTo_boundary {X B : TopCat.{0}} {A : Set B} (i : C(A, X)) :
    Set.MapsTo (attachRight i).hom A (attachOld i) := by
  intro b hb
  exact ⟨i ⟨b, hb⟩, Quot.sound (AttachmentGlue.glue (⟨b, hb⟩ : A))⟩

private def attachmentRelativePairMap {X B : TopCat.{0}} {A : Set B} (i : C(A, X)) :
    singularRelativePair B A ⟶ singularRelativePair (attachTop i) (attachOld i) :=
  singularRelativePairMap (attachRight i) (attachmentRight_mapsTo_boundary i)

/-- The attachment map induces a quasi-isomorphism on relative integral
singular chains if the closed boundary has a deforming open neighborhood.
The map attaching the boundary to the old piece is arbitrary. -/
theorem integralAttachmentRelativeMap_quasiIso {X B : TopCat.{0}} {A : Set B} (i : C(A, X))
    (hA : IsClosed A) (U : Set B) (hAU : A ⊆ U) (hU : IsOpen U)
    (H : C(unitInterval × B, B)) (hzero : ∀ b, H (0, b) = b)
    (hfix : ∀ (t : unitInterval) (a : A), H (t, a.val) = a.val)
    (hpres : ∀ (t : unitInterval) (b : U), H (t, b.val) ∈ U)
    (hone : ∀ b : U, H (1, b.val) ∈ A) :
    QuasiIso (PairChains.map (attachmentRelativePairMap i)) := by
  let Q := attachTop i
  let P := attachOld i
  let V : Set B := Aᶜ
  let W : Set Q := attachmentOpenNeighborhood i U
  let Z : Set Q := Set.range (fun b : V => attachRight i b.val)
  have hV : IsOpen V := hA.isOpen_compl
  have hW : IsOpen W := attachmentOpenNeighborhood_isOpen i U hAU hU
  have hZ : IsOpen Z := (attachmentInterior_isOpenEmbedding i hA).isOpen_range
  have hPW : P ⊆ W := Set.subset_union_left
  have hUV : U ∪ V = Set.univ := by
    apply Set.eq_univ_of_forall
    intro b
    by_cases h : b ∈ A
    · exact Or.inl (hAU h)
    · exact Or.inr h
  have hWZ : W ∪ Z = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    refine Quot.inductionOn q ?_
    rintro (x | b)
    · exact Or.inl (hPW ⟨x, rfl⟩)
    · by_cases hb : b ∈ A
      · exact Or.inl (hPW (attachmentRight_mapsTo_boundary i hb))
      · exact Or.inr ⟨⟨b, hb⟩, rfl⟩
  let hAU' : Set.MapsTo (𝟙 B : B ⟶ B).hom A U := hAU
  let hPW' : Set.MapsTo (𝟙 Q : Q ⟶ Q).hom P W := hPW
  have hAUQ : QuasiIso (SingChains.map (singularCoverSubspaceMap (𝟙 B) hAU')) := by
    let e := subspaceDeformationHomotopyEquiv hAU H hzero hfix hpres hone
    change QuasiIso (SingChains.map (TopCat.ofHom e.toFun))
    exact (singularChainHomotopyEquivOfHomotopyEquiv ZCoeff e).quasiIso_hom
  have hPWQ : QuasiIso (SingChains.map (singularCoverSubspaceMap (𝟙 Q) hPW')) := by
    let e := attachmentNeighborhoodHomotopyEquiv i U H hzero hfix hpres hone
    change QuasiIso (SingChains.map (TopCat.ofHom e.toFun))
    exact (singularChainHomotopyEquivOfHomotopyEquiv ZCoeff e).quasiIso_hom
  let e : V ≃ₜ Z := attachmentInteriorHomeomorph i hA
  have hUW : Set.MapsTo (attachRight i).hom U W := fun b hb => Or.inr ⟨b, hb, rfl⟩
  exact integralRelativePairMap_quasiIso_of_openCovers (attachRight i) hAU hPW
    (attachmentRight_mapsTo_boundary i) hUW hU hV hUV hW hZ hWZ hAUQ hPWQ e
    (fun _ => rfl) (fun b => (attachmentRight_mem_neighborhood i U hAU b.val).symm)

private abbrev CellSpace (I : Type) (n : ℕ) := Σ _ : I, StdSimplex ℝ (Fin (n + 1))

private def cellSpaceBoundary (I : Type) (n : ℕ) : Set (CellSpace I n) :=
  {p | p.2 ∈ simplexCoordinateBoundary n}

private def cellSpaceCollar (I : Type) (n : ℕ) (ε : ℝ) : Set (CellSpace I n) :=
  {p | p.2 ∈ simplexCoordinateBoundaryCollar n ε}

private theorem cellSpaceBoundary_isClosed (I : Type) (n : ℕ) :
    IsClosed (cellSpaceBoundary I n) :=
  isClosed_sigma_iff.mpr (fun _ => simplexCoordinateBoundary_isClosed n)

private def cellSpaceDeformation (I : Type) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε < 1 / ((n + 1 : ℕ) : ℝ)) : C(unitInterval × CellSpace I n, CellSpace I n) where
  toFun p := ⟨p.2.1, simplexCoordinateBoundaryDeformation n hε hε' (p.1, p.2.2)⟩
  continuous_toFun := by
    let H := simplexCoordinateBoundaryDeformation n hε hε'
    let F : (Σ _ : I, StdSimplex ℝ (Fin (n+1)) × unitInterval) → CellSpace I n :=
      fun p => ⟨p.1, H p.2.swap⟩
    change Continuous (F ∘ Homeomorph.sigmaProdDistrib ∘ Prod.swap)
    have hF : Continuous F := by
      apply continuous_sigma
      intro j
      change Continuous (fun x : StdSimplex ℝ (Fin (n + 1)) × unitInterval =>
        (⟨j, H x.swap⟩ : CellSpace I n))
      exact (continuous_sigmaMk (i := j)).comp (H.continuous.comp continuous_swap)
    exact hF.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)

private theorem cellSpaceAttachmentRelativeMap_quasiIso {X : TopCat.{0}} (I : Type) (n : ℕ)
    (i : C(cellSpaceBoundary I n, X)) :
    QuasiIso (PairChains.map (attachmentRelativePairMap (X := X) (B := TopCat.of (CellSpace I n))
      (A := cellSpaceBoundary I n) i)) := by
  let ε := 1 / (2 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : ε < 1 / ((n + 1 : ℕ) : ℝ) := by
    dsimp [ε]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [show (0 : ℝ) < ((n+1 : ℕ) : ℝ) by positivity])
  apply integralAttachmentRelativeMap_quasiIso (X := X) (B := TopCat.of (CellSpace I n))
    (A := cellSpaceBoundary I n) i (cellSpaceBoundary_isClosed I n)
    (cellSpaceCollar I n ε) (fun _ hp => simplexCoordinateBoundary_subset_collar n hε hp)
    (isOpen_sigma_iff.mpr (fun _ => simplexCoordinateBoundaryCollar_isOpen n ε))
    (cellSpaceDeformation I n hε.le hε')
  · rintro ⟨j, b⟩
    change (⟨j, simplexCoordinateBoundaryDeformation n hε.le hε' (0, b)⟩ : CellSpace I n) =
      (⟨j, b⟩ : CellSpace I n)
    rw [simplexCoordinateBoundaryDeformation_zero]
  · rintro t ⟨⟨j, b⟩, hb⟩
    change (⟨j, simplexCoordinateBoundaryDeformation n hε.le hε' (t, b)⟩ : CellSpace I n) =
      (⟨j, b⟩ : CellSpace I n)
    rw [simplexCoordinateBoundaryDeformation_fixed n hε.le hε' t (⟨b, hb⟩ : simplexCoordinateBoundary n)]
  · intro t b
    exact simplexCoordinateBoundaryDeformation_mem_collar n hε.le hε' t ⟨b.val.2, b.prop⟩
  · intro b
    exact simplexCoordinateBoundaryDeformation_one n hε.le hε' ⟨b.val.2, b.prop⟩

private def realizationSigmaIso {I : Type} (S : I → SSet.{0}) (T : I → TopCat.{0})
    (e : ∀ i, SSet.toTop.obj (S i) ≅ T i) :
    SSet.toTop.obj (∐ S) ≅ TopCat.of (Σ i, T i) :=
  PreservesCoproduct.iso SSet.toTop S ≪≫ Limits.Sigma.mapIso e ≪≫ TopCat.sigmaIsoSigma T

@[reassoc]
private theorem realizationSigmaIso_ι {I : Type} (S : I → SSet.{0}) (T : I → TopCat.{0})
    (e : ∀ i, SSet.toTop.obj (S i) ≅ T i) (i : I) :
    SSet.toTop.map (Limits.Sigma.ι S i) ≫ (realizationSigmaIso S T e).hom = (e i).hom ≫ TopCat.sigmaι T i := by
  have h : SSet.toTop.map (Limits.Sigma.ι S i) ≫ (PreservesCoproduct.iso SSet.toTop S).hom =
      Limits.Sigma.ι (fun j => SSet.toTop.obj (S j)) i := by
    apply (cancel_mono (PreservesCoproduct.iso SSet.toTop S).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, PreservesCoproduct.inv_hom,
      ι_comp_sigmaComparison]
  simp only [realizationSigmaIso, Iso.trans_hom, reassoc_of% h,
    Limits.Sigma.ι_mapIso_hom_assoc, TopCat.sigmaIsoSigma_hom_ι]

private def sigmaBoundaryHomeomorph (I : Type) [Finite I] (n : ℕ) :
    (Σ _ : I, simplexCoordinateBoundary n) ≃ₜ cellSpaceBoundary I n := by
  let e : (Σ _ : I, simplexCoordinateBoundary n) ≃ cellSpaceBoundary I n :=
    { toFun := fun ⟨i, x⟩ => ⟨⟨i, x.val⟩, x.prop⟩
      invFun := fun x => ⟨x.val.1, ⟨x.val.2, x.prop⟩⟩
      left_inv := by rintro ⟨i, x⟩; rfl
      right_inv := by rintro ⟨⟨i, x⟩, hx⟩; rfl }
  letI : CompactSpace (simplexCoordinateBoundary n) :=
    isCompact_iff_compactSpace.mp (simplexCoordinateBoundary_isClosed n).isCompact
  have h : Continuous e := by
    apply continuous_sigma
    intro i
    change Continuous (fun a : simplexCoordinateBoundary n =>
      (⟨⟨i, a.val⟩, a.prop⟩ : cellSpaceBoundary I n))
    have hi : Continuous (fun x : StdSimplex ℝ (Fin (n + 1)) => (⟨i, x⟩ : CellSpace I n)) :=
      @continuous_sigmaMk I (fun _ => StdSimplex ℝ (Fin (n + 1))) (fun _ => inferInstance) i
    exact (hi.comp continuous_subtype_val).subtype_mk _
  exact e.toHomeomorphOfContinuousClosed h h.isClosedMap

private abbrev simplexFamily (I : Type) (n : ℕ) : I → SSet.{0} := fun _ => Δ[n]
private abbrev boundaryFamily (I : Type) (n : ℕ) : I → SSet.{0} := fun _ => ∂Δ[n]
private abbrev boundaryFamilyInclusion (I : Type) (n : ℕ) :
    (∐ boundaryFamily I n) ⟶ ∐ simplexFamily I n :=
  Limits.Sigma.map (fun _ : I => ∂Δ[n].ι)

private def cellSpaceRealizationIso (I : Type) (n : ℕ) :
    SSet.toTop.obj (∐ simplexFamily I n) ≅ TopCat.of (CellSpace I n) :=
  realizationSigmaIso (simplexFamily I n)
    (fun _ => TopCat.of (StdSimplex ℝ (Fin (n+1))))
    (fun _ => TopCat.isoOfHomeo ⦋n⦌.toTopHomeo)

private def cellBoundaryRealizationIso (I : Type) [Finite I] (n : ℕ) :
    SSet.toTop.obj (∐ boundaryFamily I n) ≅ TopCat.of (cellSpaceBoundary I n) :=
  realizationSigmaIso (boundaryFamily I n) (fun _ => TopCat.of (simplexCoordinateBoundary n))
    (fun _ => TopCat.isoOfHomeo (simplexBoundaryCoordinatesHomeomorph n)) ≪≫
      TopCat.isoOfHomeo (sigmaBoundaryHomeomorph I n)

private theorem cellBoundaryRealizationIso_inclusion (I : Type) [Finite I] (n : ℕ) :
    SSet.toTop.map (boundaryFamilyInclusion I n) ≫ (cellSpaceRealizationIso I n).hom =
      (cellBoundaryRealizationIso I n).hom ≫ smallSubsetSpaceInclusion (TopCat.of (CellSpace I n)) (cellSpaceBoundary I n) := by
  apply (isColimitOfHasCoproductOfPreservesColimit SSet.toTop (boundaryFamily I n)).hom_ext
  rintro ⟨i⟩
  change SSet.toTop.map (Limits.Sigma.ι (boundaryFamily I n) i) ≫
      SSet.toTop.map (boundaryFamilyInclusion I n) ≫ (cellSpaceRealizationIso I n).hom =
    SSet.toTop.map (Limits.Sigma.ι (boundaryFamily I n) i) ≫
      (cellBoundaryRealizationIso I n).hom ≫ smallSubsetSpaceInclusion (TopCat.of (CellSpace I n)) (cellSpaceBoundary I n)
  unfold boundaryFamilyInclusion cellSpaceRealizationIso cellBoundaryRealizationIso
  rw [← Category.assoc, ← Functor.map_comp, Limits.Sigma.ι_map, Functor.map_comp,
    Category.assoc, realizationSigmaIso_ι]
  simp only [Iso.trans_hom, Category.assoc, realizationSigmaIso_ι_assoc]
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  have h := simplexBoundaryCoordinatesHomeomorph_apply_coe n x
  change (⟨i, simplexSubcomplexCoordinates (∂Δ[n]) x⟩ : CellSpace I n) =
    (⟨i, (simplexBoundaryCoordinatesHomeomorph n x).val⟩ : CellSpace I n)
  exact congrArg (fun y => (⟨i, y⟩ : CellSpace I n)) h.symm

private abbrev realizedCellAttachingMap {A : SSet.{0}} {I : Type} [Finite I] {n : ℕ}
    (f : (∐ boundaryFamily I n) ⟶ A) : C(cellSpaceBoundary I n, SSet.toTop.obj A) :=
  ((cellBoundaryRealizationIso I n).inv ≫ SSet.toTop.map f).hom

private abbrev realizedCellAttachment {A : SSet.{0}} {I : Type} [Finite I] {n : ℕ}
    (f : (∐ boundaryFamily I n) ⟶ A) : TopCat :=
  attachTop (X := SSet.toTop.obj A) (B := TopCat.of (CellSpace I n))
    (A := cellSpaceBoundary I n) (realizedCellAttachingMap f)

private abbrev realizedCellAttachmentLeft {A : SSet.{0}} {I : Type} [Finite I] {n : ℕ}
    (f : (∐ boundaryFamily I n) ⟶ A) : SSet.toTop.obj A ⟶ realizedCellAttachment f :=
  attachLeft (X := SSet.toTop.obj A) (B := TopCat.of (CellSpace I n))
    (A := cellSpaceBoundary I n) (realizedCellAttachingMap f)

private abbrev realizedCellAttachmentRight {A : SSet.{0}} {I : Type} [Finite I] {n : ℕ}
    (f : (∐ boundaryFamily I n) ⟶ A) : TopCat.of (CellSpace I n) ⟶ realizedCellAttachment f :=
  attachRight (X := SSet.toTop.obj A) (B := TopCat.of (CellSpace I n))
    (A := cellSpaceBoundary I n) (realizedCellAttachingMap f)

private theorem topologicalCellPushout {A : SSet.{0}} {I : Type} [Finite I] {n : ℕ}
    (f : (∐ boundaryFamily I n) ⟶ A) :
    IsPushout (SSet.toTop.map f) (SSet.toTop.map (boundaryFamilyInclusion I n))
      (realizedCellAttachmentLeft f)
      ((cellSpaceRealizationIso I n).hom ≫ realizedCellAttachmentRight f) := by
  let eI := cellBoundaryRealizationIso I n
  let eB := cellSpaceRealizationIso I n
  let inc := smallSubsetSpaceInclusion (TopCat.of (CellSpace I n)) (cellSpaceBoundary I n)
  let i := realizedCellAttachingMap f
  have hIB := cellBoundaryRealizationIso_inclusion I n
  apply (attachmentPushout_isPushout (TopCat.ofHom i) inc).of_iso
    eI.symm (Iso.refl _) eB.symm (Iso.refl _)
  · change (eI.inv ≫ SSet.toTop.map f) ≫ 𝟙 _ = eI.inv ≫ SSet.toTop.map f
    simp
  · change inc ≫ eB.inv = eI.inv ≫ SSet.toTop.map (boundaryFamilyInclusion I n)
    apply (cancel_mono eB.hom).mp
    have hIB' : SSet.toTop.map (boundaryFamilyInclusion I n) ≫ eB.hom = eI.hom ≫ inc := hIB
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hIB']
    simp
  · change realizedCellAttachmentLeft f = 𝟙 _ ≫ realizedCellAttachmentLeft f
    simp
  · change realizedCellAttachmentRight f ≫ 𝟙 _ =
      eB.inv ≫ eB.hom ≫ realizedCellAttachmentRight f
    simp

private def cellAttachmentRealizationIso {A K : SSet.{0}} {I : Type} [Finite I] {n : ℕ}
    {f : (∐ boundaryFamily I n) ⟶ A} {j : A ⟶ K} {k : (∐ simplexFamily I n) ⟶ K}
    (hp : IsPushout f (boundaryFamilyInclusion I n) j k) :
    SSet.toTop.obj K ≅ realizedCellAttachment f :=
  (hp.map SSet.toTop).isColimit.coconePointUniqueUpToIso (topologicalCellPushout f).isColimit

private theorem cellAttachmentRealizationIso_old {A K : SSet.{0}} {I : Type} [Finite I] {n : ℕ}
    {f : (∐ boundaryFamily I n) ⟶ A} {j : A ⟶ K} {k : (∐ simplexFamily I n) ⟶ K}
    (hp : IsPushout f (boundaryFamilyInclusion I n) j k) :
    SSet.toTop.map j ≫ (cellAttachmentRealizationIso hp).hom = realizedCellAttachmentLeft f :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (hp.map SSet.toTop).isColimit
    (topologicalCellPushout f).isColimit WalkingSpan.left

private theorem cellAttachmentRealizationIso_new {A K : SSet.{0}} {I : Type} [Finite I] {n : ℕ}
    {f : (∐ boundaryFamily I n) ⟶ A} {j : A ⟶ K} {k : (∐ simplexFamily I n) ⟶ K}
    (hp : IsPushout f (boundaryFamilyInclusion I n) j k) :
    SSet.toTop.map k ≫ (cellAttachmentRealizationIso hp).hom =
      (cellSpaceRealizationIso I n).hom ≫ realizedCellAttachmentRight f :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (hp.map SSet.toTop).isColimit
    (topologicalCellPushout f).isColimit WalkingSpan.right

private theorem realizationCellAttachment_isClosedEmbedding {A K : SSet.{0}} {I : Type} [Finite I]
    {n : ℕ} {f : (∐ boundaryFamily I n) ⟶ A} {j : A ⟶ K} {k : (∐ simplexFamily I n) ⟶ K}
    (hp : IsPushout f (boundaryFamilyInclusion I n) j k) :
    Topology.IsClosedEmbedding (SSet.toTop.map j).hom := by
  let e := cellAttachmentRealizationIso hp
  apply ((TopCat.homeoOfIso e).isClosedEmbedding.of_comp_iff).mp
  change Topology.IsClosedEmbedding (SSet.toTop.map j ≫ e.hom).hom
  rw [cellAttachmentRealizationIso_old hp]
  exact attachmentOld_isClosedEmbedding _ (cellSpaceBoundary_isClosed I n)

private def realizedPairComparison {P : SSetPair.{0}} {X : TopCat.{0}} {A : Set X}
    (a : SSet.toTop.obj P.left ⟶ TopCat.of A) (b : SSet.toTop.obj P.right ⟶ X)
    (h : SSet.toTop.map P.hom ≫ b = a ≫ smallSubsetSpaceInclusion X A) :
    P ⟶ singularRelativePair X A :=
  SSetPair.homMk (X := P) (Y := singularRelativePair X A)
    (sSetTopAdj.homEquiv P.left (TopCat.of A) a ≫ (singularSubsetIso X A).hom)
    (sSetTopAdj.homEquiv P.right X b) (by
      change (sSetTopAdj.homEquiv P.left (TopCat.of A) a ≫ (singularSubsetIso X A).hom) ≫
        (singularSubset X A).ι = P.hom ≫ sSetTopAdj.homEquiv P.right X b
      rw [Category.assoc, show (singularSubsetIso X A).hom ≫ (singularSubset X A).ι =
        TopCat.toSSet.map (smallSubsetSpaceInclusion X A) from rfl,
        ← Adjunction.homEquiv_naturality_right, ← h, Adjunction.homEquiv_naturality_left]
      rfl)

private theorem realizedAbsoluteComparison_iso_quasiIso {S : SSet.{0}} {X : TopCat.{0}}
    (e : SSet.toTop.obj S ≅ X) (hS : QuasiIso (realizationSingularComparison ZCoeff S)) :
    QuasiIso (SimpChains.map (sSetTopAdj.homEquiv S X e.hom)) := by
  rw [Adjunction.homEquiv_unit, SimpChains.map_comp]
  exact quasiIso_comp _ _ (hφ := hS) (hφ' := quasiIso_of_isIso _)

private theorem realizedPairComparison_left_quasiIso {P : SSetPair.{0}} {X : TopCat.{0}} {A : Set X}
    (a : SSet.toTop.obj P.left ≅ TopCat.of A) (b : SSet.toTop.obj P.right ⟶ X)
    (h : SSet.toTop.map P.hom ≫ b = a.hom ≫ smallSubsetSpaceInclusion X A)
    (ha : QuasiIso (realizationSingularComparison ZCoeff P.left)) :
    QuasiIso (SimpChains.map (realizedPairComparison a.hom b h).hom.left) := by
  change QuasiIso (SimpChains.map (sSetTopAdj.homEquiv P.left (TopCat.of A) a.hom ≫
    (singularSubsetIso X A).hom))
  rw [SimpChains.map_comp]
  exact quasiIso_comp _ _ (hφ := realizedAbsoluteComparison_iso_quasiIso a ha)
    (hφ' := quasiIso_of_isIso _)

set_option maxHeartbeats 850000 in
/-- The canonical realization comparison passes across the pushout attaching a
finite family of standard simplices along their boundary inclusions. -/
theorem realizationComparison_quasiIso_of_cellAttachment (I : Type) [Finite I] (n : ℕ)
    {A K : SSet.{0}} {f : (∐ boundaryFamily I n) ⟶ A}
    {j : A ⟶ K} {k : (∐ simplexFamily I n) ⟶ K}
    (hp : IsPushout f (boundaryFamilyInclusion I n) j k)
    (hA : QuasiIso (realizationSingularComparison ZCoeff A)) :
    QuasiIso (realizationSingularComparison ZCoeff K) := by
  let l := boundaryFamilyInclusion I n
  have : Mono l := inferInstanceAs (Mono (Limits.Sigma.map (fun _ : I => ∂Δ[n].ι)))
  have : Mono j := MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (P := MorphismProperty.monomorphisms SSet.{0}) hp inferInstance
  let sPair : SSetPair.of l ⟶ SSetPair.of j := SSetPair.homMk f k hp.w
  have : IsIso (PairChains.map sPair) := pairChainComplexMap_isIso_of_isPushout sPair hp.flip
  let eI := cellBoundaryRealizationIso I n
  let eB := cellSpaceRealizationIso I n
  have hIB := cellBoundaryRealizationIso_inclusion I n
  let i := realizedCellAttachingMap f
  let Q := realizedCellAttachment f
  let P : Set Q := Set.range (realizedCellAttachmentLeft f).hom
  let eK := cellAttachmentRealizationIso hp
  let eA : SSet.toTop.obj A ≅ TopCat.of P := TopCat.isoOfHomeo
    (attachmentOld_isClosedEmbedding i (cellSpaceBoundary_isClosed I n)).isEmbedding.toHomeomorph
  have hKP : SSet.toTop.map j ≫ eK.hom = eA.hom ≫ smallSubsetSpaceInclusion Q P := cellAttachmentRealizationIso_old hp
  let pK := realizedPairComparison (P := SSetPair.of j) eA.hom eK.hom hKP
  let pB := realizedPairComparison (P := SSetPair.of l) (X := TopCat.of (CellSpace I n))
    (A := cellSpaceBoundary I n) eI.hom eB.hom hIB
  let pT : singularRelativePair (TopCat.of (CellSpace I n)) (cellSpaceBoundary I n) ⟶
      singularRelativePair Q P :=
    attachmentRelativePairMap (X := SSet.toTop.obj A) (B := TopCat.of (CellSpace I n))
      (A := cellSpaceBoundary I n) i
  have hPair : sPair ≫ pK = pB ≫ pT := by
    apply simplicialPair_hom_ext_right
    change k ≫ sSetTopAdj.homEquiv K Q eK.hom =
      sSetTopAdj.homEquiv (∐ simplexFamily I n) _ eB.hom ≫ TopCat.toSSet.map (realizedCellAttachmentRight f)
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right, cellAttachmentRealizationIso_new hp]
  have : QuasiIso (PairChains.map pT) := cellSpaceAttachmentRelativeMap_quasiIso I n i
  have hbL : QuasiIso (SimpChains.map pB.hom.left) :=
    realizedPairComparison_left_quasiIso (P := SSetPair.of l) (X := TopCat.of (CellSpace I n))
      (A := cellSpaceBoundary I n) eI eB.hom hIB
      (realizationBoundaryCoproductComparison_quasiIso (fun _ : I => n))
  have hbR : QuasiIso (SimpChains.map pB.hom.right) :=
    realizedAbsoluteComparison_iso_quasiIso (S := ∐ simplexFamily I n)
      (X := TopCat.of (CellSpace I n)) eB
      (realizationSimplexCoproductComparison_quasiIso ZCoeff (fun _ : I => n))
  have : QuasiIso (PairChains.map pB) := pairChainComplexMap_quasiIso pB hbL hbR
  have hK : QuasiIso (PairChains.map pK) := by
    apply (quasiIso_iff_comp_left (PairChains.map sPair) (PairChains.map pK)).mp
    rw [← PairChains.map_comp, hPair, PairChains.map_comp]
    exact quasiIso_comp (PairChains.map pB) (PairChains.map pT)
  have hLeft : QuasiIso (SimpChains.map pK.hom.left) :=
    realizedPairComparison_left_quasiIso (P := SSetPair.of j) (X := Q) (A := P) eA eK.hom hKP hA
  have : QuasiIso (pairChainsComparison pK).τ₁ := hLeft
  have : QuasiIso (pairChainsComparison pK).τ₃ := hK
  have h := chainShortExact_middle_quasiIso (pairChainsComparison pK)
    ((SSetPair.of j).shortExact_chainComplexShortComplex ZCoeff)
    ((singularRelativePair Q P).shortExact_chainComplexShortComplex ZCoeff)
  change QuasiIso (SimpChains.map (sSetTopAdj.homEquiv K Q eK.hom)) at h
  rw [Adjunction.homEquiv_unit, SimpChains.map_comp] at h
  exact (quasiIso_iff_comp_right _ (SingChains.map eK.hom)).mp h

/-- The canonical map from simplicial chains to the singular chains of the
actual realization is an integral quasi-isomorphism for every finite
simplicial set, including simplicial sets with repeated boundary faces. -/
theorem realizationFiniteComparison_quasiIso (X : SSet.{0}) [X.Finite] :
    QuasiIso (realizationSingularComparison ZCoeff X) := by
  apply realizationFiniteComparison_quasiIso_of_cellAttachment X
  intro I _ n A K f j k hp hA
  exact realizationComparison_quasiIso_of_cellAttachment I n hp hA

/-- The finite simplicial realization comparison induces the canonical
isomorphism on integral homology in every degree. -/
def realizationFiniteComparisonHomologyIso (X : SSet.{0}) [X.Finite] (k : ℕ) :
    (X.chainComplex ZCoeff).homology k ≅ (SingChains.obj (SSet.toTop.obj X)).homology k := by
  letI := realizationFiniteComparison_quasiIso X
  letI : IsIso (homologyMap (realizationSingularComparison ZCoeff X) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
  exact asIso (homologyMap (realizationSingularComparison ZCoeff X) k)

private abbrev relativeSkeletonInclusion {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ) :
    X ⟶ (SSet.skeletonOfMono f d : SSet) :=
  SSet.Subcomplex.toRange f ≫ SSet.Subcomplex.homOfLE le_sup_left

/-- A monomorphism into a finite simplicial set realizes as a closed
embedding. The relative skeletal filtration expresses it as a finite
composition of inclusions of old pieces in cell attachments. -/
theorem finiteSimplicialRealization_isClosedEmbedding {X Y : SSet.{0}} [Y.Finite]
    (f : X ⟶ Y) [Mono f] : Topology.IsClosedEmbedding (SSet.toTop.map f).hom := by
  have h (d : ℕ) : Topology.IsClosedEmbedding (SSet.toTop.map (relativeSkeletonInclusion f d)).hom := by
    induction d with
    | zero =>
      let g : (SSet.Subcomplex.range f : SSet) ⟶ (SSet.skeletonOfMono f 0 : SSet) :=
        SSet.Subcomplex.homOfLE le_sup_left
      have : IsIso g := by
        refine ⟨⟨SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero f).le, ?_, ?_⟩⟩
        · apply (cancel_mono (SSet.Subcomplex.range f).ι).mp
          rfl
        · apply (cancel_mono (SSet.skeletonOfMono f 0).ι).mp
          rfl
      exact (TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (SSet.Subcomplex.toRange f ≫ g)))).isClosedEmbedding
    | succ d ih =>
      let := finiteRelativeSimplicialCells f d
      have hs := realizationCellAttachment_isClosedEmbedding (isPushout f d)
      have he : relativeSkeletonInclusion f (d+1) = relativeSkeletonInclusion f d ≫ r f d := by
        rfl
      rw [he, Functor.map_comp]
      exact hs.comp ih
  obtain ⟨d, hd⟩ := Y.hasDimensionLT_of_finite
  let : Y.HasDimensionLT d := hd
  have htop : SSet.skeletonOfMono f d = ⊤ := by
    change SSet.Subcomplex.range f ⊔ Y.skeleton d = _
    rw [simplicialSkeleton_eq_top_of_hasDimensionLT Y d, sup_top_eq]
  let e : (SSet.skeletonOfMono f d : SSet) ≅ Y := SSet.Subcomplex.eqToIso htop ≪≫ SSet.Subcomplex.topIso Y
  have hehom : e.hom = (SSet.skeletonOfMono f d).ι := by
    simp [e]
  have he : relativeSkeletonInclusion f d ≫ e.hom = f := by
    rw [hehom]
    rfl
  rw [← he, Functor.map_comp]
  exact (TopCat.homeoOfIso (SSet.toTop.mapIso e)).isClosedEmbedding.comp (h d)

/-- The subspace in the realized finite simplicial pair is the image of its
actual realized inclusion. -/
def finiteSimplicialRealizedSubspace (P : SSetPair.{0}) : Set (SSet.toTop.obj P.right) :=
  Set.range (SSet.toTop.map P.hom).hom

private def finiteSimplicialRealizedSubspaceIso (P : SSetPair.{0}) [P.right.Finite] :
    SSet.toTop.obj P.left ≅ TopCat.of (finiteSimplicialRealizedSubspace P) :=
  TopCat.isoOfHomeo (finiteSimplicialRealization_isClosedEmbedding (X := P.left) (Y := P.right) P.hom).isEmbedding.toHomeomorph

/-- The realization unit as a map from a finite simplicial pair to its singular pair. -/
def finiteSimplicialRealizationComparisonPairMap (P : SSetPair.{0}) [P.right.Finite] :
    P ⟶ singularRelativePair (SSet.toTop.obj P.right) (finiteSimplicialRealizedSubspace P) :=
  realizedPairComparison (P := P) (finiteSimplicialRealizedSubspaceIso P).hom
    (𝟙 (SSet.toTop.obj P.right)) (by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      rfl)

/-- The genuine relative chain comparison for a finite simplicial pair. -/
def finiteSimplicialRealizationRelativeComparison (P : SSetPair.{0}) [P.right.Finite] :
    P.chainComplex ZCoeff ⟶ integralRelativeSingularChains (SSet.toTop.obj P.right)
      (finiteSimplicialRealizedSubspace P) :=
  PairChains.map (finiteSimplicialRealizationComparisonPairMap P)

/-- The finite pair comparison is a quasi-isomorphism on integral relative chains. -/
theorem finiteSimplicialRealizationRelativeComparison_quasiIso (P : SSetPair.{0}) [P.right.Finite] :
    QuasiIso (finiteSimplicialRealizationRelativeComparison P) := by
  let : P.left.Finite := SSet.finite_of_mono (X := P.left) (Y := P.right) P.hom
  let e := finiteSimplicialRealizedSubspaceIso P
  have he : SSet.toTop.map P.hom ≫ 𝟙 _ = e.hom ≫
      smallSubsetSpaceInclusion _ (finiteSimplicialRealizedSubspace P) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  exact pairChainComplexMap_quasiIso (finiteSimplicialRealizationComparisonPairMap P)
    (realizedPairComparison_left_quasiIso e (𝟙 _) he (realizationFiniteComparison_quasiIso P.left))
    (by
      change QuasiIso (SimpChains.map (sSetTopAdj.homEquiv P.right (SSet.toTop.obj P.right) (𝟙 _)))
      exact realizedAbsoluteComparison_iso_quasiIso (Iso.refl _)
        (realizationFiniteComparison_quasiIso P.right))

/-- The canonical integral relative homology isomorphism for a finite simplicial pair. -/
def finiteSimplicialRealizationRelativeHomologyIso (P : SSetPair.{0}) [P.right.Finite] (k : ℕ) :
    P.homology ZCoeff k ≅ integralRelativeSingularHomology (SSet.toTop.obj P.right)
      (finiteSimplicialRealizedSubspace P) k := by
  letI := finiteSimplicialRealizationRelativeComparison_quasiIso P
  letI : IsIso (homologyMap (finiteSimplicialRealizationRelativeComparison P) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
  exact asIso (homologyMap (finiteSimplicialRealizationRelativeComparison P) k)

private theorem finiteSimplicialRealizationComparisonPairMap_right (P : SSetPair.{0})
    [P.right.Finite] :
    (finiteSimplicialRealizationComparisonPairMap P).hom.right = sSetTopAdj.unit.app P.right := by
  change sSetTopAdj.homEquiv P.right (SSet.toTop.obj P.right) (𝟙 _) = _
  exact sSetTopAdj.homEquiv_id P.right

/-- The realization of a map of simplicial pairs sends the realized subspace
of the source into the realized subspace of the target. -/
theorem finiteSimplicialRealizedSubspace_mapsTo {P Q : SSetPair.{0}} (f : P ⟶ Q) :
    Set.MapsTo (SSet.toTop.map f.hom.right).hom
      (finiteSimplicialRealizedSubspace P) (finiteSimplicialRealizedSubspace Q) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨SSet.toTop.map f.hom.left x, ?_⟩
  have hw : f.hom.left ≫ Q.hom = P.hom ≫ f.hom.right := by
    simpa only [Functor.id_map] using f.hom.w
  have hm := SSet.toTop.congr_map hw
  simp only [Functor.map_comp] at hm
  exact congrArg (fun g : SSet.toTop.obj P.left ⟶ SSet.toTop.obj Q.right => g x) hm

private theorem finiteSimplicialRealizationComparisonPairMap_naturality {P Q : SSetPair.{0}}
    [P.right.Finite] [Q.right.Finite] (f : P ⟶ Q) :
    f ≫ finiteSimplicialRealizationComparisonPairMap Q =
      finiteSimplicialRealizationComparisonPairMap P ≫
        singularRelativePairMap (SSet.toTop.map f.hom.right)
          (finiteSimplicialRealizedSubspace_mapsTo f) := by
  apply simplicialPair_hom_ext_right
  change f.hom.right ≫ (finiteSimplicialRealizationComparisonPairMap Q).hom.right =
    (finiteSimplicialRealizationComparisonPairMap P).hom.right ≫
      TopCat.toSSet.map (SSet.toTop.map f.hom.right)
  rw [finiteSimplicialRealizationComparisonPairMap_right,
    finiteSimplicialRealizationComparisonPairMap_right]
  exact sSetTopAdj.unit.naturality f.hom.right

/-- The canonical relative chain comparison is natural in maps of finite simplicial pairs. -/
theorem finiteSimplicialRealizationRelativeComparison_naturality {P Q : SSetPair.{0}}
    [P.right.Finite] [Q.right.Finite] (f : P ⟶ Q) :
    SSetPair.chainComplexMap f ZCoeff ≫ finiteSimplicialRealizationRelativeComparison Q =
      finiteSimplicialRealizationRelativeComparison P ≫ SSetPair.chainComplexMap
        (singularRelativePairMap (SSet.toTop.map f.hom.right)
          (finiteSimplicialRealizedSubspace_mapsTo f)) ZCoeff := by
  have h := PairChains.congr_map (finiteSimplicialRealizationComparisonPairMap_naturality f)
  simp only [Functor.map_comp] at h
  exact h

/-- The canonical absolute and relative comparisons commute with the chain quotient. -/
theorem finiteSimplicialRealizationRelativeComparison_π (P : SSetPair.{0}) [P.right.Finite] :
    realizationSingularComparison ZCoeff P.right ≫
        (singularRelativePair (SSet.toTop.obj P.right)
          (finiteSimplicialRealizedSubspace P)).chainComplexπ ZCoeff =
      P.chainComplexπ ZCoeff ≫ finiteSimplicialRealizationRelativeComparison P := by
  have h := pairChainComplexMap_π (finiteSimplicialRealizationComparisonPairMap P)
  rw [finiteSimplicialRealizationComparisonPairMap_right] at h
  exact h

@[simp]
theorem finiteSimplicialRealizationRelativeHomologyIso_hom (P : SSetPair.{0}) [P.right.Finite]
    (k : ℕ) :
    (finiteSimplicialRealizationRelativeHomologyIso P k).hom =
      homologyMap (finiteSimplicialRealizationRelativeComparison P) k := rfl

/-- The canonical relative homology isomorphism is natural in maps of finite pairs. -/
theorem finiteSimplicialRealizationRelativeHomologyIso_naturality {P Q : SSetPair.{0}}
    [P.right.Finite] [Q.right.Finite] (f : P ⟶ Q) (k : ℕ) :
    homologyMap (SSetPair.chainComplexMap f ZCoeff) k ≫
        (finiteSimplicialRealizationRelativeHomologyIso Q k).hom =
      (finiteSimplicialRealizationRelativeHomologyIso P k).hom ≫
        homologyMap (SSetPair.chainComplexMap
          (singularRelativePairMap (SSet.toTop.map f.hom.right)
            (finiteSimplicialRealizedSubspace_mapsTo f)) ZCoeff) k := by
  simp only [finiteSimplicialRealizationRelativeHomologyIso_hom, ← homologyMap_comp,
    finiteSimplicialRealizationRelativeComparison_naturality]

/-- The canonical finite pair comparison commutes with the connecting maps. -/
theorem finiteSimplicialRealizationRelativeHomologyIso_δ (P : SSetPair.{0}) [P.right.Finite]
    (k j : ℕ) (hkj : j + 1 = k) :
    (finiteSimplicialRealizationRelativeHomologyIso P k).hom ≫
        (singularRelativePair (SSet.toTop.obj P.right)
          (finiteSimplicialRealizedSubspace P)).homologyδ ZCoeff k j hkj =
      P.homologyδ ZCoeff k j hkj ≫
        SSet.homologyMap (finiteSimplicialRealizationComparisonPairMap P).hom.left ZCoeff j := by
  exact (HomologicalComplex.HomologySequence.δ_naturality
    (pairChainsComparison (finiteSimplicialRealizationComparisonPairMap P))
    (P.shortExact_chainComplexShortComplex ZCoeff)
    ((singularRelativePair (SSet.toTop.obj P.right)
      (finiteSimplicialRealizedSubspace P)).shortExact_chainComplexShortComplex ZCoeff) k j hkj).symm

end
end DaisyRips
