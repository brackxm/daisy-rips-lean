/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.AbstractComplexSingularComparison
import DaisyRips.Homology.IntegralRelativeExcision
import DaisyRips.Topology.DeletionLinkSplitting
import DaisyRips.Topology.ConeContractible
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Convexity HomologicalComplex
open scoped Simplicial

namespace DaisyRips

noncomputable section

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

variable {V W : Type} [Finite V] [Finite W] [DecidableEq V] [DecidableEq W]
variable {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
variable (f : V ↪ W) (hf : ∀ s : Finset V, s ∈ K → s.image f ∈ L)

include hf in
/-- A face-preserving embedding presents the smaller complex as a simplicial
subcomplex of the larger one using the induced vertex ordering. -/
theorem abstractComplexSubcomplex_le_of_embedding {n : ℕ} (e : W ↪ Fin (n + 1)) :
    abstractComplexSubcomplex K (f.trans e) ≤ abstractComplexSubcomplex L e := by
  apply (SSet.Subcomplex.le_iff_contains_nonDegenerate _ _).mpr
  intro d x hx
  obtain ⟨s, hs, hxs⟩ := (mem_abstractComplexSubcomplex_iff K (f.trans e) x.val).mp hx
  refine (mem_abstractComplexSubcomplex_iff L e x.val).mpr ⟨s.image f, hf s hs, ?_⟩
  intro i
  rw [← Finset.map_eq_image f, Finset.map_map]
  exact hxs i

/-- The subcomplex realized inside the larger complex, including when
the inclusion omits vertices. -/
abbrev abstractComplexRealizedSubspace : Set (geometricRealization L) :=
  Set.range (realizationMap f hf)

/-- The subcomplex realizes homeomorphically onto its image in the larger space. -/
def abstractComplexRealizedSubspaceHomeomorph :
    geometricRealization K ≃ₜ abstractComplexRealizedSubspace f hf :=
  (isEmbedding_realizationMap f f.injective hf).toHomeomorph

/-- The ordinary simplicial pair associated to an embedding of finite complexes. -/
abbrev abstractComplexSimplicialPair {n : ℕ} (e : W ↪ Fin (n + 1)) : SSetPair.{0} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (abstractComplexSubcomplex_le_of_embedding f hf e))

private def abstractComplexSingularMap {A : Type} [Finite A] [DecidableEq A] {n : ℕ}
    (J : AbstractSimplicialComplex A) (e : A ↪ Fin (n + 1)) :
    (abstractComplexSubcomplex J e : SSet.{0}) ⟶
      TopCat.toSSet.obj (TopCat.of (geometricRealization J)) :=
  sSetTopAdj.unit.app (abstractComplexSubcomplex J e : SSet.{0}) ≫
    TopCat.toSSet.map (TopCat.isoOfHomeo (abstractComplexRealizationHomeomorph J e)).hom

private theorem abstractComplexRealization_embedding_naturality {n : ℕ} (e : W ↪ Fin (n + 1)) :
    (TopCat.isoOfHomeo (abstractComplexRealizationHomeomorph K (f.trans e))).hom ≫
        TopCat.ofHom (realizationMap f hf) =
      SSet.toTop.map (SSet.Subcomplex.homOfLE (abstractComplexSubcomplex_le_of_embedding f hf e)) ≫
        (TopCat.isoOfHomeo (abstractComplexRealizationHomeomorph L e)).hom := by
  apply TopCat.hom_ext
  ext x : 1
  apply Subtype.ext
  apply StdSimplex.ext
  apply Finsupp.mapDomain_injective e.injective
  change (((abstractComplexRealizationHomeomorph K (f.trans e) x).val.map f).map e).weights =
    ((abstractComplexRealizationHomeomorph L e
      (SSet.toTop.map (SSet.Subcomplex.homOfLE (abstractComplexSubcomplex_le_of_embedding f hf e)) x)).val.map e).weights
  rw [StdSimplex.map_map]
  change ((abstractComplexRealizationHomeomorph K (f.trans e) x).val.map (f.trans e)).weights = _
  rw [abstractComplexRealizationHomeomorph_coordinates, abstractComplexRealizationHomeomorph_coordinates]
  exact congrArg (fun g => (g x).weights)
    (simplexSubcomplexCoordinates_comp (abstractComplexSubcomplex_le_of_embedding f hf e)).symm

private theorem abstractComplexSingularMap_embedding_naturality {n : ℕ} (e : W ↪ Fin (n + 1)) :
    abstractComplexSingularMap K (f.trans e) ≫ TopCat.toSSet.map (TopCat.ofHom (realizationMap f hf)) =
      SSet.Subcomplex.homOfLE (abstractComplexSubcomplex_le_of_embedding f hf e) ≫
        abstractComplexSingularMap L e := by
  unfold abstractComplexSingularMap
  rw [Category.assoc, ← Functor.map_comp, abstractComplexRealization_embedding_naturality f hf e]
  rw [Functor.map_comp, ← Functor.comp_map, ← Category.assoc, ← sSetTopAdj.unit.naturality, Category.assoc]
  rfl

/-- The realization-unit map for the pair sends simplices of the smaller
complex into the corresponding subspace of the larger realization. -/
def abstractComplexRelativePairComparison {n : ℕ} (e : W ↪ Fin (n + 1)) :
    abstractComplexSimplicialPair f hf e ⟶
      singularRelativePair (TopCat.of (geometricRealization L)) (abstractComplexRealizedSubspace f hf) := by
  let X := TopCat.of (geometricRealization L)
  let A := abstractComplexRealizedSubspace f hf
  let u : TopCat.of (geometricRealization K) ≅ TopCat.of A :=
    TopCat.isoOfHomeo (abstractComplexRealizedSubspaceHomeomorph f hf)
  let j := smallSubsetSpaceInclusion X A
  let i := singularSubsetIso X A
  refine SSetPair.homMk
    (abstractComplexSingularMap K (f.trans e) ≫ TopCat.toSSet.map u.hom ≫ i.hom)
    (abstractComplexSingularMap L e) ?_
  change (abstractComplexSingularMap K (f.trans e) ≫ TopCat.toSSet.map u.hom ≫ i.hom) ≫
      (singularSubset X A).ι = _
  rw [Category.assoc, Category.assoc, show i.hom ≫ (singularSubset X A).ι =
    TopCat.toSSet.map j from rfl, ← Functor.map_comp]
  exact abstractComplexSingularMap_embedding_naturality f hf e

/-- The canonical map from ordinary relative simplicial chains to integral
relative singular chains of the realized pair. -/
def abstractComplexRelativeSingularComparison {n : ℕ} (e : W ↪ Fin (n + 1)) :
    (abstractComplexSimplicialPair f hf e).chainComplex ℤₘ ⟶
      integralRelativeSingularChains (TopCat.of (geometricRealization L))
        (abstractComplexRealizedSubspace f hf) :=
  SSetPair.chainComplexMap (abstractComplexRelativePairComparison f hf e) ℤₘ

private theorem abstractComplexSingularMap_chains {A : Type} [Finite A] [DecidableEq A] {n : ℕ}
    (J : AbstractSimplicialComplex A) (e : A ↪ Fin (n + 1)) :
    SSet.chainComplexMap (abstractComplexSingularMap J e) ℤₘ = abstractComplexSingularComparison J e := by
  unfold abstractComplexSingularMap abstractComplexSingularComparison realizationSingularComparison
  exact ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map_comp _ _

/-- The absolute chain comparison is natural for an embedded subcomplex. -/
theorem abstractComplexSingularComparison_embedding_naturality {n : ℕ}
    (e : W ↪ Fin (n + 1)) :
    SSet.chainComplexMap (SSet.Subcomplex.homOfLE (abstractComplexSubcomplex_le_of_embedding f hf e)) ℤₘ ≫
        abstractComplexSingularComparison L e =
      abstractComplexSingularComparison K (f.trans e) ≫
        ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map
          (TopCat.ofHom (realizationMap f hf)) := by
  rw [← abstractComplexSingularMap_chains L e,
    ← abstractComplexSingularMap_chains K (f.trans e)]
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map _ ≫
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map _ =
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map _ ≫
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map _
  rw [← Functor.map_comp, ← Functor.map_comp, abstractComplexSingularMap_embedding_naturality f hf e]

theorem abstractComplexRelativeSingularComparison_quasiIso {n : ℕ} (e : W ↪ Fin (n + 1)) :
    QuasiIso (abstractComplexRelativeSingularComparison f hf e) := by
  apply pairChainComplexMap_quasiIso
  · let X := TopCat.of (geometricRealization L)
    let A := abstractComplexRealizedSubspace f hf
    let u : TopCat.of (geometricRealization K) ≅ TopCat.of A :=
      TopCat.isoOfHomeo (abstractComplexRealizedSubspaceHomeomorph f hf)
    let F := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ
    let g := TopCat.toSSet.mapIso u ≪≫ singularSubsetIso X A
    change QuasiIso (F.map (abstractComplexSingularMap K (f.trans e) ≫ g.hom))
    rw [Functor.map_comp]
    change QuasiIso (SSet.chainComplexMap (abstractComplexSingularMap K (f.trans e)) ℤₘ ≫
      (F.mapIso g).hom)
    rw [abstractComplexSingularMap_chains]
    let : IsIso (F.mapIso g).hom := (F.mapIso g).isIso_hom
    exact quasiIso_comp _ _ (hφ := abstractComplexSingularComparison_quasiIso K (f.trans e))
      (hφ' := quasiIso_of_isIso (F.mapIso g).hom)
  · change QuasiIso (SSet.chainComplexMap (abstractComplexSingularMap L e) ℤₘ)
    rw [abstractComplexSingularMap_chains]
    exact abstractComplexSingularComparison_quasiIso L e

/-- The relative comparison commutes with the maps from absolute to relative chains. -/
theorem abstractComplexRelativeSingularComparison_π {n : ℕ} (e : W ↪ Fin (n + 1)) :
    abstractComplexSingularComparison L e ≫
        (singularRelativePair (TopCat.of (geometricRealization L))
          (abstractComplexRealizedSubspace f hf)).chainComplexπ ℤₘ =
      (abstractComplexSimplicialPair f hf e).chainComplexπ ℤₘ ≫
        abstractComplexRelativeSingularComparison f hf e := by
  rw [← abstractComplexSingularMap_chains]
  exact pairChainComplexMap_π (abstractComplexRelativePairComparison f hf e)

/-- Relative simplicial and relative singular homology are canonically
isomorphic for every finite abstract complex pair and in every degree. -/
def abstractComplexRelativeSingularHomologyIso {n : ℕ} (e : W ↪ Fin (n + 1)) (k : ℕ) :
    (abstractComplexSimplicialPair f hf e).homology ℤₘ k ≅
      integralRelativeSingularHomology (TopCat.of (geometricRealization L))
        (abstractComplexRealizedSubspace f hf) k := by
  let g := homologyMap (abstractComplexRelativeSingularComparison f hf e) k
  have hg : IsIso g := (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    ((abstractComplexRelativeSingularComparison_quasiIso f hf e).quasiIsoAt k)
  exact @asIso _ _ _ _ g hg

@[simp]
theorem abstractComplexRelativeSingularHomologyIso_hom {n : ℕ} (e : W ↪ Fin (n + 1)) (k : ℕ) :
    (abstractComplexRelativeSingularHomologyIso f hf e k).hom =
      homologyMap (abstractComplexRelativeSingularComparison f hf e) k := rfl

/-- The homology comparison also commutes with the connecting maps of the pair. -/
theorem abstractComplexRelativeSingularHomologyIso_δ {n : ℕ} (e : W ↪ Fin (n + 1))
    (k j : ℕ) (hkj : j + 1 = k) :
    (abstractComplexRelativeSingularHomologyIso f hf e k).hom ≫
        (singularRelativePair (TopCat.of (geometricRealization L))
          (abstractComplexRealizedSubspace f hf)).homologyδ ℤₘ k j hkj =
      (abstractComplexSimplicialPair f hf e).homologyδ ℤₘ k j hkj ≫
        SSet.homologyMap (abstractComplexRelativePairComparison f hf e).hom.left ℤₘ j := by
  exact (HomologicalComplex.HomologySequence.δ_naturality
    (pairChainsComparison (abstractComplexRelativePairComparison f hf e))
    ((abstractComplexSimplicialPair f hf e).shortExact_chainComplexShortComplex ℤₘ)
    ((singularRelativePair (TopCat.of (geometricRealization L))
      (abstractComplexRealizedSubspace f hf)).shortExact_chainComplexShortComplex ℤₘ) k j hkj).symm

end
noncomputable section

open CategoryTheory.Limits
open scoped Classical

private theorem orderedSimplex_face {V W : Type} [Finite V] [DecidableEq V]
    {n d : ℕ} (K : AbstractSimplicialComplex V) (f : V ↪ W) (e : W ↪ Fin (n + 1))
    (x : (Δ[n] : SSet.{0}) _⦋d⦌) (S : Finset W)
    (hS : S.map e = Finset.univ.image x) :
    x ∈ (abstractComplexSubcomplex K (f.trans e)).obj (Opposite.op ⦋d⦌) ↔
      ∃ U ∈ K, U.map f = S := by
  rw [mem_abstractComplexSubcomplex_iff]
  constructor
  · rintro ⟨U, hU, hValues⟩
    let B := U.filter fun v => f v ∈ S
    have hEq : B.map f = S := by
      ext w
      constructor
      · rintro hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
        exact (Finset.mem_filter.mp hv).2
      · intro hw
        have hmem : e w ∈ S.map e := Finset.mem_map_of_mem e hw
        obtain ⟨i, _, he⟩ := Finset.mem_image.mp (hS ▸ hmem)
        obtain ⟨v, hv, hvw⟩ := Finset.mem_map.mp (hValues i)
        have h : f v = w := e.injective (hvw.trans he)
        exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h.symm ▸ hw⟩, h⟩
    have hB : B.Nonempty := by
      rw [← Finset.map_nonempty, hEq, ← Finset.map_nonempty (f := e), hS]
      exact Finset.univ_nonempty.image x
    exact ⟨B, (K.isRelLowerSet_faces hU).2 (Finset.filter_subset _ _) hB, hEq⟩
  · rintro ⟨U, hU, he⟩
    refine ⟨U, hU, fun i => ?_⟩
    rw [← Finset.map_map, he, hS]
    exact Finset.mem_image_of_mem x (Finset.mem_univ _)

private theorem orderedSimplex_has_face {V : Type} [Finite V] [DecidableEq V]
    {n d : ℕ} (K : AbstractSimplicialComplex V) (e : V ↪ Fin (n + 1))
    (x : (Δ[n] : SSet.{0}) _⦋d⦌)
    (h : x ∈ (abstractComplexSubcomplex K e).obj (Opposite.op ⦋d⦌)) :
    ∃ S ∈ K, S.map e = Finset.univ.image x :=
by
  obtain ⟨U, hU, hValues⟩ := (mem_abstractComplexSubcomplex_iff K e x).mp h
  let F := U.filter fun v => e v ∈ Finset.univ.image x
  have he : F.map e = Finset.univ.image x := by
    ext i
    constructor
    · intro hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
      exact (Finset.mem_filter.mp hv).2
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, hv, hEq⟩ := Finset.mem_map.mp (hValues j)
      exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hEq.symm ▸ hi⟩, hEq⟩
  have hn : F.Nonempty := Finset.map_nonempty.mp (he.symm ▸ Finset.univ_nonempty.image x)
  exact ⟨F, (K.isRelLowerSet_faces hU).2 (Finset.filter_subset _ _) hn, he⟩

private def orderedDeletionEmbedding {V : Type} (a : V) : {v : V // v ≠ a} ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private def orderedLinkEmbedding {V : Type} [DecidableEq V] (K : AbstractSimplicialComplex V) (a : V) :
    LinkVertex K a ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private def orderedStarEmbedding {V : Type} [DecidableEq V] (K : AbstractSimplicialComplex V) (a : V) :
    Option (LinkVertex K a) ↪ V :=
  ⟨coneToComplex, coneToComplex_injective⟩

private theorem orderedDeletion_face_iff {V : Type} [DecidableEq V] (K : AbstractSimplicialComplex V)
    (a : V) (S : Finset V) :
    (∃ U ∈ vertexDeletion K a, U.map (orderedDeletionEmbedding a) = S) ↔ S ∈ K ∧ a ∉ S := by
  constructor
  · rintro ⟨U, hu, rfl⟩
    exact ⟨by rw [Finset.map_eq_image]; exact hu,
      fun h => by obtain ⟨v, _, h⟩ := Finset.mem_map.mp h; exact v.prop h⟩
  · rintro ⟨hS, ha⟩
    let f := orderedDeletionEmbedding a
    have hr : ∀ v ∈ S, v ∈ Set.range f := fun v hv => ⟨⟨v, fun h => ha (h ▸ hv)⟩, rfl⟩
    let U := S.preimage f f.injective.injOn
    have he : U.map f = S := by
      rw [Finset.map_eq_image]
      change (S.preimage f f.injective.injOn).image f = S
      rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem hr
    refine ⟨U, ?_, he⟩
    change U.image Subtype.val ∈ K
    rw [← show U.map f = U.image Subtype.val from Finset.map_eq_image f U]
    exact he.symm ▸ hS

private theorem orderedLink_face_iff {V : Type} [DecidableEq V] (K : AbstractSimplicialComplex V)
    (a : V) (S : Finset V) :
    (∃ U ∈ vertexLink K a, U.map (orderedLinkEmbedding K a) = S) ↔
      S.Nonempty ∧ a ∉ S ∧ insert a S ∈ K := by
  constructor
  · rintro ⟨U, hu, rfl⟩
    exact ⟨hu.1.map, fun h => by obtain ⟨v, _, h⟩ := Finset.mem_map.mp h; exact v.prop.1 h,
      by rw [Finset.map_eq_image]; exact hu.2⟩
  · rintro ⟨hSn, ha, hS⟩
    let f := orderedLinkEmbedding K a
    have hr (v : V) (hv : v ∈ S) : v ∈ Set.range f := by
      refine ⟨⟨v, fun h => ha (h ▸ hv), ?_⟩, rfl⟩
      exact (K.isRelLowerSet_faces hS).2
        (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.mpr hv)) (Finset.insert_nonempty _ _)
    let U := S.preimage f f.injective.injOn
    have he : U.map f = S := by
      rw [Finset.map_eq_image]
      change (S.preimage f f.injective.injOn).image f = S
      rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem hr
    refine ⟨U, ⟨Finset.map_nonempty.mp (he.symm ▸ hSn), ?_⟩, he⟩
    rw [← show U.map f = U.image Subtype.val from Finset.map_eq_image f U, he]
    exact hS

private theorem orderedStar_face_iff {V : Type} [DecidableEq V] (K : AbstractSimplicialComplex V)
    (a : V) (S : Finset V) :
    (∃ U ∈ abstractConeComplex (vertexLink K a), U.map (orderedStarEmbedding K a) = S) ↔
      S.Nonempty ∧ insert a S ∈ K := by
  constructor
  · rintro ⟨U, hu, rfl⟩
    have hc := (cone_face_iff U).mp hu
    exact ⟨hc.1.map, by rw [Finset.map_eq_image]; exact hc.2⟩
  · rintro ⟨hSn, hS⟩
    let f := orderedStarEmbedding K a
    have hr (v : V) (hv : v ∈ S) : v ∈ Set.range f := by
      by_cases h : v = a
      · exact ⟨none, h.symm⟩
      · refine ⟨some ⟨v, h, ?_⟩, rfl⟩
        exact (K.isRelLowerSet_faces hS).2
          (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.mpr hv)) (Finset.insert_nonempty _ _)
    let U := S.preimage f f.injective.injOn
    have he : U.map f = S := by
      rw [Finset.map_eq_image]
      change (S.preimage f f.injective.injOn).image f = S
      rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem hr
    refine ⟨U, (cone_face_iff U).mpr ⟨Finset.map_nonempty.mp (he.symm ▸ hSn), ?_⟩, he⟩
    rw [← show U.map f = U.image coneToComplex from Finset.map_eq_image f U, he]
    exact hS

private theorem orderedDeletionStar_cover {V : Type} [Finite V] [DecidableEq V]
    {n : ℕ} (K : AbstractSimplicialComplex V) (a : V) (e : V ↪ Fin (n + 1)) :
    let D := abstractComplexSubcomplex (vertexDeletion K a) ((orderedDeletionEmbedding a).trans e)
    let S := abstractComplexSubcomplex (abstractConeComplex (vertexLink K a)) ((orderedStarEmbedding K a).trans e)
    let L := abstractComplexSubcomplex (vertexLink K a) ((orderedLinkEmbedding K a).trans e)
    D ⊔ S = abstractComplexSubcomplex K e ∧ D ⊓ S = L := by
  dsimp only
  constructor
  · apply le_antisymm
    · apply sup_le
      · apply abstractComplexSubcomplex_le_of_embedding
        exact fun _ h => h
      · apply abstractComplexSubcomplex_le_of_embedding
        intro U hU
        obtain ⟨hn, hc⟩ := (cone_face_iff U).mp hU
        exact (K.isRelLowerSet_faces hc).2 (Finset.subset_insert _ _) (hn.image _)
    · apply (SSet.Subcomplex.le_iff_contains_nonDegenerate _ _).mpr
      intro d x hx
      obtain ⟨F, hF, hR⟩ := orderedSimplex_has_face K e x.val hx
      by_cases ha : a ∈ F
      · exact Or.inr ((orderedSimplex_face _ _ e x.val F hR).mpr ((orderedStar_face_iff K a F).mpr
          ⟨(K.isRelLowerSet_faces hF).1, by simpa only [Finset.insert_eq_of_mem ha] using hF⟩))
      · exact Or.inl ((orderedSimplex_face _ _ e x.val F hR).mpr ((orderedDeletion_face_iff K a F).mpr ⟨hF, ha⟩))
  · apply le_antisymm
    · apply (SSet.Subcomplex.le_iff_contains_nonDegenerate _ _).mpr
      intro d x hx
      obtain ⟨U, hu, hR⟩ := orderedSimplex_has_face (vertexDeletion K a)
        ((orderedDeletionEmbedding a).trans e) x.val hx.1
      let F := U.map (orderedDeletionEmbedding a)
      have hR' : F.map e = Finset.univ.image x.val := by rw [Finset.map_map]; exact hR
      obtain ⟨hF, ha⟩ := (orderedDeletion_face_iff K a F).mp ⟨U, hu, rfl⟩
      have hs := (orderedStar_face_iff K a F).mp ((orderedSimplex_face _ _ e x.val F hR').mp hx.2)
      exact (orderedSimplex_face _ _ e x.val F hR').mpr ((orderedLink_face_iff K a F).mpr ⟨hs.1, ha, hs.2⟩)
    · apply (SSet.Subcomplex.le_iff_contains_nonDegenerate _ _).mpr
      intro d x hx
      obtain ⟨U, hu, hR⟩ := orderedSimplex_has_face (vertexLink K a)
        ((orderedLinkEmbedding K a).trans e) x.val hx
      let F := U.map (orderedLinkEmbedding K a)
      have hR' : F.map e = Finset.univ.image x.val := by rw [Finset.map_map]; exact hR
      obtain ⟨hn, ha, hF⟩ := (orderedLink_face_iff K a F).mp ⟨U, hu, rfl⟩
      exact ⟨(orderedSimplex_face _ _ e x.val F hR').mpr ((orderedDeletion_face_iff K a F).mpr
        ⟨(K.isRelLowerSet_faces hF).2 (Finset.subset_insert _ _) hn, ha⟩),
        (orderedSimplex_face _ _ e x.val F hR').mpr ((orderedStar_face_iff K a F).mpr ⟨hn, hF⟩)⟩

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

/-- At a vertex attachment, the positive homology in degree `k` splits
when the link is free in degree `k-1` and the adjacent groups vanish.
The same exact sequence propagates vanishing in degree `k-1`. -/
theorem vertexDeletion_integralHomology_step {V : Type} [Finite V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) {k : ℕ} (hk : 3 ≤ k)
    (b : ℕ)
    (hOld : IsZero (integralSingularHomology (k - 1) (geometricRealization (vertexDeletion K a))))
    (hAbove : IsZero (integralSingularHomology k (geometricRealization (vertexLink K a))))
    (hBelow : IsZero (integralSingularHomology (k - 2) (geometricRealization (vertexLink K a))))
    (eLink : integralSingularHomology (k - 1) (geometricRealization (vertexLink K a)) ≅
      ModuleCat.of ℤ (Fin b → ℤ)) :
    IsZero (integralSingularHomology (k - 1) (geometricRealization K)) ∧
      Nonempty (integralSingularHomology k (geometricRealization K) ≅
        integralSingularHomology k (geometricRealization (vertexDeletion K a)) ⊞
          ModuleCat.of ℤ (Fin b → ℤ)) := by
  let := Fintype.ofFinite V
  let e := abstractComplexVertexEmbedding V
  let d := (orderedDeletionEmbedding a).trans e
  let s := (orderedStarEmbedding K a).trans e
  let l := (orderedLinkEmbedding K a).trans e
  let D := abstractComplexSubcomplex (vertexDeletion K a) d
  let B := abstractComplexSubcomplex (abstractConeComplex (vertexLink K a)) s
  let L := abstractComplexSubcomplex (vertexLink K a) l
  obtain ⟨hCover, hInter⟩ := orderedDeletionStar_cover K a e
  let S := subcomplexUnion_chainShortComplex ℤₘ D B
  have hS : S.ShortExact := subcomplexUnion_chainShortExact ℤₘ D B
  let out (j : ℕ) : S.X₃.homology j ≅ integralSingularHomology j (geometricRealization K) :=
    eqToIso (congrArg (fun U : (Δ[Fintype.card V] : SSet.{0}).Subcomplex => (U : SSet).homology ℤₘ j) hCover) ≪≫
      abstractComplexSingularHomologyIso K e j
  let inter (j : ℕ) : S.X₁.homology j ≅ integralSingularHomology j (geometricRealization (vertexLink K a)) :=
    eqToIso (congrArg (fun U : (Δ[Fintype.card V] : SSet.{0}).Subcomplex => (U : SSet).homology ℤₘ j) hInter) ≪≫
      abstractComplexSingularHomologyIso (vertexLink K a) l j
  let middle (j : ℕ) : S.X₂.homology j ≅
      integralSingularHomology j (geometricRealization (vertexDeletion K a)) ⊞
        integralSingularHomology j (geometricRealization (abstractConeComplex (vertexLink K a))) := by
    let F := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j
    let : PreservesBinaryBiproducts F :=
      preservesBinaryBiproducts_of_preservesBinaryProducts F
    exact F.mapBiprod _ _ ≪≫ biprod.mapIso (abstractComplexSingularHomologyIso (vertexDeletion K a) d j)
      (abstractComplexSingularHomologyIso (abstractConeComplex (vertexLink K a)) s j)
  have coneZero (j : ℕ) (hj : j ≠ 0) :
      IsZero (integralSingularHomology j (geometricRealization (abstractConeComplex (vertexLink K a)))) :=
    (isZero_integralSingularHomology_of_contractible j (IntervalCone (geometricRealization (vertexLink K a))) hj).of_iso
      (integralSingularHomologyIso j (complexIntervalConeHomeomorph (vertexLink K a)).symm.toHomotopyEquiv)
  have hMid : IsZero (S.X₂.homology (k - 1)) :=
    ((biprod_isZero_iff _ _).mpr ⟨hOld, coneZero _ (by omega)⟩).of_iso (middle _)
  have hz : IsZero (S.X₃.homology (k - 1)) :=
    (hS.homology_exact₃ (k - 1) (k - 2) (by change k - 2 + 1 = k - 1; omega)).isZero_X₂
      (hMid.eq_of_src _ _) ((hBelow.of_iso (inter _)).eq_of_tgt _ _)
  refine ⟨hz.of_iso (out _).symm, ?_⟩
  let g := homologyMap S.g k
  have hkm : (ComplexShape.down ℕ).Rel k (k - 1) := by change k - 1 + 1 = k; omega
  let δ := hS.δ k (k - 1) hkm
  let P := ShortComplex.mk g δ (hS.comp_δ k (k - 1) hkm)
  have hP : P.ShortExact := {
    exact := hS.homology_exact₃ k _ hkm
    mono_f := (hS.homology_exact₂ k).mono_g ((hAbove.of_iso (inter k)).eq_of_src _ _)
    epi_g := (hS.homology_exact₁ k _ hkm).epi_f (hMid.eq_of_tgt _ _) }
  let ep := inter (k - 1) ≪≫ eLink
  let basis := (Pi.basisFun ℤ (Fin b)).map ep.symm.toLinearEquiv
  have hsurj := (ModuleCat.epi_iff_surjective δ).mp hP.epi_g
  let lift (i : Fin b) := Classical.choose (hsurj (basis i))
  let sec : P.X₃ ⟶ P.X₂ :=
    ModuleCat.ofHom ((Fintype.linearCombination ℤ lift).comp ep.toLinearEquiv.toLinearMap)
  have hSec : sec ≫ P.g = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply basis.ext
    intro i
    change δ.hom ((Fintype.linearCombination ℤ lift) (ep.toLinearEquiv (basis i))) = basis i
    have he : ep.toLinearEquiv (basis i) = Pi.single i 1 := by
      change ep.toLinearEquiv (ep.symm.toLinearEquiv (Pi.basisFun ℤ (Fin b) i)) = _
      rw [← Iso.toLinearEquiv_symm, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
    rw [he, Fintype.linearCombination_apply_single]
    let act := (inferInstance : Module ℤ (S.X₃.homology k)).toDistribMulAction.toMulAction
    have hone := @one_smul ℤ _ _ act (lift i)
    exact (congrArg (fun x : S.X₃.homology k => δ.hom x) hone).trans
      (Classical.choose_spec (hsurj (basis i)))
  let split := ShortComplex.Splitting.ofExactOfSection P hP.exact sec hSec hP.mono_f
  let eDelete : S.X₂.homology k ≅ integralSingularHomology k (geometricRealization (vertexDeletion K a)) :=
    middle k ≪≫ ⟨biprod.fst, biprod.inl, by
      apply biprod.hom_ext
      · simp
      · exact (coneZero k (by omega)).eq_of_tgt _ _, by simp⟩
  exact ⟨(out k).symm ≪≫ split.isoBinaryBiproduct ≪≫ biprod.mapIso eDelete ep⟩

/-- The integral singular homology of an empty space vanishes in every degree. -/
theorem integralSingularHomology_isZero_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X]
    (k : ℕ) : IsZero (integralSingularHomology k X) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let : S.HasDimensionLT 0 := (SSet.notNonempty_iff_hasDimensionLT_zero S).mp (by
    rintro ⟨x⟩
    exact isEmptyElim (TopCat.toSSetObj₀Equiv x))
  exact S.isZero_homology_of_hasDimensionLT ℤₘ k 0 (Nat.zero_le k)

private theorem orderedComplex_augmentation_isIso_of_pathConnected {V : Type} [Finite V] [DecidableEq V]
    {n : ℕ} (K : AbstractSimplicialComplex V) (e : V ↪ Fin (n + 1))
    [PathConnectedSpace (geometricRealization K)] :
    IsIso ((abstractComplexSubcomplex K e : SSet).homology₀ε ℤₘ) := by
  let X := TopCat.of (geometricRealization K)
  have he : (abstractComplexSingularHomologyIso K e 0).hom ≫ X.singularHomology₀ε ℤₘ =
      (abstractComplexSubcomplex K e : SSet).homology₀ε ℤₘ := by
    rw [abstractComplexSingularHomologyIso_hom, ← abstractComplexSingularMap_chains]
    exact simplicialH0_augmentation_naturality ℤₘ (abstractComplexSingularMap K e)
  rw [← he]
  infer_instance

/-- At a positive-degree vertex attachment the deletion homology
surjects if the preceding positive-degree link homology vanishes.
In degree one a path-connected link also gives surjectivity. -/
theorem vertexDeletion_integralHomology_isZero {V : Type} [Finite V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) {k : ℕ} (hk : k ≠ 0)
    (hOld : IsZero (integralSingularHomology k (geometricRealization (vertexDeletion K a))))
    (hLink : IsZero (integralSingularHomology (k - 1) (geometricRealization (vertexLink K a))) ∨
      k = 1 ∧ PathConnectedSpace (geometricRealization (vertexLink K a))) :
    IsZero (integralSingularHomology k (geometricRealization K)) := by
  let := Fintype.ofFinite V
  let e := abstractComplexVertexEmbedding V
  let d := (orderedDeletionEmbedding a).trans e
  let s := (orderedStarEmbedding K a).trans e
  let l := (orderedLinkEmbedding K a).trans e
  let D := abstractComplexSubcomplex (vertexDeletion K a) d
  let B := abstractComplexSubcomplex (abstractConeComplex (vertexLink K a)) s
  let L := abstractComplexSubcomplex (vertexLink K a) l
  obtain ⟨hCover, hInter⟩ := orderedDeletionStar_cover K a e
  let S := subcomplexUnion_chainShortComplex ℤₘ D B
  have hS : S.ShortExact := subcomplexUnion_chainShortExact ℤₘ D B
  let out : S.X₃.homology k ≅ integralSingularHomology k (geometricRealization K) :=
    eqToIso (congrArg (fun U : (Δ[Fintype.card V] : SSet.{0}).Subcomplex => (U : SSet).homology ℤₘ k) hCover) ≪≫
      abstractComplexSingularHomologyIso K e k
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) k
  let : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryProducts F
  let middle : S.X₂.homology k ≅
      integralSingularHomology k (geometricRealization (vertexDeletion K a)) ⊞
        integralSingularHomology k (geometricRealization (abstractConeComplex (vertexLink K a))) :=
    F.mapBiprod _ _ ≪≫ biprod.mapIso (abstractComplexSingularHomologyIso (vertexDeletion K a) d k)
      (abstractComplexSingularHomologyIso (abstractConeComplex (vertexLink K a)) s k)
  have hCone : IsZero (integralSingularHomology k (geometricRealization (abstractConeComplex (vertexLink K a)))) :=
    (isZero_integralSingularHomology_of_contractible k (IntervalCone (geometricRealization (vertexLink K a))) hk).of_iso
      (integralSingularHomologyIso k (complexIntervalConeHomeomorph (vertexLink K a)).symm.toHomotopyEquiv)
  have hMid := ((biprod_isZero_iff _ _).mpr ⟨hOld, hCone⟩).of_iso middle
  have hkm : (ComplexShape.down ℕ).Rel k (k - 1) := by change k - 1 + 1 = k; omega
  have hδ : hS.δ k (k - 1) hkm = 0 := by
    rcases hLink with h | ⟨hk1, hconn⟩
    · let inter : S.X₁.homology (k - 1) ≅ integralSingularHomology (k - 1)
          (geometricRealization (vertexLink K a)) :=
        eqToIso (congrArg (fun U : (Δ[Fintype.card V] : SSet.{0}).Subcomplex =>
          (U : SSet).homology ℤₘ (k - 1)) hInter) ≪≫
          abstractComplexSingularHomologyIso (vertexLink K a) l (k - 1)
      exact (h.of_iso inter).eq_of_tgt _ _
    · subst k
      let := hconn
      let : IsIso (((D ⊓ B : _).toSSet).homology₀ε ℤₘ) := by
        rw [show D ⊓ B = L from hInter]
        exact orderedComplex_augmentation_isIso_of_pathConnected (vertexLink K a) l
      let fB := SSet.Subcomplex.homOfLE (inf_le_right : D ⊓ B ≤ B)
      let : Mono (SSet.homologyMap fB ℤₘ 0) :=
        mono_of_mono_fac (simplicialH0_augmentation_naturality ℤₘ fB)
      let F₀ := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0
      let q : S.X₂ ⟶ (B : SSet).chainComplex ℤₘ := biprod.snd
      let p := F₀.map q
      have he : homologyMap S.f 0 ≫ p = -(SSet.homologyMap fB ℤₘ 0) := by
        have hq : S.f ≫ q = -(SSet.chainComplexMap fB ℤₘ) := by
          exact biprod.lift_snd _ _
        exact (F₀.map_comp S.f q).symm.trans
          ((congrArg F₀.map hq).trans F₀.map_neg)
      have hneg : Mono (-(SSet.homologyMap fB ℤₘ 0)) := ⟨fun g h hgh => by
        apply (cancel_mono (SSet.homologyMap fB ℤₘ 0)).mp
        simpa only [Preadditive.comp_neg, neg_inj] using hgh⟩
      have hmono : Mono (homologyMap S.f 0) := ⟨fun g h hgh => by
        apply hneg.right_cancellation
        rw [← he]
        exact (Category.assoc g (homologyMap S.f 0) p).symm.trans
          ((congrArg (fun u => u ≫ p) hgh).trans (Category.assoc h (homologyMap S.f 0) p))⟩
      change hS.δ 1 0 rfl = 0
      exact (cancel_mono (homologyMap S.f 0)).mp ((hS.δ_comp 1 0 rfl).trans zero_comp.symm)
  exact ((hS.homology_exact₃ k _ hkm).isZero_X₂ (hMid.eq_of_src _ _) hδ).of_iso out.symm

private abbrev vertexDeletionHomologyMap {V : Type} [Finite V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) (k : ℕ) :
    integralSingularHomology k (geometricRealization (vertexDeletion K a)) ⟶
      integralSingularHomology k (geometricRealization K) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map
    (TopCat.ofHom (realizationMap (fun x : {v : V // v ≠ a} => x.val)
      (fun S (hS : S ∈ vertexDeletion K a) => hS)))

private theorem vertexDeletion_integralHomology_exact {V : Type} [Finite V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) (k : ℕ)
    (hLink : IsZero (integralSingularHomology k (geometricRealization (vertexLink K a)))) :
    Mono (vertexDeletionHomologyMap K a k) ∧
      (k ≠ 0 → ∃ δ : integralSingularHomology k (geometricRealization K) ⟶
        integralSingularHomology (k - 1) (geometricRealization (vertexLink K a)),
        Function.Exact (vertexDeletionHomologyMap K a k).hom δ.hom) := by
  let := Fintype.ofFinite V
  let e := abstractComplexVertexEmbedding V
  let d := orderedDeletionEmbedding a
  let Kdel := vertexDeletion K a
  let fd (S : Finset {v : V // v ≠ a}) (hS : S ∈ Kdel) : S.image d ∈ K := hS
  let D := abstractComplexSubcomplex Kdel (d.trans e)
  let B := abstractComplexSubcomplex (abstractConeComplex (vertexLink K a)) ((orderedStarEmbedding K a).trans e)
  let l := (orderedLinkEmbedding K a).trans e
  obtain ⟨hCover, hInter⟩ := orderedDeletionStar_cover K a e
  let S := subcomplexUnion_chainShortComplex ℤₘ D B
  have hS : S.ShortExact := subcomplexUnion_chainShortExact ℤₘ D B
  let inter (k : ℕ) : S.X₁.homology k ≅ integralSingularHomology k (geometricRealization (vertexLink K a)) :=
    eqToIso (congrArg (fun U : (Δ[Fintype.card V] : SSet.{0}).Subcomplex => (U : SSet).homology ℤₘ k) hInter) ≪≫
      abstractComplexSingularHomologyIso (vertexLink K a) l k
  let hmonoG : Mono (homologyMap S.g k) :=
    (hS.homology_exact₂ k).mono_g ((hLink.of_iso (inter k)).eq_of_src _ _)
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) k
  let i : (D : SSet).chainComplex ℤₘ ⟶ S.X₂ := biprod.inl
  let p : S.X₂ ⟶ (D : SSet).chainComplex ℤₘ := biprod.fst
  have hp : i ≫ p = 𝟙 _ := biprod.inl_fst
  let hmonoI : Mono (F.map i) :=
    mono_of_mono_fac ((F.map_comp i p).symm.trans ((congrArg F.map hp).trans (F.map_id _)))
  let fD := SSet.Subcomplex.homOfLE (le_sup_left : D ≤ D ⊔ B)
  have he : i ≫ S.g = SSet.chainComplexMap fD ℤₘ := biprod.inl_desc _ _
  have homComp : F.map i ≫ homologyMap S.g k = SSet.homologyMap fD ℤₘ k :=
    (F.map_comp i S.g).symm.trans (congrArg F.map he)
  have hMono : Mono (SSet.homologyMap fD ℤₘ k) := by
    rw [← homComp]
    exact mono_comp (F.map i) (homologyMap S.g k)
  have transMono {U W : (Δ[Fintype.card V] : SSet.{0}).Subcomplex} (he : U = W)
      (hu : D ≤ U) (hw : D ≤ W) :
      Mono (SSet.homologyMap (SSet.Subcomplex.homOfLE hu) ℤₘ k) →
        Mono (SSet.homologyMap (SSet.Subcomplex.homOfLE hw) ℤₘ k) := by
    subst W
    exact id
  let f := SSet.Subcomplex.homOfLE (abstractComplexSubcomplex_le_of_embedding d fd e)
  let : Mono (SSet.homologyMap f ℤₘ k) := transMono hCover _ _ hMono
  let Q := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ
  let j : TopCat.of (geometricRealization Kdel) ⟶ TopCat.of (geometricRealization K) :=
    TopCat.ofHom (realizationMap d fd)
  let eD := abstractComplexSingularHomologyIso Kdel (d.trans e) k
  let eK := abstractComplexSingularHomologyIso K e k
  have hnat : SSet.homologyMap f ℤₘ k ≫ eK.hom = eD.hom ≫ Q.map j := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (abstractComplexSingularComparison_embedding_naturality d fd e)).trans
        (F.map_comp _ _))
  change Mono (Q.map j) ∧ _
  have hQ : Q.map j = eD.inv ≫ SSet.homologyMap f ℤₘ k ≫ eK.hom := by
    rw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  refine ⟨by rw [hQ]; infer_instance, ?_⟩
  intro hk
  let out : S.X₃.homology k ≅ integralSingularHomology k (geometricRealization K) :=
    eqToIso (congrArg (fun U : (Δ[Fintype.card V] : SSet.{0}).Subcomplex =>
      (U : SSet).homology ℤₘ k) hCover) ≪≫ eK
  have hinc : Q.map j = eD.inv ≫ F.map i ≫ homologyMap S.g k ≫ out.hom := by
    rw [hQ]
    congr 1
    rw [← Category.assoc (F.map i), homComp]
    have aux {U W : (Δ[Fintype.card V] : SSet.{0}).Subcomplex} (eUW : U = W)
        (hDU : D ≤ U) (hDW : D ≤ W) :
        SSet.homologyMap (SSet.Subcomplex.homOfLE hDU) ℤₘ k ≫
          (eqToIso (congrArg (fun T : (Δ[Fintype.card V] : SSet.{0}).Subcomplex =>
            (T : SSet).homology ℤₘ k) eUW)).hom =
          SSet.homologyMap (SSet.Subcomplex.homOfLE hDW) ℤₘ k := by
      subst W
      simp
    simp only [out, Iso.trans_hom]
    exact (congrArg (fun z => z ≫ eK.hom)
      (aux hCover (le_sup_left : D ≤ D ⊔ B) (abstractComplexSubcomplex_le_of_embedding d fd e))).symm.trans
      (Category.assoc _ _ _)
  let : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryProducts F
  have hCone : IsZero (F.obj ((B : SSet).chainComplex ℤₘ)) :=
    ((isZero_integralSingularHomology_of_contractible k
      (IntervalCone (geometricRealization (vertexLink K a))) hk).of_iso
        (integralSingularHomologyIso k
          (complexIntervalConeHomeomorph (vertexLink K a)).symm.toHomotopyEquiv)).of_iso
      (abstractComplexSingularHomologyIso _ _ k)
  have hepi : Epi (F.map i) := by
    let j₀ := F.mapBiprod ((D : SSet).chainComplex ℤₘ) ((B : SSet).chainComplex ℤₘ)
    have h : F.map i = biprod.inl ≫ j₀.inv := by
      rw [Functor.mapBiprod_inv, biprod.inl_desc]
      rfl
    let : IsIso (biprod.inl : F.obj ((D : SSet).chainComplex ℤₘ) ⟶
        F.obj ((D : SSet).chainComplex ℤₘ) ⊞ F.obj ((B : SSet).chainComplex ℤₘ)) :=
      ⟨⟨biprod.fst, biprod.inl_fst, by
        apply biprod.hom_ext
        · simp
        · exact hCone.eq_of_tgt _ _⟩⟩
    rw [h]
    exact epi_comp _ (j₀.inv)
  have hkm : (ComplexShape.down ℕ).Rel k (k - 1) := by change k - 1 + 1 = k; omega
  let δ := hS.δ k (k - 1) hkm
  let P := ShortComplex.mk (homologyMap S.g k) δ (hS.comp_δ k (k - 1) hkm)
  have hP : P.Exact := hS.homology_exact₃ k _ hkm
  refine ⟨out.inv ≫ δ ≫ (inter _).hom, ?_⟩
  change Function.Exact (Q.map j).hom _
  rw [hinc]
  intro y
  have hy : (inter (k - 1)).hom (δ (out.inv y)) = 0 ↔ δ (out.inv y) = 0 :=
    (inter (k - 1)).toLinearEquiv.injective.eq_iff' (map_zero _)
  change (inter (k - 1)).hom (δ (out.inv y)) = 0 ↔
    ∃ x, out.hom (P.f (F.map i (eD.inv x))) = y
  rw [hy]
  have hExact : δ (out.inv y) = 0 ↔ ∃ z, P.f z = out.inv y :=
    ⟨(ShortComplex.moduleCat_exact_iff P).mp hP (out.inv y),
      fun ⟨z, hz⟩ => hz ▸ P.moduleCat_zero_apply z⟩
  rw [hExact]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective (F.map i)).mp hepi z
    refine ⟨eD.hom u, ?_⟩
    rw [show eD.inv (eD.hom u) = u from eD.toLinearEquiv.symm_apply_apply u, hu, hz]
    exact out.toLinearEquiv.apply_symm_apply y
  · rintro ⟨x, hx⟩
    exact ⟨F.map i (eD.inv x), out.toLinearEquiv.injective
      (hx.trans (out.toLinearEquiv.apply_symm_apply y).symm)⟩

/-- If the link has zero integral homology in degree `k`, the inclusion of
the vertex deletion into the whole realization is injective in degree `k`.
The monomorphism is for the actual inclusion map. -/
theorem vertexDeletion_integralHomology_mono {V : Type} [Finite V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) (k : ℕ)
    (hLink : IsZero (integralSingularHomology k (geometricRealization (vertexLink K a)))) :
    Mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map
      (TopCat.ofHom (realizationMap (fun x : {v : V // v ≠ a} => x.val)
        (fun S (hS : S ∈ vertexDeletion K a) => hS)))) :=
  (vertexDeletion_integralHomology_exact K a k hLink).1

/-- Realizations of finite abstract simplicial complexes have finitely generated
integral homology in each degree. -/
theorem abstractComplex_integralHomology_finite {V : Type} [Finite V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (k : ℕ) :
    Module.Finite ℤ (integralSingularHomology k (geometricRealization K)) := by
  let := Fintype.ofFinite V
  let e := abstractComplexVertexEmbedding V
  let U := abstractComplexSubcomplex K e
  let X : SSet := U
  let C := X.chainComplex ℤₘ
  let I := X _⦋k⦌
  let : Finite I := by
    have : Finite ((Δ[Fintype.card V] : SSet.{0}) _⦋k⦌) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    exact Finite.of_injective (fun x : I => (U.ι.app _ x)) (by
      intro x y h
      exact Subtype.ext h)
  let : Fintype I := Fintype.ofFinite I
  let b : C.X k ≅ ∐ (fun _ : I => ℤₘ) :=
    (X.isColimitChainComplexXCofan ℤₘ k).coconePointUniqueUpToIso (coproductIsCoproduct _)
  let equiv : C.X k ≃ₗ[ℤ] (I → ℤ) :=
    (b ≪≫ ModuleCat.coprodIsoDirectSum _).toLinearEquiv.trans
      (DirectSum.linearEquivFunOnFintype ℤ I fun _ => ℤ)
  let : Module.Finite ℤ (C.X k) := Module.Finite.equiv equiv.symm
  let : Module.Finite ℤ (C.cycles k) :=
    Module.Finite.of_injective (C.iCycles k).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  let : Module.Finite ℤ (C.homology k) :=
    Module.Finite.of_surjective (C.homologyπ k).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  exact Module.Finite.equiv (abstractComplexSingularHomologyIso K e k).toLinearEquiv

/-- Integral homology in degree zero is free on the path components. -/
theorem integralSingularHomology_zero_free (X : Type) [TopologicalSpace X] :
    Module.Free ℤ (integralSingularHomology 0 X) := by
  let e := TopCat.singularHomology₀Iso (TopCat.of X) ℤₘ ≪≫ ModuleCat.coprodIsoDirectSum _
  exact Module.Free.of_equiv ((finsuppLEquivDirectSum ℤ ℤ (ZerothHomotopy X)).trans
    e.toLinearEquiv.symm)

/-- When the link homology vanishes in degree k and is free in the preceding
degree, a vertex attachment in positive degree k has a free complementary
summand, with the deletion mapped to the first summand by inclusion. -/
theorem vertexDeletion_integralHomology_split {V : Type} [Finite V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) {k : ℕ} (hk : k ≠ 0)
    (hAbove : IsZero (integralSingularHomology k (geometricRealization (vertexLink K a))))
    (hLink : Module.Free ℤ (integralSingularHomology (k - 1) (geometricRealization (vertexLink K a)))) :
    ∃ C : ModuleCat ℤ, Module.Free ℤ C ∧
      ∃ e : integralSingularHomology k (geometricRealization K) ≅
          integralSingularHomology k (geometricRealization (vertexDeletion K a)) ⊞ C,
        vertexDeletionHomologyMap K a k ≫ e.hom = biprod.inl := by
  let f := vertexDeletionHomologyMap K a k
  obtain ⟨hMono, hExact⟩ := vertexDeletion_integralHomology_exact K a k hAbove
  obtain ⟨δ, hδ⟩ := hExact hk
  let := abstractComplex_integralHomology_finite (vertexLink K a) (k - 1)
  let : Module ℤ (LinearMap.range δ.hom) := (LinearMap.range δ.hom).module
  let C := ModuleCat.of ℤ (LinearMap.range δ.hom)
  let g : _ ⟶ C := ModuleCat.ofHom δ.hom.rangeRestrict
  have hfg : f ≫ g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change δ.hom.rangeRestrict (f.hom x) = (0 : LinearMap.range δ.hom)
    exact Subtype.ext ((hδ _).mpr ⟨x, rfl⟩)
  let S := ShortComplex.mk f g hfg
  have hS : S.ShortExact := {
    exact := (ShortComplex.moduleCat_exact_iff S).mpr fun x hx =>
      (hδ x).mp (congrArg Subtype.val hx)
    mono_f := hMono
    epi_g := (ModuleCat.epi_iff_surjective g).mpr (LinearMap.surjective_rangeRestrict _) }
  let := hLink
  have hC : Module.Free ℤ C := by
    obtain ⟨_, b⟩ := (LinearMap.range δ.hom).basisOfPid (Module.Free.chooseBasis ℤ _)
    exact Module.Free.of_basis b
  let split := hS.splittingOfProjective
  refine ⟨C, hC, split.isoBinaryBiproduct, ?_⟩
  change S.f ≫ split.isoBinaryBiproduct.hom = biprod.inl
  apply biprod.hom_ext <;> simp

end
end DaisyRips
