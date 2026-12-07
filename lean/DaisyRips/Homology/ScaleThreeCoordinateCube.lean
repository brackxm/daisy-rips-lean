/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.ScaleThreeCube
import DaisyRips.Homology.IntegralHomologyModels
import DaisyRips.Homology.CircleIntegralHomology

open Finset SimpleGraph CategoryTheory AlgebraicTopology Convexity
open scoped Classical symmDiff

namespace DaisyRips

noncomputable abbrev FourCubeScaleThreeRealization :=
  geometricRealization (cliqueComplex fourCubeScaleThreeGraph)

/-- Integral H₇ of the Euclidean seven-sphere. -/
noncomputable def sevenSphereIntegralHomologySevenIso :
    integralSingularHomology 7 (EuclideanSphereModel 7) ≅ ModuleCat.of ℤ ℤ :=
    euclideanSphereIntegralHomologyShiftIso 6 7 6 rfl (by decide) (by decide) ≪≫
    euclideanSphereIntegralHomologyShiftIso 5 6 5 rfl (by decide) (by decide) ≪≫
    euclideanSphereIntegralHomologyShiftIso 4 5 4 rfl (by decide) (by decide) ≪≫
    euclideanSphereIntegralHomologyShiftIso 3 4 3 rfl (by decide) (by decide) ≪≫
    threeSphereIntegralHomologyThreeIso

/-- Integral H₇ of the actual scale-three realization of a single four-cube. -/
noncomputable def fourCubeScaleThreeIntegralH7Iso :
    integralSingularHomology 7 FourCubeScaleThreeRealization ≅ ModuleCat.of ℤ ℤ :=
  integralSingularHomologyIso 7
      (((realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso fourCubeScaleThreeGraphIso)).symm.trans
        (crossPolytopeSphereHomeomorph 7)).toHomotopyEquiv) ≪≫
    sevenSphereIntegralHomologySevenIso

/-- The vertex map from a coordinate four-cube into any family containing it. -/
def scaleThreeCoordinateCubeEmbeddingOfContained {α : Type} [DecidableEq α]
    {D : Set (Finset α)} {B : Finset α} {e : Fin 4 ↪ α}
    (hb : Disjoint B (univ.map e)) (hC : ∀ p, coordinateFourCubeVertex B e p ∈ D) :
    Finset (Fin 4) ↪ D where
  toFun p := ⟨coordinateFourCubeVertex B e p, hC p⟩
  inj' _ _ he := coordinateFourCubeVertex_injective hb (congrArg Subtype.val he)

theorem scaleThreeCoordinateCubeEmbeddingOfContained_faces {α : Type} [DecidableEq α]
    {D : Set (Finset α)} {B : Finset α} {e : Fin 4 ↪ α}
    (hb : Disjoint B (univ.map e)) (hC : ∀ p, coordinateFourCubeVertex B e p ∈ D) :
    ∀ s : Finset (Finset (Fin 4)), s ∈ cliqueComplex fourCubeScaleThreeGraph →
      s.image (scaleThreeCoordinateCubeEmbeddingOfContained hb hC) ∈ scaleThreeRipsComplex D := by
  intro s hs
  let vertex := scaleThreeCoordinateCubeEmbeddingOfContained hb hC
  refine ⟨hs.1.image _, ?_⟩
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have hadj := hs.2 hu hv (fun he => hxy (congrArg vertex he))
  refine ⟨hxy, ?_⟩
  change (coordinateFourCubeVertex B e u ∆ coordinateFourCubeVertex B e v).card ≤ 3
  rw [coordinateFourCubeVertex_symmDiff_card hb]
  exact hadj.2

/-- In a downset, containment of the top vertex suffices. -/
def scaleThreeCoordinateCubeEmbedding {α : Type} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) {B : Finset α} {e : Fin 4 ↪ α}
    (hb : Disjoint B (univ.map e)) (htop : B ∪ univ.map e ∈ D) : Finset (Fin 4) ↪ D :=
  scaleThreeCoordinateCubeEmbeddingOfContained hb (fun p =>
    hD htop (Finset.union_subset_union Finset.Subset.rfl (Finset.map_subset_map.mpr (subset_univ p))))

theorem scaleThreeCoordinateCubeEmbedding_faces {α : Type} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) {B : Finset α} {e : Fin 4 ↪ α}
    (hb : Disjoint B (univ.map e)) (htop : B ∪ univ.map e ∈ D) :
    ∀ s : Finset (Finset (Fin 4)), s ∈ cliqueComplex fourCubeScaleThreeGraph →
      s.image (scaleThreeCoordinateCubeEmbedding hD hb htop) ∈ scaleThreeRipsComplex D :=
  scaleThreeCoordinateCubeEmbeddingOfContained_faces hb _

/-- On a ground type of cardinality four the full realization is the
cross-polytope seven-sphere. -/
noncomputable def scaleThreeFullCubeFourHomeomorph {α : Type} [DecidableEq α] [Fintype α]
    (hα : Fintype.card α = 4) :
    geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α))) ≃ₜ
      EuclideanSphereModel 7 := by
  let e := (Fintype.equivFinOfCardEq hα).symm
  have hb : Disjoint (∅ : Finset α) (univ.map e.toEmbedding) := by simp
  let j : Finset (Fin 4) ↪ (Set.univ : Set (Finset α)) :=
    scaleThreeCoordinateCubeEmbeddingOfContained (B := ∅) (e := e.toEmbedding) hb (by
      intro p
      exact Set.mem_univ _)
  have hsur : Function.Surjective j := by
    intro x
    refine ⟨coordinateFourCubeProjection e.toEmbedding x.val, Subtype.ext ?_⟩
    change coordinateFourCubeVertex ∅ e.toEmbedding (coordinateFourCubeProjection e.toEmbedding x.val) = x.val
    ext a
    obtain ⟨i, rfl⟩ := e.surjective a
    simp [coordinateFourCubeVertex, coordinateFourCubeProjection]
  let g : fourCubeScaleThreeGraph ≃g scaleThreeRipsGraph (Set.univ : Set (Finset α)) := by
    refine ⟨Equiv.ofBijective j ⟨j.injective, hsur⟩, ?_⟩
    intro a b
    change (j a ≠ j b ∧ (coordinateFourCubeVertex ∅ e.toEmbedding a ∆
      coordinateFourCubeVertex ∅ e.toEmbedding b).card ≤ 3) ↔
      (a ≠ b ∧ (a ∆ b).card ≤ 3)
    rw [coordinateFourCubeVertex_symmDiff_card hb, j.injective.ne_iff]
  exact (realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso
    (fourCubeScaleThreeGraphIso.trans g))).symm.trans (crossPolytopeSphereHomeomorph 7)

/-- On at most four coordinates a nonempty downset either contracts to its
empty vertex or is the full four-cube sphere. -/
theorem scaleThreeRips_smallDownset {α : Type} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty) (hα : Fintype.card α ≤ 4) :
    ((∀ X ∈ D, (X : Finset α).card ≤ 3) ∧
      ContractibleSpace (geometricRealization (scaleThreeRipsComplex D))) ∨
      (D = Set.univ ∧ Fintype.card α = 4 ∧ Nonempty
        (geometricRealization (scaleThreeRipsComplex D) ≃ₜ EuclideanSphereModel 7)) := by
  by_cases hsmall : ∀ X ∈ D, (X : Finset α).card ≤ 3
  · obtain ⟨X, hX⟩ := hne
    let v : D := ⟨∅, hD hX (Finset.empty_subset X)⟩
    refine .inl ⟨hsmall, scaleThreeRips_contractible_of_center v ?_⟩
    intro x
    have he : v.val ∆ x.val = x.val := by ext a; simp [v, Finset.mem_symmDiff]
    rw [he]
    exact hsmall x.val x.prop
  · push Not at hsmall
    obtain ⟨X, hX, hlarge⟩ := hsmall
    have hx := Finset.card_le_univ X
    have hf : Fintype.card α = 4 := by omega
    have hX' : X = univ := Finset.eq_of_subset_of_card_le (subset_univ _) (by simp; omega)
    have huniv : D = Set.univ := Set.eq_univ_of_forall (fun Y => hD (hX' ▸ hX) (subset_univ Y))
    exact Or.inr ⟨huniv, hf, ⟨huniv.symm ▸ scaleThreeFullCubeFourHomeomorph hf⟩⟩

/-- At every degree the homology map induced by inclusion of a flag downset
into the full cube is a split injection. -/
theorem scaleThreeRips_flag_integralHomology_inclusion_split {α : Type}
    [DecidableEq α] [Fintype α] {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty)
    (hflag : MinimalNonfaceSizeBound D 2) (n : ℕ) :
    let A := integralSingularHomology n (geometricRealization (scaleThreeRipsComplex D))
    let B := integralSingularHomology n
      (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α))))
    let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
    ∃ p : B ⟶ A, H.map (TopCat.ofHom (scaleThreeRipsInclusionMap (Set.subset_univ D))) ≫ p = 𝟙 A := by
  obtain ⟨p, hpj⟩ := scaleThreeRips_flag_inclusion_retract hD hne hflag
  have hcomp : TopCat.ofHom (scaleThreeRipsInclusionMap (Set.subset_univ D)) ≫ TopCat.ofHom p = 𝟙 _ := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext hpj
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  exact ⟨H.map (TopCat.ofHom p), by rw [← H.map_comp, hcomp, H.map_id]⟩

/-- At every degree the scale-three integral homology of a flag downset
is a retract of that of the full cube. -/
theorem scaleThreeRips_flag_integralHomology_split {α : Type} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty)
    (hflag : MinimalNonfaceSizeBound D 2) (n : ℕ) :
    let A := integralSingularHomology n (geometricRealization (scaleThreeRipsComplex D))
    let B := integralSingularHomology n
      (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α))))
    ∃ (j : A ⟶ B) (p : B ⟶ A), j ≫ p = 𝟙 A := by
  obtain ⟨p, hpj⟩ := scaleThreeRips_flag_integralHomology_inclusion_split hD hne hflag n
  exact ⟨_, p, hpj⟩

/-- The vertex projection is a simplicial retraction onto a coordinate four-cube. -/
theorem scaleThreeRips_coordinateFourCube_retract {α : Type} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) {B : Finset α} {e : Fin 4 ↪ α}
    (hb : Disjoint B (univ.map e)) (htop : B ∪ univ.map e ∈ D) :
    ∃ (p : C(geometricRealization (scaleThreeRipsComplex D), FourCubeScaleThreeRealization)),
      Function.LeftInverse p (realizationMap (scaleThreeCoordinateCubeEmbedding hD hb htop)
        (scaleThreeCoordinateCubeEmbedding_faces hD hb htop)) := by
  let vertex := scaleThreeCoordinateCubeEmbedding hD hb htop
  let proj (v : D) : Finset (Fin 4) := coordinateFourCubeProjection e v.1
  have pface : ∀ s : Finset D, s ∈ scaleThreeRipsComplex D →
      s.image proj ∈ cliqueComplex fourCubeScaleThreeGraph := by
    intro s hs
    refine ⟨hs.1.image _, ?_⟩
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hadj := hs.2 hu hv (fun he => hxy (congrArg proj he))
    exact ⟨hxy, (coordinateFourCubeProjection_dist_le e u.1 v.1).trans hadj.2⟩
  refine ⟨realizationMap proj pface, ?_⟩
  intro x
  apply Subtype.ext
  change (x.1.map vertex).map proj = x.1
  rw [← StdSimplex.map_comp]
  have hcomp : proj ∘ vertex = id := funext (coordinateFourCubeProjection_vertex hb)
  rw [hcomp, StdSimplex.map_id]

/-- Any contained coordinate four-cube already forces nonzero integral H₇. -/
theorem scaleThreeRips_integralH7_rank_pos_of_coordinateFourCube {α : Type} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) {B : Finset α} {e : Fin 4 ↪ α}
    (hb : Disjoint B (univ.map e)) (htop : B ∪ univ.map e ∈ D) :
    1 ≤ Module.rank ℤ (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex D))) := by
  let j := realizationMap (scaleThreeCoordinateCubeEmbedding hD hb htop)
    (scaleThreeCoordinateCubeEmbedding_faces hD hb htop)
  obtain ⟨p, hpj⟩ := scaleThreeRips_coordinateFourCube_retract hD hb htop
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 7).obj (ModuleCat.of ℤ ℤ)
  let j' := TopCat.ofHom j
  let p' := TopCat.ofHom p
  have hi : j' ≫ p' = 𝟙 _ := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext hpj
  have hHi : H.map j' ≫ H.map p' = 𝟙 _ := by
    rw [← H.map_comp, hi]
    exact H.map_id _
  have hinj : Function.Injective (H.map j').hom := by
    apply (show Function.LeftInverse (H.map p').hom (H.map j').hom from ?_).injective
    intro x
    exact congrArg (fun f => f.hom x) hHi
  have hrank := LinearMap.rank_le_of_injective (H.map j').hom hinj
  exact (fourCubeScaleThreeIntegralH7Iso.toLinearEquiv.rank_eq.trans
    (CommSemiring.rank_self ℤ)) ▸ hrank

end DaisyRips
