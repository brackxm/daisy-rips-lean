/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.ComplexIntervalCone
import DaisyRips.Topology.MappingConeWedge

open Convexity ContinuousMap Finset Set SimpleGraph

namespace DaisyRips

/-- The induced subcomplex on the vertices other than the deleted vertex. -/
def vertexDeletion {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) :
    AbstractSimplicialComplex {v : V // v ≠ a} where
  faces := {S | S.image Subtype.val ∈ K}
  isRelLowerSet_faces := by
    intro S hS
    refine ⟨Finset.image_nonempty.mp (K.isRelLowerSet_faces hS).1, ?_⟩
    intro T hTS hT
    exact (K.isRelLowerSet_faces hS).2 (Finset.image_subset_image hTS) (hT.image _)
  singleton_mem v := by
    simpa using (show ({v.1} : Finset V) ∈ K from K.singleton_mem v.1)

/-- Vertices of the link are the other vertices whose edge to the apex is a face. -/
abbrev LinkVertex {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) (a : V) :=
  {v : V // v ≠ a ∧ insert a ({v} : Finset V) ∈ K}

/-- The link of a vertex in an arbitrary abstract simplicial complex. -/
def vertexLink {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) : AbstractSimplicialComplex (LinkVertex K a) where
  faces := {S | S.Nonempty ∧ insert a (S.image Subtype.val) ∈ K}
  isRelLowerSet_faces := by
    intro S hS
    refine ⟨hS.1, ?_⟩
    intro T hTS hT
    exact ⟨hT, (K.isRelLowerSet_faces hS.2).2
      (Finset.insert_subset_insert _ (Finset.image_subset_image hTS)) (Finset.insert_nonempty _ _)⟩
  singleton_mem v := ⟨Finset.singleton_nonempty _, by simpa using v.2.2⟩

theorem mem_cliqueLinkVertex_iff_adj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (a v : V) :
    (v ≠ a ∧ insert a ({v} : Finset V) ∈ cliqueComplex G) ↔ G.Adj a v := by
  simp only [mem_cliqueComplex_iff, Finset.insert_nonempty, true_and,
    Finset.coe_insert, Finset.coe_singleton, G.isClique_pair]
  exact ⟨fun ⟨hne, h⟩ => h hne.symm, fun h => ⟨h.ne.symm, fun _ => h⟩⟩

/-- In a flag complex the link is the flag complex of the induced graph on its vertices. -/
theorem vertexLink_cliqueComplex_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a : V) :
    vertexLink (cliqueComplex G) a =
      cliqueComplex (G.induce {v | v ≠ a ∧ insert a ({v} : Finset V) ∈ cliqueComplex G}) := by
  ext S
  change (S.Nonempty ∧ insert a (S.image Subtype.val) ∈ cliqueComplex G) ↔
    S ∈ cliqueComplex (G.induce {v | v ≠ a ∧ insert a ({v} : Finset V) ∈ cliqueComplex G})
  simp only [mem_cliqueComplex_iff, Finset.insert_nonempty, true_and,
    Finset.coe_insert, Finset.coe_image, G.isClique_insert]
  constructor
  · exact fun ⟨hne, hc, _⟩ => ⟨hne, isClique_induce_iff.mpr hc⟩
  · rintro ⟨hne, hc⟩
    refine ⟨hne, isClique_induce_iff.mp hc, ?_⟩
    rintro _ ⟨v, _, rfl⟩ _
    exact (mem_cliqueLinkVertex_iff_adj G a v).mp v.2

private def linkToDeletion {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {a : V} (v : LinkVertex K a) : {v : V // v ≠ a} :=
  ⟨v.1, v.2.1⟩

/-- The actual inclusion of the link into the deletion. -/
noncomputable def vertexLinkInclusion {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) :
    C(geometricRealization (vertexLink K a), geometricRealization (vertexDeletion K a)) :=
  realizationMap linkToDeletion (fun S hS => by
    change (S.image linkToDeletion).image Subtype.val ∈ K
    rw [Finset.image_image]
    exact (K.isRelLowerSet_faces hS.2).2 (Finset.subset_insert _ _) (hS.1.image _))

/-- Passing from the link into the deletion retains the vertices of the
support and forgets their link membership proofs. -/
theorem vertexLinkInclusion_support {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) (x : geometricRealization (vertexLink K a)) :
    (vertexLinkInclusion K a x).val.weights.support =
      x.val.weights.support.image (fun v => (⟨v.val, v.prop.1⟩ : {v : V // v ≠ a})) :=
  realizationMap_support _ _ x

private noncomputable def deletionInclusion {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) :
    C(geometricRealization (vertexDeletion K a), geometricRealization K) :=
  realizationMap Subtype.val (fun _ hS => hS)

/-- The vertex embedding of the closed star, presented as the cone on the link. -/
def coneToComplex {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {a : V} : Option (LinkVertex K a) → V
  | none => a
  | some v => v.1

theorem coneToComplex_injective {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {a : V} :
    Function.Injective (coneToComplex (K := K) (a := a)) := by
  intro u v h
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v => exact (v.2.1 h.symm).elim
  | some u =>
    cases v with
    | none => exact (u.2.1 h).elim
    | some v => exact congrArg some (Subtype.ext h)

private theorem insert_image_coneToComplex {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {a : V} (S : Finset (Option (LinkVertex K a))) :
    insert a (S.image coneToComplex) = insert a ((coneDrop S).image Subtype.val) := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_image, mem_coneDrop]
  constructor
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl rfl
    · cases u with
      | none => exact Or.inl rfl
      | some u => exact Or.inr ⟨u, hu, rfl⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨some u, hu, rfl⟩

theorem cone_face_iff {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {a : V} (S : Finset (Option (LinkVertex K a))) :
    S ∈ abstractConeComplex (vertexLink K a) ↔
      S.Nonempty ∧ insert a (S.image coneToComplex) ∈ K := by
  rw [mem_abstractConeComplex, insert_image_coneToComplex]
  by_cases h : coneDrop S = ∅
  · simp [h, show ({a} : Finset V) ∈ K from K.singleton_mem a]
  · simp only [h, false_or]
    change S.Nonempty ∧ ((coneDrop S).Nonempty ∧ _) ↔ S.Nonempty ∧ _
    simp [Finset.nonempty_iff_ne_empty.mpr h]

private theorem cone_image_face {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {a : V} {S : Finset (Option (LinkVertex K a))}
    (hS : S ∈ abstractConeComplex (vertexLink K a)) : S.image coneToComplex ∈ K := by
  obtain ⟨hne, hf⟩ := (cone_face_iff S).mp hS
  exact (K.isRelLowerSet_faces hf).2 (Finset.subset_insert _ _) (hne.image _)

private noncomputable def starInclusion {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) :
    C(geometricRealization (abstractConeComplex (vertexLink K a)), geometricRealization K) :=
  realizationMap coneToComplex (fun _ => cone_image_face)

private theorem deletion_star_square {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) :
    (deletionInclusion K a).comp (vertexLinkInclusion K a) =
      (starInclusion K a).comp (complexConeBaseInclusion (vertexLink K a)) := by
  ext x : 1
  apply Subtype.ext
  change (x.1.map linkToDeletion).map Subtype.val =
    (x.1.map Option.some).map coneToComplex
  rw [StdSimplex.map_map, StdSimplex.map_map]
  rfl

private theorem deletion_star_cover {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) (x : geometricRealization K) :
    x ∈ Set.range (deletionInclusion K a) ∨ x ∈ Set.range (starInclusion K a) := by
  by_cases ha : a ∈ x.1.weights.support
  · right
    have hr : (x.1.weights.support : Set V) ⊆ Set.range (coneToComplex (K := K) (a := a)) := by
      intro v hv
      by_cases hva : v = a
      · exact ⟨none, hva.symm⟩
      · have hedge : insert a ({v} : Finset V) ∈ K :=
          (K.isRelLowerSet_faces x.2).2
            (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hv⟩)
            (Finset.insert_nonempty _ _)
        exact ⟨some ⟨v, hva, hedge⟩, rfl⟩
    obtain ⟨y, hy⟩ := simplexMap_exists_of_support_subset_range _ coneToComplex_injective x.1 hr
    have hs : y.weights.support.image coneToComplex = x.1.weights.support := by
      rw [← hy, StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg y.nonneg]
    have hf : y.weights.support ∈ abstractConeComplex (vertexLink K a) := by
      apply (cone_face_iff _).mpr
      exact ⟨y.support_weights_nonempty, by simpa only [hs, Finset.insert_eq_of_mem ha] using x.2⟩
    exact ⟨⟨y, hf⟩, Subtype.ext hy⟩
  · left
    apply (realizationMap_range_iff Subtype.val Subtype.val_injective (fun _ => Iff.rfl) x).mpr
    exact fun v hv => ⟨⟨v, fun h => ha (h ▸ hv)⟩, rfl⟩

private theorem deletion_star_overlap {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (a : V)
    (x : geometricRealization (vertexDeletion K a))
    (y : geometricRealization (abstractConeComplex (vertexLink K a)))
    (h : deletionInclusion K a x = starInclusion K a y) :
    ∃ z, vertexLinkInclusion K a z = x ∧ complexConeBaseInclusion (vertexLink K a) z = y := by
  have hw := congrArg (fun z : geometricRealization K => z.1.weights a) h
  change (x.1.map Subtype.val).weights a = (y.1.map coneToComplex).weights a at hw
  rw [StdSimplex.weights_map, StdSimplex.weights_map,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨v, hv⟩; exact v.2 hv)] at hw
  have hz : y.1.weights none = 0 := by
    simpa only [coneToComplex] using
      (Finsupp.mapDomain_apply_of_injective coneToComplex_injective y.1.weights none).symm.trans hw.symm
  obtain ⟨z, hzy⟩ := (complexConeBaseInclusion_range _ y).mpr hz
  refine ⟨z, (isEmbedding_realizationMap Subtype.val Subtype.val_injective
    (fun _ hS => hS)).injective ?_, hzy⟩
  change deletionInclusion K a (vertexLinkInclusion K a z) = deletionInclusion K a x
  exact (congrArg (fun f : C(geometricRealization (vertexLink K a), geometricRealization K) => f z)
    (deletion_star_square K a)).trans ((congrArg (starInclusion K a) hzy).trans h.symm)

/-- The realization of a finite complex is the standard mapping cone of the link
inclusion into the vertex deletion. -/
noncomputable def deletionLinkMappingConeHomeomorph {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (a : V) :
    StandardMappingCone (vertexLinkInclusion K a) ≃ₜ geometricRealization K := by
  let e := complexIntervalConeHomeomorph (vertexLink K a)
  let v := (starInclusion K a).comp ⟨e, e.continuous⟩
  have hs : Function.Injective (starInclusion K a) :=
    (isEmbedding_realizationMap coneToComplex coneToComplex_injective (fun _ => cone_image_face)).injective
  apply attachmentPushoutHomeomorph (vertexLinkInclusion K a) intervalConeBase
    (deletionInclusion K a) v
  · ext z : 1
    change deletionInclusion K a (vertexLinkInclusion K a z) =
      starInclusion K a (e (intervalConeBase z))
    rw [complexIntervalConeHomeomorph_base]
    exact congrArg (fun f : C(geometricRealization (vertexLink K a), geometricRealization K) => f z)
      (deletion_star_square K a)
  · exact (isEmbedding_realizationMap Subtype.val Subtype.val_injective (fun _ hS => hS)).injective
  · exact hs.comp e.injective
  · intro x
    rcases deletion_star_cover K a x with hx | ⟨y, hy⟩
    · exact Or.inl hx
    · obtain ⟨q, rfl⟩ := e.surjective y
      exact Or.inr ⟨q, hy⟩
  · intro x q h
    obtain ⟨z, hx, hy⟩ := deletion_star_overlap K a x (e q) h
    exact ⟨z, hx, e.injective ((complexIntervalConeHomeomorph_base _ z).trans hy)⟩

/-- A nullhomotopic link inclusion splits the realization as the deletion wedged
with the unreduced suspension of the link. -/
theorem deletionLink_splits_of_nullhomotopic {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (a : V) (h : (vertexLinkInclusion K a).Nullhomotopic) :
    ∃ p : geometricRealization (vertexDeletion K a),
      Nonempty (geometricRealization K ≃ₕ
        PointedWedge p (coneSuspensionSouth (geometricRealization (vertexLink K a)))) := by
  obtain ⟨p, ⟨e⟩⟩ := mappingCone_splits_of_nullhomotopic (vertexLinkInclusion K a) h
  exact ⟨p, ⟨(deletionLinkMappingConeHomeomorph K a).symm.toHomotopyEquiv.trans e⟩⟩

end DaisyRips
