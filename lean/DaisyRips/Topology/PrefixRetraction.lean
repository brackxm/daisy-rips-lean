/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.CountedFiltration

open ContinuousMap Convexity Finset Set SimpleGraph

namespace DaisyRips

/-- A mapping cone retracts onto its old space when its attaching map is nullhomotopic. -/
theorem standardMappingCone_old_hasRetraction {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A, X)) (hf : f.Nullhomotopic) :
    ∃ r : C(StandardMappingCone f, X), Function.LeftInverse r (standardMappingConeOld f) := by
  obtain ⟨p, ⟨H⟩⟩ := hf
  let c := intervalConeDesc f p H
  have hc : (ContinuousMap.id X).comp f = c.comp intervalConeBase := by
    ext x
    exact (H.map_zero_left x).symm
  exact ⟨attachmentPushoutMap f intervalConeBase (ContinuousMap.id X) c hc, fun _ => rfl⟩

/-- The deletion inclusion itself has a continuous retraction when the link inclusion is nullhomotopic. -/
theorem vertexDeletion_hasRetraction {V : Type*} [Finite V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) (h : (vertexLinkInclusion K a).Nullhomotopic) :
    ∃ r : C(geometricRealization K, geometricRealization (vertexDeletion K a)),
      Function.LeftInverse r (realizationMap Subtype.val (fun _ hs => hs)) := by
  obtain ⟨r, hr⟩ := standardMappingCone_old_hasRetraction (vertexLinkInclusion K a) h
  let E := deletionLinkMappingConeHomeomorph K a
  refine ⟨r.comp ⟨E.symm, E.symm.continuous⟩, ?_⟩
  intro x
  have hx : E (standardMappingConeOld (vertexLinkInclusion K a) x) =
      realizationMap Subtype.val (fun _ hs => hs) x := rfl
  change r (E.symm (realizationMap Subtype.val (fun _ hs => hs) x)) = x
  rw [← hx, E.symm_apply_apply]
  exact hr x

/-- Restricting the vertex family of a scale-two complex induces the full subcomplex. -/
theorem scaleTwoRipsSubfamily_face_iff {α : Type*} [DecidableEq α]
    {D E : Set (Finset α)} (h : E ⊆ D) (s : Finset E) :
    s.image (Set.inclusion h) ∈ scaleTwoRipsComplex D ↔ s ∈ scaleTwoRipsComplex E := by
  simp only [scaleTwoRipsComplex, mem_cliqueComplex_iff, Finset.image_nonempty, Finset.coe_image]
  apply and_congr_right
  intro _
  constructor
  · intro hs a ha b hb hab
    obtain ⟨_, hdist⟩ := hs (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
      (fun he => hab (Set.inclusion_injective h he))
    exact ⟨hab, hdist⟩
  · rintro hs _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    obtain ⟨_, hdist⟩ := hs ha hb (fun he => hab (congrArg (Set.inclusion h) he))
    exact ⟨hab, hdist⟩

abbrev colexPrefix {α : Type*} [LinearOrder α] (D : Set (Finset α)) (S : Finset α) :=
  {T | T ∈ D ∧ toColex T ≤ toColex S}

abbrev strictColexPrefix {α : Type*} [LinearOrder α] (D : Set (Finset α)) (S : Finset α) :=
  {T | T ∈ D ∧ toColex T < toColex S}

private theorem strictColexPrefix_subset {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) : strictColexPrefix D S ⊆ colexPrefix D S :=
  fun _ h => ⟨h.1, h.2.le⟩

/-- The inclusion of the preceding prefix into the current prefix on its vertices. -/
def colexPrefixVertexEmbedding {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) : strictColexPrefix D S ↪ colexPrefix D S :=
  ⟨Set.inclusion (strictColexPrefix_subset D S), Set.inclusion_injective _⟩

theorem colexPrefixVertexEmbedding_faces {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) (F : Finset (strictColexPrefix D S))
    (hF : F ∈ scaleTwoRipsComplex (strictColexPrefix D S)) :
    F.image (colexPrefixVertexEmbedding D S) ∈ scaleTwoRipsComplex (colexPrefix D S) :=
  (scaleTwoRipsSubfamily_face_iff (strictColexPrefix_subset D S) F).mpr hF

private def strictColexPrefixDeletionIso {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α} (hS : S ∈ D) :
    AbstractComplexIso (scaleTwoRipsComplex (strictColexPrefix D S))
      (vertexDeletion (scaleTwoRipsComplex (colexPrefix D S)) ⟨S, hS, le_rfl⟩) where
  toEquiv := {
    toFun := fun T => ⟨colexPrefixVertexEmbedding D S T, fun h =>
      (ne_of_lt T.prop.2) (congrArg (fun U : colexPrefix D S => toColex U.val) h)⟩
    invFun := fun T => ⟨T.val.val, T.val.prop.1,
      lt_of_le_of_ne T.val.prop.2 (fun h => T.prop (Subtype.ext (toColex.injective h)))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  map_face_iff := by
    intro F
    change (F.map _).image Subtype.val ∈ scaleTwoRipsComplex (colexPrefix D S) ↔ _
    rw [Finset.map_eq_image, Finset.image_image]
    exact scaleTwoRipsSubfamily_face_iff (strictColexPrefix_subset D S) F

theorem colexPrefix_downClosed {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} (hD : DownClosed D) (S : Finset α) :
    DownClosed (colexPrefix D S) :=
  fun _ _ hT hUT => ⟨hD hT.1 hUT, (Finset.Colex.toColex_le_toColex_of_subset hUT).trans hT.2⟩

theorem strictColexPrefix_downClosed {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} (hD : DownClosed D) (S : Finset α) :
    DownClosed (strictColexPrefix D S) :=
  fun _ _ hT hUT => ⟨hD hT.1 hUT, (Finset.Colex.toColex_le_toColex_of_subset hUT).trans_lt hT.2⟩

theorem strictColexPrefix_nonempty {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    (strictColexPrefix D S).Nonempty :=
  ⟨∅, hD hS (Finset.empty_subset _),
    lt_of_le_of_ne (Finset.Colex.toColex_le_toColex_of_subset (Finset.empty_subset _))
      (fun h => hne.ne_empty (toColex.injective h.symm))⟩

/-- The actual inclusion of the strict prefix into the next stage has a continuous retraction. -/
theorem scaleTwoColexPrefix_hasRetraction {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    ∃ r : C(geometricRealization (scaleTwoRipsComplex (colexPrefix D S)),
        geometricRealization (scaleTwoRipsComplex (strictColexPrefix D S))),
      Function.LeftInverse r
        (realizationMap (colexPrefixVertexEmbedding D S) (colexPrefixVertexEmbedding_faces D S)) := by
  let P := colexPrefix D S
  let Q := strictColexPrefix D S
  let K := scaleTwoRipsComplex P
  let a : P := ⟨S, hS, le_rfl⟩
  let e := realizationHomeomorphOfIso (strictColexPrefixDeletionIso hS)
  obtain ⟨eQ⟩ := scaleTwoRips_countedSphereModel (strictColexPrefix_downClosed hD S)
    (strictColexPrefix_nonempty hD hS hne)
  obtain ⟨eL⟩ := earlierLink_countedSphereModel hD hS hne
  let eLink := (realizationHomotopyEquivOfIso
    (scaleTwoPrefixLinkIsoEarlierLink (P := P) (fun _ => Iff.rfl) hS)).trans eL
  have hnull := nullhomotopic_of_models eLink (e.symm.toHomotopyEquiv.trans eQ)
    (concreteSphereBouquet_modelMapsNull (explicitLocalSphereCount D S) (explicitGlobalSphereCount Q))
    (vertexLinkInclusion K a)
  obtain ⟨r, hr⟩ := vertexDeletion_hasRetraction K a hnull
  refine ⟨(⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp r, ?_⟩
  intro x
  have hx : realizationMap Subtype.val (fun _ hs => hs) (e x) =
      realizationMap (colexPrefixVertexEmbedding D S) (colexPrefixVertexEmbedding_faces D S) x := by
    apply Subtype.ext
    change (x.val.map (strictColexPrefixDeletionIso hS).toEquiv).map Subtype.val =
      x.val.map (colexPrefixVertexEmbedding D S)
    rw [StdSimplex.map_map]
    rfl
  change e.symm (r _) = x
  rw [← hx, hr (e x), e.symm_apply_apply]

end DaisyRips
