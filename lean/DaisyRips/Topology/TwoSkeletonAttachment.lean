/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.ComplexIntervalCone

open ContinuousMap Convexity Set

namespace DaisyRips

theorem finsetOption_card_le_coneDrop_add_one {V : Type*} [DecidableEq V]
    (S : Finset (Option V)) : S.card≤(coneDrop S).card+1 := by
  classical
  have hs : S⊆insert none ((coneDrop S).image Option.some) := by
    intro q hq
    cases q with
    | none => exact Finset.mem_insert_self _ _
    | some v => exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_image.mpr ⟨v,(mem_coneDrop S v).mpr hq,rfl⟩))
  calc
    S.card ≤ (insert none ((coneDrop S).image Option.some)).card := Finset.card_le_card hs
    _ ≤ ((coneDrop S).image Option.some).card+1 := Finset.card_insert_le _ _
    _ = (coneDrop S).card+1 := by rw [Finset.card_image_of_injective _ (Option.some_injective V)]

theorem coneDrop_image_some_eq_erase {V : Type*} [DecidableEq V]
    (S : Finset (Option V)) : (coneDrop S).image Option.some=S.erase none := by
  ext q
  cases q <;> simp

theorem coneDrop_card_of_none_mem {V : Type*} [DecidableEq V]
    (S : Finset (Option V)) (h : none∈S) : (coneDrop S).card+1=S.card := by
  have hc := congrArg Finset.card (coneDrop_image_some_eq_erase S)
  rw [Finset.card_image_of_injective _ (Option.some_injective V),Finset.card_erase_of_mem h] at hc
  have hp := Finset.card_pos.mpr ⟨none,h⟩
  omega

theorem twoSkeletonOld_face_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) (S : Finset V) :
    S.image Option.some∈cliqueSkeleton (attachVertexGraph G N) 2 ↔ S∈cliqueSkeleton G 2 := by
  simp only [mem_cliqueSkeleton,Finset.image_nonempty,Finset.coe_image,
    attachVertexGraph_isClique_image,Finset.card_image_of_injective _ (Option.some_injective V)]

noncomputable def twoSkeletonOldInclusion {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    C(geometricRealization (cliqueSkeleton G 2),
      geometricRealization (cliqueSkeleton (attachVertexGraph G N) 2)) :=
  realizationMap Option.some (fun S hS => (twoSkeletonOld_face_iff G N S).mpr hS)

theorem twoSkeletonNeighbor_face {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) (S : Finset N) (hS : S∈cliqueSkeleton (G.induce N) 1) :
    S.image Subtype.val∈cliqueSkeleton G 2 := by
  refine ⟨Finset.image_nonempty.mpr hS.1,?_,?_⟩
  · intro v hv w hw hvw
    obtain ⟨a,ha,hav⟩ := Finset.mem_image.mp hv
    obtain ⟨b,hb,hbw⟩ := Finset.mem_image.mp hw
    subst v
    subst w
    exact hS.2.1 ha hb (fun h => hvw (congrArg Subtype.val h))
  · have hc := Finset.card_image_le (s := S) (f := Subtype.val)
    have hs := hS.2.2
    omega

/-- Actual attaching map from the neighbor ONE-complex into the old TWO-skeleton. -/
noncomputable def twoSkeletonNeighborInclusion {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    C(geometricRealization (cliqueSkeleton (G.induce N) 1),geometricRealization (cliqueSkeleton G 2)) :=
  realizationMap Subtype.val (twoSkeletonNeighbor_face G N)

theorem twoSkeletonCone_image_face {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) (S : Finset (Option N))
    (hS : S∈abstractConeComplex (cliqueSkeleton (G.induce N) 1)) :
    S.image (attachmentConeVertexMap N)∈cliqueSkeleton (attachVertexGraph G N) 2 := by
  have hs := (coneOneSkeleton_face_iff (G.induce N) S).mp hS
  have hf : S∈cliqueComplex (attachVertexGraph (G.induce N) Set.univ) := by
    apply (attachVertexGraph_face_iff _ _ _).mpr
    refine ⟨hs.1,?_,by simp⟩
    intro v hv w hw hvw
    exact hs.2.1 ((mem_coneDrop S v).mpr hv) ((mem_coneDrop S w).mpr hw) hvw
  have hi := (attachmentCone_image_face_iff G N S).mpr hf
  refine ⟨hi.1,hi.2,?_⟩
  have hc := Finset.card_image_le (s := S) (f := attachmentConeVertexMap N)
  have hb := finsetOption_card_le_coneDrop_add_one S
  omega

noncomputable def twoSkeletonConeInclusion {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    C(geometricRealization (abstractConeComplex (cliqueSkeleton (G.induce N) 1)),
      geometricRealization (cliqueSkeleton (attachVertexGraph G N) 2)) :=
  realizationMap (attachmentConeVertexMap N) (twoSkeletonCone_image_face G N)

theorem twoSkeletonAttachment_square {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    (twoSkeletonOldInclusion G N).comp (twoSkeletonNeighborInclusion G N)=
      (twoSkeletonConeInclusion G N).comp (complexConeBaseInclusion (cliqueSkeleton (G.induce N) 1)) := by
  ext x : 1
  apply Subtype.ext
  change StdSimplex.map Option.some (StdSimplex.map Subtype.val x.1)=
    StdSimplex.map (attachmentConeVertexMap N) (StdSimplex.map Option.some x.1)
  rw [← StdSimplex.map_comp,← StdSimplex.map_comp]
  rfl

theorem isEmbedding_twoSkeletonOldInclusion {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) : Topology.IsEmbedding (twoSkeletonOldInclusion G N) :=
  isEmbedding_realizationMap _ (Option.some_injective V) _

theorem isEmbedding_twoSkeletonConeInclusion {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) : Topology.IsEmbedding (twoSkeletonConeInclusion G N) :=
  isEmbedding_realizationMap _ (attachmentConeVertexMap_injective N) _

@[simp] theorem twoSkeletonOldInclusion_none {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) (x : geometricRealization (cliqueSkeleton G 2)) :
    (twoSkeletonOldInclusion G N x).1.weights none=0 := by
  change (StdSimplex.map Option.some x.1).weights none=0
  rw [StdSimplex.weights_map]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

@[simp] theorem twoSkeletonConeInclusion_none {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (abstractConeComplex (cliqueSkeleton (G.induce N) 1))) :
    (twoSkeletonConeInclusion G N x).1.weights none=x.1.weights none := by
  change (StdSimplex.map (attachmentConeVertexMap N) x.1).weights
    (attachmentConeVertexMap N none)=x.1.weights none
  rw [StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective (attachmentConeVertexMap_injective N) _ none

theorem twoSkeletonOldInclusion_range {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (cliqueSkeleton (attachVertexGraph G N) 2)) :
    x∈Set.range (twoSkeletonOldInclusion G N) ↔ x.1.weights none=0 := by
  rw [show x∈Set.range (twoSkeletonOldInclusion G N) ↔
    (x.1.weights.support : Set (Option V))⊆Set.range Option.some from
    realizationMap_range_iff Option.some (Option.some_injective V) (twoSkeletonOld_face_iff G N) x]
  constructor
  · intro h
    by_contra hn
    obtain ⟨v,hv⟩ := h (Finsupp.mem_support_iff.mpr hn)
    cases hv
  · intro h v hv
    cases v with
    | none => exact False.elim ((Finsupp.mem_support_iff.mp hv) h)
    | some v => exact ⟨v,rfl⟩

end DaisyRips
