/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.TwoSkeletonAttachment

open ContinuousMap Convexity Set

namespace DaisyRips

/-- The actual two-skeleton is covered by its old stage and the cone on the
neighbor one-complex. An active apex forces at most two old coordinates. -/
theorem twoSkeletonAttachment_cover {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (cliqueSkeleton (attachVertexGraph G N) 2)) :
    x∈Set.range (twoSkeletonOldInclusion G N) ∨ x∈Set.range (twoSkeletonConeInclusion G N) := by
  classical
  by_cases hn : x.1.weights none=0
  · exact Or.inl ((twoSkeletonOldInclusion_range G N x).mpr hn)
  · apply Or.inr
    have hf : x.1.weights.support∈cliqueComplex (attachVertexGraph G N) := ⟨x.2.1,x.2.2.1⟩
    have hc := (attachVertexGraph_face_iff G N _).mp hf
    have hxnone : none∈x.1.weights.support := Finsupp.mem_support_iff.mpr hn
    have hsub : (x.1.weights.support : Set (Option V))⊆Set.range (attachmentConeVertexMap N) := by
      intro q hq
      cases q with
      | none => exact ⟨none,rfl⟩
      | some v => exact ⟨some ⟨v,hc.2.2 hxnone v hq⟩,rfl⟩
    obtain ⟨y,hy⟩ := simplexMap_exists_of_support_subset_range (attachmentConeVertexMap N)
      (attachmentConeVertexMap_injective N) x.1 hsub
    have hsupp : y.weights.support.image (attachmentConeVertexMap N)=x.1.weights.support := by
      rw [← hy,StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg y.nonneg]
    have hyflag : y.weights.support∈cliqueComplex (attachVertexGraph (G.induce N) Set.univ) :=
      (attachmentCone_image_face_iff G N _).mp (by rw [hsupp];exact hf)
    have hcy := (attachVertexGraph_face_iff (G.induce N) Set.univ _).mp hyflag
    have hnone : none∈y.weights.support := by
      apply Finsupp.mem_support_iff.mpr
      intro hz
      have hcoord : (StdSimplex.map (attachmentConeVertexMap N) y).weights none=y.weights none := by
        rw [StdSimplex.weights_map]
        exact Finsupp.mapDomain_apply_of_injective (attachmentConeVertexMap_injective N) _ none
      rw [hy,hz] at hcoord
      exact hn hcoord
    have hycard : y.weights.support.card=x.1.weights.support.card := by
      have hi := Finset.card_image_of_injective y.weights.support (attachmentConeVertexMap_injective N)
      rw [hsupp] at hi
      exact hi.symm
    have hdrop : (coneDrop y.weights.support).card≤2 := by
      have hi := coneDrop_card_of_none_mem y.weights.support hnone
      have hb := x.2.2.2
      omega
    have hyface : y.weights.support∈abstractConeComplex (cliqueSkeleton (G.induce N) 1) := by
      apply (coneOneSkeleton_face_iff _ _).mpr
      refine ⟨y.support_weights_nonempty,?_,hdrop⟩
      intro u hu w hw huw
      exact hcy.2.1 ((mem_coneDrop _ u).mp hu) ((mem_coneDrop _ w).mp hw) huw
    exact ⟨⟨y,hyface⟩,Subtype.ext hy⟩

/-- The actual overlap is the one-dimensional neighbor realization. -/
theorem twoSkeletonAttachment_overlap {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (cliqueSkeleton G 2))
    (c : geometricRealization (abstractConeComplex (cliqueSkeleton (G.induce N) 1)))
    (h : twoSkeletonOldInclusion G N x=twoSkeletonConeInclusion G N c) :
    ∃ a, twoSkeletonNeighborInclusion G N a=x ∧
      complexConeBaseInclusion (cliqueSkeleton (G.induce N) 1) a=c := by
  have hz : c.1.weights none=0 := by
    have hh := congrArg (fun z => z.1.weights none) h
    rw [twoSkeletonOldInclusion_none,twoSkeletonConeInclusion_none] at hh
    exact hh.symm
  obtain ⟨a,ha⟩ := (complexConeBaseInclusion_range _ c).mpr hz
  refine ⟨a,?_,ha⟩
  apply (isEmbedding_twoSkeletonOldInclusion G N).injective
  have hs := congrArg (fun f => f a) (twoSkeletonAttachment_square G N)
  exact hs.trans ((congrArg (twoSkeletonConeInclusion G N) ha).trans h.symm)

/-- Actual compact realized pushout; no attaching-equivalence premise. -/
noncomputable def twoSkeletonAttachmentPushoutHomeomorph {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) :
    AttachmentPushout (twoSkeletonNeighborInclusion G N)
      (complexConeBaseInclusion (cliqueSkeleton (G.induce N) 1)) ≃ₜ
        geometricRealization (cliqueSkeleton (attachVertexGraph G N) 2) :=
  attachmentPushoutHomeomorph _ _ (twoSkeletonOldInclusion G N) (twoSkeletonConeInclusion G N)
    (twoSkeletonAttachment_square G N) (isEmbedding_twoSkeletonOldInclusion G N).injective
    (isEmbedding_twoSkeletonConeInclusion G N).injective
    (twoSkeletonAttachment_cover G N) (twoSkeletonAttachment_overlap G N)

noncomputable def twoSkeletonStandardConeInclusion {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) :
    C(IntervalCone (geometricRealization (cliqueSkeleton (G.induce N) 1)),
      geometricRealization (cliqueSkeleton (attachVertexGraph G N) 2)) :=
  (twoSkeletonConeInclusion G N).comp
    ⟨complexIntervalConeHomeomorph (cliqueSkeleton (G.induce N) 1),
      (complexIntervalConeHomeomorph (cliqueSkeleton (G.induce N) 1)).continuous⟩

theorem twoSkeletonStandardCone_square {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) :
    (twoSkeletonOldInclusion G N).comp (twoSkeletonNeighborInclusion G N)=
      (twoSkeletonStandardConeInclusion G N).comp intervalConeBase := by
  ext a : 1
  change twoSkeletonOldInclusion G N (twoSkeletonNeighborInclusion G N a)=
    twoSkeletonConeInclusion G N (complexIntervalConeHomeomorph _ (intervalConeBase a))
  rw [complexIntervalConeHomeomorph_base]
  exact congrArg (fun f => f a) (twoSkeletonAttachment_square G N)

/-- The actual two-skeleton vertex step is the standard mapping cone on its
neighbor ONE-complex inclusion, including the empty-neighbor apex convention. -/
noncomputable def twoSkeletonAttachmentMappingConeHomeomorph {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) :
    StandardMappingCone (twoSkeletonNeighborInclusion G N) ≃ₜ
      geometricRealization (cliqueSkeleton (attachVertexGraph G N) 2) := by
  let e := complexIntervalConeHomeomorph (cliqueSkeleton (G.induce N) 1)
  apply attachmentPushoutHomeomorph (twoSkeletonNeighborInclusion G N) intervalConeBase
    (twoSkeletonOldInclusion G N) (twoSkeletonStandardConeInclusion G N)
    (twoSkeletonStandardCone_square G N) (isEmbedding_twoSkeletonOldInclusion G N).injective
    ((isEmbedding_twoSkeletonConeInclusion G N).injective.comp e.injective)
  · intro x
    rcases twoSkeletonAttachment_cover G N x with hx|⟨c,hc⟩
    · exact Or.inl hx
    · obtain ⟨q,hq⟩ := e.surjective c
      exact Or.inr ⟨q,(congrArg (twoSkeletonConeInclusion G N) hq).trans hc⟩
  · intro x q h
    obtain ⟨a,ha,hb⟩ := twoSkeletonAttachment_overlap G N x (e q) h
    refine ⟨a,ha,e.injective ?_⟩
    exact (complexIntervalConeHomeomorph_base _ a).trans hb

/-- When the neighbor set is a clique, its actual ONE-complex inclusion
contracts inside the old TWO-skeleton to any chosen neighbor. -/
noncomputable def twoSkeletonNeighborConeHomotopy {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) (hN : G.IsClique N) (c0 : V) (hc0 : c0∈N) :
    Homotopy (twoSkeletonNeighborInclusion G N)
      (ContinuousMap.const _ (realizationVertex (cliqueSkeleton G 2) c0)) := by
  classical
  apply realizationConeHomotopy _ c0 (twoSkeletonNeighborInclusion G N)
  intro y
  have hsupp : (twoSkeletonNeighborInclusion G N y).1.weights.support=
      y.1.weights.support.image Subtype.val := by
    change (StdSimplex.map Subtype.val y.1).weights.support=_
    rw [StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg y.1.nonneg]
  refine ⟨Finset.insert_nonempty _ _,hN.subset ?_,?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with he|hv
    · exact he.symm ▸ hc0
    · rw [hsupp] at hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      exact u.2
  · have hi := Finset.card_insert_le c0 (twoSkeletonNeighborInclusion G N y).1.weights.support
    have hj := Finset.card_image_le (s := y.1.weights.support) (f := Subtype.val)
    rw [hsupp] at hi
    have hy := y.2.2.2
    rw [hsupp]
    omega

theorem twoSkeletonNeighborInclusion_nullhomotopic_of_clique {V : Type*}
    [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (hN : G.IsClique N) (hne : N.Nonempty) : (twoSkeletonNeighborInclusion G N).Nullhomotopic := by
  obtain ⟨c0,hc0⟩ := hne
  exact ⟨realizationVertex (cliqueSkeleton G 2) c0,⟨twoSkeletonNeighborConeHomotopy G N hN c0 hc0⟩⟩

@[simp] theorem twoSkeletonAttachmentMappingConeHomeomorph_old {V : Type*}
    [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (cliqueSkeleton G 2)) :
    twoSkeletonAttachmentMappingConeHomeomorph G N
      (attachmentPushoutInl (twoSkeletonNeighborInclusion G N) intervalConeBase x)=
        twoSkeletonOldInclusion G N x := rfl

end DaisyRips
