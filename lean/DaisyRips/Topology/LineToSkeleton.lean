/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.LineClosedCover
import DaisyRips.Topology.LineCoverOverlap
import DaisyRips.Topology.LineTriangleReplacement

open ContinuousMap Convexity Set

namespace DaisyRips

open scoped Classical in
theorem lineStarReplacement_eq_midpoint_of_face {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (x : {x : geometricRealization (cliqueComplex G.lineGraph) |
      (x.1.weights.support : Set G.edgeSet)⊆lineGraphStar G v})
    (hface : ((lineStarSimplexHomeomorph G v).symm x).weights.support ∈
      cliqueSkeleton (rootStarNeighborGraph G v) 1) :
    (lineStarReplacement G v x).1=lineEdgeMidpointMap G x.1.1 := by
  classical
  let y := (lineStarSimplexHomeomorph G v).symm x
  have hy : lineStarSimplexMap G v y=x.1 :=
    congrArg Subtype.val ((lineStarSimplexHomeomorph G v).apply_symm_apply x)
  have h := lineStarReplacement_base_midpoint G v (⟨y,hface⟩ :
    geometricRealization (cliqueSkeleton (rootStarNeighborGraph G v) 1))
  change (lineStarReplacement G v (lineStarSimplexHomeomorph G v y)).1=
    lineEdgeMidpointMap G (lineStarSimplexMap G v y).1 at h
  rw [Homeomorph.apply_symm_apply,hy] at h
  exact h

theorem lineStar_inverse_support_image {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (x : {x : geometricRealization (cliqueComplex G.lineGraph) |
      (x.1.weights.support : Set G.edgeSet)⊆lineGraphStar G v}) :
    (((lineStarSimplexHomeomorph G v).symm x).weights.support.image (rootStarEdge G v))=
      x.1.1.weights.support := by
  classical
  have hy : lineStarSimplexMap G v ((lineStarSimplexHomeomorph G v).symm x)=x.1 :=
    congrArg Subtype.val ((lineStarSimplexHomeomorph G v).apply_symm_apply x)
  rw [← hy]
  change _=(StdSimplex.map (rootStarEdge G v) _).weights.support
  rw [StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg
    ((lineStarSimplexHomeomorph G v).symm x).nonneg]

theorem lineStarReplacement_triangle_overlap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (x : {x : geometricRealization (cliqueComplex G.lineGraph) |
      (x.1.weights.support : Set G.edgeSet)⊆lineGraphStar G v})
    (ht : (x.1.1.weights.support : Set G.edgeSet)⊆lineGraphTriangle G a b c) :
    (lineStarReplacement G v x).1=lineEdgeMidpointMap G x.1.1 := by
  classical
  apply lineStarReplacement_eq_midpoint_of_face
  let y := (lineStarSimplexHomeomorph G v).symm x
  have hc := rootStarNeighbors_of_triangle G v a b c hab hac hbc y.weights.support
    (by rw [lineStar_inverse_support_image];exact ht)
  exact ⟨y.support_weights_nonempty,hc.2,hc.1⟩

theorem lineStarReplacement_star_overlap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v w : V) (hvw : v≠w)
    (x : {x : geometricRealization (cliqueComplex G.lineGraph) |
      (x.1.weights.support : Set G.edgeSet)⊆lineGraphStar G v})
    (hw : (x.1.1.weights.support : Set G.edgeSet)⊆lineGraphStar G w) :
    (lineStarReplacement G v x).1=lineEdgeMidpointMap G x.1.1 := by
  classical
  apply lineStarReplacement_eq_midpoint_of_face
  let y := (lineStarSimplexHomeomorph G v).symm x
  have hcard := lineStar_intersection_card_le_one G v w hvw x.1.1.weights.support x.2 hw
  have hi := Finset.card_image_of_injective y.weights.support (rootStarEdge_injective G v)
  rw [lineStar_inverse_support_image] at hi
  have hy : y.weights.support.card ≤ 1 := by omega
  refine ⟨y.support_weights_nonempty,?_,?_⟩
  · intro a ha b hb hab
    exact False.elim (hab (Finset.card_le_one.mp hy a ha b hb))
  · change y.weights.support.card ≤ 2
    omega

/-- The concrete continuous maps on every star and triangle source piece. -/
noncomputable def lineToSkeletonPiece {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : LineClosedCoverIndex G) :
    C(lineClosedCoverSet G i,geometricRealization (cliqueSkeleton G 2)) :=
  match i with
  | .inl v => lineStarReplacement G v
  | .inr t => lineTriangleReplacement G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2

theorem lineToSkeletonPiece_agree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i j : LineClosedCoverIndex G)
    (x : geometricRealization (cliqueComplex G.lineGraph))
    (hi : x∈lineClosedCoverSet G i) (hj : x∈lineClosedCoverSet G j) :
    lineToSkeletonPiece G i ⟨x,hi⟩=lineToSkeletonPiece G j ⟨x,hj⟩ := by
  classical
  apply Subtype.ext
  cases i with
  | inl v =>
    cases j with
    | inl w =>
      by_cases hvw : v=w
      · subst w; rfl
      · exact (lineStarReplacement_star_overlap G v w hvw ⟨x,hi⟩ hj).trans
          (lineStarReplacement_star_overlap G w v (Ne.symm hvw) ⟨x,hj⟩ hi).symm
    | inr t =>
      exact (lineStarReplacement_triangle_overlap G v t.1.1 t.1.2.1 t.1.2.2
        t.2.1 t.2.2.1 t.2.2.2 ⟨x,hi⟩ hj).trans
        (lineTriangleReplacement_midpoint G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 ⟨x,hj⟩).symm
  | inr t =>
    cases j with
    | inl v =>
      exact (lineTriangleReplacement_midpoint G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 ⟨x,hi⟩).trans
        (lineStarReplacement_triangle_overlap G v t.1.1 t.1.2.1 t.1.2.2
          t.2.1 t.2.2.1 t.2.2.2 ⟨x,hj⟩ hi).symm
    | inr u =>
      exact (lineTriangleReplacement_midpoint G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 ⟨x,hi⟩).trans
        (lineTriangleReplacement_midpoint G u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2.1 u.2.2.2 ⟨x,hj⟩).symm

/-- Actual global forward comparison, glued from relative star replacements
and triangle midpoint maps. No nerve or model-equivalence premise occurs. -/
noncomputable def lineToTwoSkeletonMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    C(geometricRealization (cliqueComplex G.lineGraph),geometricRealization (cliqueSkeleton G 2)) :=
  finiteClosedCoverMap (lineClosedCoverSet G) (lineToSkeletonPiece G)
    (lineToSkeletonPiece_agree G) (lineClosedCoverSet_cover G) (lineClosedCoverSet_closed G)

end DaisyRips
