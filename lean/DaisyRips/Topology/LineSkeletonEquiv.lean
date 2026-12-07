/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.LineToSkeleton
import DaisyRips.Topology.SkeletonReverseWeights

open ContinuousMap Convexity Set

namespace DaisyRips

/-- Actual reverse maps on the finite closed target cover. -/
noncomputable def skeletonToLinePiece {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (i : LineClosedCoverIndex G) :
    C(rootClosedCoverSet G i,geometricRealization (cliqueComplex G.lineGraph)) :=
  match i with
  | .inl v => rootCornerLineMap G hn v
  | .inr t => rootTriangleLineMap G t

theorem skeletonToLinePiece_coordinate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (i : LineClosedCoverIndex G)
    (x : rootClosedCoverSet G i) (e : G.edgeSet) :
    (skeletonToLinePiece G hn i x).1.weights e=skeletonReverseWeight G x.1.1 e.1 := by
  cases i with
  | inl v => exact rootCornerLineMap_reverseWeight G hn v x e
  | inr t => exact rootTriangleLineMap_reverseWeight G t x e

theorem skeletonToLinePiece_agree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (i j : LineClosedCoverIndex G)
    (x : geometricRealization (cliqueSkeleton G 2))
    (hi : x∈rootClosedCoverSet G i) (hj : x∈rootClosedCoverSet G j) :
    skeletonToLinePiece G hn i ⟨x,hi⟩=skeletonToLinePiece G hn j ⟨x,hj⟩ := by
  apply Subtype.ext
  apply StdSimplex.ext
  ext e
  rw [skeletonToLinePiece_coordinate,skeletonToLinePiece_coordinate]

/-- Actual global reverse comparison. Its mass and face conditions come from
actual corner/central maps, rather than from an assumed global model. -/
noncomputable def twoSkeletonToLineMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) :
    C(geometricRealization (cliqueSkeleton G 2),geometricRealization (cliqueComplex G.lineGraph)) :=
  finiteClosedCoverMap (rootClosedCoverSet G) (skeletonToLinePiece G hn)
    (skeletonToLinePiece_agree G hn) (rootClosedCoverSet_cover G) (rootClosedCoverSet_closed G)

@[simp] theorem lineToTwoSkeletonMap_star {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : lineClosedCoverSet G (.inl v)) :
    lineToTwoSkeletonMap G x.1=lineStarReplacement G v x :=
  finiteClosedCoverMap_coe _ _ _ _ _ x

@[simp] theorem lineToTwoSkeletonMap_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : RootTriangleIndex G) (x : lineClosedCoverSet G (.inr t)) :
    lineToTwoSkeletonMap G x.1=
      lineTriangleReplacement G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 x :=
  finiteClosedCoverMap_coe _ _ _ _ _ x

@[simp] theorem twoSkeletonToLineMap_corner {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (v : V)
    (x : rootClosedCoverSet G (.inl v)) :
    twoSkeletonToLineMap G hn x.1=rootCornerLineMap G hn v x :=
  finiteClosedCoverMap_coe _ _ _ _ _ x

@[simp] theorem twoSkeletonToLineMap_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (t : RootTriangleIndex G)
    (x : rootClosedCoverSet G (.inr t)) :
    twoSkeletonToLineMap G hn x.1=rootTriangleLineMap G t x :=
  finiteClosedCoverMap_coe _ _ _ _ _ x

open scoped Classical in
theorem lineToTwoSkeletonMap_star_simplex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : StdSimplex ℝ {u // G.Adj v u}) :
    lineToTwoSkeletonMap G (lineStarSimplexMap G v x)=
      rootStarConeMap G v (starConeProjection (rootStarNeighborGraph G v) x) := by
  classical
  change lineToTwoSkeletonMap G ((lineStarSimplexHomeomorph G v) x).1=_
  rw [lineToTwoSkeletonMap_star G v (lineStarSimplexHomeomorph G v x),lineStarReplacement_simplex]

theorem lineToTwoSkeletonMap_triangle_simplex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : RootTriangleIndex G) (x : StdSimplex ℝ (Fin 3)) :
    lineToTwoSkeletonMap G (lineTriangleSimplexMap G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 x)=
      rootTriangleMap G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 x := by
  classical
  let e := lineTriangleSimplexHomeomorph G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2
  change lineToTwoSkeletonMap G (e x).1=_
  rw [lineToTwoSkeletonMap_triangle G t (e x)]
  change rootTriangleMap G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 (e.symm (e x))=_
  rw [Homeomorph.symm_apply_apply]

open scoped Classical in
theorem twoSkeletonToLineMap_cone {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (v : V)
    (x : geometricRealization (abstractConeComplex (cliqueSkeleton (rootStarNeighborGraph G v) 1)))
    [Nonempty ({u | G.Adj v u} : Set V)] :
    twoSkeletonToLineMap G hn (rootStarConeMap G v x)=
      lineStarSimplexMap G v (starConeSpread (rootStarNeighborGraph G v) x) := by
  classical
  let e := rootStarCornerHomeomorph G v
  change twoSkeletonToLineMap G hn (e x).1=_
  rw [twoSkeletonToLineMap_corner G hn v (e x)]
  change lineStarSimplexMap G v (starConeSpread (rootStarNeighborGraph G v) (e.symm (e x)))=_
  rw [Homeomorph.symm_apply_apply]

theorem twoSkeletonToLineMap_triangle_simplex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (t : RootTriangleIndex G)
    (x : StdSimplex ℝ (Fin 3)) :
    twoSkeletonToLineMap G hn
      (rootTriangleMap G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 x)=
      lineTriangleSimplexMap G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 x := by
  classical
  let e := rootTriangleHomeomorph G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2
  change twoSkeletonToLineMap G hn (e x).1=_
  rw [twoSkeletonToLineMap_triangle G hn t (e x)]
  change lineTriangleSimplexMap G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 (e.symm (e x))=_
  rw [Homeomorph.symm_apply_apply]

end DaisyRips
