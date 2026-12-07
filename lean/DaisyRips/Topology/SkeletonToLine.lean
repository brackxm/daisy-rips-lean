/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.RootSkeletonCover
import DaisyRips.Topology.LineTriangleReplacement

open ContinuousMap Convexity Set

namespace DaisyRips

/-- A genuine graph condition used by the inverse geometric comparison.
The forward comparison does not need it. -/
def GraphHasNoIsolatedVertices {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v, ∃ u, G.Adj v u

/-- On a corner, return through its actual cone coordinates and spread its
hub uniformly across the incident root edges. -/
noncomputable def rootCornerLineMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (v : V) :
    C(rootClosedCoverSet G (.inl v),geometricRealization (cliqueComplex G.lineGraph)) := by
  classical
  letI : Nonempty ({u | G.Adj v u} : Set V) := ⟨⟨Classical.choose (hn v),Classical.choose_spec (hn v)⟩⟩
  exact (lineStarSimplexMap G v).comp ((starConeSpread (rootStarNeighborGraph G v)).comp
    ⟨(rootStarCornerHomeomorph G v).symm,(rootStarCornerHomeomorph G v).symm.continuous⟩)

/-- On a central triangle, use its actual midpoint coordinates as edge masses. -/
noncomputable def rootTriangleLineMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : RootTriangleIndex G) :
    C(rootClosedCoverSet G (.inr t),geometricRealization (cliqueComplex G.lineGraph)) :=
  (lineTriangleSimplexMap G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2).comp
    ⟨(rootTriangleHomeomorph G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2).symm,
      (rootTriangleHomeomorph G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2).symm.continuous⟩

theorem rootCornerInverse_none {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : rootClosedCoverSet G (.inl v)) :
    ((rootStarCornerHomeomorph G v).symm x).1.weights none=2*x.1.1.weights v-1 := by
  have hh := congrArg (fun z => z.1.1.weights v) ((rootStarCornerHomeomorph G v).apply_symm_apply x)
  change (rootStarConeMap G v ((rootStarCornerHomeomorph G v).symm x)).1.weights v=x.1.1.weights v at hh
  rw [rootStarConeMap_root] at hh
  linarith

theorem rootCornerInverse_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : rootClosedCoverSet G (.inl v)) (u : {u // G.Adj v u}) :
    ((rootStarCornerHomeomorph G v).symm x).1.weights (some u)=2*x.1.1.weights u.1 := by
  have hh := congrArg (fun z => z.1.1.weights u.1) ((rootStarCornerHomeomorph G v).apply_symm_apply x)
  change (rootStarConeMap G v ((rootStarCornerHomeomorph G v).symm x)).1.weights u.1=x.1.1.weights u.1 at hh
  rw [rootStarConeMap_neighbor] at hh
  linarith

open scoped Classical in
/-- Exact old-edge coordinate of the corner reverse map. -/
theorem rootCornerLineMap_incident {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (v : V)
    (x : rootClosedCoverSet G (.inl v)) (u : {u // G.Adj v u}) :
    (rootCornerLineMap G hn v x).1.weights (rootStarEdge G v u)=
      2*x.1.1.weights u.1+(2*x.1.1.weights v-1)/(Fintype.card {u // G.Adj v u}:ℝ) := by
  classical
  have : Nonempty ({u | G.Adj v u} : Set V) := ⟨⟨Classical.choose (hn v),Classical.choose_spec (hn v)⟩⟩
  change ((StdSimplex.map (rootStarEdge G v)
    (starConeSpread (rootStarNeighborGraph G v) ((rootStarCornerHomeomorph G v).symm x))).weights
      (rootStarEdge G v u))=_
  rw [StdSimplex.weights_map,Finsupp.mapDomain_apply_of_injective (rootStarEdge_injective G v)]
  change ((rootStarCornerHomeomorph G v).symm x).1.weights (some u)+
    ((rootStarCornerHomeomorph G v).symm x).1.weights none/_=_
  rw [rootCornerInverse_some,rootCornerInverse_none]
  congr 2

theorem rootCornerLineMap_nonincident {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (v : V)
    (x : rootClosedCoverSet G (.inl v)) (e : G.edgeSet) (he : v ∉ e.1) :
    (rootCornerLineMap G hn v x).1.weights e=0 := by
  classical
  change (StdSimplex.map (rootStarEdge G v) _).weights e=0
  rw [StdSimplex.weights_map]
  apply Finsupp.mapDomain_of_notMem_range
  rw [rootStarEdge_range]
  exact he

theorem rootTriangleInverse_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : RootTriangleIndex G)
    (x : rootClosedCoverSet G (.inr t)) :
    (rootTriangleHomeomorph G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2).symm x=
      rootTriangleSource t.1.1 t.1.2.1 t.1.2.2 x.1.1 x.2.1 x.2.2
        (G.ne_of_adj t.2.1) (G.ne_of_adj t.2.2.1) (G.ne_of_adj t.2.2.2) := by
  let e := rootTriangleHomeomorph G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2
  apply e.injective
  change e (e.symm ⟨x.1,x.2⟩)=_
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  exact (rootTriangleSimplex_source _ _ _ x.1.1 x.2.1 x.2.2 _ _ _).symm

/-- The central reverse coordinates are exactly the midpoint max/min weights. -/
theorem rootTriangleLineMap_coordinates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : RootTriangleIndex G)
    (x : rootClosedCoverSet G (.inr t)) :
    (rootTriangleLineMap G t x).1.weights (rootTriangleEdge G t.1.1 t.1.2.1 t.1.2.2
      t.2.1 t.2.2.1 t.2.2.2 0)=midpointEdge (x.1.1.weights t.1.1) (x.1.1.weights t.1.2.1) ∧
    (rootTriangleLineMap G t x).1.weights (rootTriangleEdge G t.1.1 t.1.2.1 t.1.2.2
      t.2.1 t.2.2.1 t.2.2.2 1)=midpointEdge (x.1.1.weights t.1.1) (x.1.1.weights t.1.2.2) ∧
    (rootTriangleLineMap G t x).1.weights (rootTriangleEdge G t.1.1 t.1.2.1 t.1.2.2
      t.2.1 t.2.2.1 t.2.2.2 2)=midpointEdge (x.1.1.weights t.1.2.1) (x.1.1.weights t.1.2.2) := by
  classical
  have hi (i : Fin 3) :
    (rootTriangleLineMap G t x).1.weights (rootTriangleEdge G t.1.1 t.1.2.1 t.1.2.2
      t.2.1 t.2.2.1 t.2.2.2 i)=
      ((rootTriangleHomeomorph G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2).symm x).weights i := by
    change (StdSimplex.map (rootTriangleEdge G t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2) _).weights _=_
    rw [StdSimplex.weights_map]
    exact Finsupp.mapDomain_apply_of_injective (rootTriangleEdge_injective G _ _ _ _ _ _) _ i
  simp_rw [hi,rootTriangleInverse_eq]
  exact rootTriangleSource_midpoint _ _ _ x.1.1 x.2.1 x.2.2 _ _ _

end DaisyRips
