/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.LineStarReplacement

open ContinuousMap Convexity

namespace DaisyRips

/-- Symmetric midpoint distribution of an unordered root edge. -/
noncomputable def edgeMidpoint {V : Type*} : Sym2 V → StdSimplex ℝ V :=
  Sym2.lift ⟨fun a b => StdSimplex.duple a b (s := (1:ℝ)/2) (t := (1:ℝ)/2)
    (by norm_num) (by norm_num) (by norm_num),by
      intro a b
      apply StdSimplex.ext
      simp only [StdSimplex.weights_duple,add_comm]⟩

@[simp] theorem edgeMidpoint_mk {V : Type*} (a b : V) :
    edgeMidpoint s(a,b)=StdSimplex.duple a b (s := (1:ℝ)/2) (t := (1:ℝ)/2)
      (by norm_num) (by norm_num) (by norm_num) := rfl

/-- The affine edge-midpoint map on the entire edge probability simplex. Its
restriction to a line clique need not itself land in the root two-skeleton. -/
noncomputable def lineEdgeMidpointMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : C(StdSimplex ℝ G.edgeSet,StdSimplex ℝ V) := by
  classical
  exact simplexBarycentricContinuousMap (fun e : G.edgeSet => edgeMidpoint e.1)

/-- On the base one-complex, the corner map is exactly the affine midpoint map. -/
theorem rootStarConeMap_base_midpoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (x : geometricRealization (cliqueSkeleton (rootStarNeighborGraph G v) 1)) :
    (rootStarConeMap G v (starConeBaseInclusion (rootStarNeighborGraph G v) x)).1 =
      lineEdgeMidpointMap G (lineStarSimplexMap G v x.1).1 := by
  classical
  change simplexBarycentricMap (rootStarVertexDistribution G v) (StdSimplex.map Option.some x.1)=
    simplexBarycentricMap (fun e : G.edgeSet => edgeMidpoint e.1)
      (StdSimplex.map (rootStarEdge G v) x.1)
  rw [simplexBarycentricMap_map,simplexBarycentricMap_map]
  rfl

open scoped Classical in
/-- Formula for the actual local map, on its chosen star-simplex coordinates. -/
theorem lineStarReplacement_simplex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : StdSimplex ℝ {u // G.Adj v u}) :
    lineStarReplacement G v (lineStarSimplexHomeomorph G v x)=
      rootStarConeMap G v (starConeProjection (rootStarNeighborGraph G v) x) := by
  classical
  change rootStarConeMap G v (starConeProjection _ ((lineStarSimplexHomeomorph G v).symm
    (lineStarSimplexHomeomorph G v x)))=_
  rw [Homeomorph.symm_apply_apply]

/-- The local replacement fixes its actual overlap graph, in common root
midpoint coordinates. This supplies the relative compatibility needed for gluing. -/
theorem lineStarReplacement_base_midpoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (x : geometricRealization (cliqueSkeleton (rootStarNeighborGraph G v) 1)) :
    (lineStarReplacement G v (lineStarSimplexHomeomorph G v x.1)).1 =
      lineEdgeMidpointMap G (lineStarSimplexMap G v x.1).1 := by
  classical
  rw [lineStarReplacement_simplex,starConeProjection_base]
  exact rootStarConeMap_base_midpoint G v x

end DaisyRips
