/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.RootStarCone
import DaisyRips.Topology.CliqueCoverTopology

open ContinuousMap Convexity Set

namespace DaisyRips

/-- The edge from a root to one of its actual neighbors. -/
def rootStarEdge {V : Type*} (G : SimpleGraph V) (v : V) (u : {u // G.Adj v u}) : G.edgeSet :=
  ⟨s(v,u.1),u.2⟩

theorem rootStarEdge_injective {V : Type*} (G : SimpleGraph V) (v : V) :
    Function.Injective (rootStarEdge G v) := by
  intro u w h
  have he := congrArg Subtype.val h
  change s(v,u.1)=s(v,w.1) at he
  rcases Sym2.eq_iff.mp he with he|he
  · exact Subtype.ext he.2
  · exact False.elim (G.ne_of_adj w.2 he.1)

theorem rootStarEdge_range {V : Type*} (G : SimpleGraph V) (v : V) :
    Set.range (rootStarEdge G v)=lineGraphStar G v := by
  ext e
  constructor
  · rintro ⟨u,rfl⟩
    exact Sym2.mem_mk_left _ _
  · intro he
    obtain ⟨u,hu⟩ := Sym2.mem_iff_exists.mp he
    have ha : G.Adj v u := by simpa only [hu,SimpleGraph.mem_edgeSet] using e.2
    exact ⟨⟨u,ha⟩,Subtype.ext hu.symm⟩

/-- The full root-star simplex as an actual continuous map into the line complex. -/
noncomputable def lineStarSimplexMap {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    C(StdSimplex ℝ {u // G.Adj v u},geometricRealization (cliqueComplex G.lineGraph)) := by
  classical
  refine ⟨fun x => ⟨StdSimplex.map (rootStarEdge G v) x,?_,?_⟩,?_⟩
  · exact (StdSimplex.map (rootStarEdge G v) x).support_weights_nonempty
  · apply (lineGraphStar_isClique G v).subset
    rw [StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg x.nonneg]
    intro e he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
    exact Sym2.mem_mk_left _ _
  · exact (StdSimplex.continuous_map ℝ (rootStarEdge G v)).subtype_mk _

theorem lineStarSimplexMap_injective {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Function.Injective (lineStarSimplexMap G v) := by
  intro x y h
  apply StdSimplex.ext
  exact Finsupp.mapDomain_injective (rootStarEdge_injective G v)
    (congrArg (fun z => z.1.weights) h)

theorem lineStarSimplexMap_range {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Set.range (lineStarSimplexMap G v)=
      {x | (x.1.weights.support : Set G.edgeSet)⊆lineGraphStar G v} := by
  classical
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change ((StdSimplex.map (rootStarEdge G v) y).weights.support : Set G.edgeSet)⊆_
    rw [StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg y.nonneg]
    intro e he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
    exact Sym2.mem_mk_left _ _
  · intro hx
    obtain ⟨y,hy⟩ := simplexMap_exists_of_support_subset_range (rootStarEdge G v)
      (rootStarEdge_injective G v) x.1 (by rw [rootStarEdge_range];exact hx)
    exact ⟨y,Subtype.ext hy⟩

noncomputable def lineStarSimplexHomeomorph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    StdSimplex ℝ {u // G.Adj v u} ≃ₜ
      {x : geometricRealization (cliqueComplex G.lineGraph) |
        (x.1.weights.support : Set G.edgeSet)⊆lineGraphStar G v} := by
  classical
  exact ((lineStarSimplexMap G v).continuous.isClosedEmbedding
    (lineStarSimplexMap_injective G v)).isEmbedding.toHomeomorph |>.trans
      (Homeomorph.setCongr (lineStarSimplexMap_range G v))

/-- The actual local replacement map on the entire closed star piece. -/
noncomputable def lineStarReplacement {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    C({x : geometricRealization (cliqueComplex G.lineGraph) |
        (x.1.weights.support : Set G.edgeSet)⊆lineGraphStar G v},
      geometricRealization (cliqueSkeleton G 2)) := by
  classical
  exact (rootStarConeMap G v).comp ((starConeProjection (rootStarNeighborGraph G v)).comp
    ⟨(lineStarSimplexHomeomorph G v).symm,(lineStarSimplexHomeomorph G v).symm.continuous⟩)

end DaisyRips
