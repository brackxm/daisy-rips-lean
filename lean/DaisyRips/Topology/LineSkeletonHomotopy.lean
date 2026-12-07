/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.LineSkeletonEquiv

open ContinuousMap Convexity Set

namespace DaisyRips

/-- Two barycentric points in one actual clique can be interpolated there. -/
theorem cliqueRealization_segment_face {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (T : Set W) (hT : G.IsClique T)
    (x y : geometricRealization (cliqueComplex G))
    (hx : (x.1.weights.support : Set W)⊆T) (hy : (y.1.weights.support : Set W)⊆T)
    (t : unitInterval) : (simplexSegment t x.1 y.1).weights.support∈cliqueComplex G := by
  refine ⟨(simplexSegment t x.1 y.1).support_weights_nonempty,hT.subset ?_⟩
  intro w hw
  have hh := simplexSegment_support_subset t x.1 y.1 hw
  rcases Finset.mem_union.mp hh with hh|hh
  · exact hx hh
  · exact hy hh

/-- The source interpolation stays in an actual star simplex; on central
triangle pieces the reverse-forward composite is exactly identity. -/
theorem lineSkeletonSource_segment_face {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (t : unitInterval)
    (x : geometricRealization (cliqueComplex G.lineGraph)) :
    (simplexSegment t (twoSkeletonToLineMap G hn (lineToTwoSkeletonMap G x)).1 x.1).weights.support∈
      cliqueComplex G.lineGraph := by
  classical
  obtain ⟨i,hi⟩ := Set.iUnion_eq_univ_iff.mp (lineClosedCoverSet_cover G) x
  cases i with
  | inl v =>
    have : Nonempty ({u | G.Adj v u} : Set V) :=
      ⟨⟨Classical.choose (hn v),Classical.choose_spec (hn v)⟩⟩
    let y := (lineStarSimplexHomeomorph G v).symm ⟨x,hi⟩
    have hy : lineStarSimplexMap G v y=x :=
      congrArg Subtype.val ((lineStarSimplexHomeomorph G v).apply_symm_apply ⟨x,hi⟩)
    rw [← hy,lineToTwoSkeletonMap_star_simplex,twoSkeletonToLineMap_cone]
    apply cliqueRealization_segment_face G.lineGraph (lineGraphStar G v) (lineGraphStar_isClique G v)
    · exact (lineStarSimplexHomeomorph G v _).2
    · exact (lineStarSimplexHomeomorph G v y).2
  | inr r =>
    let e := lineTriangleSimplexHomeomorph G r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2.1 r.2.2.2
    let y := e.symm ⟨x,hi⟩
    have hy : lineTriangleSimplexMap G r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2.1 r.2.2.2 y=x :=
      congrArg Subtype.val (e.apply_symm_apply ⟨x,hi⟩)
    rw [← hy,lineToTwoSkeletonMap_triangle_simplex,twoSkeletonToLineMap_triangle_simplex]
    simpa only [simplexSegment,convexCombPair_same] using
      (lineTriangleSimplexMap G r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2.1 r.2.2.2 y).2

/-- On each corner the target interpolation is the affine image of the
proved relative cone homotopy. It is constant on every central triangle. -/
theorem lineSkeletonTarget_segment_face {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (t : unitInterval)
    (x : geometricRealization (cliqueSkeleton G 2)) :
    (simplexSegment t (lineToTwoSkeletonMap G (twoSkeletonToLineMap G hn x)).1 x.1).weights.support∈
      cliqueSkeleton G 2 := by
  classical
  obtain ⟨i,hi⟩ := Set.iUnion_eq_univ_iff.mp (rootClosedCoverSet_cover G) x
  cases i with
  | inl v =>
    have : Nonempty ({u | G.Adj v u} : Set V) :=
      ⟨⟨Classical.choose (hn v),Classical.choose_spec (hn v)⟩⟩
    let e := rootStarCornerHomeomorph G v
    let y := e.symm ⟨x,hi⟩
    have hy : rootStarConeMap G v y=x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hi⟩)
    rw [← hy,twoSkeletonToLineMap_cone,lineToTwoSkeletonMap_star_simplex]
    have h := (rootStarConeMap G v (starConeRightHomotopy (rootStarNeighborGraph G v) (t,y))).2
    change (simplexBarycentricMap (rootStarVertexDistribution G v)
      (simplexSegment t (starConeProjection (rootStarNeighborGraph G v)
        (starConeSpread (rootStarNeighborGraph G v) y)).1 y.1)).weights.support∈cliqueSkeleton G 2 at h
    rw [simplexBarycentricMap_segment] at h
    exact h
  | inr r =>
    let e := rootTriangleHomeomorph G r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2.1 r.2.2.2
    let y := e.symm ⟨x,hi⟩
    have hy : rootTriangleMap G r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2.1 r.2.2.2 y=x :=
      congrArg Subtype.val (e.apply_symm_apply ⟨x,hi⟩)
    rw [← hy,twoSkeletonToLineMap_triangle_simplex,lineToTwoSkeletonMap_triangle_simplex]
    simpa only [simplexSegment,convexCombPair_same] using
      (rootTriangleMap G r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2.1 r.2.2.2 y).2

/-- The actual reverse-forward inverse homotopy. -/
noncomputable def lineSkeletonSourceHomotopy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) :
    Homotopy ((twoSkeletonToLineMap G hn).comp (lineToTwoSkeletonMap G)) (ContinuousMap.id _) := by
  classical
  let f : C(geometricRealization (cliqueComplex G.lineGraph),StdSimplex ℝ G.edgeSet) :=
    ⟨fun x => (twoSkeletonToLineMap G hn (lineToTwoSkeletonMap G x)).1,
      continuous_subtype_val.comp ((twoSkeletonToLineMap G hn).continuous.comp (lineToTwoSkeletonMap G).continuous)⟩
  let g : C(geometricRealization (cliqueComplex G.lineGraph),StdSimplex ℝ G.edgeSet) :=
    ⟨Subtype.val,continuous_subtype_val⟩
  let H := simplexSegmentHomotopy f g
  exact { toFun := fun z => ⟨H z,lineSkeletonSource_segment_face G hn z.1 z.2⟩
          continuous_toFun := H.continuous.subtype_mk _
          map_zero_left := fun x => Subtype.ext (H.map_zero_left x)
          map_one_left := fun x => Subtype.ext (H.map_one_left x) }

/-- The actual forward-reverse inverse homotopy. -/
noncomputable def lineSkeletonTargetHomotopy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) :
    Homotopy ((lineToTwoSkeletonMap G).comp (twoSkeletonToLineMap G hn)) (ContinuousMap.id _) := by
  classical
  let f : C(geometricRealization (cliqueSkeleton G 2),StdSimplex ℝ V) :=
    ⟨fun x => (lineToTwoSkeletonMap G (twoSkeletonToLineMap G hn x)).1,
      continuous_subtype_val.comp ((lineToTwoSkeletonMap G).continuous.comp (twoSkeletonToLineMap G hn).continuous)⟩
  let g : C(geometricRealization (cliqueSkeleton G 2),StdSimplex ℝ V) :=
    ⟨Subtype.val,continuous_subtype_val⟩
  let H := simplexSegmentHomotopy f g
  exact { toFun := fun z => ⟨H z,lineSkeletonTarget_segment_face G hn z.1 z.2⟩
          continuous_toFun := H.continuous.subtype_mk _
          map_zero_left := fun x => Subtype.ext (H.map_zero_left x)
          map_one_left := fun x => Subtype.ext (H.map_one_left x) }

/-- Constructive line-graph/two-skeleton reduction for every finite root
without isolated vertices. Both maps and inverse homotopies are explicit. -/
noncomputable def lineCliqueTwoSkeletonHomotopyEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) :
    geometricRealization (cliqueComplex G.lineGraph) ≃ₕ geometricRealization (cliqueSkeleton G 2) where
  toFun := lineToTwoSkeletonMap G
  invFun := twoSkeletonToLineMap G hn
  left_inv := ⟨lineSkeletonSourceHomotopy G hn⟩
  right_inv := ⟨lineSkeletonTargetHomotopy G hn⟩

/-- The nonempty-edge premise removes precisely the connected one-vertex
exception, so the geometric reduction needs no extra application hypothesis. -/
theorem graphHasNoIsolatedVertices_of_connected_edge {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (he : G.edgeSet.Nonempty) :
    GraphHasNoIsolatedVertices G := by
  obtain ⟨e,he⟩ := he
  obtain ⟨a,b,hab⟩ : ∃ a b : V,e=s(a,b) := Sym2.ind (fun a b => ⟨a,b,rfl⟩) e
  have ha : G.Adj a b := by simpa only [hab,SimpleGraph.mem_edgeSet] using he
  have : Nontrivial V := ⟨⟨a,b,G.ne_of_adj ha⟩⟩
  exact hc.preconnected.exists_adj_of_nontrivial

/-- In particular, the actual corrected chordal-line-graph application has
the constructive two-skeleton reduction without an additional premise. -/
noncomputable def connectedLineCliqueTwoSkeletonHomotopyEquiv {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hc : G.Connected)
    (he : G.edgeSet.Nonempty) :
    geometricRealization (cliqueComplex G.lineGraph) ≃ₕ geometricRealization (cliqueSkeleton G 2) :=
  lineCliqueTwoSkeletonHomotopyEquiv G (graphHasNoIsolatedVertices_of_connected_edge G hc he)

end DaisyRips
