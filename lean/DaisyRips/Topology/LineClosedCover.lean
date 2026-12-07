/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.ComplexCompact
import DaisyRips.Topology.ClosedCoverMaps
import DaisyRips.Topology.LineCliqueCover

open ContinuousMap Convexity Set

namespace DaisyRips

/-- A fixed vertex-support stratum is closed in any actual realization. -/
theorem isClosed_realizedSupportSubset {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (T : Set V) :
    IsClosed {x : geometricRealization K | (x.1.weights.support : Set V) ⊆ T} := by
  have he : {x : geometricRealization K | (x.1.weights.support : Set V) ⊆ T} =
      ⋂ v, ⋂ (_ : v ∉ T), {x | x.1.weights v=0} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    constructor
    · intro h v hv
      exact Finsupp.notMem_support_iff.mp (fun hs => hv (h hs))
    · intro h v hv
      by_contra hn
      exact Finsupp.mem_support_iff.mp hv (h v hn)
  rw [he]
  exact isClosed_iInter (fun v => isClosed_iInter (fun _ => isClosed_eq
    ((StdSimplex.continuous_weights_apply ℝ v).comp continuous_subtype_val) continuous_const))

/-- Actual ordered root triangles, carrying their three adjacency witnesses. -/
abbrev RootTriangleIndex {V : Type*} (G : SimpleGraph V) :=
  {t : V × V × V // G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2}

abbrev LineClosedCoverIndex {V : Type*} (G : SimpleGraph V) := V ⊕ RootTriangleIndex G

/-- Closed source pieces for the constructive line-to-two-skeleton reduction. -/
def lineClosedCoverSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    LineClosedCoverIndex G → Set (geometricRealization (cliqueComplex G.lineGraph))
  | .inl v => {x | (x.1.weights.support : Set G.edgeSet) ⊆ lineGraphStar G v}
  | .inr t => {x | (x.1.weights.support : Set G.edgeSet) ⊆
      lineGraphTriangle G t.1.1 t.1.2.1 t.1.2.2}

theorem lineClosedCoverSet_closed {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (i : LineClosedCoverIndex G) : IsClosed (lineClosedCoverSet G i) := by
  cases i with
  | inl v => exact isClosed_realizedSupportSubset _ _
  | inr t => exact isClosed_realizedSupportSubset _ _

theorem lineClosedCoverSet_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ⋃ i, lineClosedCoverSet G i = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rcases lineClique_face_star_or_triangle G x.2 with hv|ht
  · obtain ⟨v,hv⟩ := hv
    exact Set.mem_iUnion.mpr ⟨Sum.inl v,hv⟩
  · obtain ⟨a,b,c,hab,hac,hbc,ht⟩ := ht
    exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨(a,b,c),hab,hac,hbc⟩,ht⟩

end DaisyRips
