/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.LineClosedCover
import DaisyRips.Topology.RootStarCone
import DaisyRips.Topology.RootTriangle

open ContinuousMap Convexity Set

namespace DaisyRips

section RootSkeletonCover

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed root target pieces use exactly the source cover's index:
root-vertex corners and the actual central triangles. -/
def rootClosedCoverSet (G : SimpleGraph V) :
    LineClosedCoverIndex G → Set (geometricRealization (cliqueSkeleton G 2))
  | .inl v => {x | (1:ℝ)/2 ≤ x.1.weights v}
  | .inr t => rootCentralTriangle G t.1.1 t.1.2.1 t.1.2.2

theorem rootClosedCoverSet_closed (G : SimpleGraph V) (i : LineClosedCoverIndex G) :
    IsClosed (rootClosedCoverSet G i) := by
  cases i with
  | inl v =>
    exact isClosed_le continuous_const
      ((StdSimplex.continuous_weights_apply ℝ v).comp continuous_subtype_val)
  | inr t =>
    exact isClosed_rootCentralTriangle G t.1.1 t.1.2.1 t.1.2.2
      t.2.1 t.2.2.1 t.2.2.2

omit [Fintype V] in
/-- If no coordinate reaches one half, a root two-skeleton point must have
exactly three support vertices. The nonempty strict sum rules out size <= 2. -/
theorem rootSkeleton_small_weights_card_three (G : SimpleGraph V)
    (x : geometricRealization (cliqueSkeleton G 2))
    (hlt : ∀ v, x.1.weights v < (1:ℝ)/2) : x.1.weights.support.card=3 := by
  have hsum : (∑ v ∈ x.1.weights.support, x.1.weights v) <
      ∑ _v ∈ x.1.weights.support, (1:ℝ)/2 :=
    Finset.sum_lt_sum_of_nonempty x.1.support_weights_nonempty (fun v _ => hlt v)
  have ht : (∑ v ∈ x.1.weights.support, x.1.weights v)=1 := x.1.total
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  have hcast : (2:ℝ) < (x.1.weights.support.card : ℝ) := by
    linarith only [hsum,ht]
  have hcard : 2 < x.1.weights.support.card := by exact_mod_cast hcast
  have hbound := x.2.2.2
  omega

/-- Closed corners and central root triangles cover the actual root clique
two-skeleton, including points at isolated root vertices. -/
theorem rootClosedCoverSet_cover (G : SimpleGraph V) :
    ⋃ i, rootClosedCoverSet G i = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro x
  by_cases hcorner : ∃ v, (1:ℝ)/2 ≤ x.1.weights v
  · obtain ⟨v,hv⟩ := hcorner
    exact Set.mem_iUnion.mpr ⟨Sum.inl v,hv⟩
  · have hlt : ∀ v, x.1.weights v < (1:ℝ)/2 := by
      intro v
      exact lt_of_not_ge (fun hv => hcorner ⟨v,hv⟩)
    obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := Finset.card_eq_three.mp
      (rootSkeleton_small_weights_card_three G x hlt)
    have ha : a ∈ x.1.weights.support := by rw [hs]; simp
    have hb : b ∈ x.1.weights.support := by rw [hs]; simp
    have hc : c ∈ x.1.weights.support := by rw [hs]; simp
    have hAB : G.Adj a b := x.2.2.1 ha hb hab
    have hAC : G.Adj a c := x.2.2.1 ha hc hac
    have hBC : G.Adj b c := x.2.2.1 hb hc hbc
    let t : RootTriangleIndex G := ⟨(a,b,c),hAB,hAC,hBC⟩
    refine Set.mem_iUnion.mpr ⟨Sum.inr t,?_⟩
    change x.1.weights.support ⊆ {a,b,c} ∧ ∀ v, x.1.weights v ≤ (1:ℝ)/2
    refine ⟨?_,fun v => (hlt v).le⟩
    intro v hv
    simpa only [hs] using hv

end RootSkeletonCover
end DaisyRips
