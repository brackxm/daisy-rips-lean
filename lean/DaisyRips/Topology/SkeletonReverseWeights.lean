/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SkeletonToLine
import DaisyRips.Topology.RootMidpointBounds

open ContinuousMap Convexity Set

namespace DaisyRips

/-- Symmetric edge coordinates for the global reverse comparison. -/
noncomputable def skeletonReverseWeight {V : Type*} (G : SimpleGraph V)
    (x : StdSimplex ℝ V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u w => midpointEdge (x.weights u) (x.weights w)+
    midpointHub (x.weights u)/(Nat.card {z // G.Adj u z}:ℝ)+
    midpointHub (x.weights w)/(Nat.card {z // G.Adj w z}:ℝ),by
      intro u w
      dsimp only
      rw [midpointEdge_comm]
      ring⟩

@[simp] theorem skeletonReverseWeight_mk {V : Type*} (G : SimpleGraph V)
    (x : StdSimplex ℝ V) (u w : V) :
    skeletonReverseWeight G x s(u,w)=midpointEdge (x.weights u) (x.weights w)+
      midpointHub (x.weights u)/(Nat.card {z // G.Adj u z}:ℝ)+
      midpointHub (x.weights w)/(Nat.card {z // G.Adj w z}:ℝ) := rfl

theorem continuous_skeletonReverseWeight {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    Continuous (fun x : StdSimplex ℝ V => skeletonReverseWeight G x e) := by
  induction e using Sym2.ind with
  | _ u w =>
    simp only [skeletonReverseWeight_mk]
    exact (((continuous_midpointEdge.comp
      ((StdSimplex.continuous_weights_apply ℝ u).prodMk (StdSimplex.continuous_weights_apply ℝ w))).add
      ((continuous_midpointHub.comp (StdSimplex.continuous_weights_apply ℝ u)).div_const _)).add
      ((continuous_midpointHub.comp (StdSimplex.continuous_weights_apply ℝ w)).div_const _))

/-- On every root corner, these coordinates are the actual reverse-map
coordinates, so no separate mass-normalization assumption is required. -/
theorem rootCornerLineMap_reverseWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : GraphHasNoIsolatedVertices G) (v : V)
    (x : rootClosedCoverSet G (.inl v)) (e : G.edgeSet) :
    (rootCornerLineMap G hn v x).1.weights e=skeletonReverseWeight G x.1.1 e.1 := by
  classical
  by_cases he : v∈e.1
  · obtain ⟨u,hu⟩ := Sym2.mem_iff_exists.mp he
    have ha : G.Adj v u := by simpa only [hu,SimpleGraph.mem_edgeSet] using e.2
    have heq : e=rootStarEdge G v ⟨u,ha⟩ := Subtype.ext hu
    subst e
    rw [rootCornerLineMap_incident]
    change _=skeletonReverseWeight G x.1.1 s(v,u)
    rw [skeletonReverseWeight_mk,midpointEdge_simplex_corner x.1.1 v x.2 v u (G.ne_of_adj ha),
      midpointHub_simplex_corner x.1.1 v x.2 v,midpointHub_simplex_corner x.1.1 v x.2 u]
    simp [Ne.symm (G.ne_of_adj ha),Nat.card_eq_fintype_card]
  · rw [rootCornerLineMap_nonincident G hn v x e he]
    obtain ⟨a,b,hab⟩ : ∃ a b : V,e.1=s(a,b) := Sym2.ind (fun a b => ⟨a,b,rfl⟩) e.1
    have ha : a≠v := by intro h; exact he (hab ▸ (h ▸ Sym2.mem_mk_left a b))
    have hb : b≠v := by intro h; exact he (hab ▸ (h ▸ Sym2.mem_mk_right a b))
    have hadj : G.Adj a b := by simpa only [hab,SimpleGraph.mem_edgeSet] using e.2
    rw [hab,skeletonReverseWeight_mk,
      midpointEdge_simplex_corner x.1.1 v x.2 a b (G.ne_of_adj hadj),
      midpointHub_simplex_corner x.1.1 v x.2 a,midpointHub_simplex_corner x.1.1 v x.2 b]
    simp [ha,hb]

theorem midpointEdge_zero_left (r : ℝ) : midpointEdge 0 r=0 := by
  apply max_eq_left
  exact (min_le_left _ _).trans (by norm_num)

theorem midpointEdge_zero_right (r : ℝ) : midpointEdge r 0=0 := by
  rw [midpointEdge_comm]
  exact midpointEdge_zero_left r

/-- On a central triangle, the reverse coordinate formula is exactly the
actual inverse triangle map, including its zero coordinates off that triangle. -/
theorem rootTriangleLineMap_reverseWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : RootTriangleIndex G)
    (x : rootClosedCoverSet G (.inr t)) (e : G.edgeSet) :
    (rootTriangleLineMap G t x).1.weights e=skeletonReverseWeight G x.1.1 e.1 := by
  classical
  let a := t.1.1
  let b := t.1.2.1
  let c := t.1.2.2
  have hh (w : V) : midpointHub (x.1.1.weights w)=0 := by
    apply max_eq_left
    have hw : x.1.1.weights w≤(1:ℝ)/2 := x.2.2 w
    linarith
  have hc := rootTriangleLineMap_coordinates G t x
  by_cases he : e∈lineGraphTriangle G a b c
  · rcases he with he|he|he
    · have heq : e=rootTriangleEdge G a b c t.2.1 t.2.2.1 t.2.2.2 0 := Subtype.ext he
      subst e
      change _=skeletonReverseWeight G x.1.1 s(a,b)
      rw [skeletonReverseWeight_mk,hh,hh]
      simpa only [zero_div,add_zero] using hc.1
    · have heq : e=rootTriangleEdge G a b c t.2.1 t.2.2.1 t.2.2.2 1 := Subtype.ext he
      subst e
      change _=skeletonReverseWeight G x.1.1 s(a,c)
      rw [skeletonReverseWeight_mk,hh,hh]
      simpa only [zero_div,add_zero] using hc.2.1
    · have heq : e=rootTriangleEdge G a b c t.2.1 t.2.2.1 t.2.2.2 2 := Subtype.ext he
      subst e
      change _=skeletonReverseWeight G x.1.1 s(b,c)
      rw [skeletonReverseWeight_mk,hh,hh]
      simpa only [zero_div,add_zero] using hc.2.2
  · have hz : (rootTriangleLineMap G t x).1.weights e=0 := by
      change (StdSimplex.map (rootTriangleEdge G a b c t.2.1 t.2.2.1 t.2.2.2) _).weights e=0
      rw [StdSimplex.weights_map]
      apply Finsupp.mapDomain_of_notMem_range
      rw [rootTriangleEdge_range]
      exact he
    rw [hz]
    obtain ⟨u,w,heq⟩ : ∃ u w : V,e.1=s(u,w) := Sym2.ind (fun u w => ⟨u,w,rfl⟩) e.1
    have huw : u≠w := G.ne_of_adj (by simpa only [heq,SimpleGraph.mem_edgeSet] using e.2)
    have hzero : x.1.1.weights u=0 ∨ x.1.1.weights w=0 := by
      by_contra h
      push Not at h
      have hu : u∈({a,b,c} : Finset V) := x.2.1 (Finsupp.mem_support_iff.mpr h.1)
      have hw : w∈({a,b,c} : Finset V) := x.2.1 (Finsupp.mem_support_iff.mpr h.2)
      apply he
      change e.1=s(a,b) ∨ e.1=s(a,c) ∨ e.1=s(b,c)
      rw [heq]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu hw
      rcases hu with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;>
        simp_all [Sym2.eq_swap]
    rw [heq,skeletonReverseWeight_mk,hh,hh]
    rcases hzero with hz|hz
    · simp [hz,midpointEdge_zero_left]
    · simp [hz,midpointEdge_zero_right]

end DaisyRips
