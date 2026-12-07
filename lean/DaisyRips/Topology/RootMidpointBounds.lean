/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.RootStarCone
import DaisyRips.Topology.MidpointScalar

open Finset Convexity

namespace DaisyRips

theorem simplex_finset_mass_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (x : StdSimplex ℝ V) (S : Finset V) : (∑ v∈S, x.weights v)≤1 := by
  calc
    (∑ v∈S, x.weights v) ≤ ∑ v, x.weights v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun v _ _ => x.nonneg v)
    _ = 1 := x.total_of_fintype

theorem simplex_pair_mass_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (x : StdSimplex ℝ V) (a b : V) (hab : a≠b) : x.weights a+x.weights b≤1 := by
  simpa [hab] using simplex_finset_mass_le_one x {a,b}

theorem simplex_triple_mass_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (x : StdSimplex ℝ V) (a b c : V) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    x.weights a+x.weights b+x.weights c≤1 := by
  simpa [hab,hac,hbc,add_assoc] using simplex_finset_mass_le_one x {a,b,c}

/-- A probability corner has only its own original-vertex hub weight. -/
theorem midpointHub_simplex_corner {V : Type*} [Fintype V] [DecidableEq V]
    (x : StdSimplex ℝ V) (v : V) (hv : (1:ℝ)/2≤x.weights v) (w : V) :
    midpointHub (x.weights w) = if w=v then 2*x.weights v-1 else 0 := by
  by_cases hw : w=v
  · subst w
    simp only
    exact max_eq_right (by linarith)
  · rw [ite_eq_right hw]
    have hp := simplex_pair_mass_le_one x v w (Ne.symm hw)
    exact max_eq_left (by linarith)

private theorem midpointEdge_simplex_corner_root {V : Type*} [Fintype V] [DecidableEq V]
    (x : StdSimplex ℝ V) (v w : V) (hv : (1:ℝ)/2≤x.weights v) (hvw : v≠w) :
    midpointEdge (x.weights v) (x.weights w)=2*x.weights w := by
  have hp := simplex_pair_mass_le_one x v w hvw
  exact (midpoint_corner (x.weights v) (x.weights w) (1-x.weights v-x.weights w)
    (x.nonneg v) (x.nonneg w) (by linarith) (by ring) hv).2.2.2.1

/-- The midpoint coordinates of a probability corner are supported only on
edges through its root. No graph or skeleton-face hypothesis is used. -/
theorem midpointEdge_simplex_corner {V : Type*} [Fintype V] [DecidableEq V]
    (x : StdSimplex ℝ V) (v : V) (hv : (1:ℝ)/2≤x.weights v)
    (u w : V) (huw : u≠w) :
    midpointEdge (x.weights u) (x.weights w) =
      if u=v then 2*x.weights w else if w=v then 2*x.weights u else 0 := by
  by_cases hu : u=v
  · subst u
    simp only
    exact midpointEdge_simplex_corner_root x v w hv huw
  · by_cases hw : w=v
    · subst w
      simp only [ite_eq_right hu]
      rw [midpointEdge_comm]
      exact midpointEdge_simplex_corner_root x v u hv huw.symm
    · rw [ite_eq_right hu,ite_eq_right hw]
      have ht := simplex_triple_mass_le_one x v u w (Ne.symm hu) (Ne.symm hw) huw
      apply max_eq_left
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

end DaisyRips
