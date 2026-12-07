/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.GraphCounts
import DaisyRips.Combinatorics.SphereCountArithmetic
import Mathlib.Tactic

open Finset Set SimpleGraph
open scoped Classical

namespace DaisyRips

/-- A clique of a split graph has at most one vertex on the independent
side. This includes one-vertex cliques and does not use chordality. -/
theorem split_clique_outside_card_le_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} {C : Set V}
    (hI : G.IsIndepSet Cᶜ) {s : Finset V} (hs : G.IsClique s) :
    (s.filter (fun v => v ∉ C)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  by_contra hxy
  exact hI hx'.2 hy'.2 hxy (hs hx'.1 hy'.1 hxy)

/-- Count a clique once, either in the core or at its unique outside
vertex. The sum is over actual ambient vertices. -/
theorem split_clique_indicator_sum
    {V : Type*} [Fintype V] {G : SimpleGraph V} {C : Set V}
    (hI : G.IsIndepSet Cᶜ) {s : Finset V} (hs : G.IsClique s) :
    (if ∀ x ∈ s, x ∈ C then 1 else 0) +
      (∑ v ∈ Cᶜ.toFinset, if v ∈ s then 1 else 0) = (1 : ℕ) := by
  classical
  have hsum : (∑ v ∈ Cᶜ.toFinset, if v ∈ s then 1 else 0) =
      (s.filter (fun v => v ∉ C)).card := by
    calc
      _ = (Cᶜ.toFinset.filter (fun v => v ∈ s)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = (s.filter (fun v => v ∉ C)).card := by
        congr 1
        ext v
        simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_compl_iff]
        exact and_comm
  rw [hsum]
  by_cases hall : ∀ x ∈ s, x ∈ C
  · have hz : s.filter (fun v => v ∉ C) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro v hv
      exact not_not.mpr (hall v hv)
    rw [ite_eq_left hall, hz]
    simp
  · have hnon : (s.filter (fun v => v ∉ C)).Nonempty := by
      push Not at hall
      obtain ⟨v, hv, hn⟩ := hall
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hn⟩⟩
    have heq : (s.filter (fun v => v ∉ C)).card = 1 := by
      have hp := Finset.card_pos.mpr hnon
      have hl := split_clique_outside_card_le_one hI hs
      omega
    simp [hall, heq]

/-- Actual finite clique-count decomposition for a split partition. Each
clique is counted at its unique independent-side vertex, or in the core. -/
theorem graphCliqueCount_split_decomposition
    {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Set V)
    (hI : G.IsIndepSet Cᶜ) (k : ℕ) :
    graphCliqueCount G (k+1) = graphCliqueCount (G.induce C) (k+1) +
      ∑ v ∈ Cᶜ.toFinset, graphCliqueCount (G.induce (G.neighborSet v)) k := by
  classical
  have hcore : (∑ s ∈ G.cliqueFinset (k+1), if ∀ x ∈ s, x ∈ C then 1 else 0) =
      graphCliqueCount (G.induce C) (k+1) := by
    rw [graphCliqueCount_induce]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hneighbor (v : V) : (∑ s ∈ G.cliqueFinset (k+1), if v ∈ s then 1 else 0) =
      graphCliqueCount (G.induce (G.neighborSet v)) k := by
    rw [← graphCliqueCount_containing_vertex]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    graphCliqueCount G (k+1) =
        ∑ s ∈ G.cliqueFinset (k+1),
          ((if ∀ x ∈ s, x ∈ C then 1 else 0) +
            ∑ v ∈ Cᶜ.toFinset, if v ∈ s then 1 else 0) := by
      rw [graphCliqueCount_eq_card, Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro s hs
      exact (split_clique_indicator_sum hI (mem_cliqueFinset_iff.mp hs).isClique).symm
    _ = graphCliqueCount (G.induce C) (k+1) +
        ∑ v ∈ Cᶜ.toFinset, graphCliqueCount (G.induce (G.neighborSet v)) k := by
      rw [Finset.sum_add_distrib, hcore, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      exact hneighbor v

/-- Every neighbor of a vertex on the independent side belongs to the core. -/
theorem split_outside_neighbor_subset_core
    {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hI : G.IsIndepSet Cᶜ) {v : V} (hv : v ∉ C) : G.neighborSet v ⊆ C := by
  intro x hx
  by_contra hn
  exact hI hv hn hx.ne hx

/-- A clique induces the actual complete graph, not only a graph with the
same cardinality. -/
theorem induce_eq_top_of_isClique
    {V : Type*} (G : SimpleGraph V) (C : Set V) (hC : G.IsClique C) :
    G.induce C = ⊤ := by
  ext x y
  change G.Adj x.val y.val ↔ x ≠ y
  constructor
  · intro h
    exact fun he => h.ne (congrArg Subtype.val he)
  · intro h
    exact hC x.property y.property (fun he => h (Subtype.ext he))

/-- The precise clique formula for a split graph. -/
theorem graphCliqueCount_split
    {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Set V)
    (hC : G.IsClique C) (hI : G.IsIndepSet Cᶜ) (k : ℕ) :
    graphCliqueCount G (k+1) = (Nat.card C).choose (k+1) +
      ∑ v ∈ Cᶜ.toFinset, (Nat.card (G.neighborSet v)).choose k := by
  classical
  rw [graphCliqueCount_split_decomposition G C hI k,
    induce_eq_top_of_isClique G C hC, graphCliqueCount_top]
  rw [Nat.card_eq_fintype_card]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v ∉ C := by simpa only [Set.mem_toFinset, Set.mem_compl_iff] using hv
  have hN : G.IsClique (G.neighborSet v) := by
    intro x hx y hy hxy
    exact hC (split_outside_neighbor_subset_core hI hv' hx)
      (split_outside_neighbor_subset_core hI hv' hy) hxy
  rw [induce_eq_top_of_isClique G (G.neighborSet v) hN, graphCliqueCount_top,
    Nat.card_eq_fintype_card]

theorem graphEdgeCount_split
    {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Set V)
    (hC : G.IsClique C) (hI : G.IsIndepSet Cᶜ) :
    graphEdgeCount G = (Nat.card C).choose 2 +
      ∑ v ∈ Cᶜ.toFinset, Nat.card (G.neighborSet v) := by
  have h := graphCliqueCount_split G C hC hI 1
  norm_num only at h
  simpa only [graphCliqueCount_two, Nat.choose_one_right] using h

theorem graphTriangleCount_split
    {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Set V)
    (hC : G.IsClique C) (hI : G.IsIndepSet Cᶜ) :
    graphTriangleCount G = (Nat.card C).choose 3 +
      ∑ v ∈ Cᶜ.toFinset, (Nat.card (G.neighborSet v)).choose 2 := by
  exact graphCliqueCount_split G C hC hI 2

theorem split_vertex_card_partition
    {V : Type*} [Fintype V] (C : Set V) :
    Fintype.card V = Nat.card C + Cᶜ.toFinset.card := by
  classical
  have h := Finset.card_add_card_compl C.toFinset
  rw [← Set.toFinset_compl, Set.toFinset_card] at h
  simpa only [Nat.card_eq_fintype_card] using h.symm

/-- Precise split-graph Euler count, with independently defined unordered
edge/triangle cardinalities and actual neighbor sets. -/
theorem graphTwoEuler_split
    {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Set V)
    (hC : G.IsClique C) (hI : G.IsIndepSet Cᶜ) (s : ℕ)
    (hcard : Nat.card C = s+1)
    (hpos : ∀ v ∈ Cᶜ.toFinset, 0 < Nat.card (G.neighborSet v)) :
    graphTwoEuler G = (s.choose 3 : ℤ) +
      ∑ v ∈ Cᶜ.toFinset, (((Nat.card (G.neighborSet v))-1).choose 2 : ℤ) := by
  rw [graphTwoEuler, graphTriangleCount_split G C hC hI,
    graphEdgeCount_split G C hC hI, split_vertex_card_partition C, hcard]
  push_cast
  exact sphereCount_split_euler_identity s Cᶜ.toFinset
    (fun v => Nat.card (G.neighborSet v)) hpos

end DaisyRips
