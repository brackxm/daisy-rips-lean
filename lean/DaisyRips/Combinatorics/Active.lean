/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Elimination
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

open Finset Set
open SimpleGraph

open scoped symmDiff

namespace DaisyRips

/-- Removing isolated vertices from a graph by restricting it to its support. -/
def supportGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph G.support :=
  G.induce G.support

/-- The active auxiliary graph is the auxiliary graph with all isolated vertices
removed.  Its line graph carries exactly the information relevant to the local
Rips link. -/
def activeAuxGraph {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) :
    SimpleGraph (auxGraph D S).support :=
  supportGraph (auxGraph D S)

/-- Any edge gives a vertex in the graph support. -/
theorem support_nonempty_of_edgeSet_nonempty {V : Type*} {G : SimpleGraph V}
    (h : G.edgeSet.Nonempty) : G.support.Nonempty := by
  rcases h with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      exact ⟨a, he.mem_support_left⟩

/-- For the auxiliary graph, if there is any active vertex at all, then the
special vertex `none` is active.  Every nontrivial component is therefore
anchored at `none`. -/
theorem none_mem_auxSupport_of_nonempty
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (h : (auxGraph D S).support.Nonempty) :
    none ∈ (auxGraph D S).support := by
  rcases h with ⟨x, hx⟩
  rcases (auxGraph D S).mem_support.mp hx with ⟨y, hxy⟩
  cases x with
  | none =>
      exact hx
  | some i =>
      cases y with
      | none =>
          exact hxy.mem_support_right
      | some j =>
          change i ≠ j ∧ max i j ∈ S ∧ (S ∆ {i, j}) ∈ D at hxy
          apply (auxGraph D S).mem_support.mpr
          refine ⟨some (max i j), ?_⟩
          change max i j ∈ S
          exact hxy.2.1

/-- Every active auxiliary vertex can reach the distinguished active vertex
`none` inside the support-restricted graph.  The path has length at most two. -/
theorem activeAuxGraph_reachable_none
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hnone : none ∈ (auxGraph D S).support)
    (x : (auxGraph D S).support) :
    (activeAuxGraph D S).Reachable x ⟨none, hnone⟩ := by
  rcases x with ⟨x, hx⟩
  cases x with
  | none =>
      exact SimpleGraph.Reachable.rfl
  | some i =>
      rcases (auxGraph D S).mem_support.mp hx with ⟨y, hiy⟩
      cases y with
      | none =>
          have hact :
              (activeAuxGraph D S).Adj
                (⟨some i, hx⟩ : (auxGraph D S).support)
                ⟨none, hnone⟩ := by
            exact hiy
          exact hact.reachable
      | some j =>
          have hiy' := hiy
          change i ≠ j ∧ max i j ∈ S ∧ (S ∆ {i, j}) ∈ D at hiy'
          rcases le_total i j with hij | hji
          · have hjS : j ∈ S := by
              simpa [max_eq_right hij] using hiy'.2.1
            have hjSupport : some j ∈ (auxGraph D S).support :=
              hiy.mem_support_right
            let mid : (auxGraph D S).support := ⟨some j, hjSupport⟩
            have h1 :
                (activeAuxGraph D S).Adj
                  (⟨some i, hx⟩ : (auxGraph D S).support) mid := by
              exact hiy
            have hstar : (auxGraph D S).Adj (some j) none := by
              change j ∈ S
              exact hjS
            have h2 :
                (activeAuxGraph D S).Adj mid ⟨none, hnone⟩ := by
              exact hstar
            exact h1.reachable.trans h2.reachable
          · have hiS : i ∈ S := by
              simpa [max_eq_left hji] using hiy'.2.1
            have hstar : (auxGraph D S).Adj (some i) none := by
              change i ∈ S
              exact hiS
            have hact :
                (activeAuxGraph D S).Adj
                  (⟨some i, hx⟩ : (auxGraph D S).support)
                  ⟨none, hnone⟩ := by
              exact hstar
            exact hact.reachable

/-- Once isolated vertices are removed, a nonempty auxiliary graph is connected. -/
theorem activeAuxGraph_connected_of_support_nonempty
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hsupp : (auxGraph D S).support.Nonempty) :
    (activeAuxGraph D S).Connected := by
  have hnone := none_mem_auxSupport_of_nonempty hsupp
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(⟨none, hnone⟩ : (auxGraph D S).support), ?_⟩
  intro x
  exact (activeAuxGraph_reachable_none hnone x).symm

/-- Edge nonemptiness is a convenient sufficient hypothesis for connectedness
of the active auxiliary graph. -/
theorem activeAuxGraph_connected_of_edgeSet_nonempty
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hedge : (auxGraph D S).edgeSet.Nonempty) :
    (activeAuxGraph D S).Connected :=
  activeAuxGraph_connected_of_support_nonempty
    (support_nonempty_of_edgeSet_nonempty hedge)

/-- Induced subgraphs of split graphs are split. -/
theorem IsSplit.induce {V : Type*} {G : SimpleGraph V}
    (h : IsSplit G) (s : Set V) :
    IsSplit (G.induce s) := by
  rcases h with ⟨C, hC, hI⟩
  let C' : Set s := {x | (x : V) ∈ C}
  refine ⟨C', ?_, ?_⟩
  · intro x hx y hy hxy
    change G.Adj (x : V) (y : V)
    apply hC hx hy
    intro hval
    exact hxy (Subtype.ext hval)
  · intro x hx y hy hxy hadj
    have hxC : (x : V) ∉ C := by
      simpa [C'] using hx
    have hyC : (y : V) ∉ C := by
      simpa [C'] using hy
    have hxCompl : (x : V) ∈ Cᶜ := by simpa using hxC
    have hyCompl : (y : V) ∈ Cᶜ := by simpa using hyC
    have hxyVal : (x : V) ≠ (y : V) := by
      intro hval
      exact hxy (Subtype.ext hval)
    have hnot : ¬ G.Adj (x : V) (y : V) := hI hxCompl hyCompl hxyVal
    exact hnot hadj

/-- The active auxiliary graph remains split. -/
theorem activeAuxGraph_isSplit
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    IsSplit (activeAuxGraph D S) :=
  (auxGraph_isSplit hdown hS).induce _

/-- Hence, on finite coordinate sets, the connected active graph also carries a
perfect-elimination certificate. -/
theorem activeAuxGraph_hasPerfectEliminationRank
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    HasPerfectEliminationRank (activeAuxGraph D S) := by
  classical
  let : Fintype (auxGraph D S).support := Fintype.ofFinite _
  exact (activeAuxGraph_isSplit hdown hS).hasPerfectEliminationRank

end DaisyRips
