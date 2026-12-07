/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.SupportLine
import Mathlib.Tactic

open Finset Set
open SimpleGraph

namespace DaisyRips

/-- A nonempty base set always supplies an auxiliary edge `none -- i`.
Thus every non-base step in the Boolean/downset filtration has a nonempty local
line-graph model. -/
theorem auxGraph_edgeSet_nonempty_of_base_nonempty
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hSnonempty : S.Nonempty) :
    (auxGraph D S).edgeSet.Nonempty := by
  rcases hSnonempty with ⟨i, hi⟩
  refine ⟨s(none, some i), ?_⟩
  change auxAdj D S none (some i)
  exact hi

/-- Restricting to the support retains every edge; the relevant active root
therefore has an edge as well as being connected. -/
theorem activeAuxGraph_edgeSet_nonempty_of_base_nonempty
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hSnonempty : S.Nonempty) :
    (activeAuxGraph D S).edgeSet.Nonempty := by
  obtain ⟨e, he⟩ := auxGraph_edgeSet_nonempty_of_base_nonempty (D := D) hSnonempty
  let e' := (activeLineGraphIsoAuxLineGraph D S).toEquiv.symm ⟨e, he⟩
  exact ⟨e'.1, e'.2⟩

/-- Consequently the support-restricted auxiliary graph is connected at every
non-base step. -/
theorem activeAuxGraph_connected_of_base_nonempty
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hSnonempty : S.Nonempty) :
    (activeAuxGraph D S).Connected :=
  activeAuxGraph_connected_of_edgeSet_nonempty
    (auxGraph_edgeSet_nonempty_of_base_nonempty hSnonempty)

/-- All purely combinatorial hypotheses needed to invoke the chordal-line-graph
topology theorem on one earlier Rips link.

The remaining topological formalization can consume this object without
reopening any Boolean-cube or line-graph combinatorics. -/
structure EarlierLinkCertificate
    {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (S : Finset α) where
  rootConnected : (activeAuxGraph D S).Connected
  rootEdgeNonempty : (activeAuxGraph D S).edgeSet.Nonempty
  rootSplit : IsSplit (activeAuxGraph D S)
  rootPerfectElimination : HasPerfectEliminationRank (activeAuxGraph D S)
  linkIso :
    AbstractComplexIso
      (cliqueComplex (activeAuxGraph D S).lineGraph)
      (earlierLinkComplex D S)

/-- Every nonempty vertex of a finite Boolean downset has a certified connected
split root graph whose line-graph clique complex is exactly its earlier
scale-two link. -/
noncomputable def earlierLinkCertificate
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) (hSnonempty : S.Nonempty) :
    EarlierLinkCertificate D S where
  rootConnected := activeAuxGraph_connected_of_base_nonempty hSnonempty
  rootEdgeNonempty := activeAuxGraph_edgeSet_nonempty_of_base_nonempty hSnonempty
  rootSplit := activeAuxGraph_isSplit hdown hS
  rootPerfectElimination := activeAuxGraph_hasPerfectEliminationRank hdown hS
  linkIso := activeLineCliqueComplexIsoEarlierLink hdown hS

/-- The graph `H = activeAuxGraph D S` is connected and split. It also has
a perfect-elimination certificate. Its line-graph clique complex identifies
with the earlier link via the isomorphism
`Cl(L(H)) ≅ earlierLinkComplex D S`. -/
theorem earlierLink_ready_for_chordal_lineGraph_theorem
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) (hSnonempty : S.Nonempty) :
    (activeAuxGraph D S).Connected ∧
      IsSplit (activeAuxGraph D S) ∧
      HasPerfectEliminationRank (activeAuxGraph D S) := by
  let c := earlierLinkCertificate hdown hS hSnonempty
  exact ⟨c.rootConnected, c.rootSplit, c.rootPerfectElimination⟩

end DaisyRips
