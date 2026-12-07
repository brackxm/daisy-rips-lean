/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Chordal
import Mathlib.Tactic

open Finset Set
open SimpleGraph

universe u

namespace DaisyRips

/-- An abstract-simplicial-complex property is invariant under the explicit
complex isomorphisms used in this development. -/
def ComplexPropertyIsoInvariant
    (P : {V : Type u} → AbstractSimplicialComplex V → Prop) : Prop :=
  ∀ {V W : Type u}
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W},
    AbstractComplexIso K L → (P K ↔ P L)

/-- Generic form of the Goyal--Shukla--Singh input needed by the Daisy/Rips
argument.  `P` will eventually be instantiated by
"the realization is homotopy equivalent to a wedge of 2-spheres".

The nonempty-edge premise excludes the singleton graph, whose empty line-graph
realization cannot be modeled by the zero bouquet (a point). Every active
auxiliary graph used below has an explicitly proved edge.

This is a *proposition passed as a hypothesis*, not an axiom. -/
def ChordalLineGraphPrinciple
    (P : {V : Type u} → AbstractSimplicialComplex V → Prop) : Prop := by
  classical
  exact ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    G.Connected → IsChordal G → G.edgeSet.Nonempty → P (cliqueComplex G.lineGraph)

/-- A complex property transfers across our bundled abstract-complex
isomorphisms. -/
theorem transfer_complex_property
    {P : {V : Type u} → AbstractSimplicialComplex V → Prop}
    (hP : ComplexPropertyIsoInvariant P)
    {V W : Type u}
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (e : AbstractComplexIso K L) :
    P K → P L := by
  intro hK
  exact (hP e).mp hK

/-- The entire local topological reduction.

Once an isomorphism-invariant property `P` is known for clique complexes of
line graphs of finite connected chordal graphs with an edge, every nonempty earlier
scale-two Rips link in a finite Boolean downset has `P`.

For the sphere-bouquet application, take `P` to mean homotopy equivalence
to a wedge of 2-spheres and use Theorem 3.5 of Goyal--Shukla--Singh for `hline`. -/
theorem earlierLink_property_of_chordalLineGraph
    {P : {V : Type u} → AbstractSimplicialComplex V → Prop}
    (hP : ComplexPropertyIsoInvariant P)
    (hline : ChordalLineGraphPrinciple P)
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) (hSnonempty : S.Nonempty) :
    P (earlierLinkComplex D S) := by
  classical
  let H := activeAuxGraph D S
  let : Fintype (auxGraph D S).support := Fintype.ofFinite _
  have hconn : H.Connected :=
    activeAuxGraph_connected_of_base_nonempty hSnonempty
  have hchord : IsChordal H :=
    (activeAuxGraph_hasPerfectEliminationRank hdown hS).isChordal
  have hroot : P (cliqueComplex H.lineGraph) :=
    hline H hconn hchord (activeAuxGraph_edgeSet_nonempty_of_base_nonempty hSnonempty)
  exact transfer_complex_property hP
    (activeLineCliqueComplexIsoEarlierLink hdown hS) hroot

/-- Same reduction packaged through the upgraded local certificate. -/
theorem ChordalEarlierLinkCertificate.transfer
    {P : {V : Type u} → AbstractSimplicialComplex V → Prop}
    (hP : ComplexPropertyIsoInvariant P)
    (hline : ChordalLineGraphPrinciple P)
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (c : ChordalEarlierLinkCertificate D S) :
    P (earlierLinkComplex D S) := by
  classical
  let : Fintype (auxGraph D S).support := Fintype.ofFinite _
  have hroot : P (cliqueComplex (activeAuxGraph D S).lineGraph) :=
    hline (activeAuxGraph D S) c.rootConnected c.rootChordal c.rootEdgeNonempty
  exact transfer_complex_property hP c.linkIso hroot

end DaisyRips
