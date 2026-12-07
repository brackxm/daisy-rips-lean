/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Active
import DaisyRips.Combinatorics.Clique
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic

open Finset Set
open SimpleGraph

namespace DaisyRips

/-- Restricting a graph to its support does not change its line graph, up to a
canonical graph isomorphism.  Isolated vertices never occur in an edge, hence
are invisible to the line graph. -/
noncomputable def supportLineGraphIso {V : Type*} (G : SimpleGraph V) :
    (supportGraph G).lineGraph ≃g G.lineGraph := by
  classical
  let f : (supportGraph G).lineGraph ↪g G.lineGraph :=
    (SimpleGraph.Copy.induce G G.support).toLineGraphEmbedding

  have hsurj : Function.Surjective f := by
    intro e
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        let a' : G.support := ⟨a, he.mem_support_left⟩
        let b' : G.support := ⟨b, he.mem_support_right⟩
        let e' : (supportGraph G).edgeSet :=
          ⟨s(a', b'), by
            change G.Adj a b
            exact he⟩
        refine ⟨e', ?_⟩
        apply Subtype.ext
        rfl

  refine
    { toEquiv := Equiv.ofBijective f ⟨f.injective, hsurj⟩
      map_rel_iff' := ?_ }
  intro e₁ e₂
  change G.lineGraph.Adj (f e₁) (f e₂) ↔
    (supportGraph G).lineGraph.Adj e₁ e₂
  exact f.map_rel_iff

/-- Specialization to the auxiliary graph. -/
noncomputable def activeLineGraphIsoAuxLineGraph
    {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) :
    (activeAuxGraph D S).lineGraph ≃g (auxGraph D S).lineGraph :=
  supportLineGraphIso (auxGraph D S)

/-- Combining support restriction with the already formalized edge/link
correspondence gives a graph isomorphism from the line graph of the connected
active auxiliary graph directly to the earlier Rips-link graph. -/
noncomputable def activeLineGraphIsoEarlierLink
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    (activeAuxGraph D S).lineGraph ≃g earlierLinkGraph D S :=
  (activeLineGraphIsoAuxLineGraph D S).trans
    (lineGraphIsoEarlierLink hdown hS)

/-- Complex-level version: the earlier scale-two Rips link is the clique
complex of the line graph of the *connected*, support-restricted auxiliary
split graph. -/
noncomputable def activeLineCliqueComplexIsoEarlierLink
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    AbstractComplexIso
      (cliqueComplex (activeAuxGraph D S).lineGraph)
      (earlierLinkComplex D S) :=
  cliqueComplexIsoOfGraphIso (activeLineGraphIsoEarlierLink hdown hS)

/-- Facewise form of the support-restricted local-link theorem. -/
theorem earlierLink_face_iff_activeLineGraph_face
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D)
    (σ : Finset (activeAuxGraph D S).edgeSet) :
    σ.map (activeLineCliqueComplexIsoEarlierLink hdown hS).toEquiv.toEmbedding ∈
        earlierLinkComplex D S ↔
      σ ∈ cliqueComplex (activeAuxGraph D S).lineGraph := by
  exact (activeLineCliqueComplexIsoEarlierLink hdown hS).map_face_iff σ

end DaisyRips
