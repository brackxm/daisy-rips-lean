/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Link
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Tactic

open Finset Set
open SimpleGraph

namespace DaisyRips

/-- The flag (clique) complex of a simple graph.  Mathlib currently has a
construction of the 1-dimensional simplicial complex of a graph; for Rips
complexes we instead need the full flag complex, whose nonempty faces are
exactly the finite cliques. -/
def cliqueComplex {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    AbstractSimplicialComplex V where
  faces := {s : Finset V | s.Nonempty ∧ G.IsClique (s : Set V)}
  isRelLowerSet_faces := by
    intro s hs
    constructor
    · exact hs.1
    · intro t hts ht
      refine ⟨ht, hs.2.subset ?_⟩
      intro x hx
      exact hts hx
  singleton_mem := by
    intro v
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    simpa only [Finset.coe_singleton] using G.isClique_singleton v

/-- Membership in the flag complex is exactly nonemptiness plus the clique
condition. -/
@[simp]
theorem mem_cliqueComplex_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V) :
    s ∈ cliqueComplex G ↔ s.Nonempty ∧ G.IsClique (s : Set V) :=
  Iff.rfl

/-- A lightweight notion of isomorphism for abstract simplicial complexes.

`AbstractSimplicialComplex` in current mathlib does not yet carry a bundled
simplicial-map/isomorphism API.  This structure records exactly the data needed
here: a vertex equivalence preserving finite faces. -/
structure AbstractComplexIso {V W : Type*}
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) where
  toEquiv : V ≃ W
  map_face_iff : ∀ s : Finset V,
    s.map toEquiv.toEmbedding ∈ L ↔ s ∈ K

/-- A graph isomorphism preserves the clique condition on a finite set. -/
theorem graphIso_isClique_map_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (s : Finset V) :
    H.IsClique ((s.map f.toEquiv.toEmbedding : Finset W) : Set W) ↔
      G.IsClique (s : Set V) := by
  have hc : H.comap f.toEquiv.toEmbedding = G := f.toEmbedding.comap_eq
  have hm : G.map f.toEquiv.toEmbedding = H :=
    (congrArg (SimpleGraph.map f.toEquiv.toEmbedding) hc.symm).trans
      (SimpleGraph.map_comap_eq f.toEquiv.surjective H)
  rw [Finset.coe_map, ← SimpleGraph.isClique_map_image_iff (G := G)
    (f := f.toEquiv.toEmbedding), hm]

/-- Every graph isomorphism induces an isomorphism of flag complexes. -/
def cliqueComplexIsoOfGraphIso
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) :
    AbstractComplexIso (cliqueComplex G) (cliqueComplex H) where
  toEquiv := f.toEquiv
  map_face_iff := by
    intro s
    change
      ((s.map f.toEquiv.toEmbedding).Nonempty ∧
        H.IsClique ((s.map f.toEquiv.toEmbedding : Finset W) : Set W)) ↔
      (s.Nonempty ∧ G.IsClique (s : Set V))
    rw [Finset.map_nonempty, graphIso_isClique_map_iff f s]

/-- The abstract complex carried by the earlier scale-two link.  Since a
Vietoris--Rips complex is flag, this is the clique complex of the earlier-link
graph. -/
def earlierLinkComplex {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) :
    AbstractSimplicialComplex (EarlierLinkVertex D S) :=
  cliqueComplex (earlierLinkGraph D S)

/-- The flag complex of the line graph of the auxiliary graph. -/
def auxLineCliqueComplex {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) :
    AbstractSimplicialComplex (auxGraph D S).edgeSet :=
  cliqueComplex (auxGraph D S).lineGraph

/-- Complex-level form of the local-link identification:

`Cl(L(H_S)) ≅ link_{<S}(S)`.

The right-hand side is represented by `earlierLinkComplex`, i.e. the flag
complex on the earlier scale-two neighbors of `S`.  The graph-level
isomorphism was proved in `DaisyRipsLink.lean`; this theorem lifts it to all
simplices at once. -/
noncomputable def lineGraphCliqueComplexIsoEarlierLink
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    AbstractComplexIso (auxLineCliqueComplex D S) (earlierLinkComplex D S) :=
  cliqueComplexIsoOfGraphIso (lineGraphIsoEarlierLink hdown hS)

/-- Facewise formulation of the local-link lemma.  This is often the most
convenient theorem to use in later homology/homotopy formalization. -/
theorem earlierLink_face_iff_lineGraph_face
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D)
    (σ : Finset (auxGraph D S).edgeSet) :
    σ.map (lineGraphCliqueComplexIsoEarlierLink hdown hS).toEquiv.toEmbedding ∈
        earlierLinkComplex D S ↔
      σ ∈ auxLineCliqueComplex D S := by
  exact (lineGraphCliqueComplexIsoEarlierLink hdown hS).map_face_iff σ

end DaisyRips
