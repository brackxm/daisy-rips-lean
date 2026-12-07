/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.ChordalElimination
import DaisyRips.Topology.SkeletonCone
import DaisyRips.Topology.AttachmentGraph
import Mathlib.Logic.Equiv.Option

open SimpleGraph ContinuousMap

namespace DaisyRips

/-- Reattaching the deleted actual vertex, with precisely its old neighbors,
recovers the original graph. This is independent of simpliciality. -/
def attachVertexGraphDeletionIso {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    attachVertexGraph (G.induce {x | x ≠ v}) {x | G.Adj v x.1} ≃g G where
  toEquiv := Equiv.optionSubtypeNe v
  map_rel_iff' := by
    intro x y
    cases x with
    | none =>
      cases y with
      | none =>
        change G.Adj v v ↔ False
        simp
      | some y => rfl
    | some x =>
      cases y with
      | none =>
        change G.Adj x.1 v ↔ G.Adj v x.1
        exact G.adj_comm x.1 v
      | some y => rfl

@[simp] theorem attachVertexGraphDeletionIso_none {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) : attachVertexGraphDeletionIso G v none = v := rfl

@[simp] theorem attachVertexGraphDeletionIso_some {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : {x : V // x ≠ v}) :
    attachVertexGraphDeletionIso G v (some x) = x.1 := rfl

/-- Graph isomorphisms preserve every finite clique skeleton, including the
face cardinality bound. -/
def cliqueSkeletonIsoOfGraphIso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (d : ℕ) :
    AbstractComplexIso (cliqueSkeleton G d) (cliqueSkeleton H d) where
  toEquiv := f.toEquiv
  map_face_iff := by
    intro s
    change
      ((s.map f.toEquiv.toEmbedding).Nonempty ∧
        H.IsClique ((s.map f.toEquiv.toEmbedding : Finset W) : Set W) ∧
        (s.map f.toEquiv.toEmbedding).card ≤ d + 1) ↔
      (s.Nonempty ∧ G.IsClique (s : Set V) ∧ s.card ≤ d + 1)
    rw [Finset.map_nonempty, graphIso_isClique_map_iff f s, Finset.card_map]

/-- The skeleton transport acts on the actual barycentric realizations. -/
noncomputable def cliqueSkeletonRealizationHomeomorphOfGraphIso
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (d : ℕ) :
    geometricRealization (cliqueSkeleton G d) ≃ₜ
      geometricRealization (cliqueSkeleton H d) :=
  realizationHomeomorphOfIso (cliqueSkeletonIsoOfGraphIso f d)

/-- The same reconstruction is valid for every actual skeleton realization. -/
noncomputable def attachVertexDeletionSkeletonHomeomorph
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) (d : ℕ) :
    geometricRealization
      (cliqueSkeleton (attachVertexGraph (G.induce {x | x ≠ v})
        {x | G.Adj v x.1}) d) ≃ₜ geometricRealization (cliqueSkeleton G d) :=
  cliqueSkeletonRealizationHomeomorphOfGraphIso (attachVertexGraphDeletionIso G v) d

/-- Any connected graph with a vertex distinct from `v` has an actual neighbor
of `v`. No degree or neighborhood assumption is added. -/
theorem connected_exists_neighbor_of_other {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (v : V) (hother : ∃ x, x ≠ v) : ∃ a, G.Adj v a := by
  obtain ⟨x, hx⟩ := hother
  obtain ⟨p⟩ := hG v x
  exact ⟨p.snd, p.adj_snd (p.not_nil_of_ne hx.symm)⟩

/-- Deleting a simplicial vertex preserves preconnectedness. The proof builds
actual avoiding walks: all neighbors of the deleted vertex lie in one
remaining component, so that component is adjacency-closed in the original
graph after temporarily restoring the deleted vertex. -/
theorem IsSimplicialVertex.preconnected_delete {V : Type*} {G : SimpleGraph V}
    {v : V} (hv : IsSimplicialVertex G v) (hG : G.Preconnected) :
    (G.induce {x | x ≠ v}).Preconnected := by
  classical
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have hxS : x ∉ ({v} : Set V) := by simpa using hx
  have hsep : ¬ ReachableAvoiding G ({v} : Set V) x v := by
    intro h
    exact h.target_notMem (by simp)
  have hrest : ReachableAvoiding G (({v} : Set V) \ {v}) x v := by
    obtain ⟨p⟩ := hG x v
    refine ⟨p, ?_⟩
    intro z hz
    simp
  obtain ⟨a, ha, hav⟩ := restoredVertex_has_region_neighbor hxS hsep hrest
  let P : Set V := {z | ReachableAvoiding G ({v} : Set V) x z ∨ z = v}
  have hstep : ∀ ⦃z w⦄, z ∈ P → G.Adj z w → w ∈ P := by
    intro z w hz hzw
    rcases hz with hz | hz
    · by_cases hw : w = v
      · exact Or.inr hw
      · exact Or.inl (hz.extend hzw (by simpa using hw))
    · subst z
      have hw : w ≠ v := hzw.ne.symm
      by_cases haw : a = w
      · exact Or.inl (by simpa [haw] using ha)
      · exact Or.inl (ha.extend (hv hav.symm hzw haw) (by simpa using hw))
  have hyP : y ∈ P := reachable_mem_of_adj_closed P hstep
    (Or.inl (ReachableAvoiding.refl hxS)) (hG x y)
  have hreach : ReachableAvoiding G ({v} : Set V) x y := by
    rcases hyP with h | h
    · exact h
    · exact False.elim (hy h)
  obtain ⟨p, hp⟩ := hreach
  have hallowed : ∀ z ∈ p.support, z ∈ {z | z ≠ v} := by
    intro z hz
    simpa using hp z hz
  exact ⟨p.induce {z | z ≠ v} hallowed⟩

/-- A connected graph remains connected after deleting a simplicial vertex
when at least one actual vertex remains. The one-vertex case is therefore
kept separate rather than declaring the empty graph connected. -/
theorem IsSimplicialVertex.connected_delete {V : Type*} {G : SimpleGraph V}
    {v : V} (hv : IsSimplicialVertex G v) (hG : G.Connected)
    (hother : ∃ x, x ≠ v) : (G.induce {x | x ≠ v}).Connected := by
  obtain ⟨x, hx⟩ := hother
  have : Nonempty ({x | x ≠ v} : Set V) := ⟨⟨x, hx⟩⟩
  exact ⟨hv.preconnected_delete hG.preconnected⟩

end DaisyRips
