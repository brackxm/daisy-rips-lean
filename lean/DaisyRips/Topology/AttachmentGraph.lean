/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.TopologyBoundary

open Finset Set SimpleGraph Convexity ContinuousMap

namespace DaisyRips

/-- Add one vertex, represented by `none`, adjacent exactly to `N`. -/
def attachVertexGraph {V : Type*} (G : SimpleGraph V) (N : Set V) :
    SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | none, some v => v ∈ N
    | some v, none => v ∈ N
    | some v, some w => G.Adj v w
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp_all [G.adj_comm]⟩
  loopless := ⟨by
    intro x
    cases x <;> simp⟩

@[simp] theorem attachVertexGraph_adj_some_some {V : Type*}
    (G : SimpleGraph V) (N : Set V) (v w : V) :
    (attachVertexGraph G N).Adj (some v) (some w) ↔ G.Adj v w := Iff.rfl

@[simp] theorem attachVertexGraph_adj_none_some {V : Type*}
    (G : SimpleGraph V) (N : Set V) (v : V) :
    (attachVertexGraph G N).Adj none (some v) ↔ v ∈ N := Iff.rfl

@[simp] theorem attachVertexGraph_adj_some_none {V : Type*}
    (G : SimpleGraph V) (N : Set V) (v : V) :
    (attachVertexGraph G N).Adj (some v) none ↔ v ∈ N := Iff.rfl

/-- The actual neighbors of the new vertex are precisely `some '' N`. -/
theorem attachVertexGraph_neighborSet {V : Type*} (G : SimpleGraph V) (N : Set V) :
    (attachVertexGraph G N).neighborSet none = Option.some '' N := by
  ext x
  cases x <;> simp [SimpleGraph.mem_neighborSet, attachVertexGraph]

/-- Identify `N` with the actual neighborhood subtype, including when `N` is empty. -/
noncomputable def attachNeighborEquiv {V : Type*} (G : SimpleGraph V) (N : Set V) :
    N ≃ (attachVertexGraph G N).neighborSet none :=
  Equiv.ofBijective (fun v => ⟨some v.1, v.2⟩) (by
    constructor
    · intro v w h
      apply Subtype.ext
      exact Option.some.inj (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      cases x with
      | none => exact False.elim hx
      | some v => exact ⟨⟨v, hx⟩, rfl⟩)

/-- For a flag complex, the link graph at the apex is the induced graph on its
neighbors. This is an actual graph isomorphism, not a topology hypothesis. -/
noncomputable def attachNeighborGraphIso {V : Type*} (G : SimpleGraph V) (N : Set V) :
    G.induce N ≃g
      (attachVertexGraph G N).induce ((attachVertexGraph G N).neighborSet none) where
  toEquiv := attachNeighborEquiv G N
  map_rel_iff' := by intro v w; rfl

/-- The induced flag complex on the actual apex neighbors is the neighborhood complex. -/
noncomputable def attachNeighborCliqueComplexIso {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    AbstractComplexIso (cliqueComplex (G.induce N))
      (cliqueComplex ((attachVertexGraph G N).induce
        ((attachVertexGraph G N).neighborSet none))) :=
  cliqueComplexIsoOfGraphIso (attachNeighborGraphIso G N)

/-- The preceding link identification holds for the actual barycentric realizations. -/
noncomputable def attachNeighborRealizationHomeomorph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    geometricRealization (cliqueComplex (G.induce N)) ≃ₜ
      geometricRealization (cliqueComplex ((attachVertexGraph G N).induce
        ((attachVertexGraph G N).neighborSet none))) :=
  realizationHomeomorphOfIso (attachNeighborCliqueComplexIso G N)

/-- Old cliques remain exactly the same cliques after adding the new vertex. -/
theorem attachVertexGraph_isClique_image {V : Type*}
    (G : SimpleGraph V) (N : Set V) (S : Set V) :
    (attachVertexGraph G N).IsClique (Option.some '' S) ↔ G.IsClique S := by
  constructor
  · intro h v hv w hw hne
    exact h ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ (fun e => hne (Option.some.inj e))
  · intro h x hx y hy hne
    rcases hx with ⟨v, hv, rfl⟩
    rcases hy with ⟨w, hw, rfl⟩
    exact h hv hw (fun e => hne (congrArg Option.some e))

/-- Every attached face consists of an old clique; if it contains the apex,
all of its old vertices must belong to the specified neighborhood. -/
theorem attachVertexGraph_face_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) (s : Finset (Option V)) :
    s ∈ cliqueComplex (attachVertexGraph G N) ↔
      s.Nonempty ∧ G.IsClique {v | some v ∈ s} ∧
        (none ∈ s → ∀ v, some v ∈ s → v ∈ N) := by
  rw [mem_cliqueComplex_iff]
  constructor
  · rintro ⟨hne, hc⟩
    refine ⟨hne, ?_, ?_⟩
    · intro v hv w hw hne
      exact hc hv hw (fun e => hne (Option.some.inj e))
    · intro hn v hv
      exact hc hn hv (by simp)
  · rintro ⟨hne, hc, hN⟩
    refine ⟨hne, ?_⟩
    intro x hx y hy hxy
    cases x with
    | none =>
      cases y with
      | none => exact False.elim (hxy rfl)
      | some v => exact hN hx v hy
    | some v =>
      cases y with
      | none => exact hN hy v hx
      | some w => exact hc hx hy (fun e => hxy (congrArg Option.some e))

/-- Exact preservation of the old clique complex. -/
theorem attachVertexGraph_old_face_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) (s : Finset V) :
    s.image Option.some ∈ cliqueComplex (attachVertexGraph G N) ↔
      s ∈ cliqueComplex G := by
  simp only [mem_cliqueComplex_iff, Finset.image_nonempty, Finset.coe_image,
    attachVertexGraph_isClique_image]

/-- Adjoining the apex to any neighborhood face gives an attached face.
The apex singleton is also a face, so the empty-neighborhood case is retained. -/
theorem attachVertexGraph_cone_face {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) (s : Finset N)
    (hs : s ∈ cliqueComplex (G.induce N)) :
    insert none (s.image (fun v : N => some v.1)) ∈
      cliqueComplex (attachVertexGraph G N) := by
  rw [attachVertexGraph_face_iff]
  refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro v hv w hw hne
    have hv' : ∃ v' ∈ s, (v' : V) = v := by simpa using hv
    have hw' : ∃ w' ∈ s, (w' : V) = w := by simpa using hw
    rcases hv' with ⟨v', hv', rfl⟩
    rcases hw' with ⟨w', hw', rfl⟩
    exact hs.2 hv' hw' (fun e => hne (congrArg Subtype.val e))
  · intro _ v hv
    have hv' : ∃ v' ∈ s, (v' : V) = v := by simpa using hv
    rcases hv' with ⟨v', _, rfl⟩
    exact v'.2

/-- The actual continuous inclusion of the old realization into the attachment. -/
noncomputable def attachOldRealizationInclusion {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    C(geometricRealization (cliqueComplex G),
      geometricRealization (cliqueComplex (attachVertexGraph G N))) :=
  realizationMap Option.some (fun s hs => (attachVertexGraph_old_face_iff G N s).2 hs)

/-- The actual continuous inclusion of the neighborhood realization into the attachment. -/
noncomputable def attachNeighborRealizationInclusion {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    C(geometricRealization (cliqueComplex (G.induce N)),
      geometricRealization (cliqueComplex (attachVertexGraph G N))) :=
  (attachOldRealizationInclusion G N).comp (inducedCliqueRealizationInclusion G N)

/-- The actual neighborhood attaching map factors through the old stage. -/
theorem attachRealization_square_commutes {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    (attachOldRealizationInclusion G N).comp (inducedCliqueRealizationInclusion G N) =
      attachNeighborRealizationInclusion G N := rfl

/-- An empty neighborhood has empty realization; the apex still exists in
its attachment, so it must not be dropped by a nonempty-face convention. -/
theorem attachEmptyNeighborhood_isEmpty {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) :
    IsEmpty (geometricRealization (cliqueComplex (G.induce (∅ : Set V)))) := by
  refine ⟨fun x => ?_⟩
  rcases x.1.support_weights_nonempty with ⟨v, _⟩
  exact v.2

/-- The underlying barycentric formula makes the attachment square explicit. -/
theorem attachNeighborRealizationInclusion_val {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (cliqueComplex (G.induce N))) :
    (attachNeighborRealizationInclusion G N x).1 =
      StdSimplex.map (R := ℝ) (fun v : N => some v.1) x.1 := by
  change StdSimplex.map Option.some (StdSimplex.map (fun v : N => v.1) x.1) = _
  exact (StdSimplex.map_comp x.1 (fun v : N => v.1) Option.some).symm

end DaisyRips
