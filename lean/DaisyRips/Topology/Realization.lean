/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.Transfer
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Tactic

open Finset Set
open SimpleGraph
open Convexity
open ContinuousMap

universe u

namespace DaisyRips

/-- The standard barycentric geometric realization of a finite-face abstract
simplicial complex.  A point of `StdSimplex ℝ V` is a finitely supported
probability distribution on the vertices; it belongs to the realization when
its support is a face of `K`. -/
abbrev geometricRealization {V : Type*} (K : AbstractSimplicialComplex V) :=
  {t : StdSimplex ℝ V // t.weights.support ∈ K}

/-- Reverse an abstract-complex isomorphism. -/
def AbstractComplexIso.symm
    {V W : Type*}
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (e : AbstractComplexIso K L) : AbstractComplexIso L K where
  toEquiv := e.toEquiv.symm
  map_face_iff := by
    intro t
    have h := e.map_face_iff (t.map e.toEquiv.symm.toEmbedding)
    have ht : (t.map e.toEquiv.symm.toEmbedding).map e.toEquiv.toEmbedding = t := by
      ext w
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨v, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hw
        exact ⟨e.toEquiv.symm w, ⟨w, hw, rfl⟩, e.toEquiv.apply_symm_apply w⟩
    simpa only [ht] using h.symm

/-- Mapping barycentric coordinates along the vertex equivalence of a complex
isomorphism maps one realization into the other. -/
noncomputable def realizationMapOfIso
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (e : AbstractComplexIso K L) :
    geometricRealization K → geometricRealization L := by
  intro x
  refine ⟨StdSimplex.map (R := ℝ) e.toEquiv x.1, ?_⟩
  have hsupp :
      (StdSimplex.map (R := ℝ) e.toEquiv x.1).weights.support =
        x.1.weights.support.map e.toEquiv.toEmbedding := by
    rw [StdSimplex.weights_map,
      Finsupp.support_mapDomain_of_nonneg x.1.nonneg e.toEquiv]
    rw [Finset.map_eq_image]
    rfl

  rw [hsupp]
  exact (e.map_face_iff x.1.weights.support).2 x.2

@[simp]
theorem realizationMapOfIso_val
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (e : AbstractComplexIso K L) (x : geometricRealization K) :
    (realizationMapOfIso e x : StdSimplex ℝ W) =
      StdSimplex.map (R := ℝ) e.toEquiv x.1 :=
  rfl

/-- Complex isomorphisms induce homeomorphisms of the standard barycentric
realizations. -/
noncomputable def realizationHomeomorphOfIso
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (e : AbstractComplexIso K L) :
    geometricRealization K ≃ₜ geometricRealization L where
  toFun := realizationMapOfIso e
  invFun := realizationMapOfIso e.symm
  left_inv := by
    intro x
    apply Subtype.ext
    simp only [realizationMapOfIso_val, AbstractComplexIso.symm]
    rw [← StdSimplex.map_comp]
    simp only [Function.comp_def, Equiv.symm_apply_apply]
    exact StdSimplex.map_id x.1
  right_inv := by
    intro y
    apply Subtype.ext
    simp only [realizationMapOfIso_val, AbstractComplexIso.symm]
    rw [← StdSimplex.map_comp]
    simp only [Function.comp_def, Equiv.apply_symm_apply]
    exact StdSimplex.map_id y.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (StdSimplex.continuous_map ℝ e.toEquiv).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (StdSimplex.continuous_map ℝ e.toEquiv.symm).comp continuous_subtype_val

/-- The induced homeomorphism is, in particular, a homotopy equivalence. -/
noncomputable def realizationHomotopyEquivOfIso
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (e : AbstractComplexIso K L) :
    geometricRealization K ≃ₕ geometricRealization L :=
  (realizationHomeomorphOfIso e).toHomotopyEquiv

/-- Any property of spaces invariant under homeomorphism gives an
isomorphism-invariant property of abstract simplicial complexes via geometric
realization. -/
theorem realization_property_isoInvariant
    (Q : ∀ (X : Type u) [TopologicalSpace X], Prop)
    (hQ : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y],
      (X ≃ₜ Y) → (Q X ↔ Q Y)) :
    ComplexPropertyIsoInvariant
      (fun K => Q (geometricRealization K)) := by
  intro V W K L e
  classical
  exact hQ (realizationHomeomorphOfIso e)

end DaisyRips
