/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.Realization
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic

open Set
open SimpleGraph
open Convexity
open ContinuousMap

namespace DaisyRips

/-- Nullhomotopy is preserved when the source map is replaced by a homotopic
map. -/
theorem ContinuousMap.Nullhomotopic.of_homotopic
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (hfg : f.Homotopic g) (hg : g.Nullhomotopic) :
    f.Nullhomotopic := by
  rcases hg with ⟨y, hgy⟩
  exact ⟨y, hfg.trans hgy⟩

/-- A useful transport lemma: if, after replacing source and target by
homotopy-equivalent models, every map between the models is nullhomotopic,
then the original map is nullhomotopic as well.

This is the formal form needed later with `A = ∨ S²` and `B = ∨ S³`. -/
theorem nullhomotopic_of_models
    {X Y A B : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [TopologicalSpace B]
    (eX : X ≃ₕ A) (eY : Y ≃ₕ B)
    (hAB : ∀ g : C(A, B), g.Nullhomotopic)
    (f : C(X, Y)) :
    f.Nullhomotopic := by
  let g : C(A, B) := eY.toFun.comp (f.comp eX.invFun)
  have hg : g.Nullhomotopic := hAB g
  have hgX : (g.comp eX.toFun).Nullhomotopic :=
    hg.comp_left eX.toFun
  have hback : (eY.invFun.comp (g.comp eX.toFun)).Nullhomotopic :=
    hgX.comp_right eY.invFun

  have hsource :
      (f.comp (eX.invFun.comp eX.toFun)).Homotopic f := by
    simpa [ContinuousMap.comp_assoc] using
      ContinuousMap.Homotopic.comp (.refl f) eX.left_inv

  have htarget :
      (eY.invFun.comp (eY.toFun.comp
        (f.comp (eX.invFun.comp eX.toFun)))).Homotopic
        (f.comp (eX.invFun.comp eX.toFun)) := by
    simpa [ContinuousMap.comp_assoc] using
      ContinuousMap.Homotopic.comp eY.left_inv
        (.refl (f.comp (eX.invFun.comp eX.toFun)))

  have hreconstruct :
      (eY.invFun.comp (g.comp eX.toFun)).Homotopic f := by
    have h₁ :
        (eY.invFun.comp (g.comp eX.toFun)).Homotopic
          (f.comp (eX.invFun.comp eX.toFun)) := by
      simpa [g, ContinuousMap.comp_assoc] using htarget
    exact h₁.trans hsource

  exact ContinuousMap.Nullhomotopic.of_homotopic hreconstruct.symm hback

/-- A continuous map on realizations obtained from a vertex map which sends
every face to a face. -/
noncomputable def realizationMap
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : V → W)
    (hface : ∀ s : Finset V, s ∈ K → s.image f ∈ L) :
    C(geometricRealization K, geometricRealization L) where
  toFun x := by
    refine ⟨StdSimplex.map (R := ℝ) f x.1, ?_⟩
    have hsupp :
        (StdSimplex.map (R := ℝ) f x.1).weights.support =
          x.1.weights.support.image f := by
      simpa only [StdSimplex.weights_map] using
        (Finsupp.support_mapDomain_of_nonneg x.1.nonneg f)
    rw [hsupp]
    exact hface x.1.weights.support x.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (StdSimplex.continuous_map ℝ f).comp continuous_subtype_val

/-- The nonzero barycentric weights of a realized vertex map lie exactly
on the image of the original support. -/
theorem realizationMap_support {V W : Type*} [DecidableEq V] [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : V → W) (hface : ∀ s : Finset V, s ∈ K → s.image f ∈ L) (x : geometricRealization K) :
    (realizationMap f hface x).val.weights.support = x.val.weights.support.image f := by
  change (StdSimplex.map (R := ℝ) f x.val).weights.support = _
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg x.val.nonneg]

/-- Inclusion of the flag complex of an induced subgraph into the flag complex
of the ambient graph, on geometric realizations. -/
noncomputable def inducedCliqueRealizationInclusion
    {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    C(geometricRealization (cliqueComplex (G.induce N)),
      geometricRealization (cliqueComplex G)) := by
  classical
  refine realizationMap (K := cliqueComplex (G.induce N))
    (L := cliqueComplex G) (fun x : N => x.1) ?_
  intro s hs
  rw [mem_cliqueComplex_iff] at hs ⊢
  refine ⟨?_, ?_⟩
  · simpa using hs.1
  · rw [Finset.coe_image]
    intro x hx y hy hxy
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    change G.Adj (x' : V) (y' : V)
    apply hs.2 hx' hy'
    intro h
    exact hxy (congrArg Subtype.val h)

/-- The exact nullhomotopy reduction used in the vertex-attachment induction.
If the neighborhood complex and the old complex admit models `A` and `B`, and
all maps `A → B` are nullhomotopic, then the realized neighborhood inclusion
is nullhomotopic. -/
theorem inducedCliqueRealizationInclusion_nullhomotopic_of_models
    {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V)
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (eN : geometricRealization (cliqueComplex (G.induce N)) ≃ₕ A)
    (eG : geometricRealization (cliqueComplex G) ≃ₕ B)
    (hAB : ∀ g : C(A, B), g.Nullhomotopic) :
    (inducedCliqueRealizationInclusion G N).Nullhomotopic := by
  exact nullhomotopic_of_models eN eG hAB _

end DaisyRips
