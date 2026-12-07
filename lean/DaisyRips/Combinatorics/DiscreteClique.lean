/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.ComplexCompact
import DaisyRips.Topology.SphereSuspension

open ContinuousMap Convexity

namespace DaisyRips

/-- An edgeless clique probability distribution has exactly one support vertex. -/
theorem edgelessClique_support_card_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : ∀ v w, ¬ G.Adj v w)
    (x : geometricRealization (cliqueComplex G)) : x.1.weights.support.card=1 := by
  have hle : x.1.weights.support.card≤1 := Finset.card_le_one.mpr (by
    intro v hv w hw
    by_contra h
    exact hG v w (x.2.2 hv hw h))
  exact le_antisymm hle (Finset.one_le_card.mpr x.1.support_weights_nonempty)

/-- Every actual point of an edgeless clique realization is an actual vertex. -/
theorem edgelessClique_eq_vertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : ∀ v w, ¬ G.Adj v w)
    (x : geometricRealization (cliqueComplex G)) :
    ∃ v, x=realizationVertex (cliqueComplex G) v := by
  obtain ⟨v,hs⟩ := Finset.card_eq_one.mp (edgelessClique_support_card_one G hG x)
  have ht : (∑ w ∈ x.1.weights.support,x.1.weights w)=1 := x.1.total
  rw [hs] at ht
  have hv : x.1.weights v=1 := by simpa using ht
  refine ⟨v,?_⟩
  apply Subtype.ext
  apply StdSimplex.ext
  ext w
  by_cases hw : w=v
  · subst w
    simpa [realizationVertex,StdSimplex.weights_single,Finsupp.single_apply] using hv
  · have hz : x.1.weights w=0 := Finsupp.notMem_support_iff.mp (by simp [hs,hw])
    simp [realizationVertex,StdSimplex.weights_single,Ne.symm hw,hz]

/-- The vertex inclusion is a bijection onto an edgeless actual realization. -/
theorem edgelessCliqueVertex_bijective {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : ∀ v w, ¬ G.Adj v w) :
    Function.Bijective (realizationVertex (cliqueComplex G)) := by
  constructor
  · intro v w h
    have he := congrArg (fun x => x.1.weights v) h
    by_contra hvw
    simp [realizationVertex,StdSimplex.weights_single,Ne.symm hvw] at he
  · intro x
    obtain ⟨v,hv⟩ := edgelessClique_eq_vertex G hG x
    exact ⟨v,hv.symm⟩

/-- A finite edgeless clique realization is its actual discrete vertex set,
including the empty vertex set. Its inverse is exactly vertex inclusion. -/
noncomputable def edgelessCliqueHomeomorph {V : Type*} [Finite V] [DecidableEq V]
    [TopologicalSpace V] [DiscreteTopology V]
    (G : SimpleGraph V) (hG : ∀ v w, ¬ G.Adj v w) :
    geometricRealization (cliqueComplex G) ≃ₜ V :=
  ((Equiv.ofBijective (realizationVertex (cliqueComplex G))
    (edgelessCliqueVertex_bijective G hG)).toHomeomorphOfContinuousClosed
      continuous_of_discreteTopology continuous_of_discreteTopology.isClosedMap).symm

@[simp] theorem edgelessCliqueHomeomorph_symm_apply {V : Type*} [Finite V] [DecidableEq V]
    [TopologicalSpace V] [DiscreteTopology V]
    (G : SimpleGraph V) (hG : ∀ v w, ¬ G.Adj v w) (v : V) :
    (edgelessCliqueHomeomorph G hG).symm v=realizationVertex (cliqueComplex G) v := rfl

@[simp] theorem edgelessCliqueHomeomorph_vertex {V : Type*} [Finite V] [DecidableEq V]
    [TopologicalSpace V] [DiscreteTopology V]
    (G : SimpleGraph V) (hG : ∀ v w, ¬ G.Adj v w) (v : V) :
    edgelessCliqueHomeomorph G hG (realizationVertex (cliqueComplex G) v)=v :=
  (edgelessCliqueHomeomorph G hG).apply_symm_apply v

/-- Canonical specialization to the bottom graph on a finite discrete type. -/
noncomputable def discreteCliqueHomeomorph (V : Type*) [Finite V] [DecidableEq V]
    [TopologicalSpace V] [DiscreteTopology V] :
    geometricRealization (cliqueComplex (⊥ : SimpleGraph V)) ≃ₜ V :=
  edgelessCliqueHomeomorph ⊥ (by intro v w; simp)

/-- False is the canonical positive point of S0; true is its antipode. -/
noncomputable def boolZeroSphere : Bool → EuclideanSphereModel 0
  | false => euclideanSphereBasepoint 0
  | true => euclideanSphereAntipode 0

theorem boolZeroSphere_bijective : Function.Bijective boolZeroSphere := by
  constructor
  · intro b c h
    cases b <;> cases c
    · rfl
    · have he := congrArg (fun z : EuclideanSphereModel 0 => z.1 0) h
      norm_num [boolZeroSphere,euclideanSphereBasepoint,euclideanSphereAntipode,EuclideanSpace.single] at he
    · have he := congrArg (fun z : EuclideanSphereModel 0 => z.1 0) h
      norm_num [boolZeroSphere,euclideanSphereBasepoint,euclideanSphereAntipode,EuclideanSpace.single] at he
    · rfl
  · intro y
    have hn : ‖y.1‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using y.2
    have hs := EuclideanSpace.real_norm_sq_eq y.1
    rw [hn] at hs
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hs
    change (1:ℝ)^2=(y.1 0)^2 at hs
    have hsq : (y.1 0)^2=1 := by linarith only [hs]
    rcases sq_eq_one_iff.mp hsq with h | h
    · refine ⟨false,?_⟩
      apply Subtype.ext
      ext i
      have hi : i=(0 : Fin 1) := Fin.eq_zero i
      subst i
      simpa [boolZeroSphere,euclideanSphereBasepoint,EuclideanSpace.single] using h.symm
    · refine ⟨true,?_⟩
      apply Subtype.ext
      ext i
      have hi : i=(0 : Fin 1) := Fin.eq_zero i
      subst i
      simpa [boolZeroSphere,euclideanSphereBasepoint,euclideanSphereAntipode,EuclideanSpace.single] using h.symm

/-- Actual homeomorphism between two discrete vertices and the Euclidean S0. -/
noncomputable def boolZeroSphereHomeomorph : Bool ≃ₜ EuclideanSphereModel 0 :=
  (Equiv.ofBijective boolZeroSphere boolZeroSphere_bijective).toHomeomorphOfContinuousClosed
    continuous_of_discreteTopology continuous_of_discreteTopology.isClosedMap

@[simp] theorem boolZeroSphereHomeomorph_false :
    boolZeroSphereHomeomorph false=euclideanSphereBasepoint 0 := rfl
@[simp] theorem boolZeroSphereHomeomorph_true :
    boolZeroSphereHomeomorph true=euclideanSphereAntipode 0 := rfl

/-- The actual two-vertex edgeless clique realization is an actual S0. -/
noncomputable def edgelessBoolCliqueSphereHomeomorph :
    geometricRealization (cliqueComplex (⊥ : SimpleGraph Bool)) ≃ₜ EuclideanSphereModel 0 :=
  (discreteCliqueHomeomorph Bool).trans boolZeroSphereHomeomorph

@[simp] theorem edgelessBoolCliqueSphereHomeomorph_false :
    edgelessBoolCliqueSphereHomeomorph (realizationVertex (cliqueComplex (⊥ : SimpleGraph Bool)) false)=
      euclideanSphereBasepoint 0 := by
  change boolZeroSphereHomeomorph (discreteCliqueHomeomorph Bool
    (realizationVertex (cliqueComplex (⊥ : SimpleGraph Bool)) false))=_
  rw [discreteCliqueHomeomorph,edgelessCliqueHomeomorph_vertex,boolZeroSphereHomeomorph_false]

/-- Suspending the actual edgeless pair yields the actual circle. -/
noncomputable def edgelessBoolCliqueSuspensionHomeomorph :
    ConeSuspension (geometricRealization (cliqueComplex (⊥ : SimpleGraph Bool))) ≃ₜ EuclideanSphereModel 1 :=
  (coneSuspensionHomeomorphCongr edgelessBoolCliqueSphereHomeomorph).trans
    (euclideanSphereSuspensionHomeomorph 0)

@[simp] theorem edgelessBoolCliqueSuspensionHomeomorph_south :
    edgelessBoolCliqueSuspensionHomeomorph
      (coneSuspensionSouth (geometricRealization (cliqueComplex (⊥ : SimpleGraph Bool))))=
      euclideanSphereBasepoint 1 := by
  change euclideanSphereSuspensionHomeomorph 0
    (coneSuspensionHomeomorphCongr edgelessBoolCliqueSphereHomeomorph
      (coneSuspensionSouth (geometricRealization (cliqueComplex (⊥ : SimpleGraph Bool)))))=_
  rw [coneSuspensionHomeomorphCongr_south,euclideanSphereSuspensionHomeomorph_south]

end DaisyRips
