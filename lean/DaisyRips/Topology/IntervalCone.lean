/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.AttachmentPushout
import Mathlib.Data.Fintype.BigOperators

open Finset Set SimpleGraph Convexity ContinuousMap Topology

namespace DaisyRips

/-- The standard interval cone has a separate apex even if its base is empty. -/
inductive IntervalConeRel (A : Type*) : (unitInterval × A) ⊕ Unit → (unitInterval × A) ⊕ Unit → Prop
  | tip (a : A) : IntervalConeRel A (Sum.inl (1, a)) (Sum.inr ())

abbrev IntervalCone (A : Type*) := Quot (IntervalConeRel A)

def intervalConeApex (A : Type*) : IntervalCone A := Quot.mk _ (Sum.inr ())

noncomputable def intervalConeCylinder {A : Type*} [TopologicalSpace A] :
    C(unitInterval × A, IntervalCone A) :=
  ⟨fun p => Quot.mk _ (Sum.inl p), continuous_quot_mk.comp continuous_inl⟩

noncomputable def intervalConeBase {A : Type*} [TopologicalSpace A] : C(A, IntervalCone A) :=
  (intervalConeCylinder (A := A)).comp ⟨fun a => (0, a), continuous_const.prodMk continuous_id⟩

/-- A homotopy to a specified point descends to a continuous map from the cone. -/
noncomputable def intervalConeDesc {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (f : C(A, Y)) (p : Y) (h : Homotopy f (ContinuousMap.const A p)) : C(IntervalCone A, Y) where
  toFun := Quot.lift (Sum.elim h (fun _ => p)) (by
    intro x y hxy
    cases hxy with
    | tip a => exact h.map_one_left a)
  continuous_toFun := continuous_quot_lift _ (h.continuous.sumElim continuous_const)

/-- The canonical straight-line homotopy from the base of a graph cone to its apex. -/
noncomputable def graphConeBaseHomotopy {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) :
    Homotopy (attachOldRealizationInclusion G Set.univ)
      (ContinuousMap.const _ (realizationVertex (cliqueComplex (attachVertexGraph G Set.univ)) none)) :=
  realizationConeHomotopy _ none (attachOldRealizationInclusion G Set.univ) (fun x =>
    attachVertexGraph_univ_cone_face G _ (attachOldRealizationInclusion G Set.univ x).2)

noncomputable def graphIntervalConeComparison {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) :
    C(IntervalCone (geometricRealization (cliqueComplex G)),
      geometricRealization (cliqueComplex (attachVertexGraph G Set.univ))) :=
  intervalConeDesc _ _ (graphConeBaseHomotopy G)

/-- The apex coordinate records the interval parameter exactly. -/
theorem simplexCone_map_some_none {V : Type*} (t : unitInterval) (x : StdSimplex ℝ V) :
    (simplexCone t (StdSimplex.map Option.some x) none).weights none = (t : ℝ) := by
  have hn : (Finsupp.mapDomain Option.some x.weights) none = 0 :=
    Finsupp.mapDomain_of_notMem_range x.weights none (by simp)
  simp [simplexCone, StdSimplex.weights_convexCombPair, hn]

theorem simplexCone_map_some_some {V : Type*} (t : unitInterval) (x : StdSimplex ℝ V) (v : V) :
    (simplexCone t (StdSimplex.map Option.some x) none).weights (some v) =
      (1 - (t : ℝ)) * x.weights v := by
  have hv : (Finsupp.mapDomain Option.some x.weights) (some v) = x.weights v :=
    Finsupp.mapDomain_apply_of_injective (Option.some_injective V) x.weights v
  simp [simplexCone, StdSimplex.weights_convexCombPair, hv]

theorem graphIntervalConeComparison_cylinder_val
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V)
    (t : unitInterval) (x : geometricRealization (cliqueComplex G)) :
    (graphIntervalConeComparison G (intervalConeCylinder (t, x))).1 =
      simplexCone t (StdSimplex.map Option.some x.1) none := rfl

theorem graphIntervalConeComparison_apex
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) :
    graphIntervalConeComparison G (intervalConeApex _) =
      realizationVertex (cliqueComplex (attachVertexGraph G Set.univ)) none := rfl

/-- The old coordinates of a simplex on Option V have total mass 1 minus the apex mass. -/
theorem simplexOption_sum_some {V : Type*} [Fintype V] (x : StdSimplex ℝ (Option V)) :
    ∑ v, x.weights (some v) = 1 - x.weights none := by
  have ht := x.total_of_fintype
  rw [Fintype.sum_option] at ht
  linarith

/-- Away from the apex, normalize the old coordinates into a probability distribution. -/
noncomputable def simplexOptionNormalize {V : Type*} [Finite V]
    (x : StdSimplex ℝ (Option V)) (h : x.weights none ≠ 1) : StdSimplex ℝ V := by
  classical
  letI := Fintype.ofFinite V
  let w : V →₀ ℝ := Finsupp.equivFunOnFinite.symm
    (fun v => x.weights (some v) / (1 - x.weights none))
  refine ⟨w, ?_, ?_⟩
  · intro v
    exact div_nonneg (x.nonneg (some v)) (sub_nonneg.mpr (x.weights_apply_le_one none))
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ v, x.weights (some v) / (1 - x.weights none)) = 1
    rw [← Finset.sum_div, simplexOption_sum_some, div_self]
    exact sub_ne_zero.mpr h.symm

@[simp] theorem simplexOptionNormalize_weights {V : Type*} [Finite V]
    (x : StdSimplex ℝ (Option V)) (h : x.weights none ≠ 1) (v : V) :
    (simplexOptionNormalize x h).weights v = x.weights (some v) / (1 - x.weights none) := rfl

/-- The normalized coordinates give a point of the original graph realization. -/
noncomputable def graphConeNormalize {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V)
    (x : geometricRealization (cliqueComplex (attachVertexGraph G Set.univ)))
    (h : x.1.weights none ≠ 1) : geometricRealization (cliqueComplex G) := by
  refine ⟨simplexOptionNormalize x.1 h, (simplexOptionNormalize x.1 h).support_weights_nonempty, ?_⟩
  intro v hv w hw hvw
  have hv' : some v ∈ x.1.weights.support := by
    apply Finsupp.mem_support_iff.mpr
    intro he
    exact (Finsupp.mem_support_iff.mp hv) (by simp [he])
  have hw' : some w ∈ x.1.weights.support := by
    apply Finsupp.mem_support_iff.mpr
    intro he
    exact (Finsupp.mem_support_iff.mp hw) (by simp [he])
  exact x.2.2 hv' hw' ((Option.some_injective V).ne hvw)

/-- Weight one at the apex forces every other coordinate to vanish. -/
theorem simplexOption_eq_apex_of_weight_one {V : Type*} [Finite V]
    (x : StdSimplex ℝ (Option V)) (h : x.weights none = 1) :
    x = StdSimplex.single none := by
  classical
  let := Fintype.ofFinite V
  have hsum : ∑ v, x.weights (some v) = 0 := by rw [simplexOption_sum_some, h]; ring
  have hz : ∀ v, x.weights (some v) = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => x.nonneg (some v))).1 hsum
    intro v
    exact hh v (Finset.mem_univ v)
  apply StdSimplex.ext
  ext v
  cases v <;> simp [StdSimplex.weights_single, h, hz]

/-- Exact barycentric reconstruction away from the apex. -/
theorem simplexOption_reconstruct {V : Type*} [Finite V]
    (x : StdSimplex ℝ (Option V)) (h : x.weights none ≠ 1) :
    simplexCone ⟨x.weights none, x.nonneg none, x.weights_apply_le_one none⟩
      (StdSimplex.map Option.some (simplexOptionNormalize x h)) none = x := by
  apply StdSimplex.ext
  ext v
  cases v with
  | none => exact simplexCone_map_some_none _ _
  | some v =>
    rw [simplexCone_map_some_some, simplexOptionNormalize_weights]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr h.symm)

/-- The comparison has exactly the tip identifications of the standard cone. -/
theorem graphIntervalConeComparison_bijective
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) :
    Function.Bijective (graphIntervalConeComparison G) := by
  constructor
  · intro p q
    refine Quot.inductionOn p ?_
    intro p
    refine Quot.inductionOn q ?_
    intro q he
    cases p with
    | inl p =>
      rcases p with ⟨t, a⟩
      cases q with
      | inl q =>
        rcases q with ⟨s, b⟩
        have ht : t = s := by
          apply Subtype.ext
          have hh := congrArg (fun x => x.1.weights none) he
          change (simplexCone t (StdSimplex.map Option.some a.1) none).weights none =
            (simplexCone s (StdSimplex.map Option.some b.1) none).weights none at hh
          simpa only [simplexCone_map_some_none] using hh
        subst s
        by_cases ht : t = 1
        · subst t
          exact (Quot.sound (IntervalConeRel.tip a)).trans (Quot.sound (IntervalConeRel.tip b)).symm
        · have hm : 1 - (t : ℝ) ≠ 0 := by
            intro hm
            apply ht
            exact Subtype.ext (by change (t : ℝ) = 1; linarith)
          have hab : a = b := by
            apply Subtype.ext
            apply StdSimplex.ext
            ext v
            have hh := congrArg (fun x => x.1.weights (some v)) he
            change (simplexCone t (StdSimplex.map Option.some a.1) none).weights (some v) =
              (simplexCone t (StdSimplex.map Option.some b.1) none).weights (some v) at hh
            simp only [simplexCone_map_some_some] at hh
            exact mul_left_cancel₀ hm hh
          exact congrArg (fun a => Quot.mk _ (Sum.inl (t, a))) hab
      | inr u =>
        cases u
        have ht : t = 1 := by
          apply Subtype.ext
          have hh := congrArg (fun x => x.1.weights none) he
          change (simplexCone t (StdSimplex.map Option.some a.1) none).weights none =
            (StdSimplex.single none).weights none at hh
          simpa [simplexCone_map_some_none, StdSimplex.weights_single] using hh
        subst t
        exact Quot.sound (IntervalConeRel.tip a)
    | inr u =>
      cases u
      cases q with
      | inl q =>
        rcases q with ⟨t, a⟩
        have ht : t = 1 := by
          apply Subtype.ext
          have hh := congrArg (fun x => x.1.weights none) he.symm
          change (simplexCone t (StdSimplex.map Option.some a.1) none).weights none =
            (StdSimplex.single none).weights none at hh
          simpa [simplexCone_map_some_none, StdSimplex.weights_single] using hh
        subst t
        exact (Quot.sound (IntervalConeRel.tip a)).symm
      | inr u => cases u; rfl
  · intro x
    by_cases hx : x.1.weights none = 1
    · refine ⟨intervalConeApex _, ?_⟩
      apply Subtype.ext
      exact (simplexOption_eq_apex_of_weight_one x.1 hx).symm
    · let t : unitInterval := ⟨x.1.weights none, x.1.nonneg none, x.1.weights_apply_le_one none⟩
      refine ⟨intervalConeCylinder (t, graphConeNormalize G x hx), ?_⟩
      apply Subtype.ext
      rw [graphIntervalConeComparison_cylinder_val]
      exact simplexOption_reconstruct x.1 hx

/-- Actual identification of the standard interval cone with the realized
simplicial graph cone, valid for every finite graph including an empty base. -/
noncomputable def graphIntervalConeHomeomorph
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) :
    IntervalCone (geometricRealization (cliqueComplex G)) ≃ₜ
      geometricRealization (cliqueComplex (attachVertexGraph G Set.univ)) :=
  (Equiv.ofBijective (graphIntervalConeComparison G) (graphIntervalConeComparison_bijective G)).toHomeomorphOfContinuousClosed (graphIntervalConeComparison G).continuous
      (graphIntervalConeComparison G).continuous.isClosedMap

/-- The homeomorphism preserves the specified base attaching map. -/
theorem graphIntervalConeHomeomorph_base
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V)
    (a : geometricRealization (cliqueComplex G)) :
    graphIntervalConeHomeomorph G (intervalConeBase a) = attachOldRealizationInclusion G Set.univ a := by
  apply Subtype.ext
  exact simplexCone_zero _ _

/-- The homeomorphism preserves the canonical apex. -/
theorem graphIntervalConeHomeomorph_apex
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) :
    graphIntervalConeHomeomorph G (intervalConeApex _) =
      realizationVertex (cliqueComplex (attachVertexGraph G Set.univ)) none := rfl

/-- The neighborhood cone used in the realized attachment is the standard cone. -/
noncomputable def attachmentIntervalConeHomeomorph
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V) :
    IntervalCone (geometricRealization (cliqueComplex (G.induce N))) ≃ₜ attachmentCone G N :=
  graphIntervalConeHomeomorph (G.induce N)

theorem attachmentIntervalConeHomeomorph_base
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (a : geometricRealization (cliqueComplex (G.induce N))) :
    attachmentIntervalConeHomeomorph G N (intervalConeBase a) =
      attachOldRealizationInclusion (G.induce N) Set.univ a :=
  graphIntervalConeHomeomorph_base (G.induce N) a

/-- The standard mapping cone: attach the apex-containing interval cone along its base. -/
abbrev StandardMappingCone {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (i : C(A, X)) := AttachmentPushout i (intervalConeBase (A := A))

/-- The continuous map from the standard neighborhood cone into the actual attachment. -/
noncomputable def graphStandardConeInclusion
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V) :
    C(IntervalCone (geometricRealization (cliqueComplex (G.induce N))),
      geometricRealization (cliqueComplex (attachVertexGraph G N))) :=
  (attachmentConeInclusion G N).comp
    ⟨attachmentIntervalConeHomeomorph G N, (attachmentIntervalConeHomeomorph G N).continuous⟩

theorem graphStandardCone_square
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V) :
    (attachOldRealizationInclusion G N).comp (inducedCliqueRealizationInclusion G N) =
      (graphStandardConeInclusion G N).comp intervalConeBase := by
  ext a : 1
  change attachOldRealizationInclusion G N (inducedCliqueRealizationInclusion G N a) =
    attachmentConeInclusion G N (attachmentIntervalConeHomeomorph G N (intervalConeBase a))
  rw [attachmentIntervalConeHomeomorph_base]
  exact (congrArg (fun f => f a) (attachmentCone_square G N)).symm

/-- The graph attachment is the standard mapping cone of its actual
neighborhood inclusion, without any model-family or nullhomotopy premise. -/
noncomputable def graphStandardMappingConeHomeomorph
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V) :
    StandardMappingCone (inducedCliqueRealizationInclusion G N) ≃ₜ
      geometricRealization (cliqueComplex (attachVertexGraph G N)) := by
  let e := attachmentIntervalConeHomeomorph G N
  apply attachmentPushoutHomeomorph (inducedCliqueRealizationInclusion G N)
    intervalConeBase (attachOldRealizationInclusion G N) (graphStandardConeInclusion G N)
    (graphStandardCone_square G N)
    (isEmbedding_attachOldRealizationInclusion G N).injective
    ((isEmbedding_attachmentConeInclusion G N).injective.comp e.injective)
  · intro x
    rcases attachment_realization_cover G N x with hx | ⟨c, hc⟩
    · exact Or.inl hx
    · obtain ⟨q, hq⟩ := e.surjective c
      exact Or.inr ⟨q, (congrArg (attachmentConeInclusion G N) hq).trans hc⟩
  · intro x q h
    obtain ⟨a, ha, hb⟩ := attachment_realization_overlap G N x (e q) h
    refine ⟨a, ha, e.injective ?_⟩
    exact (attachmentIntervalConeHomeomorph_base G N a).trans hb

theorem graphStandardMappingConeHomeomorph_old
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (cliqueComplex G)) :
    graphStandardMappingConeHomeomorph G N
      (attachmentPushoutInl (inducedCliqueRealizationInclusion G N) intervalConeBase x) =
      attachOldRealizationInclusion G N x := rfl

theorem graphStandardMappingConeHomeomorph_cone
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (q : IntervalCone (geometricRealization (cliqueComplex (G.induce N)))) :
    graphStandardMappingConeHomeomorph G N
      (attachmentPushoutInr (inducedCliqueRealizationInclusion G N) intervalConeBase q) =
      graphStandardConeInclusion G N q := rfl

/-- The cone on an empty base is a single apex, not an empty space. -/
noncomputable def intervalConeEmptyHomeomorph (A : Type*) [TopologicalSpace A] [IsEmpty A] :
    IntervalCone A ≃ₜ Unit where
  toFun _ := ()
  invFun _ := intervalConeApex A
  left_inv q := by
    refine Quot.inductionOn q ?_
    intro p
    cases p with
    | inl p => exact isEmptyElim p.2
    | inr u => cases u; rfl
  right_inv u := by cases u; rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- The standard cone carries its canonical homotopy from its base to its apex. -/
noncomputable def intervalConeBaseHomotopy {A : Type*} [TopologicalSpace A] :
    Homotopy (intervalConeBase (A := A)) (ContinuousMap.const A (intervalConeApex A)) where
  toFun := intervalConeCylinder
  continuous_toFun := intervalConeCylinder.continuous
  map_zero_left _ := rfl
  map_one_left a := Quot.sound (IntervalConeRel.tip a)

end DaisyRips
