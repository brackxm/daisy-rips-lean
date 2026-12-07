/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SkeletonCone
import DaisyRips.Topology.ComplexCompact

open ContinuousMap Convexity Set

namespace DaisyRips

/-- The actual base inclusion of an arbitrary simplicial cone. -/
noncomputable def complexConeBaseInclusion {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) :
    C(geometricRealization K,geometricRealization (abstractConeComplex K)) :=
  realizationMap Option.some (fun S hS => (abstractConeComplex_some_face_iff K S).mpr hS)

noncomputable def complexConeBaseHomotopy {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) :
    Homotopy (complexConeBaseInclusion K)
      (ContinuousMap.const _ (realizationVertex (abstractConeComplex K) none)) :=
  realizationConeHomotopy _ none (complexConeBaseInclusion K) (fun x =>
    abstractConeComplex_insert_apex K (complexConeBaseInclusion K x).2)

/-- Standard interval cone comparison for any finite complex, retaining the
independent apex even for an empty base realization. -/
noncomputable def complexIntervalConeComparison {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) :
    C(IntervalCone (geometricRealization K),geometricRealization (abstractConeComplex K)) :=
  intervalConeDesc _ _ (complexConeBaseHomotopy K)

theorem complexIntervalConeComparison_cylinder_val {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (t : unitInterval) (x : geometricRealization K) :
    (complexIntervalConeComparison K (intervalConeCylinder (t,x))).1=
      simplexCone t (StdSimplex.map Option.some x.1) none := rfl

noncomputable def complexConeNormalize {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (x : geometricRealization (abstractConeComplex K))
    (h : x.1.weights none≠1) : geometricRealization K := by
  classical
  have hs : (simplexOptionNormalize x.1 h).weights.support=coneDrop x.1.weights.support := by
    ext v
    simp only [Finsupp.mem_support_iff,mem_coneDrop,simplexOptionNormalize_weights]
    rw [div_ne_zero_iff]
    exact and_iff_left (sub_ne_zero.mpr h.symm)
  refine ⟨simplexOptionNormalize x.1 h,?_⟩
  rcases x.2.2 with he|hf
  · have hn := (simplexOptionNormalize x.1 h).support_weights_nonempty
    rw [hs,he] at hn
    exact False.elim (Finset.not_nonempty_empty hn)
  · rw [hs]
    exact hf

theorem complexIntervalConeComparison_bijective
    {V : Type*} [DecidableEq V] [Finite V] (K : AbstractSimplicialComplex V) :
    Function.Bijective (complexIntervalConeComparison K) := by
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
      refine ⟨intervalConeCylinder (t, complexConeNormalize K x hx), ?_⟩
      apply Subtype.ext
      rw [complexIntervalConeComparison_cylinder_val]
      exact simplexOption_reconstruct x.1 hx

/-- The standard cone and the actual simplicial cone are homeomorphic for
every finite abstract complex, with no flag assumption. -/
noncomputable def complexIntervalConeHomeomorph {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) :
    IntervalCone (geometricRealization K) ≃ₜ geometricRealization (abstractConeComplex K) :=
  (Equiv.ofBijective (complexIntervalConeComparison K) (complexIntervalConeComparison_bijective K)).toHomeomorphOfContinuousClosed
    (complexIntervalConeComparison K).continuous (complexIntervalConeComparison K).continuous.isClosedMap

theorem complexIntervalConeHomeomorph_base {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (x : geometricRealization K) :
    complexIntervalConeHomeomorph K (intervalConeBase x)=complexConeBaseInclusion K x := by
  apply Subtype.ext
  exact simplexCone_zero _ _

theorem complexIntervalConeHomeomorph_apex {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) :
    complexIntervalConeHomeomorph K (intervalConeApex _)=realizationVertex (abstractConeComplex K) none := rfl

theorem complexConeBaseInclusion_range {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (x : geometricRealization (abstractConeComplex K)) :
    x∈Set.range (complexConeBaseInclusion K) ↔ x.1.weights none=0 := by
  rw [show x∈Set.range (complexConeBaseInclusion K) ↔
    (x.1.weights.support : Set (Option V))⊆Set.range Option.some from
    realizationMap_range_iff Option.some (Option.some_injective V)
      (abstractConeComplex_some_face_iff K) x]
  constructor
  · intro h
    by_contra hn
    obtain ⟨v,hv⟩ := h (Finsupp.mem_support_iff.mpr hn)
    cases hv
  · intro h v hv
    cases v with
    | none => exact False.elim ((Finsupp.mem_support_iff.mp hv) h)
    | some v => exact ⟨v,rfl⟩

end DaisyRips
