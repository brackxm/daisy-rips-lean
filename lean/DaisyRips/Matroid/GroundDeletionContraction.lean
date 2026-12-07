/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GroundRipsModels
import DaisyRips.Matroid.SphereDeletionContraction

open Finset Polynomial Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Deletion commutes with moving to the actual ground, up to the canonical
ground isomorphism. The deleted set may be arbitrary. -/
def matroidGroundRestrictionDeleteIso {α : Type*} (M : Matroid α) (X : Set M.E) :
    MatroidGroundIso (M.restrictSubtype M.E ＼ X) (M ＼ (Subtype.val '' X)) := by
  let R := M.restrictSubtype M.E ＼ X
  let N := M ＼ (Subtype.val '' X)
  let e : R.E ≃ N.E :=
    { toFun := fun x =>
        ⟨x.val.val, x.val.prop, by
          rintro ⟨y, hy, he⟩
          exact x.prop.2 ((Subtype.ext he) ▸ hy)⟩
      invFun := fun x =>
        ⟨⟨x.val, x.prop.1⟩, by simp [Matroid.restrictSubtype_ground], fun hx =>
          x.prop.2 ⟨⟨x.val, x.prop.1⟩, hx, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply MatroidGroundIso.ofIndepEquiv R N e
  intro I
  rw [Matroid.restrictSubtype_indep_iff (M := R), Matroid.restrictSubtype_indep_iff (M := N)]
  have hR : Disjoint ((Subtype.val : R.E → M.E) '' I) X := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, _, rfl⟩
    exact x.prop.2
  have hN : Disjoint ((Subtype.val : N.E → α) '' (e '' I)) (Subtype.val '' X) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, _, rfl⟩
    exact x.prop.2
  change (M.restrictSubtype M.E ＼ X).Indep (Subtype.val '' I) ↔
    (M ＼ (Subtype.val '' X)).Indep (Subtype.val '' (e '' I))
  rw [Matroid.delete_indep_iff, Matroid.delete_indep_iff, and_iff_left hR, and_iff_left hN,
    Matroid.restrictSubtype_indep_iff, Set.image_image, Set.image_image]
  rfl

/-- Contraction commutes with ground restriction by duality. -/
def matroidGroundRestrictionContractIso {α : Type*} (M : Matroid α) (X : Set M.E) :
    MatroidGroundIso (M.restrictSubtype M.E ／ X) (M ／ (Subtype.val '' X)) := by
  rw [← Matroid.dual_delete_dual (M.restrictSubtype M.E) X,
    ← Matroid.dual_delete_dual M (Subtype.val '' X), Matroid.restrictSubtype_dual]
  exact (matroidGroundRestrictionDeleteIso M✶ X).dual

theorem matroidGroundRestriction_nonloop_iff {α : Type*} (M : Matroid α) (e : M.E) :
    (M.restrictSubtype M.E).IsNonloop e ↔ M.IsNonloop e.val := by
  rw [← Matroid.indep_singleton, ← Matroid.indep_singleton, Matroid.restrictSubtype_indep_iff,
    Set.image_singleton]

theorem matroidGroundRestriction_loop_iff {α : Type*} (M : Matroid α) (e : M.E) :
    (M.restrictSubtype M.E).IsLoop e ↔ M.IsLoop e.val := by
  apply not_iff_not.mp
  rw [Matroid.not_isLoop_iff (by simp), Matroid.not_isLoop_iff e.prop,
    matroidGroundRestriction_nonloop_iff]

theorem matroidGroundRestriction_coloop_iff {α : Type*} (M : Matroid α) (e : M.E) :
    (M.restrictSubtype M.E).IsColoop e ↔ M.IsColoop e.val := by
  rw [← Matroid.dual_isLoop_iff_isColoop, ← Matroid.dual_isLoop_iff_isColoop,
    Matroid.restrictSubtype_dual]
  exact matroidGroundRestriction_loop_iff M✶ e

/-- The nonnegative independent-set correction, enumerated on the finite ground. -/
def finiteMatroidDeletionContractionFaceIncrement {α : Type*}
    (M : Matroid α) [M.Finite] (e : M.E) : ℕ := by
  let : Fintype M.E := M.ground_finite.fintype
  exact matroidDeletionContractionFaceIncrement (M.restrictSubtype M.E ／ {e})

/-- The nonnegative pointed-circuit correction, enumerated on the finite ground. -/
def finiteMatroidDeletionContractionCircuitIncrement {α : Type*}
    (M : Matroid α) [M.Finite] (e : M.E) : ℕ := by
  let : Fintype M.E := M.ground_finite.fintype
  exact matroidDeletionContractionCircuitIncrement (M.restrictSubtype M.E) e

private abbrev finiteGroundOrder {α : Type*} (M : Matroid α) [Fintype M.E] : LinearOrder M.E :=
  LinearOrder.lift' (Fintype.equivFin M.E) (Fintype.equivFin M.E).injective

private theorem finiteMatroidGroundDeletionCount {α : Type} (M : Matroid α) [M.Finite] (e : M.E) :
    finiteMatroidSphereCount (M.restrictSubtype M.E ＼ {e}) = finiteMatroidSphereCount (M ＼ {e.val}) := by
  have h := (matroidGroundRestrictionDeleteIso M {e}).finiteMatroidSphereCount_eq
  simpa only [Set.image_singleton] using h

private theorem finiteMatroidGroundContractionCount {α : Type} (M : Matroid α) [M.Finite] (e : M.E) :
    finiteMatroidSphereCount (M.restrictSubtype M.E ／ {e}) = finiteMatroidSphereCount (M ／ {e.val}) := by
  have h := (matroidGroundRestrictionContractIso M {e}).finiteMatroidSphereCount_eq
  simpa only [Set.image_singleton] using h

/-- Deletion–contraction is an additive identity for every nonloop of a matroid
with finite ground, including when its ambient type is infinite. -/
theorem finiteMatroidSphereCount_delete_contraction {α : Type} (M : Matroid α) [M.Finite]
    (e : M.E) (he : M.IsNonloop e.val) :
    finiteMatroidSphereCount M =
      finiteMatroidSphereCount (M ＼ {e.val}) + finiteMatroidSphereCount (M ／ {e.val}) +
        finiteMatroidDeletionContractionFaceIncrement M e +
          finiteMatroidDeletionContractionCircuitIncrement M e := by
  let : Fintype M.E := M.ground_finite.fintype
  let : LinearOrder M.E := finiteGroundOrder M
  have h := matroidSphereCount_delete_contraction (M.restrictSubtype M.E)
    ((matroidGroundRestriction_nonloop_iff M e).mpr he)
  rw [← finiteMatroidSphereCount_eq_explicit, ← finiteMatroidSphereCount_eq_explicit,
    ← finiteMatroidSphereCount_eq_explicit, ← (matroidGroundRestrictionIso M).finiteMatroidSphereCount_eq,
    finiteMatroidGroundDeletionCount M e, finiteMatroidGroundContractionCount M e] at h
  exact h

theorem finiteMatroidSphereCount_delete_loop {α : Type} (M : Matroid α) [M.Finite]
    (e : M.E) (he : M.IsLoop e.val) :
    finiteMatroidSphereCount M = finiteMatroidSphereCount (M ＼ {e.val}) := by
  let : Fintype M.E := M.ground_finite.fintype
  let : LinearOrder M.E := finiteGroundOrder M
  have h := matroidSphereCount_delete_loop (M.restrictSubtype M.E)
    ((matroidGroundRestriction_loop_iff M e).mpr he)
  rw [← finiteMatroidSphereCount_eq_explicit, ← finiteMatroidSphereCount_eq_explicit,
    ← (matroidGroundRestrictionIso M).finiteMatroidSphereCount_eq, finiteMatroidGroundDeletionCount M e] at h
  exact h

theorem finiteMatroidSphereCount_delete_coloop {α : Type} (M : Matroid α) [M.Finite]
    (e : M.E) (he : M.IsColoop e.val) :
    finiteMatroidSphereCount M = 2 * finiteMatroidSphereCount (M ／ {e.val}) +
      finiteMatroidDeletionContractionFaceIncrement M e := by
  let : Fintype M.E := M.ground_finite.fintype
  let : LinearOrder M.E := finiteGroundOrder M
  have h := matroidSphereCount_delete_coloop (M.restrictSubtype M.E)
    ((matroidGroundRestriction_coloop_iff M e).mpr he)
  rw [← finiteMatroidSphereCount_eq_explicit, ← finiteMatroidSphereCount_eq_explicit,
    ← (matroidGroundRestrictionIso M).finiteMatroidSphereCount_eq,
    finiteMatroidGroundContractionCount M e] at h
  exact h

theorem finiteMatroidSphereCount_delete_contraction_le {α : Type} (M : Matroid α) [M.Finite]
    (e : M.E) (he : M.IsNonloop e.val) :
    finiteMatroidSphereCount (M ＼ {e.val}) + finiteMatroidSphereCount (M ／ {e.val}) ≤
      finiteMatroidSphereCount M := by
  rw [finiteMatroidSphereCount_delete_contraction M e he]
  omega

theorem finiteMatroidSphereCount_delete_contraction_eq_iff {α : Type} (M : Matroid α) [M.Finite]
    (e : M.E) (he : M.IsNonloop e.val) :
    finiteMatroidSphereCount M =
      finiteMatroidSphereCount (M ＼ {e.val}) + finiteMatroidSphereCount (M ／ {e.val}) ↔
      M.eRank.toNat ≤ 2 := by
  let : Fintype M.E := M.ground_finite.fintype
  let : LinearOrder M.E := finiteGroundOrder M
  have h := matroidSphereCount_delete_contraction_eq_iff (M.restrictSubtype M.E)
    ((matroidGroundRestriction_nonloop_iff M e).mpr he)
  rw [← finiteMatroidSphereCount_eq_explicit, ← finiteMatroidSphereCount_eq_explicit,
    ← finiteMatroidSphereCount_eq_explicit, ← (matroidGroundRestrictionIso M).finiteMatroidSphereCount_eq,
    finiteMatroidGroundDeletionCount M e, finiteMatroidGroundContractionCount M e,
    matroidGroundRestriction_eRank] at h
  exact h

set_option maxHeartbeats 600000 in
/-- The finite-ground recurrence also has the derivative and pointed Tutte form
on the common ground presentation. -/
theorem finiteMatroidSphereCount_delete_contraction_derivatives_tutte
    {α : Type} (M : Matroid α) [M.Finite] (e : M.E) (he : M.IsNonloop e.val) :
    letI : Fintype M.E := M.ground_finite.fintype
    let R := M.restrictSubtype M.E
    let I := faceEnumerator (matroidIndependenceFamily (R ／ {e}))
    (finiteMatroidSphereCount M : ℚ) =
      (finiteMatroidSphereCount (M ＼ {e.val}) : ℚ) +
      (finiteMatroidSphereCount (M ／ {e.val}) : ℚ) +
      (I.derivative.derivative.eval 1 - I.derivative.eval 1 + I.eval 1 - 1) +
        ∑ C ∈ (matroidCircuitFinsets R).filter (e ∈ ·), ((C.card - 2).choose 2 : ℚ) *
          (MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
            (matroidTuttePolynomial (R ／ R.closure (C : Set M.E))) : ℚ) := by
  dsimp only
  let : Fintype M.E := M.ground_finite.fintype
  let : LinearOrder M.E := finiteGroundOrder M
  have h := matroidSphereCount_delete_contraction_derivatives_tutte (M.restrictSubtype M.E)
    ((matroidGroundRestriction_nonloop_iff M e).mpr he)
  dsimp only at h
  rw [← finiteMatroidSphereCount_eq_explicit, ← finiteMatroidSphereCount_eq_explicit,
    ← finiteMatroidSphereCount_eq_explicit, ← (matroidGroundRestrictionIso M).finiteMatroidSphereCount_eq,
    finiteMatroidGroundDeletionCount M e, finiteMatroidGroundContractionCount M e] at h
  refine h.trans ?_
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [Finset.mem_filter]

/-- The nonloop recurrence computes the actual third integral Betti rank on
every finite matroid ground. -/
theorem finiteMatroidScaleTwoRipsIntegralH3_finrank_delete_contraction
    {α : Type} [DecidableEq α] (M : Matroid α) [M.Finite] (e : M.E) (he : M.IsNonloop e.val) :
    let b (N : Matroid α) := Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily N))))
    b M = b (M ＼ {e.val}) + b (M ／ {e.val}) +
      finiteMatroidDeletionContractionFaceIncrement M e +
        finiteMatroidDeletionContractionCircuitIncrement M e := by
  dsimp only
  simp only [finiteMatroidScaleTwoRipsIntegralH3_finrank]
  exact finiteMatroidSphereCount_delete_contraction M e he

end
end DaisyRips
