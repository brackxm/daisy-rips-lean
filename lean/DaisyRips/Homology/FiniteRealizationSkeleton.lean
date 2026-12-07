/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SimplexBoundarySingularComparison
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open SSet.relativeCellComplexOfMono
open scoped Simplicial

namespace DaisyRips

noncomputable section

private abbrev ZCoeff := ModuleCat.of ℤ ℤ

private theorem realizationComparison_quasiIso_of_iso {X Y : SSet.{0}} (e : X ≅ Y)
    (hX : QuasiIso (realizationSingularComparison ZCoeff X)) :
    QuasiIso (realizationSingularComparison ZCoeff Y) := by
  have h := realizationSingularComparison_naturality ZCoeff e.hom
  rw [← quasiIso_iff_comp_left (SSet.chainComplexMap e.hom ZCoeff), h]
  exact quasiIso_comp _ _ (hφ := hX)

private def simplicialBottomIso (X Y : SSet.{0}) :
    ((⊥ : X.Subcomplex) : SSet) ≅ ((⊥ : Y.Subcomplex) : SSet) := by
  let f (A B : SSet.{0}) : ((⊥ : A.Subcomplex) : SSet) ⟶ ((⊥ : B.Subcomplex) : SSet) :=
    { app := fun d => TypeCat.ofHom (fun s => False.elim s.prop)
      naturality := by rintro _ _ _; ext s; exact False.elim s.prop }
  exact ⟨f X Y, f Y X,
    by ext d s; exact False.elim s.prop,
    by ext d s; exact False.elim s.prop⟩

private theorem realizationBottomComparison_quasiIso (X : SSet.{0}) :
    QuasiIso (realizationSingularComparison ZCoeff ((⊥ : X.Subcomplex) : SSet)) := by
  have h := realizationSimplexBoundaryComparison_quasiIso 0
  rw [SSet.boundary_zero] at h
  exact realizationComparison_quasiIso_of_iso
    (simplicialBottomIso (Δ[0] : SSet.{0}) X) h

/-- A dimension bound is a stage at which the simplicial skeleton exhausts its target. -/
theorem simplicialSkeleton_eq_top_of_hasDimensionLT (X : SSet.{0}) (d : ℕ) [X.HasDimensionLT d] :
    X.skeleton d = ⊤ := by
  apply le_antisymm le_top
  rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]
  intro n x _
  have hn : n < d := by
    by_contra! h
    have hx : x.val ∈ X.nonDegenerate n := x.prop
    simp only [X.nonDegenerate_eq_empty_of_hasDimensionLT d n h, Set.mem_empty_iff_false] at hx
  exact X.mem_skeleton x.val hn

/-- The nondegenerate cells at a fixed relative stage form a finite type if
its target simplicial set is finite. -/
theorem finiteRelativeSimplicialCells {X Y : SSet.{0}} [Y.Finite] (i : X ⟶ Y) (d : ℕ) :
    Finite (Cell i d) :=
  Finite.of_injective (fun c : Cell i d => c.simplex) (fun _ _ h => Cell.ext h)

/-- The categorical induction for the canonical realization comparison on
finite simplicial sets. The sole comparison step is attachment of finitely
many copies of a standard simplex along their boundaries. -/
theorem realizationFiniteComparison_quasiIso_of_cellAttachment (X : SSet.{0}) [X.Finite]
    (attach : ∀ (I : Type) [Finite I] (d : ℕ) {A K : SSet.{0}}
      {f : (∐ fun _ : I => (∂Δ[d] : SSet.{0})) ⟶ A}
      {j : A ⟶ K} {k : (∐ fun _ : I => (Δ[d] : SSet.{0})) ⟶ K},
      IsPushout f (Limits.Sigma.map (fun _ : I => ∂Δ[d].ι)) j k →
        QuasiIso (realizationSingularComparison ZCoeff A) →
        QuasiIso (realizationSingularComparison ZCoeff K)) :
    QuasiIso (realizationSingularComparison ZCoeff X) := by
  let i : ((⊥ : X.Subcomplex) : SSet) ⟶ X := (⊥ : X.Subcomplex).ι
  have hi : SSet.Subcomplex.range i = ⊥ := by
    ext n x
    change (∃ s : ((⊥ : X.Subcomplex) : SSet).obj n, s.val = x) ↔ False
    exact ⟨fun ⟨s, _⟩ => s.prop, False.elim⟩
  have hs (d : ℕ) : SSet.skeletonOfMono i d = X.skeleton d := by
    change SSet.Subcomplex.range i ⊔ X.skeleton d = _
    rw [hi, bot_sup_eq]
  have hstep (d : ℕ) : QuasiIso (realizationSingularComparison ZCoeff
      (SSet.skeletonOfMono i d : SSet)) := by
    induction d with
    | zero =>
      rw [SSet.skeletonOfMono_zero, hi]
      exact realizationBottomComparison_quasiIso X
    | succ d ih =>
      let := finiteRelativeSimplicialCells i d
      exact attach (Cell i d) d (isPushout i d) ih
  obtain ⟨d, hd⟩ := X.hasDimensionLT_of_finite
  let : X.HasDimensionLT d := hd
  have ht := hstep d
  rw [hs d, simplicialSkeleton_eq_top_of_hasDimensionLT X d] at ht
  exact realizationComparison_quasiIso_of_iso (SSet.Subcomplex.topIso X) ht

end
end DaisyRips
