/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SubdivisionChainMap
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.LinearMap.End

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace DaisyRips

/-- Genuine integral singular chains, with the usual library coproduct in each degree. -/
noncomputable abbrev integralSingularChains (X : TopCat.{0}) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)

abbrev integralSingularSimplex (X : TopCat.{0}) (n : ℕ) : Type :=
  (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))

/-- The actual singular generator, evaluated on the coefficient 1. -/
noncomputable def integralSingularGenerator (X : TopCat.{0}) (n : ℕ)
    (s : integralSingularSimplex X n) : (integralSingularChains X).X n :=
  (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s 1

/-- The genuine singular coproduct is isomorphic to the concrete finite-support module.
Both sides satisfy the same actual coproduct universal property. -/
noncomputable def integralSingularChainFinsuppIso (X : TopCat.{0}) (n : ℕ) :
    ModuleCat.of ℤ (integralSingularSimplex X n →₀ ℤ) ≅
      (integralSingularChains X).X n :=
  (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (integralSingularSimplex X n)).coconePointUniqueUpToIso
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n)

theorem integralSingularChainFinsuppIso_single (X : TopCat.{0}) (n : ℕ)
    (s : integralSingularSimplex X n) (a : ℤ) :
    (integralSingularChainFinsuppIso X n).hom (Finsupp.single s a) =
      (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s a := by
  have h := (ModuleCat.finsuppCoconeIsColimit ℤ ℤ
    (integralSingularSimplex X n)).comp_coconePointUniqueUpToIso_hom
      ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n)
      (Discrete.mk s)
  exact congrArg (fun f => f a) h

theorem integralSingularChainFinsuppIso_single_eq_smul (X : TopCat.{0}) (n : ℕ)
    (s : integralSingularSimplex X n) (a : ℤ) :
    (integralSingularChainFinsuppIso X n).hom (Finsupp.single s a) =
      a • integralSingularGenerator X n s := by
  rw [integralSingularChainFinsuppIso_single]
  change ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s).hom a =
    a • ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s).hom 1
  have ha : a • (1 : ℤ) = a := by simp
  have h := map_zsmul ((TopCat.toSSet.obj X).ιChainComplex
    (R := ModuleCat.of ℤ ℤ) s).hom a (1 : ℤ)
  rw [ha] at h
  exact h

/-- Every element of the actual singular chain object is a finite integral
linear combination of its actual singular generators. -/
theorem integralSingularChain_exists_finite_expansion (X : TopCat.{0}) (n : ℕ)
    (c : (integralSingularChains X).X n) :
    ∃ a : integralSingularSimplex X n →₀ ℤ,
      c = ∑ s ∈ a.support, a s • integralSingularGenerator X n s := by
  classical
  let e := integralSingularChainFinsuppIso X n
  let a := e.inv c
  refine ⟨a, ?_⟩
  have hs := congrArg (fun z => e.hom z) (Finsupp.sum_single a)
  rw [Finsupp.sum, map_sum] at hs
  have he : e.hom a = c := ModuleCat.hom_inv_apply e c
  rw [he] at hs
  exact hs.symm.trans (Finset.sum_congr rfl fun s _ =>
    integralSingularChainFinsuppIso_single_eq_smul X n s (a s))

/-- The actual degree map iterated as a linear endomorphism. -/
noncomputable def integralSubdivisionIterate (X : TopCat.{0}) (n k : ℕ) :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X n :=
  (signedSubdivisionDegree (ModuleCat.of ℤ ℤ) X n).hom ^ k

@[simp] theorem integralSubdivisionIterate_zero (X : TopCat.{0}) (n : ℕ)
    (c : (integralSingularChains X).X n) :
    integralSubdivisionIterate X n 0 c = c := rfl

theorem integralSubdivisionIterate_succ (X : TopCat.{0}) (n k : ℕ)
    (c : (integralSingularChains X).X n) :
    integralSubdivisionIterate X n (k+1) c =
      integralSubdivisionIterate X n k ((signedSubdivisionDegree (ModuleCat.of ℤ ℤ) X n) c) := by
  simp only [integralSubdivisionIterate, pow_succ, mul_apply_eq_comp]

end DaisyRips
