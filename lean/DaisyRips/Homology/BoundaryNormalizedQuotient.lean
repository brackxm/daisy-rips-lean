/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.BoundaryNormalizedChains
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexKernels
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Tactic

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe w v u

namespace DaisyRips

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

/-- The actual cokernel of the actual normalized boundary-inclusion chain
map. No ordinary-relative or singular comparison is built into this definition. -/
noncomputable def boundaryNormalizedQuotient (R : C) (n : ℕ) : ChainComplex C ℕ :=
  cokernel (SSet.normalizedChainComplexMap (SSet.boundary.{w} n).ι R)

/-- Chain-complex cokernels are the actual degreewise cokernels. -/
noncomputable def boundaryNormalizedQuotientComponentIso (R : C) (n k : ℕ) :
    (boundaryNormalizedQuotient R n).X k ≅
      cokernel ((SSet.normalizedChainComplexMap (SSet.boundary.{w} n).ι R).f k) := by
  let f := SSet.normalizedChainComplexMap (SSet.boundary.{w} n).ι R
  letI := HomologicalComplex.eval_preservesColimit_of_hasCokernel_f f k
  exact PreservesCokernel.iso (HomologicalComplex.eval C (ComplexShape.down ℕ) k) f

/-- Below top degree the actual inclusion is an isomorphism, so the actual
normalized quotient has zero chain objects there. -/
theorem boundaryNormalizedQuotient_isZero_below (R : C) (n k : ℕ) (hk : k < n) :
    IsZero ((boundaryNormalizedQuotient R n).X k) := by
  let f := (SSet.normalizedChainComplexMap (SSet.boundary.{w} n).ι R).f k
  let : IsIso f := (boundaryNormalizedInclusionIso R n k hk).isIso_hom
  exact (isZero_cokernel_of_epi f).of_iso (boundaryNormalizedQuotientComponentIso R n k)

/-- Above top degree even the actual full-simplex normalized chain object
is zero, hence so is its actual quotient. -/
theorem boundaryNormalizedQuotient_isZero_above (R : C) (n k : ℕ) (hk : n < k) :
    IsZero ((boundaryNormalizedQuotient R n).X k) := by
  let f := (SSet.normalizedChainComplexMap (SSet.boundary.{w} n).ι R).f k
  have hz : IsZero (((Δ[n] : SSet.{w}).normalizedChainComplex R).X k) :=
    (Δ[n] : SSet.{w}).isZero_normalizedChainComplex_X_of_hasDimensionLT R k (n+1)
      (by omega)
  exact (IsZero.of_epi (cokernel.π f) hz).of_iso
    (boundaryNormalizedQuotientComponentIso R n k)

/-- Top degree leaves exactly the coefficient object: the boundary top
chains vanish and the full simplex has its one actual identity generator. -/
noncomputable def boundaryNormalizedQuotientTopIso (R : C) (n : ℕ) :
    (boundaryNormalizedQuotient R n).X n ≅ R := by
  let f := (SSet.normalizedChainComplexMap (SSet.boundary.{w} n).ι R).f n
  have hf : f=0 := (boundaryNormalizedChains_isZero R n n le_rfl).eq_of_src f 0
  exact boundaryNormalizedQuotientComponentIso R n n ≪≫ cokernelIsoOfEq hf ≪≫
    cokernelZeroIsoTarget ≪≫ simplexNormalizedTopIso R n

theorem boundaryNormalizedQuotient_isZero_of_ne (R : C) (n k : ℕ) (hk : k≠n) :
    IsZero ((boundaryNormalizedQuotient R n).X k) := by
  rcases lt_or_gt_of_ne hk with h|h
  · exact boundaryNormalizedQuotient_isZero_below R n k h
  · exact boundaryNormalizedQuotient_isZero_above R n k h


/-- Every actual quotient differential vanishes: away from top one of its
endpoints is zero, and the chain shape excludes a top-to-top differential. -/
theorem boundaryNormalizedQuotient_d_eq_zero (R : C) (n i j : ℕ) :
    (boundaryNormalizedQuotient R n).d i j=0 := by
  by_cases hi : i=n
  · subst i
    by_cases hj : j=n
    · subst j
      exact (boundaryNormalizedQuotient R n).shape n n (by
        change ¬n+1=n
        omega)
    · exact (boundaryNormalizedQuotient_isZero_of_ne R n j hj).eq_of_tgt _ _
  · exact (boundaryNormalizedQuotient_isZero_of_ne R n i hi).eq_of_src _ _

/-- Degreewise identification with the actual coefficient complex supported
in one degree, including its actual zero chain objects elsewhere. -/
noncomputable def boundaryNormalizedQuotientDegreeIso (R : C) (n k : ℕ) :
    (boundaryNormalizedQuotient R n).X k ≅
      ((HomologicalComplex.single C (ComplexShape.down ℕ) n).obj R).X k := by
  classical
  by_cases hk : k=n
  · subst k
    exact boundaryNormalizedQuotientTopIso R n ≪≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) n R).symm
  · exact (boundaryNormalizedQuotient_isZero_of_ne R n k hk).iso
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) n R k hk)

/-- The genuine normalized boundary quotient chain complex is actually
isomorphic to one coefficient object concentrated in top degree. -/
noncomputable def boundaryNormalizedQuotientIsoSingle (R : C) (n : ℕ) :
    boundaryNormalizedQuotient R n ≅
      (HomologicalComplex.single C (ComplexShape.down ℕ) n).obj R := by
  refine HomologicalComplex.Hom.isoOfComponents (boundaryNormalizedQuotientDegreeIso R n) ?_
  intro i j _
  rw [HomologicalComplex.single_obj_d,boundaryNormalizedQuotient_d_eq_zero]
  simp only [comp_zero,zero_comp]

/-- This computes the actual normalized-quotient homology, independently
of any still separate ordinary-relative or topological comparison. -/
noncomputable def boundaryNormalizedQuotientHomologyIso (R : C) (n : ℕ) :
    (boundaryNormalizedQuotient R n).homology n ≅ R :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).mapIso
    (boundaryNormalizedQuotientIsoSingle R n) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) n R

theorem boundaryNormalizedQuotientHomology_isZero (R : C) (n k : ℕ) (hk : k≠n) :
    IsZero ((boundaryNormalizedQuotient R n).homology k) :=
  (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) n R k hk).of_iso
    ((HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) k).mapIso
      (boundaryNormalizedQuotientIsoSingle R n))

end DaisyRips
