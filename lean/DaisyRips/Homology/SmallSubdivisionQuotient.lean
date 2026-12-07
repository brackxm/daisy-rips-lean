/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SmallSubdivisionRestriction
import Mathlib.Algebra.Homology.HomologicalComplexKernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe w v u

namespace DaisyRips

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  (R : C) (X : TopCat.{w}) (U V : Set X)

/-- The ACTUAL categorical quotient of all singular chains by small chains. -/
noncomputable def smallSubdivisionQuotient : ChainComplex C ℕ :=
  cokernel (smallSubdivisionInclusion R X U V)

noncomputable def smallSubdivisionQuotientπ :
    subdivisionSingularChains R X ⟶ smallSubdivisionQuotient R X U V :=
  cokernel.π (smallSubdivisionInclusion R X U V)

noncomputable def smallSubdivisionQuotientComponentIso (n : ℕ) :
    (smallSubdivisionQuotient R X U V).X n ≅
      cokernel ((smallSubdivisionInclusion R X U V).f n) := by
  let f := smallSubdivisionInclusion R X U V
  letI := HomologicalComplex.eval_preservesColimit_of_hasCokernel_f f n
  exact PreservesCokernel.iso (HomologicalComplex.eval C (ComplexShape.down ℕ) n) f

theorem smallSubdivisionQuotientπ_component (n : ℕ) :
    (smallSubdivisionQuotientπ R X U V).f n ≫
        (smallSubdivisionQuotientComponentIso R X U V n).hom =
      cokernel.π ((smallSubdivisionInclusion R X U V).f n) := by
  let f := smallSubdivisionInclusion R X U V
  let := HomologicalComplex.eval_preservesColimit_of_hasCokernel_f f n
  exact PreservesCokernel.π_iso_hom (HomologicalComplex.eval C (ComplexShape.down ℕ) n) f

theorem smallSubdivisionQuotientπ_f_epi (n : ℕ) :
    Epi ((smallSubdivisionQuotientπ R X U V).f n) := by
  have h : (smallSubdivisionQuotientπ R X U V).f n =
      cokernel.π ((smallSubdivisionInclusion R X U V).f n) ≫
        (smallSubdivisionQuotientComponentIso R X U V n).inv := by
    rw [←smallSubdivisionQuotientπ_component, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

theorem smallSubdivisionQuotient_condition (n : ℕ) :
    (smallSubdivisionInclusion R X U V).f n ≫ (smallSubdivisionQuotientπ R X U V).f n = 0 :=
  congrArg (fun f => f.f n) (cokernel.condition (smallSubdivisionInclusion R X U V))

/-- The actual signed chain map descends because it preserves actual small
chains; no quotient compatibility premise is assumed. -/
noncomputable def quotientSignedSubdivisionChainMap :
    smallSubdivisionQuotient R X U V ⟶ smallSubdivisionQuotient R X U V :=
  cokernel.desc (smallSubdivisionInclusion R X U V)
    (signedSubdivisionChainMap R X ≫ smallSubdivisionQuotientπ R X U V) (by
      rw [←Category.assoc, ←smallSignedSubdivisionChainMap_comp, Category.assoc]
      change smallSignedSubdivisionChainMap R X U V ≫
        (smallSubdivisionInclusion R X U V ≫ cokernel.π (smallSubdivisionInclusion R X U V)) = 0
      rw [cokernel.condition, comp_zero])

theorem quotientSignedSubdivisionChainMap_comp :
    smallSubdivisionQuotientπ R X U V ≫ quotientSignedSubdivisionChainMap R X U V =
      signedSubdivisionChainMap R X ≫ smallSubdivisionQuotientπ R X U V :=
  cokernel.π_desc _ _ _

theorem quotientSignedSubdivisionDegree_comp (n : ℕ) :
    (smallSubdivisionQuotientπ R X U V).f n ≫ (quotientSignedSubdivisionChainMap R X U V).f n =
      signedSubdivisionDegree R X n ≫ (smallSubdivisionQuotientπ R X U V).f n :=
  congrArg (fun f => f.f n) (quotientSignedSubdivisionChainMap_comp R X U V)

noncomputable def quotientSubdivisionHomotopyDegree (n : ℕ) :
    (smallSubdivisionQuotient R X U V).X n ⟶ (smallSubdivisionQuotient R X U V).X (n+1) :=
  (smallSubdivisionQuotientComponentIso R X U V n).hom ≫
    cokernel.desc ((smallSubdivisionInclusion R X U V).f n)
      (subdivisionHomotopyDegree R n X ≫ (smallSubdivisionQuotientπ R X U V).f (n+1)) (by
        rw [←Category.assoc, ←smallSubdivisionHomotopyDegree_comp, Category.assoc,
          smallSubdivisionQuotient_condition, comp_zero])

theorem quotientSubdivisionHomotopyDegree_comp (n : ℕ) :
    (smallSubdivisionQuotientπ R X U V).f n ≫ quotientSubdivisionHomotopyDegree R X U V n =
      subdivisionHomotopyDegree R n X ≫ (smallSubdivisionQuotientπ R X U V).f (n+1) := by
  rw [quotientSubdivisionHomotopyDegree, ←Category.assoc,
    smallSubdivisionQuotientπ_component, cokernel.π_desc]

theorem quotientSignedSubdivisionDegree_zero :
    (quotientSignedSubdivisionChainMap R X U V).f 0 = 𝟙 _ := by
  let : Epi ((smallSubdivisionQuotientπ R X U V).f 0) := smallSubdivisionQuotientπ_f_epi R X U V 0
  apply (cancel_epi ((smallSubdivisionQuotientπ R X U V).f 0)).1
  rw [quotientSignedSubdivisionDegree_comp, signedSubdivisionDegree_zero,
    Category.id_comp, Category.comp_id]

theorem quotientSubdivisionHomotopyDegree_zero : quotientSubdivisionHomotopyDegree R X U V 0 = 0 := by
  let : Epi ((smallSubdivisionQuotientπ R X U V).f 0) := smallSubdivisionQuotientπ_f_epi R X U V 0
  apply (cancel_epi ((smallSubdivisionQuotientπ R X U V).f 0)).1
  rw [quotientSubdivisionHomotopyDegree_comp, subdivisionHomotopyDegree_zero, zero_comp, comp_zero]

theorem quotientSubdivisionHomotopyDegree_equation (n : ℕ) :
    (quotientSignedSubdivisionChainMap R X U V).f (n+1) =
      (smallSubdivisionQuotient R X U V).d (n+1) n ≫ quotientSubdivisionHomotopyDegree R X U V n +
        quotientSubdivisionHomotopyDegree R X U V (n+1) ≫
          (smallSubdivisionQuotient R X U V).d (n+2) (n+1) + 𝟙 _ := by
  let p := smallSubdivisionQuotientπ R X U V
  let : Epi (p.f (n+1)) := smallSubdivisionQuotientπ_f_epi R X U V (n+1)
  have hprev : p.f (n+1) ≫ ((smallSubdivisionQuotient R X U V).d (n+1) n ≫
      quotientSubdivisionHomotopyDegree R X U V n) =
      ((subdivisionSingularChains R X).d (n+1) n ≫ subdivisionHomotopyDegree R n X) ≫
        p.f (n+1) := by
    rw [←Category.assoc, p.comm (n+1) n, Category.assoc,
      quotientSubdivisionHomotopyDegree_comp, ←Category.assoc]
  have hnext : p.f (n+1) ≫ (quotientSubdivisionHomotopyDegree R X U V (n+1) ≫
      (smallSubdivisionQuotient R X U V).d (n+2) (n+1)) =
      (subdivisionHomotopyDegree R (n+1) X ≫ (subdivisionSingularChains R X).d (n+2) (n+1)) ≫
        p.f (n+1) := by
    rw [←Category.assoc, quotientSubdivisionHomotopyDegree_comp, Category.assoc,
      p.comm (n+2) (n+1), ←Category.assoc]
  apply (cancel_epi (p.f (n+1))).1
  rw [Preadditive.comp_add, Preadditive.comp_add, Category.comp_id,
    quotientSignedSubdivisionDegree_comp, hprev, hnext]
  have h := congrArg (fun f => f ≫ p.f (n+1)) (subdivisionHomotopyDegree_equation R n X)
  simpa only [Preadditive.add_comp, Category.assoc, Category.id_comp] using h

/-- ACTUAL quotient homotopy, descended from the proved compatible small
and all-chain homotopies, without a quotient-homotopy premise. -/
noncomputable def quotientSignedSubdivisionHomotopy :
    _root_.Homotopy (quotientSignedSubdivisionChainMap R X U V)
      (𝟙 (smallSubdivisionQuotient R X U V)) :=
  homotopyOfSubdivisionDegreeEquations (quotientSignedSubdivisionChainMap R X U V)
    (quotientSubdivisionHomotopyDegree R X U V) (quotientSubdivisionHomotopyDegree_zero R X U V)
    (quotientSignedSubdivisionDegree_zero R X U V) (quotientSubdivisionHomotopyDegree_equation R X U V)

end DaisyRips
