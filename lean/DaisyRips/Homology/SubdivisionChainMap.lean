/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.FlagBoundary

open CategoryTheory CategoryTheory.Limits Convexity
open scoped BigOperators

universe w v u

namespace DaisyRips

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (R : C) (X : TopCat.{w})

/-- Full signed boundary identity on an ACTUAL singular generator. Internal
flag faces cancel in pairs; the external faces reindex with integral signs. -/
theorem signedFlagGenerator_boundary_eq (n : ℕ)
    (s : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk (n+1)))) :
    signedFlagGenerator R X (n+1) s ≫
        ((TopCat.toSSet.obj X).chainComplex R).d (n+1) n =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val •
        signedFlagGenerator R X n ((TopCat.toSSet.obj X).δ i s) := by
  rw [signedFlagGenerator_boundary]
  simp_rw [singularSimplexPrecompose_face]
  have hsplit (p : Equiv.Perm (Fin (n+2))) :
      ((p.sign : ℤˣ) : ℤ) •
        (∑ i : Fin (n+2), (-1:ℤ)^i.val •
          (TopCat.toSSet.obj X).ιChainComplex
            (singularSimplexPrecompose X s.down
              ((flagSubdivisionMap (n+1) p).comp (simplexFaceMap n i))) :
          R ⟶ ((TopCat.toSSet.obj X).chainComplex R).X n) =
      (∑ i : Fin (n+1), (((p.sign : ℤˣ) : ℤ) * (-1:ℤ)^i.val) •
        (TopCat.toSSet.obj X).ιChainComplex
          (singularSimplexPrecompose X s.down
            ((flagSubdivisionMap (n+1) p).comp (simplexFaceMap n i.castSucc)))) +
        ((((p.sign : ℤˣ) : ℤ) * (-1:ℤ)^(n+1)) •
          (TopCat.toSSet.obj X).ιChainComplex
            (singularSimplexPrecompose X s.down ((flagSubdivisionMap (n+1) p).comp
              (simplexFaceMap n (Fin.last (n+1)))))) := by
    rw [Fin.sum_univ_castSucc]
    simp only [smul_add, Finset.smul_sum, ←mul_smul, Fin.val_castSucc, Fin.val_last]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, singular_internalFlagBoundary_sum_zero, zero_add]
  rw [signed_externalFlagBoundary_sum n (fun a =>
    (TopCat.toSSet.obj X).ιChainComplex (singularSimplexPrecompose X s.down a))]
  simp only [signedFlagGenerator, singularSimplexFace_precompose]

/-- The ACTUAL signed degree maps commute with the ACTUAL singular boundary. -/
theorem signedSubdivisionDegree_boundary (n : ℕ) :
    signedSubdivisionDegree R X (n+1) ≫ ((TopCat.toSSet.obj X).chainComplex R).d (n+1) n =
      ((TopCat.toSSet.obj X).chainComplex R).d (n+1) n ≫ signedSubdivisionDegree R X n := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [ι_signedSubdivisionDegree_assoc, SSet.ιChainComplex_d_assoc,
    Preadditive.sum_comp, Preadditive.zsmul_comp, ι_signedSubdivisionDegree]
  exact signedFlagGenerator_boundary_eq R X n s

/-- Genuine signed singular barycentric subdivision chain endomorphism.
The structure's boundary field is discharged by proved face cancellation. -/
noncomputable def signedSubdivisionChainMap :
    (TopCat.toSSet.obj X).chainComplex R ⟶ (TopCat.toSSet.obj X).chainComplex R where
  f := signedSubdivisionDegree R X
  comm' i j hij := by
    have hi : i = j+1 := by change j+1=i at hij; omega
    subst i
    exact signedSubdivisionDegree_boundary R X j

@[simp] theorem signedSubdivisionChainMap_f (n : ℕ) :
    (signedSubdivisionChainMap R X).f n = signedSubdivisionDegree R X n := rfl

/-- Naturality of the ACTUAL chain endomorphism under continuous maps. -/
theorem signedSubdivisionChainMap_naturality {Y : TopCat.{w}} (f : X ⟶ Y) :
    signedSubdivisionChainMap R X ≫ SSet.chainComplexMap (TopCat.toSSet.map f) R =
      SSet.chainComplexMap (TopCat.toSSet.map f) R ≫ signedSubdivisionChainMap R Y := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact signedSubdivisionDegree_naturality R X f n

@[simp] theorem signedSubdivisionChainMap_f_zero :
    (signedSubdivisionChainMap R X).f 0 = 𝟙 _ := signedSubdivisionDegree_zero R X

end DaisyRips
