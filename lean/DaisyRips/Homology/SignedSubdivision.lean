/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SubdivisionMesh
import Mathlib.GroupTheory.Perm.Fin

open CategoryTheory CategoryTheory.Limits Convexity
open scoped BigOperators

universe w v u

namespace DaisyRips

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (R : C) (X : TopCat.{w})

/-- The actual signed sum of affine barycentric flag precompositions of an
actual singular simplex, as a morphism into its genuine singular chains. -/
noncomputable def signedFlagGenerator (n : ℕ)
    (s : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))) :
    R ⟶ ((TopCat.toSSet.obj X).chainComplex R).X n :=
  ∑ p : Equiv.Perm (Fin (n+1)), ((p.sign : ℤˣ) : ℤ) •
    (TopCat.toSSet.obj X).ιChainComplex
      (singularSimplexPrecompose X s.down (flagSubdivisionMap n p))

/-- Genuine degree maps on the actual free singular chains. Boundary
compatibility is proved separately, rather than assumed in this definition. -/
noncomputable def signedSubdivisionDegree (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex R).X n ⟶
      ((TopCat.toSSet.obj X).chainComplex R).X n :=
  Sigma.desc (signedFlagGenerator R X n)

@[reassoc (attr := simp)] theorem ι_signedSubdivisionDegree (n : ℕ)
    (s : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ signedSubdivisionDegree R X n =
      signedFlagGenerator R X n s := by
  apply Sigma.ι_comp_desc

/-- The signed sum is natural under actual continuous maps of targets. -/
theorem signedSubdivisionDegree_naturality {Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    signedSubdivisionDegree R X n ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n =
      (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫ signedSubdivisionDegree R Y n := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [ι_signedSubdivisionDegree_assoc, SSet.ι_chainComplexMap_f_assoc]
  rw [ι_signedSubdivisionDegree]
  simp only [signedFlagGenerator, Preadditive.sum_comp, Preadditive.zsmul_comp,
    SSet.ι_chainComplexMap_f]
  rfl

/-- Exact expansion of the genuine boundary of the actual signed sum.
The next face-cancellation step identifies this with subdivision of boundary. -/
theorem signedFlagGenerator_boundary (n : ℕ)
    (s : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk (n+1)))) :
    signedFlagGenerator R X (n+1) s ≫
        ((TopCat.toSSet.obj X).chainComplex R).d (n+1) n =
      ∑ p : Equiv.Perm (Fin (n+2)), ((p.sign : ℤˣ) : ℤ) •
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
          (TopCat.toSSet.obj X).ιChainComplex
            ((TopCat.toSSet.obj X).δ i
              (singularSimplexPrecompose X s.down (flagSubdivisionMap (n+1) p))) := by
  simp only [signedFlagGenerator, Preadditive.sum_comp, Preadditive.zsmul_comp,
    SSet.ιChainComplex_d]

/-- The actual zero-dimensional signed operator is the identity. -/
theorem signedSubdivisionDegree_zero : signedSubdivisionDegree R X 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [ι_signedSubdivisionDegree, Category.comp_id]
  have hmap (p : Equiv.Perm (Fin 1)) :
      flagSubdivisionMap 0 p = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    apply StdSimplex.ext
    apply Finsupp.ext
    intro i
    have hi : i = (0 : Fin 1) := Fin.ext (by omega)
    subst i
    have hx : x.weights (0 : Fin 1) = 1 := by simp
    have hy : (flagSubdivisionMap 0 p x).weights (0 : Fin 1) = 1 := by
      simp
    exact hy.trans hx.symm
  simp only [signedFlagGenerator, hmap]
  have hp : (∑ p : Equiv.Perm (Fin 1), ((p.sign : ℤˣ) : ℤ)) = 1 := by
    simp
  have he : singularSimplexPrecompose X s.down (ContinuousMap.id _) = s := by
    apply ULift.ext
    rfl
  simp only [he, ← Finset.sum_smul, hp, one_smul]

end DaisyRips
