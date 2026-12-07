/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SignedSubdivision
import DaisyRips.Homology.FlagFaceCancellation

open CategoryTheory CategoryTheory.Limits Convexity
open scoped BigOperators

universe w

namespace DaisyRips

/-- Append the omitted vertex to a lower-dimensional flag. -/
noncomputable def externalFlagPermutation (n : ℕ) (j : Fin (n+2))
    (q : Equiv.Perm (Fin (n+1))) : Equiv.Perm (Fin (n+2)) :=
  Equiv.Perm.decomposeFin'Symm j q * finRotate (n+2)

@[simp] theorem externalFlagPermutation_castSucc (n : ℕ) (j : Fin (n+2))
    (q : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    externalFlagPermutation n j q i.castSucc = j.succAbove (q i) := by
  have hr : finRotate (n+2) i.castSucc = i.succ := finRotate_of_lt i.is_lt
  simp only [externalFlagPermutation, Equiv.Perm.mul_apply, hr,
    Equiv.Perm.decomposeFin'Symm_succ]

@[simp] theorem externalFlagPermutation_last (n : ℕ) (j : Fin (n+2))
    (q : Equiv.Perm (Fin (n+1))) :
    externalFlagPermutation n j q (Fin.last (n+1)) = j := by
  simp [externalFlagPermutation, Equiv.Perm.mul_apply]

@[simp] theorem externalFlagPermutation_symm_vertex (n : ℕ) (j : Fin (n+2))
    (q : Equiv.Perm (Fin (n+1))) :
    (externalFlagPermutation n j q).symm j = Fin.last (n+1) := by
  apply (externalFlagPermutation n j q).injective
  simp

@[simp] theorem externalFlagPermutation_symm_succAbove (n : ℕ) (j : Fin (n+2))
    (q : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    (externalFlagPermutation n j q).symm (j.succAbove (q i)) = i.castSucc := by
  apply (externalFlagPermutation n j q).injective
  simp

/-- Genuine bijection indexing the external flag faces. -/
noncomputable def externalFlagEquiv (n : ℕ) :
    (Fin (n+2) × Equiv.Perm (Fin (n+1))) ≃ Equiv.Perm (Fin (n+2)) :=
  Equiv.Perm.decomposeFin'.symm.trans (Equiv.mulRight (finRotate (n+2)))

@[simp] theorem externalFlagEquiv_apply (n : ℕ) (j : Fin (n+2))
    (q : Equiv.Perm (Fin (n+1))) :
    externalFlagEquiv n (j,q) = externalFlagPermutation n j q := rfl

/-- The last-facet boundary sign precisely cancels the cyclic shift used
to append the omitted vertex. This is integer orientation, not a mod-two claim. -/
theorem externalFlagPermutation_orientation (n : ℕ) (j : Fin (n+2))
    (q : Equiv.Perm (Fin (n+1))) :
    (((externalFlagPermutation n j q).sign : ℤˣ) : ℤ) * (-1:ℤ)^(n+1) =
      (-1:ℤ)^j.val * ((q.sign : ℤˣ) : ℤ) := by
  have hpow : (-1:ℤ)^(n+1) * (-1:ℤ)^(n+1) = 1 := by
    rw [← mul_pow]
    norm_num
  simp only [externalFlagPermutation, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_decomposeFin'Symm, sign_finRotate,
    Units.val_mul, Units.val_pow_eq_pow_val]
  change ((-1:ℤ)^j.val * ((q.sign : ℤˣ) : ℤ) * (-1:ℤ)^(n+1)) *
    (-1:ℤ)^(n+1) = _
  rw [mul_assoc, hpow, mul_one]

/-- Actual prefix barycenters on an external facet are the lower-dimensional
prefix barycenters relabeled along the omitted-vertex injection. -/
theorem externalFlagBarycenter (n : ℕ) (j : Fin (n+2))
    (q : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    flagBarycenter (n+1) (externalFlagPermutation n j q) i.castSucc =
      StdSimplex.map j.succAbove (flagBarycenter n q i) := by
  apply StdSimplex.ext
  ext v
  induction v using Fin.succAboveCases j with
  | x =>
    rw [flagBarycenter_weights, externalFlagPermutation_symm_vertex]
    rw [ite_eq_right (not_le.mpr i.castSucc_lt_last)]
    symm
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k,hk⟩
    exact Fin.succAbove_ne j k hk
  | p k =>
    obtain ⟨r,rfl⟩ := q.surjective k
    rw [flagBarycenter_weights, externalFlagPermutation_symm_succAbove]
    change _ = ((flagBarycenter n q i).weights.mapDomain j.succAbove) (j.succAbove (q r))
    rw [Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := j))]
    simp

/-- The actual external affine face is precisely the corresponding lower
flag map followed by its actual omitted-vertex face inclusion. -/
theorem externalFlagMap_face (n : ℕ) (j : Fin (n+2))
    (q : Equiv.Perm (Fin (n+1))) :
    (flagSubdivisionMap (n+1) (externalFlagPermutation n j q)).comp
        (simplexFaceMap n (Fin.last (n+1))) =
      (simplexFaceMap n j).comp (flagSubdivisionMap n q) := by
  apply ContinuousMap.ext
  intro x
  change simplexBarycentricMap (flagBarycenter (n+1) (externalFlagPermutation n j q))
      (simplexBarycentricMap (fun i => StdSimplex.single ((Fin.last (n+1)).succAbove i)) x) =
    simplexBarycentricMap (fun i => StdSimplex.single (j.succAbove i))
      (simplexBarycentricMap (flagBarycenter n q) x)
  rw [simplexBarycentricMap_comp, simplexBarycentricMap_comp]
  apply congrArg (fun m : Fin (n+1) → StdSimplex ℝ (Fin (n+2)) => simplexBarycentricMap m x)
  funext i
  rw [simplexBarycentricMap_single, Fin.succAbove_last]
  change _ = simplexFaceMap n j (flagBarycenter n q i)
  rw [simplexFaceMap_apply]
  exact externalFlagBarycenter n j q i

/-- The genuine singular face of a precomposition is precomposition with
the actual affine simplex face. -/
theorem singularSimplexPrecompose_face {m n : ℕ} (X : TopCat.{w})
    (σ : SimplexCategory.toTop.{w}.obj (SimplexCategory.mk m) ⟶ X)
    (a : C(StdSimplex ℝ (Fin (n+2)), StdSimplex ℝ (Fin (m+1))))
    (i : Fin (n+2)) :
    (TopCat.toSSet.obj X).δ i (singularSimplexPrecompose X σ a) =
      singularSimplexPrecompose X σ (a.comp (simplexFaceMap n i)) := by
  apply ULift.ext
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ (finiteSimplexLiftMap a ≫ σ) = _
  apply ConcreteCategory.hom_ext
  intro x
  change σ.hom (ULift.up (a (StdSimplex.map i.succAbove x.down))) =
    σ.hom (ULift.up (a (simplexFaceMap n i x.down)))
  rw [simplexFaceMap_apply]

/-- Precomposing an actual singular face with a lower-dimensional affine
map gives the same actual singular simplex as the composed affine maps. -/
theorem singularSimplexFace_precompose {n : ℕ} (X : TopCat.{w})
    (s : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk (n+1))))
    (a : C(StdSimplex ℝ (Fin (n+1)), StdSimplex ℝ (Fin (n+1))))
    (i : Fin (n+2)) :
    singularSimplexPrecompose X ((TopCat.toSSet.obj X).δ i s).down a =
      singularSimplexPrecompose X s.down ((simplexFaceMap n i).comp a) := by
  apply ULift.ext
  change finiteSimplexLiftMap a ≫ (SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ s.down) = _
  apply ConcreteCategory.hom_ext
  intro x
  change s.down.hom (ULift.up (StdSimplex.map i.succAbove (a x.down))) =
    s.down.hom (ULift.up (simplexFaceMap n i (a x.down)))
  rw [simplexFaceMap_apply]

/-- The surviving external facets have exactly the signed lower-flag
boundary sum, in any additive target. -/
theorem signed_externalFlagBoundary_sum {A : Type*} [AddCommGroup A] (n : ℕ)
    (F : C(StdSimplex ℝ (Fin (n+1)), StdSimplex ℝ (Fin (n+2))) → A) :
    (∑ p : Equiv.Perm (Fin (n+2)),
      (((p.sign : ℤˣ) : ℤ) * (-1:ℤ)^(n+1)) •
        F ((flagSubdivisionMap (n+1) p).comp (simplexFaceMap n (Fin.last (n+1))))) =
      ∑ j : Fin (n+2), (-1:ℤ)^j.val •
        ∑ q : Equiv.Perm (Fin (n+1)), ((q.sign : ℤˣ) : ℤ) •
          F ((simplexFaceMap n j).comp (flagSubdivisionMap n q)) := by
  classical
  calc
    _ = ∑ z : Fin (n+2) × Equiv.Perm (Fin (n+1)),
        ((((externalFlagEquiv n z).sign : ℤˣ) : ℤ) * (-1:ℤ)^(n+1)) •
          F ((flagSubdivisionMap (n+1) (externalFlagEquiv n z)).comp
            (simplexFaceMap n (Fin.last (n+1)))) :=
      (Fintype.sum_equiv (externalFlagEquiv n) _ _ (by intro z; rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [externalFlagEquiv_apply, externalFlagPermutation_orientation,
        externalFlagMap_face, Finset.smul_sum, mul_smul]

end DaisyRips
