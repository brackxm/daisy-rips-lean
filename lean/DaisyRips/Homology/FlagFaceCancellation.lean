/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SubdivisionMesh
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open ContinuousMap Convexity CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe w v u

namespace DaisyRips

/-- The actual continuous affine face map omitting vertex i. -/
noncomputable def simplexFaceMap (n : ℕ) (i : Fin (n+2)) :
    C(StdSimplex ℝ (Fin (n+1)),StdSimplex ℝ (Fin (n+2))) :=
  simplexBarycentricContinuousMap (fun j=>StdSimplex.single (i.succAbove j))

theorem simplexBarycentricMap_single_identity {I : Type*} [Fintype I]
    (x : StdSimplex ℝ I) : simplexBarycentricMap (fun i=>StdSimplex.single i) x=x := by
  classical
  apply StdSimplex.ext
  ext j
  simp [simplexBarycentricMap_weights,StdSimplex.weights_single,Finsupp.single_apply]

@[simp] theorem simplexFaceMap_apply (n : ℕ) (i : Fin (n+2))
    (x : StdSimplex ℝ (Fin (n+1))) : simplexFaceMap n i x=StdSimplex.map i.succAbove x := by
  change simplexBarycentricMap (fun j=>StdSimplex.single (i.succAbove j)) x=_
  calc
    _ = simplexBarycentricMap (fun v : Fin (n+2)=>StdSimplex.single v)
        (StdSimplex.map i.succAbove x) :=
      (simplexBarycentricMap_map i.succAbove (fun v : Fin (n+2)=>StdSimplex.single v) x).symm
    _ = _ := simplexBarycentricMap_single_identity _

/-- Right composition swaps two adjacent positions of a flag permutation. -/
def adjacentFlagSwap (n : ℕ) (i : Fin (n+1))
    (p : Equiv.Perm (Fin (n+2))) : Equiv.Perm (Fin (n+2)) :=
  p * Equiv.swap i.castSucc i.succ

theorem adjacentFlagSwap_involutive (n : ℕ) (i : Fin (n+1))
    (p : Equiv.Perm (Fin (n+2))) :
    adjacentFlagSwap n i (adjacentFlagSwap n i p)=p := by
  apply Equiv.ext
  intro j
  change p (Equiv.swap i.castSucc i.succ (Equiv.swap i.castSucc i.succ j))=p j
  rw [Equiv.swap_apply_self]

theorem adjacentFlagSwap_ne_self (n : ℕ) (i : Fin (n+1))
    (p : Equiv.Perm (Fin (n+2))) : adjacentFlagSwap n i p≠p := by
  intro h
  have hj := congrArg (fun q : Equiv.Perm (Fin (n+2))=>q i.castSucc) h
  change p (Equiv.swap i.castSucc i.succ i.castSucc)=p i.castSucc at hj
  rw [Equiv.swap_apply_left] at hj
  have hv := congrArg Fin.val (p.injective hj)
  change i.val+1=i.val at hv
  omega

/-- The integer permutation sign reverses under this actual adjacent swap. -/
theorem adjacentFlagSwap_sign (n : ℕ) (i : Fin (n+1))
    (p : Equiv.Perm (Fin (n+2))) :
    (Equiv.Perm.sign (adjacentFlagSwap n i p) : ℤ)=-(Equiv.Perm.sign p : ℤ) := by
  have hne : i.castSucc≠i.succ := by
    intro h
    have hv := congrArg Fin.val h
    change i.val=i.val+1 at hv
    omega
  simp [adjacentFlagSwap,Equiv.Perm.sign_swap hne]

/-- An adjacent swap preserves every prefix-membership test except at the
one cutoff separating the swapped positions. -/
theorem adjacentSwap_prefix_le_iff (n : ℕ) (i : Fin (n+1))
    (j k : Fin (n+2)) (hj : j≠i.castSucc) :
    Equiv.swap i.castSucc i.succ k≤j ↔ k≤j := by
  have hval : j.val≠i.val := fun h=>hj (Fin.ext h)
  by_cases hki : k=i.castSucc
  · subst k
    rw [Equiv.swap_apply_left]
    change i.val+1≤j.val ↔ i.val≤j.val
    omega
  by_cases hks : k=i.succ
  · subst k
    rw [Equiv.swap_apply_right]
    change i.val≤j.val ↔ i.val+1≤j.val
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hki hks]

/-- Fixed-point-free pairing cancels signs in any additive group, including
targets with torsion. No division by two is used. -/
theorem sum_sign_adjacentInvariant_eq_zero {A : Type*} [AddCommGroup A]
    (n : ℕ) (i : Fin (n+1)) (f : Equiv.Perm (Fin (n+2)) → A)
    (hf : ∀ p,f (adjacentFlagSwap n i p)=f p) :
    (∑ p,(Equiv.Perm.sign p : ℤ) • f p)=0 := by
  classical
  exact Finset.sum_involution (fun p _=>adjacentFlagSwap n i p)
    (fun p _=>by rw [adjacentFlagSwap_sign,hf];simp)
    (fun p _ _=>adjacentFlagSwap_ne_self n i p)
    (fun _ _=>Finset.mem_univ _)
    (fun p _=>adjacentFlagSwap_involutive n i p)

/-- Swapping adjacent positions changes only the prefix barycenter at the
cutoff between those two positions. -/
theorem flagBarycenter_adjacentSwap_of_ne (n : ℕ) (i : Fin (n+1))
    (p : Equiv.Perm (Fin (n+2))) (j : Fin (n+2)) (hj : j≠i.castSucc) :
    flagBarycenter (n+1) (adjacentFlagSwap n i p) j=flagBarycenter (n+1) p j := by
  apply StdSimplex.ext
  ext v
  rw [flagBarycenter_weights,flagBarycenter_weights]
  have he : (adjacentFlagSwap n i p).symm v=
      Equiv.swap i.castSucc i.succ (p.symm v) := rfl
  rw [he]
  simp only [adjacentSwap_prefix_le_iff n i j (p.symm v) hj]

/-- The two actual affine flag faces agree after omitting the one changed
prefix column. This is equality of actual continuous simplex maps. -/
theorem flagSubdivisionMap_internalFace_swap (n : ℕ) (i : Fin (n+1))
    (p : Equiv.Perm (Fin (n+2))) :
    (flagSubdivisionMap (n+1) (adjacentFlagSwap n i p)).comp (simplexFaceMap n i.castSucc)=
      (flagSubdivisionMap (n+1) p).comp (simplexFaceMap n i.castSucc) := by
  apply ContinuousMap.ext
  intro x
  change simplexBarycentricMap (flagBarycenter (n+1) (adjacentFlagSwap n i p))
      (simplexBarycentricMap (fun j=>StdSimplex.single (i.castSucc.succAbove j)) x)=
    simplexBarycentricMap (flagBarycenter (n+1) p)
      (simplexBarycentricMap (fun j=>StdSimplex.single (i.castSucc.succAbove j)) x)
  rw [simplexBarycentricMap_comp,simplexBarycentricMap_comp]
  apply congrArg (fun m : Fin (n+1) → StdSimplex ℝ (Fin (n+2))=>simplexBarycentricMap m x)
  funext j
  rw [simplexBarycentricMap_single,simplexBarycentricMap_single]
  exact flagBarycenter_adjacentSwap_of_ne n i p (i.castSucc.succAbove j)
    (Fin.succAbove_ne i.castSucc j)

/-- Any additive-valued function of the actual internal affine faces has
zero permutation-signed sum. -/
theorem signed_internalFlagFace_sum_zero {A : Type*} [AddCommGroup A]
    (n : ℕ) (i : Fin (n+1))
    (F : C(StdSimplex ℝ (Fin (n+1)),StdSimplex ℝ (Fin (n+2))) → A) :
    (∑ p : Equiv.Perm (Fin (n+2)),(Equiv.Perm.sign p : ℤ) •
      F ((flagSubdivisionMap (n+1) p).comp (simplexFaceMap n i.castSucc)))=0 := by
  apply sum_sign_adjacentInvariant_eq_zero n i
  intro p
  exact congrArg F (flagSubdivisionMap_internalFace_swap n i p)

/-- All internal facets cancel with their actual alternating boundary
coefficients, in every additive target. The external last facets remain
outside this statement. -/
theorem signed_internalFlagBoundary_sum_zero {A : Type*} [AddCommGroup A]
    (n : ℕ)
    (F : Fin (n+1) → C(StdSimplex ℝ (Fin (n+1)),StdSimplex ℝ (Fin (n+2))) → A) :
    (∑ p : Equiv.Perm (Fin (n+2)),∑ i : Fin (n+1),
      ((Equiv.Perm.sign p : ℤ) * (-1 : ℤ)^i.val) •
        F i ((flagSubdivisionMap (n+1) p).comp (simplexFaceMap n i.castSucc)))=0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have h := signed_internalFlagFace_sum_zero n i (fun a=>(-1 : ℤ)^i.val • F i a)
  simpa only [←mul_smul] using h

/-- Specialization to the actual coefficient generators of an actual
singular simplex: its signed internal flag facets cancel as chain maps. -/
theorem singular_internalFlagBoundary_sum_zero
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    (R : C) (X : TopCat.{w}) (n : ℕ)
    (σ : SimplexCategory.toTop.{w}.obj (SimplexCategory.mk (n+1)) ⟶ X) :
    (∑ p : Equiv.Perm (Fin (n+2)),∑ i : Fin (n+1),
      ((Equiv.Perm.sign p : ℤ) * (-1 : ℤ)^i.val) •
        (TopCat.toSSet.obj X).ιChainComplex
          (singularSimplexPrecompose X σ
            ((flagSubdivisionMap (n+1) p).comp (simplexFaceMap n i.castSucc))) :
        R ⟶ ((TopCat.toSSet.obj X).chainComplex R).X n)=0 :=
  signed_internalFlagBoundary_sum_zero n (fun _ a=>
    (TopCat.toSSet.obj X).ιChainComplex (singularSimplexPrecompose X σ a))

end DaisyRips
