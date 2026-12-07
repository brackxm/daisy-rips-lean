/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.IntegralSingularChains

open CategoryTheory CategoryTheory.Limits Convexity
open scoped BigOperators

namespace DaisyRips

/-- The actual generator expansion of a single subdivision, evaluated at 1. -/
theorem integralSubdivision_generator (X : TopCat.{0}) (n : ℕ)
    (s : integralSingularSimplex X n) :
    signedSubdivisionDegree (ModuleCat.of ℤ ℤ) X n (integralSingularGenerator X n s) =
      ∑ p : Equiv.Perm (Fin (n+1)), ((p.sign : ℤˣ) : ℤ) •
        integralSingularGenerator X n
          (singularSimplexPrecompose X s.down (flagSubdivisionMap n p)) := by
  have h := ι_signedSubdivisionDegree (ModuleCat.of ℤ ℤ) X n s
  have h' := congrArg (fun f => f.hom 1) h
  change (signedSubdivisionDegree (ModuleCat.of ℤ ℤ) X n).hom
    (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s).hom 1) =
      ∑ p : Equiv.Perm (Fin (n+1)), ((p.sign : ℤˣ) : ℤ) •
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ)
          (singularSimplexPrecompose X s.down (flagSubdivisionMap n p))).hom 1
  have heval (f : ℤ →ₗ[ℤ] (integralSingularChains X).X n) (a : ℤ) :
      (a • f) 1 = a • f 1 :=
    map_zsmul (LinearMap.evalAddMonoidHom (1 : ℤ)) a f
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, signedFlagGenerator,
    ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, heval] using h'

theorem singularSimplexPrecompose_id (X : TopCat.{0}) (n : ℕ)
    (s : integralSingularSimplex X n) :
    singularSimplexPrecompose X s.down (ContinuousMap.id _) = s := by
  apply ULift.ext
  rfl

theorem singularSimplexPrecompose_comp_same (X : TopCat.{0}) (n : ℕ)
    (s : integralSingularSimplex X n)
    (a b : C(StdSimplex ℝ (Fin (n+1)), StdSimplex ℝ (Fin (n+1)))) :
    singularSimplexPrecompose X (singularSimplexPrecompose X s.down a).down b =
      singularSimplexPrecompose X s.down (a.comp b) := rfl

/-- If every actual flag word of a fixed depth lands in a submodule, then
that same power of the actual signed subdivision sends the generator there.
The induction uses the genuine signed expansion, including its coefficients. -/
theorem integralSubdivisionIterate_generator_mem (X : TopCat.{0}) (n k : ℕ)
    (P : Submodule ℤ ((integralSingularChains X).X n))
    (s : integralSingularSimplex X n)
    (h : ∀ l : List (Equiv.Perm (Fin (n+1))), l.length = k →
      integralSingularGenerator X n
        (singularSimplexPrecompose X s.down (iteratedFlagMap n l)) ∈ P) :
    integralSubdivisionIterate X n k (integralSingularGenerator X n s) ∈ P := by
  classical
  induction k generalizing s with
  | zero =>
    simpa only [iteratedFlagMap, singularSimplexPrecompose_id,
      integralSubdivisionIterate_zero] using h [] rfl
  | succ k ih =>
    rw [integralSubdivisionIterate_succ, integralSubdivision_generator, map_sum]
    apply P.sum_mem
    intro p _
    rw [map_zsmul]
    apply P.toAddSubgroup.zsmul_mem
    apply ih
    intro l hl
    have hh := h (p :: l) (by simp only [List.length_cons, hl])
    simpa only [iteratedFlagMap, singularSimplexPrecompose_comp_same] using hh

/-- A genuine small singular generator belongs to the range of the actual
small-chain inclusion as a linear map. -/
theorem integralSmallSingularGenerator_mem_range (X : TopCat.{0})
    (U V : Set X) (n : ℕ) (s : integralSingularSimplex X n)
    (hs : s ∈ (smallSingularSubset X U V).obj (Opposite.op (SimplexCategory.mk n))) :
    integralSingularGenerator X n s ∈
      LinearMap.range ((smallSingularToAll (ModuleCat.of ℤ ℤ) X U V).f n).hom := by
  obtain ⟨g, hg⟩ := smallSingularGenerator_lifts (ModuleCat.of ℤ ℤ) X U V n s hs
  refine ⟨g 1, ?_⟩
  exact congrArg (fun f => f.hom 1) hg

/-- Eventual smallness of every actual integral singular chain for an actual
open two-set cover. Finite support comes from the genuine coproduct, and the
uniform depth comes from the actual flag-mesh and locality theorems. -/
theorem integralSingularChain_eventually_small (X : TopCat.{0})
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (n : ℕ) (c : (integralSingularChains X).X n) :
    ∃ k : ℕ, ∃ b : (smallSingularChainComplex (ModuleCat.of ℤ ℤ) X U V).X n,
      (smallSingularToAll (ModuleCat.of ℤ ℤ) X U V).f n b =
        integralSubdivisionIterate X n k c := by
  classical
  obtain ⟨a, ha⟩ := integralSingularChain_exists_finite_expansion X n c
  obtain ⟨k, hk⟩ := finiteSingularSimplex_flag_depth X n a.support
    (fun s : integralSingularSimplex X n => s.down) U V hU hV hcover
  refine ⟨k, ?_⟩
  let P := LinearMap.range ((smallSingularToAll (ModuleCat.of ℤ ℤ) X U V).f n).hom
  change integralSubdivisionIterate X n k c ∈ P
  rw [ha, map_sum]
  apply P.sum_mem
  intro s hs
  rw [map_zsmul]
  apply P.toAddSubgroup.zsmul_mem
  apply integralSubdivisionIterate_generator_mem X n k P s
  intro l hl
  exact integralSmallSingularGenerator_mem_range X U V n _ (hk s hs l hl)

end DaisyRips
