/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SmallSubdivisionQuotient
import DaisyRips.Homology.IntegralChainSmallness
import DaisyRips.Topology.LocallyNilpotentHomotopy

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DaisyRips

variable (X : TopCat.{0}) (U V : Set X)

theorem integralQuotientSubdivision_apply_projection (n : ℕ)
    (c : (integralSingularChains X).X n) :
    ((quotientSignedSubdivisionChainMap (ModuleCat.of ℤ ℤ) X U V).f n).hom
        (((smallSubdivisionQuotientπ (ModuleCat.of ℤ ℤ) X U V).f n).hom c) =
      ((smallSubdivisionQuotientπ (ModuleCat.of ℤ ℤ) X U V).f n).hom
        ((signedSubdivisionDegree (ModuleCat.of ℤ ℤ) X n).hom c) := by
  have h := congrArg (fun f => f.hom c)
    (quotientSignedSubdivisionDegree_comp (ModuleCat.of ℤ ℤ) X U V n)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h

theorem integralQuotientSubdivision_iterate_projection (n k : ℕ)
    (c : (integralSingularChains X).X n) :
    (((quotientSignedSubdivisionChainMap (ModuleCat.of ℤ ℤ) X U V).f n).hom ^ k)
        (((smallSubdivisionQuotientπ (ModuleCat.of ℤ ℤ) X U V).f n).hom c) =
      ((smallSubdivisionQuotientπ (ModuleCat.of ℤ ℤ) X U V).f n).hom
        (integralSubdivisionIterate X n k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, integralQuotientSubdivision_apply_projection,
      ih, integralSubdivisionIterate_succ]

/-- Every ACTUAL quotient chain is killed by some power of its ACTUAL
subdivision. Finite support and geometric eventual smallness were proved,
and quotient representatives exist because its actual projection is epi. -/
theorem integralQuotientSubdivision_locallyNilpotent
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (n : ℕ) (x : (smallSubdivisionQuotient (ModuleCat.of ℤ ℤ) X U V).X n) :
    ∃ k : ℕ,
      (((quotientSignedSubdivisionChainMap (ModuleCat.of ℤ ℤ) X U V).f n).hom ^ k) x = 0 := by
  let p := smallSubdivisionQuotientπ (ModuleCat.of ℤ ℤ) X U V
  let : Epi (p.f n) := smallSubdivisionQuotientπ_f_epi (ModuleCat.of ℤ ℤ) X U V n
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective (p.f n)).mp inferInstance x
  change (p.f n).hom c = x at hc
  obtain ⟨k,b,hb⟩ := integralSingularChain_eventually_small X U V hU hV hcover n c
  change ((smallSubdivisionInclusion (ModuleCat.of ℤ ℤ) X U V).f n).hom b =
    integralSubdivisionIterate X n k c at hb
  refine ⟨k, ?_⟩
  rw [←hc]
  change (((quotientSignedSubdivisionChainMap (ModuleCat.of ℤ ℤ) X U V).f n).hom ^ k)
    (((smallSubdivisionQuotientπ (ModuleCat.of ℤ ℤ) X U V).f n).hom c) = 0
  rw [integralQuotientSubdivision_iterate_projection, ←hb]
  have h := congrArg (fun f => f.hom b)
    (smallSubdivisionQuotient_condition (ModuleCat.of ℤ ℤ) X U V n)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using h

/-- Vanishing of the genuine quotient homology, including degree zero. -/
theorem integralSmallSingularQuotient_homology_isZero
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    IsZero ((smallSubdivisionQuotient (ModuleCat.of ℤ ℤ) X U V).homology n) :=
  isZero_homology_of_locallyNilpotentHomotopy
    (quotientSignedSubdivisionChainMap (ModuleCat.of ℤ ℤ) X U V)
    (quotientSignedSubdivisionHomotopy (ModuleCat.of ℤ ℤ) X U V)
    (integralQuotientSubdivision_locallyNilpotent X U V hU hV hcover) n

theorem integralSmallSingularQuotient_shortExact :
    (ShortComplex.cokernelSequence (smallSubdivisionInclusion (ModuleCat.of ℤ ℤ) X U V)).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := smallSingularToAll_mono (ModuleCat.of ℤ ℤ) X U V

/-- ACTUAL integral small-to-all comparison for two open sets covering an
arbitrary universe-zero topological space. No excision or finite-chain
principle is supplied as a hypothesis. -/
theorem smallSingularToAll_integral_quasiIso
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    QuasiIso (smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) := by
  let S := ShortComplex.cokernelSequence (smallSubdivisionInclusion (ModuleCat.of ℤ ℤ) X U V)
  have hS : S.ShortExact := integralSmallSingularQuotient_shortExact X U V
  change QuasiIso S.f
  refine ⟨fun n => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hnext : IsZero (S.X₃.homology (n+1)) :=
    integralSmallSingularQuotient_homology_isZero X U V hU hV hcover (n+1)
  have hnow : IsZero (S.X₃.homology n) :=
    integralSmallSingularQuotient_homology_isZero X U V hU hV hcover n
  let : Mono (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₁ (n+1) n rfl).mono_g (hnext.eq_of_src _ 0)
  let : Epi (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₂ n).epi_f (hnow.eq_of_tgt _ 0)
  exact isIso_of_mono_of_epi _

/-- Genuine integral homology of all chains is computed by actual small
chains for the open cover, in every degree. -/
noncomputable def smallSingularIntegralHomologyComparisonIso
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    (smallSingularChainComplex (ModuleCat.of ℤ ℤ) X U V).homology n ≅
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) := by
  let f := smallSingularToAll (ModuleCat.of ℤ ℤ) X U V
  have hiso : IsIso (HomologicalComplex.homologyMap f n) :=
    (quasiIsoAt_iff_isIso_homologyMap f n).mp
      ((smallSingularToAll_integral_quasiIso X U V hU hV hcover).quasiIsoAt n)
  exact @asIso _ _ _ _ (HomologicalComplex.homologyMap f n) hiso

end DaisyRips
