/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.RelativeNormalization
import DaisyRips.Homology.BoundaryNormalizedQuotient
import DaisyRips.Homology.SimplexAcyclic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Subsingleton

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial

universe w v u

namespace DaisyRips

section GeneralCoefficients

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

/-- The library's ORDINARY relative simplicial homology of the actual
simplex/boundary pair is computed by its actual normalized quotient. -/
noncomputable def simplexBoundary_relativeNormalizationIso (n k : ℕ) :
    (SSet.boundary.{w} n).pair.homology R k ≅
      (boundaryNormalizedQuotient R n).homology k :=
  relativeNormalizationHomologyIso R (SSet.boundary n).pair k

/-- Actual ordinary relative simplex homology: one coefficient object in
top degree. No relative-normalization principle is assumed by the caller. -/
noncomputable def simplexBoundary_relativeHomologyTopIso (n : ℕ) :
    (SSet.boundary.{w} n).pair.homology R n ≅ R :=
  simplexBoundary_relativeNormalizationIso R n n ≪≫ boundaryNormalizedQuotientHomologyIso R n

/-- Actual ordinary relative homology of the simplex/boundary pair vanishes
in every other degree. This is an ordinary simplicial, not yet a Euclidean
singular, homology calculation. -/
theorem simplexBoundary_relativeHomology_isZero (n k : ℕ) (hk : k ≠ n) :
    IsZero ((SSet.boundary.{w} n).pair.homology R k) :=
  (boundaryNormalizedQuotientHomology_isZero R n k hk).of_iso
    (simplexBoundary_relativeNormalizationIso R n k)

/-- The actual long-exact-sequence connecting map is an isomorphism in
positive boundary degree because the actual full simplex is acyclic there.
Its inverse identifies ordinary boundary homology with ordinary relative
homology one degree higher. -/
noncomputable def simplexBoundary_positiveHomologyIsoRelative (n k : ℕ) (hk : k ≠ 0) :
    (SSet.boundary.{w} n : SSet).homology R k ≅
      (SSet.boundary n).pair.homology R (k + 1) :=
  ((SSet.boundary n).pair.shortExact_chainComplexShortComplex R).δIso (k + 1) k
    (by simp)
    (simplexHomology_isZero R n (k + 1) (by omega))
    (simplexHomology_isZero R n k hk) |>.symm

/-- Genuine ORDINARY simplicial homology of the boundary of a simplex:
H_k(∂Δ[k+1];R) is the coefficient object for k positive. This is not a claim
about singular homology of its realization or of a Euclidean sphere. -/
noncomputable def simplexBoundary_topPositiveHomologyIso (k : ℕ) (hk : k ≠ 0) :
    (SSet.boundary.{w} (k + 1) : SSet).homology R k ≅ R :=
  simplexBoundary_positiveHomologyIsoRelative R (k + 1) k hk ≪≫
    simplexBoundary_relativeHomologyTopIso R (k + 1)

theorem simplexBoundary_positiveHomology_isZero (n k : ℕ) (hk : k ≠ 0) (hkn : k + 1 ≠ n) :
    IsZero ((SSet.boundary.{w} n : SSet).homology R k) :=
  (simplexBoundary_relativeHomology_isZero R n (k + 1) hkn).of_iso
    (simplexBoundary_positiveHomologyIsoRelative R n k hk)

end GeneralCoefficients

/-- Genuine integral ordinary relative simplicial homology of the actual
standard simplex and its boundary, in universe zero. -/
noncomputable abbrev integralSimplexBoundaryRelativeHomology (n k : ℕ) : ModuleCat.{0} ℤ :=
  (SSet.boundary.{0} n).pair.homology (ModuleCat.of ℤ ℤ) k

noncomputable def integralSimplexBoundaryRelativeTopIso (n : ℕ) :
    integralSimplexBoundaryRelativeHomology n n ≅ ModuleCat.of ℤ ℤ :=
  simplexBoundary_relativeHomologyTopIso (ModuleCat.of ℤ ℤ) n

theorem integralSimplexBoundaryRelativeTop_rank (n : ℕ) :
    Module.rank ℤ (integralSimplexBoundaryRelativeHomology n n) = 1 :=
  (integralSimplexBoundaryRelativeTopIso n).toLinearEquiv.rank_eq.trans
    (CommSemiring.rank_self ℤ)

theorem integralSimplexBoundaryRelativeTop_finrank (n : ℕ) :
    Module.finrank ℤ (integralSimplexBoundaryRelativeHomology n n) = 1 :=
  (integralSimplexBoundaryRelativeTopIso n).toLinearEquiv.finrank_eq.trans
    (CommSemiring.finrank_self ℤ)

theorem integralSimplexBoundaryRelative_isZero (n k : ℕ) (hk : k ≠ n) :
    IsZero (integralSimplexBoundaryRelativeHomology n k) :=
  simplexBoundary_relativeHomology_isZero (ModuleCat.of ℤ ℤ) n k hk

theorem integralSimplexBoundaryRelative_rank_zero (n k : ℕ) (hk : k ≠ n) :
    Module.rank ℤ (integralSimplexBoundaryRelativeHomology n k) = 0 := by
  let : Subsingleton (integralSimplexBoundaryRelativeHomology n k) :=
    ModuleCat.subsingleton_of_isZero (integralSimplexBoundaryRelative_isZero n k hk)
  exact rank_subsingleton' ℤ _

/-- The actual ordinary simplicial homology object of ∂Δ[n], with integral
coefficients. It is not defined from any proposed sphere count. -/
noncomputable abbrev integralSimplicialBoundaryHomology (n k : ℕ) : ModuleCat.{0} ℤ :=
  (SSet.boundary.{0} n : SSet).homology (ModuleCat.of ℤ ℤ) k

noncomputable def integralSimplicialBoundaryTopIso (k : ℕ) (hk : k ≠ 0) :
    integralSimplicialBoundaryHomology (k + 1) k ≅ ModuleCat.of ℤ ℤ :=
  simplexBoundary_topPositiveHomologyIso (ModuleCat.of ℤ ℤ) k hk

theorem integralSimplicialBoundaryTop_rank (k : ℕ) (hk : k ≠ 0) :
    Module.rank ℤ (integralSimplicialBoundaryHomology (k + 1) k) = 1 :=
  (integralSimplicialBoundaryTopIso k hk).toLinearEquiv.rank_eq.trans
    (CommSemiring.rank_self ℤ)

theorem integralSimplicialBoundaryTop_finrank (k : ℕ) (hk : k ≠ 0) :
    Module.finrank ℤ (integralSimplicialBoundaryHomology (k + 1) k) = 1 :=
  (integralSimplicialBoundaryTopIso k hk).toLinearEquiv.finrank_eq.trans
    (CommSemiring.finrank_self ℤ)

theorem integralSimplicialBoundary_positive_isZero
    (n k : ℕ) (hk : k ≠ 0) (hkn : k + 1 ≠ n) :
    IsZero (integralSimplicialBoundaryHomology n k) :=
  simplexBoundary_positiveHomology_isZero (ModuleCat.of ℤ ℤ) n k hk hkn

theorem integralSimplicialBoundary_positive_rank_zero
    (n k : ℕ) (hk : k ≠ 0) (hkn : k + 1 ≠ n) :
    Module.rank ℤ (integralSimplicialBoundaryHomology n k) = 0 := by
  let : Subsingleton (integralSimplicialBoundaryHomology n k) :=
    ModuleCat.subsingleton_of_isZero (integralSimplicialBoundary_positive_isZero n k hk hkn)
  exact rank_subsingleton' ℤ _

end DaisyRips
