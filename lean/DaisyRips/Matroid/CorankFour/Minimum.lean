/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankFour.Candidate
import DaisyRips.Matroid.CorankFour.Loss
import DaisyRips.Matroid.FixedGirthSpecialization

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

/-- Strict fixed-girth comparison at the stated large-cap threshold. -/
theorem matroidSphereCount_corank_four_large_candidate_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 4) (g : ℕ) (hg : 4 ≤ g)
    (hgirth : matroidGirth M = (g:ℕ∞)) (h₁ : 14 ≤ matroidCorankFourCap M) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankFourCandidate M.E.toFinset.card g)) : ℚ) <
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) := by
  have h := matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 3 (by simp [hr]) g hg hgirth
  refine lt_of_le_of_ne h.1 ?_
  intro he
  have hcapEq := (matroidCorankFour_cap_three_iff_candidate_groundIso
    M hr g (by omega) hgirth).mpr (h.2.mp he.symm)
  change matroidCorankFourCap M = 3 at hcapEq
  omega

/-- At every cap greater than three, the actual sphere count strictly
exceeds the fixed-ground-size, fixed-girth candidate value. -/
theorem matroidSphereCount_corank_four_candidate_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 4) (g : ℕ) (hg : 4 ≤ g)
    (hgirth : matroidGirth M = (g:ℕ∞)) (hcap : 3 < matroidCorankFourCap M) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankFourCandidate M.E.toFinset.card g)) : ℚ) <
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) := by
  have h := matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 3 (by simp [hr]) g hg hgirth
  refine lt_of_le_of_ne h.1 ?_
  intro he
  have hcapEq := (matroidCorankFour_cap_three_iff_candidate_groundIso
    M hr g (by omega) hgirth).mpr (h.2.mp he.symm)
  change matroidCorankFourCap M = 3 at hcapEq
  omega

/-- In corank four and girth at least four, the candidate minimizes the
actual sphere count, with equality exactly up to ground isomorphism. -/
theorem matroidSphereCount_corank_four_candidate_iso_minimum_all_caps {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 4)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankFourCandidate M.E.toFinset.card g)) : ℚ) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankFourCandidate M.E.toFinset.card g)) : ℚ) ↔
      Nonempty (MatroidGroundIso M (matroidCorankFourCandidate M.E.toFinset.card g))) := by
  exact matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 3 (by simp [hr]) g hg hG

/-- The same strict comparison holds for the integral third homology rank. -/
theorem matroidScaleTwoRipsIntegralH3_finrank_corank_four_candidate_strict
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 4)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞))
    (hcap : 3 < matroidCorankFourCap M) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankFourCandidate M.E.toFinset.card g))))) : ℚ) <
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_four_candidate_strict M hr g hg hG hcap

/-- Unconditional corank-four fixed-girth optimality and equality for
the actual integral third homology rank of the scale-two Rips realization. -/
theorem matroidScaleTwoRipsIntegralH3_finrank_corank_four_candidate_iso_minimum_all_caps
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 4)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankFourCandidate M.E.toFinset.card g))))) : ℚ) ≤
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) ∧
    ((Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankFourCandidate M.E.toFinset.card g))))) : ℚ) ↔
      Nonempty (MatroidGroundIso M (matroidCorankFourCandidate M.E.toFinset.card g))) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_four_candidate_iso_minimum_all_caps M hr g hg hG

end
end DaisyRips
