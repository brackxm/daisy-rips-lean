/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankNine.Candidate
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
theorem matroidSphereCount_corank_nine_uniform_candidate_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=9)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hA : 64≤matroidCorankNineCap M) :
    (explicitGlobalSphereCount (matroidIndependenceFamily
      (matroidCorankNineCandidate M.E.toFinset.card g)):ℚ) <
    (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
  have h := matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 8 (by simp [hr]) g hg hG
  refine lt_of_le_of_ne h.1 ?_
  intro he
  have hcapEq := (matroidCorankNine_cap_eight_iff_candidate_groundIso
    M hr g (by omega) hG).mpr (h.2.mp he.symm)
  change matroidCorankNineCap M = 8 at hcapEq
  omega

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_nine_uniform_candidate_strict
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=9)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hA : 64≤matroidCorankNineCap M) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankNineCandidate M.E.toFinset.card g))))) : ℚ) <
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_nine_uniform_candidate_strict M hr g hg hG hA

/-- The corank-nine minimum over every cap, with equality exactly
up to ground isomorphism to the literal uniform/free candidate. -/
theorem matroidSphereCount_corank_nine_candidate_iso_minimum_all_caps {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=9)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞)) :
    let b := explicitGlobalSphereCount (matroidIndependenceFamily M)
    let bstar := explicitGlobalSphereCount
      (matroidIndependenceFamily (matroidCorankNineCandidate M.E.toFinset.card g))
    (bstar:ℚ) ≤ (b:ℚ) ∧
      ((b:ℚ) = (bstar:ℚ) ↔ Nonempty (MatroidGroundIso M
        (matroidCorankNineCandidate M.E.toFinset.card g))) := by
  exact matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 8 (by simp [hr]) g hg hG

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_nine_candidate_iso_minimum_all_caps
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=9)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞)) :
    let Mstar := matroidCorankNineCandidate M.E.toFinset.card g
    let h := Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M))))
    let hstar := Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily Mstar))))
    (hstar:ℚ) ≤ (h:ℚ) ∧ ((h:ℚ) = (hstar:ℚ) ↔ Nonempty (MatroidGroundIso M Mstar)) := by
  dsimp only
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
      (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_nine_candidate_iso_minimum_all_caps M hr g hg hG

end
end DaisyRips
