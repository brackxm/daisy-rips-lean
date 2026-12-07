/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThirteen.Candidate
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
theorem matroidSphereCount_corank_thirteen_uniform_candidate_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=13)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hA : 72≤matroidCorankThirteenCap M) :
    (explicitGlobalSphereCount (matroidIndependenceFamily
      (matroidCorankThirteenCandidate M.E.toFinset.card g)):ℚ) <
    (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
  have h := matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 12 (by simp [hr]) g hg hG
  refine lt_of_le_of_ne h.1 ?_
  intro he
  have hcapEq := (matroidCorankThirteen_cap_twelve_iff_candidate_groundIso
    M hr g (by omega) hG).mpr (h.2.mp he.symm)
  change matroidCorankThirteenCap M = 12 at hcapEq
  omega

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_thirteen_uniform_candidate_strict
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=13)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hA : 72≤matroidCorankThirteenCap M) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankThirteenCandidate M.E.toFinset.card g))))) : ℚ) <
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_thirteen_uniform_candidate_strict M hr g hg hG hA

/-- The corank-thirteen minimum over every cap, with equality exactly
up to ground isomorphism to the literal uniform/free candidate. -/
theorem matroidSphereCount_corank_thirteen_candidate_iso_minimum_all_caps {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=13)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞)) :
    let b := explicitGlobalSphereCount (matroidIndependenceFamily M)
    let bstar := explicitGlobalSphereCount
      (matroidIndependenceFamily (matroidCorankThirteenCandidate M.E.toFinset.card g))
    (bstar:ℚ) ≤ (b:ℚ) ∧
      ((b:ℚ) = (bstar:ℚ) ↔ Nonempty (MatroidGroundIso M
        (matroidCorankThirteenCandidate M.E.toFinset.card g))) := by
  exact matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 12 (by simp [hr]) g hg hG

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_thirteen_candidate_iso_minimum_all_caps
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=13)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞)) :
    let Mstar := matroidCorankThirteenCandidate M.E.toFinset.card g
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
  exact matroidSphereCount_corank_thirteen_candidate_iso_minimum_all_caps M hr g hg hG

end
end DaisyRips
