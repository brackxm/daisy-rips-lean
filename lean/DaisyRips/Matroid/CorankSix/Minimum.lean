/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankSix.Candidate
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
theorem matroidSphereCount_corank_six_uniform_candidate_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=6)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hlarge : 64≤matroidCorankSixCap M) :
    (explicitGlobalSphereCount (matroidIndependenceFamily
      (matroidCorankSixCandidate M.E.toFinset.card g)):ℚ) <
    (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
  have h := matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 5 (by simp [hr]) g hg hG
  refine lt_of_le_of_ne h.1 ?_
  intro he
  have hcapEq := (matroidCorankSix_cap_five_iff_candidate_groundIso
    M hr g (by omega) hG).mpr (h.2.mp he.symm)
  change matroidCorankSixCap M = 5 at hcapEq
  omega

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_six_uniform_candidate_strict
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=6)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞)) (hlarge : 64≤matroidCorankSixCap M) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankSixCandidate M.E.toFinset.card g))))) : ℚ) <
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_six_uniform_candidate_strict M hr g hg hG hlarge

/-- Strict fixed-girth comparison whenever the cap exceeds five. -/
theorem matroidSphereCount_corank_six_candidate_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=6)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hcap : 5<matroidCorankSixCap M) :
    (explicitGlobalSphereCount (matroidIndependenceFamily
      (matroidCorankSixCandidate M.E.toFinset.card g)):ℚ) <
    (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
  have h := matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 5 (by simp [hr]) g hg hG
  refine lt_of_le_of_ne h.1 ?_
  intro he
  have hcapEq := (matroidCorankSix_cap_five_iff_candidate_groundIso
    M hr g (by omega) hG).mpr (h.2.mp he.symm)
  change matroidCorankSixCap M = 5 at hcapEq
  omega

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_six_candidate_strict
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=6)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞)) (hcap : 5<matroidCorankSixCap M) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankSixCandidate M.E.toFinset.card g))))) : ℚ) <
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_six_candidate_strict M hr g hg hG hcap

/-- Corank-six fixed-girth sphere-count minimum at every cap.
Equality is characterized by an actual ground isomorphism to the
uniform/free candidate. -/
theorem matroidSphereCount_corank_six_candidate_iso_minimum_all_caps {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=6)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞)) :
    (explicitGlobalSphereCount (matroidIndependenceFamily
      (matroidCorankSixCandidate M.E.toFinset.card g)):ℚ) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily
        (matroidCorankSixCandidate M.E.toFinset.card g)):ℚ) ↔
      Nonempty (MatroidGroundIso M (matroidCorankSixCandidate M.E.toFinset.card g))) := by
  exact matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 5 (by simp [hr]) g hg hG

/-- The same minimum and exact isomorphism criterion hold
for the actual integral third homology rank of the scale-two Rips space. -/
theorem matroidScaleTwoRipsIntegralH3_finrank_corank_six_candidate_iso_minimum_all_caps
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=6)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞)) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankSixCandidate M.E.toFinset.card g))))) : ℚ) ≤
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) ∧
    ((Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankSixCandidate M.E.toFinset.card g))))) : ℚ) ↔
      Nonempty (MatroidGroundIso M (matroidCorankSixCandidate M.E.toFinset.card g))) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_six_candidate_iso_minimum_all_caps M hr g hg hG

end
end DaisyRips
