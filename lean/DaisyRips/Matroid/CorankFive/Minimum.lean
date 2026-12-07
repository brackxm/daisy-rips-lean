/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankFive.Candidate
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
theorem matroidSphereCount_corank_five_large_candidate_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=5)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hA : 32≤matroidCorankFiveCap M) :
    (explicitGlobalSphereCount (matroidIndependenceFamily
      (matroidCorankFiveCandidate M.E.toFinset.card g)):ℚ) <
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
  have h := matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 4 (by simp [hr]) g hg hG
  refine lt_of_le_of_ne h.1 ?_
  intro he
  have hcapEq := (matroidCorankFive_cap_four_iff_candidate_groundIso
    M hr g (by omega) hG).mpr (h.2.mp he.symm)
  change matroidCorankFiveCap M = 4 at hcapEq
  omega

/-- Strict comparison holds at every cap above the uniform equality cap. -/
theorem matroidSphereCount_corank_five_candidate_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=5)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hcap : 4<matroidCorankFiveCap M) :
    (explicitGlobalSphereCount (matroidIndependenceFamily
      (matroidCorankFiveCandidate M.E.toFinset.card g)):ℚ) <
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
  have h := matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 4 (by simp [hr]) g hg hG
  refine lt_of_le_of_ne h.1 ?_
  intro he
  have hcapEq := (matroidCorankFive_cap_four_iff_candidate_groundIso
    M hr g (by omega) hG).mpr (h.2.mp he.symm)
  change matroidCorankFiveCap M = 4 at hcapEq
  omega

/-- Unconditional corank-five fixed-girth sphere-count minimum. Equality
is characterized by an actual ground isomorphism to the uniform/free
candidate, with no extra cap or class hypothesis. -/
theorem matroidSphereCount_corank_five_candidate_iso_minimum_all_caps {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=5)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞)) :
    (explicitGlobalSphereCount (matroidIndependenceFamily
      (matroidCorankFiveCandidate M.E.toFinset.card g)):ℚ) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily
        (matroidCorankFiveCandidate M.E.toFinset.card g)):ℚ) ↔
      Nonempty (MatroidGroundIso M (matroidCorankFiveCandidate M.E.toFinset.card g))) := by
  exact matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ M 4 (by simp [hr]) g hg hG

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_five_candidate_strict
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=5)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hcap : 4<matroidCorankFiveCap M) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankFiveCandidate M.E.toFinset.card g))))) : ℚ) <
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_five_candidate_strict M hr g hg hG hcap

/-- The same unconditional minimum and exact isomorphism criterion hold
for the actual integral third homology rank of the scale-two Rips space. -/
theorem matroidScaleTwoRipsIntegralH3_finrank_corank_five_candidate_iso_minimum_all_caps
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=5)
    (g : ℕ) (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞)) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankFiveCandidate M.E.toFinset.card g))))) : ℚ) ≤
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) ∧
    ((Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankFiveCandidate M.E.toFinset.card g))))) : ℚ) ↔
      Nonempty (MatroidGroundIso M (matroidCorankFiveCandidate M.E.toFinset.card g))) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_five_candidate_iso_minimum_all_caps M hr g hg hG

end
end DaisyRips
