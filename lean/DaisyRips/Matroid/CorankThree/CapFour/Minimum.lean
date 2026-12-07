/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.Candidate

open Finset
open scoped Classical Matroid
namespace DaisyRips
noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

/-- Strict fixed-girth cap-four comparison. All class profiles, pair budgets,
cost signs and positive gap certificates are discharged from actual data. -/
theorem matroidSphereCount_corank_three_cap_four_reference_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 4≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hn : M.E.toFinset.card=M✶.loops.toFinset.card+g+4) :
    corankThreeCandidateValue M.E.toFinset.card g <
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
  obtain ⟨hsize,hcap⟩:=matroidDualRankThree_cap_four_of_girth M hr g hg hn hgir
  obtain ⟨ht,htd,hm⟩:=matroidCapFour_class_profile M✶ hr hcap
  have hground : M✶.E.toFinset=M.E.toFinset := Set.toFinset_congr M.dual_ground
  rw [hground] at hm
  have hmass : matroidClassTypeCount M✶ 1+2*matroidClassTypeCount M✶ 2+
      3*matroidClassTypeCount M✶ 3=g+4 := by omega
  have hcomp:=matroidSphereCount_dual_rank_three_cap_four_comparisons M hr hsize hcap
  have hmixed : corankThreeCapFourMixedBound M.E.toFinset.card M✶.loops.toFinset.card
      (matroidClassTypeCount M✶ 1) (matroidClassTypeCount M✶ 2) (matroidClassTypeCount M✶ 3) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
    have h:=hcomp.1
    rw [matroidPairBaseline_cap_four_profile M hr hcap] at h
    exact h
  rcases corankThreeCapFour_profile_reference_strict M.E.toFinset.card M✶.loops.toFinset.card g
    (matroidClassTypeCount M✶ 1) (matroidClassTypeCount M✶ 2) (matroidClassTypeCount M✶ 3)
    hg hn hmass ht htd with hs | ⟨ht0,hs⟩
  · exact hs.trans_le hmixed
  · have hsingle : corankThreeCapFourSingletonBound M.E.toFinset.card M✶.loops.toFinset.card
        (matroidClassTypeCount M✶ 1) (matroidClassTypeCount M✶ 2) ≤
        (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
      have h:=hcomp.2.1
      rw [matroidPairBaseline_cap_four_profile M hr hcap,ht0] at h
      change corankThreePairProfileValue _ _ _ _ 0+
        (weightedLineDelta1111 _ _-(weightedLineDelta1111 _ _-6*weightedLineDelta211 _ _))/6*
          ((matroidClassTypeCount M✶ 1).choose 2:ℚ) ≤ _ at h
      unfold corankThreeCapFourSingletonBound
      convert h using 1; ring
    exact hs.trans_le hsingle

theorem matroidSphereCount_corank_three_cap_four_candidate_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 4≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hn : M.E.toFinset.card=M✶.loops.toFinset.card+g+4) :
    (explicitGlobalSphereCount (matroidIndependenceFamily
      (matroidCorankThreeCandidate M.E.toFinset.card g)):ℚ) <
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
  rw [matroidCorankThreeCandidate_sphere_value _ _ (by omega) (by omega)]
  exact matroidSphereCount_corank_three_cap_four_reference_strict M hr g hg hgir hn

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_three_cap_four_candidate_strict
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 4≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hn : M.E.toFinset.card=M✶.loops.toFinset.card+g+4) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g))))):ℚ) <
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))):ℚ) := by
  rw [matroidCorankThreeCandidate_integralH3_finrank_value _ _ (by omega) (by omega),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
      (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_corank_three_cap_four_reference_strict M hr g hg hgir hn

end
end DaisyRips
