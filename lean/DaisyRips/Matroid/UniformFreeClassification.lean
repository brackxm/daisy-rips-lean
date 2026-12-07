/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.UniformFreeRepresentative

open Set Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β

private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

theorem matroidCorankTwo_girth_add_one_le_ground_card {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) (g : ℕ) (hG : matroidGirth M = (g : ℕ∞)) :
    g + 1 ≤ M.E.toFinset.card := by
  have hn := matroidCorankTwo_ground_eq_loops_add_cap_add_girth M hr g hG
  have hp := matroidMaxParallelClassSize_rank_two_pos M✶ hr
  omega

/-- Actual equality data constructs an actual ground isomorphism to the literal
uniform/free direct sum, even when the original ambient ground is proper. -/
def matroidCorankTwoProfile_groundIso {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) (g : ℕ) (hg : 1 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞)) (hprof : matroidCorankTwoReferenceProfile M g) :
    MatroidGroundIso M (matroidUniformFreeRepresentative M.E.toFinset.card g) := by
  let n := M.E.toFinset.card
  let K := matroidRankTwoLoopRepresentative (g + 1) (n - g - 1)
  have hcap := (matroidCorankTwo_cap_one_iff_reference_profile M hr g hG).mpr hprof
  have hrel := matroidCorankTwo_ground_eq_loops_add_cap_add_girth M hr g hG
  rw [hcap] at hrel
  have hground : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hP : (M✶.E \ M✶.loops).ncard = (K.E \ K.loops).ncard := by
    rw [matroidRankTwoLoopRepresentative_nonloop_ncard]
    rw [Set.ncard_sdiff M✶.loops_subset_ground]
    simp only [Set.ncard_eq_toFinset_card']
    rw [hground]
    omega
  have hL : M✶.loops.ncard = K.loops.ncard := by
    rw [matroidRankTwoLoopRepresentative_loop_ncard, Set.ncard_eq_toFinset_card']
    exact hprof.1
  have e := matroidRankTwoSingleton_groundIso M✶ K hr
    (matroidRankTwoLoopRepresentative_eRank _ _ (by omega)) hcap
    (matroidRankTwoLoopRepresentative_cap_one _ _ (by omega)) hP hL
  have ed := e.dual
  have heq : K✶ = matroidUniformFreeRepresentative n g := by
    dsimp only [K]
    rw [← matroidUniformFreeRepresentative_dual n g hg, Matroid.dual_dual]
  rw [Matroid.dual_dual, heq] at ed
  exact ed

/-- The equality profile is equivalent to a GENUINE ground-map isomorphism.
The reverse implication uses transported dual nonloop-pair independence. -/
theorem matroidCorankTwo_profile_iff_uniformFree_iso {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) (g : ℕ) (hg : 1 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞)) :
    matroidCorankTwoReferenceProfile M g ↔
      Nonempty (MatroidGroundIso M (matroidUniformFreeRepresentative M.E.toFinset.card g)) := by
  constructor
  · intro hprof
    exact ⟨matroidCorankTwoProfile_groundIso M hr g hg hG hprof⟩
  · rintro ⟨e⟩
    have hp : matroidNonloopPairsIndependent (matroidUniformFreeRepresentative M.E.toFinset.card g)✶ := by
      rw [matroidUniformFreeRepresentative_dual _ g hg]
      exact matroidRankTwoLoopRepresentative_nonloopPairs _ _
    have hcap := matroidNonloopPairs_capOne M✶ hr (e.dual.nonloopPairs_of_target hp)
    exact (matroidCorankTwo_cap_one_iff_reference_profile M hr g hG).mp hcap

theorem matroidSphereCount_corank_two_uniformFree_minimum {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    (explicitGlobalSphereCount (matroidIndependenceFamily
      (matroidUniformFreeRepresentative M.E.toFinset.card g)) : ℚ) ≤
        (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
      ((explicitGlobalSphereCount (matroidIndependenceFamily
        (matroidUniformFreeRepresentative M.E.toFinset.card g)) : ℚ) =
        (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ↔
        Nonempty (MatroidGroundIso M (matroidUniformFreeRepresentative M.E.toFinset.card g))) := by
  rw [matroidUniformFreeRepresentative_sphere_value _ g hg
    (matroidCorankTwo_girth_add_one_le_ground_card M hr g hG)]
  have h := matroidSphereCount_corank_two_global_minimum M hr g hg hG
  exact ⟨h.1, h.2.trans (matroidCorankTwo_profile_iff_uniformFree_iso M hr g (by omega) hG)⟩

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_two_uniformFree_minimum
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily
        (matroidUniformFreeRepresentative M.E.toFinset.card g))))) : ℚ) ≤
        (Module.finrank ℤ (integralSingularHomology 3
          (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) ∧
      ((Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
        (scaleTwoRipsComplex (matroidIndependenceFamily
          (matroidUniformFreeRepresentative M.E.toFinset.card g))))) : ℚ) =
        (Module.finrank ℤ (integralSingularHomology 3
          (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) ↔
        Nonempty (MatroidGroundIso M (matroidUniformFreeRepresentative M.E.toFinset.card g))) := by
  rw [matroidUniformFreeRepresentative_integralH3_finrank_value _ g hg
    (matroidCorankTwo_girth_add_one_le_ground_card M hr g hG)]
  have h := matroidScaleTwoRipsIntegralH3_finrank_corank_two_global_minimum M hr g hg hG
  exact ⟨h.1, h.2.trans (matroidCorankTwo_profile_iff_uniformFree_iso M hr g (by omega) hG)⟩

end

end DaisyRips
