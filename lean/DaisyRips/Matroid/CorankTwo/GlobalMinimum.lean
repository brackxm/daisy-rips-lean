/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CrossLoopComparison

open Finset Set Multiset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Factual equality data, without assuming any uniform/free realization or
matroid-isomorphism classification. -/
def matroidCorankTwoReferenceProfile {α : Type*} [Fintype α] (M : Matroid α) (g : ℕ) : Prop :=
  M✶.loops.toFinset.card = M.E.toFinset.card - g - 1 ∧
    matroidParallelClassSizeParts M✶ = Multiset.replicate (g + 1) 1

theorem matroidCorankTwo_cap_one_iff_reference_profile {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) (g : ℕ) (hG : matroidGirth M = (g : ℕ∞)) :
    matroidMaxParallelClassSize M✶ = 1 ↔ matroidCorankTwoReferenceProfile M g := by
  have hn := matroidCorankTwo_ground_eq_loops_add_cap_add_girth M hr g hG
  constructor
  · intro hA
    have hloop : M✶.loops.toFinset.card = M.E.toFinset.card - g - 1 := by omega
    have hp : matroidParallelClassSizeParts M✶ =
        Multiset.replicate (matroidParallelClassSizeParts M✶).card 1 := by
      apply Multiset.eq_replicate_card.mpr
      intro a ha
      have h := matroidParallelClassSizeParts_pos_le M✶ a ha
      rw [hA] at h
      omega
    have hs := matroidParallelClassSizeParts_sum M✶
    rw [hp] at hs
    simp only [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one] at hs
    have hground : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
    rw [hground] at hs
    have hcard : (matroidParallelClassSizeParts M✶).card = g + 1 := by omega
    exact ⟨hloop, by rwa [hcard] at hp⟩
  · rintro ⟨_, hparts⟩
    have hp := matroidMaxParallelClassSize_rank_two_pos M✶ hr
    have hle : matroidMaxParallelClassSize M✶ ≤ 1 := by
      unfold matroidMaxParallelClassSize
      apply Finset.sup_le
      intro P hP
      have hm : (matroidParallelClassOfFlat M✶ P).card ∈ matroidParallelClassSizeParts M✶ :=
        Multiset.mem_map.mpr ⟨P, hP, rfl⟩
      rw [hparts] at hm
      have he := (Multiset.mem_replicate.mp hm).2
      omega
    omega

/-- Global cross-loop corank-two bound, with equality exactly the ACTUAL
singleton-class profile and actual maximal dual-loop count. -/
theorem matroidSphereCount_corank_two_global_minimum {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    matroidCorankTwoGlobalReference M.E.toFinset.card g ≤
        (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
      (matroidCorankTwoGlobalReference M.E.toFinset.card g =
        (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ↔
        matroidCorankTwoReferenceProfile M g) := by
  have hfixed := matroidSphereCount_corank_two_fixed_loop_minimum M hr g hg hG
  dsimp only at hfixed
  have hn := matroidCorankTwo_ground_eq_loops_add_cap_add_girth M hr g hG
  have hp := matroidMaxParallelClassSize_rank_two_pos M✶ hr
  by_cases hA : matroidMaxParallelClassSize M✶ = 1
  · have hprof := (matroidCorankTwo_cap_one_iff_reference_profile M hr g hG).mp hA
    have heq := hfixed.2.mpr (by simpa only [hA, Nat.div_one, Nat.mod_one, ite_true, add_zero]
      using hprof.2)
    have href : matroidCorankTwoGlobalReference M.E.toFinset.card g =
        matroidFixedLoopCanonicalValue M.E.toFinset.card M✶.loops.toFinset.card
          (matroidMaxParallelClassSize M✶) g := by
      unfold matroidCorankTwoGlobalReference
      rw [hA, ← hprof.1]
    have hfinal := href.trans heq
    exact ⟨hfinal.le, ⟨fun _ => hprof, fun _ => hfinal⟩⟩
  · have hcross := matroidFixedLoopCanonicalValue_cross_loop_strict M.E.toFinset.card
      M✶.loops.toFinset.card (matroidMaxParallelClassSize M✶) g hg (by omega) hn
    have hlt := lt_of_lt_of_le hcross hfixed.1
    refine ⟨hlt.le, ⟨?_, ?_⟩⟩
    · intro he
      exact False.elim (hlt.ne he)
    · intro hprof
      exact False.elim (hA ((matroidCorankTwo_cap_one_iff_reference_profile M hr g hG).mpr hprof))

/-- The n=g+1 boundary is included and forces the actual equality data.
No uniform-matroid realization or isomorphism is asserted. -/
theorem matroidSphereCount_corank_two_boundary {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞))
    (hsize : M.E.toFinset.card = g + 1) :
    matroidCorankTwoGlobalReference M.E.toFinset.card g =
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
      matroidCorankTwoReferenceProfile M g := by
  have hn := matroidCorankTwo_ground_eq_loops_add_cap_add_girth M hr g hG
  have hp := matroidMaxParallelClassSize_rank_two_pos M✶ hr
  have hA : matroidMaxParallelClassSize M✶ = 1 := by omega
  have hprof := (matroidCorankTwo_cap_one_iff_reference_profile M hr g hG).mp hA
  exact ⟨(matroidSphereCount_corank_two_global_minimum M hr g hg hG).2.mpr hprof, hprof⟩

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_two_global_minimum
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    matroidCorankTwoGlobalReference M.E.toFinset.card g ≤
        (Module.finrank ℤ (integralSingularHomology 3
          (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) ∧
      (matroidCorankTwoGlobalReference M.E.toFinset.card g =
        (Module.finrank ℤ (integralSingularHomology 3
          (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) ↔
        matroidCorankTwoReferenceProfile M g) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_corank_two_global_minimum M hr g hg hG

end

end DaisyRips
