/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.ContractionClosureCounts
import DaisyRips.Matroid.TutteModels

open CategoryTheory CategoryTheory.Limits Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Closed factor for the actual closure contraction complementary to any
actual dual rank-one flat. No global corank or circuit premise is needed. -/
theorem matroidContractionCount_rankOneFlat {α : Type*} [Fintype α]
    (M : Matroid α) (P : Finset α) (hP : P ∈ matroidRankFlatFinsets M✶ 1) :
    matroidCircuitContractionCount M (M.E.toFinset \ P) =
      2 ^ M✶.loops.toFinset.card * (2 ^ (matroidParallelClassOfFlat M✶ P).card - 1) := by
  unfold matroidCircuitContractionCount
  rw [Finset.coe_sdiff, matroidContractionCount_complement_flat M P
    ((mem_matroidRankFlatFinsets M✶ 1 P).mp hP).1,
    matroidClosureFiberCount_rank_one_nat M✶ P hP]

/-- Closed sigma factor for an actual dual rank-two flat, derived from the
actual restriction and actual parallel classes contained in that flat. -/
theorem matroidContractionCount_rankTwoFlat {α : Type*} [Fintype α]
    (M : Matroid α) (H : Finset α) (hH : H ∈ matroidRankFlatFinsets M✶ 2) :
    matroidCircuitContractionCount M (M.E.toFinset \ H) =
      2 ^ M✶.loops.toFinset.card * matroidLineSigma M✶ H := by
  unfold matroidCircuitContractionCount
  rw [Finset.coe_sdiff, matroidContractionCount_complement_flat M H
    ((mem_matroidRankFlatFinsets M✶ 2 H).mp hH).1,
    matroidClosureFiberCount_rank_two_nat M✶ H hH]

theorem matroidTutteClosureContraction_rankOneFlat {α : Type*} [Fintype α]
    (M : Matroid α) (P : Finset α) (hP : P ∈ matroidRankFlatFinsets M✶ 1) :
    MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
      (matroidTuttePolynomial (M ／ M.closure (M.E.toFinset \ P : Set α))) =
      (2 : ℤ) ^ M✶.loops.toFinset.card *
        ((2 : ℤ) ^ (matroidParallelClassOfFlat M✶ P).card - 1) := by
  rw [matroidTuttePolynomial_eval_two_one, matroidContractionCount_complement_flat M P
    ((mem_matroidRankFlatFinsets M✶ 1 P).mp hP).1,
    matroidClosureFiberCount_rank_one M✶ P hP]

theorem matroidTutteClosureContraction_rankTwoFlat {α : Type*} [Fintype α]
    (M : Matroid α) (H : Finset α) (hH : H ∈ matroidRankFlatFinsets M✶ 2) :
    MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
      (matroidTuttePolynomial (M ／ M.closure (M.E.toFinset \ H : Set α))) =
      (2 : ℤ) ^ M✶.loops.toFinset.card * matroidLineSigmaInt M✶ H := by
  rw [matroidTuttePolynomial_eval_two_one, matroidContractionCount_complement_flat M H
    ((mem_matroidRankFlatFinsets M✶ 2 H).mp hH).1]
  exact matroidClosureFiberCount_rank_two M✶ H hH

/-- Reindex a genuine actual-circuit sum by genuine actual dual hyperplanes.
Complementation is injective because every hyperplane lies in the actual ground. -/
theorem sum_matroidCircuits_eq_dual_hyperplanes {α : Type*} [Fintype α]
    {R : Type*} [AddCommMonoid R] (M : Matroid α) (f : Finset α → R) :
    (∑ C ∈ matroidCircuitFinsets M, f C) =
      ∑ H ∈ matroidHyperplaneFinsets M✶, f (M.E.toFinset \ H) := by
  rw [matroidCircuitFinsets_eq_image_dual_hyperplanes]
  apply Finset.sum_image
  intro A hA B hB heq
  have hga := matroidHyperplane_subset_ground M✶ A ((mem_matroidHyperplaneFinsets M✶ A).mp hA)
  have hgb := matroidHyperplane_subset_ground M✶ B ((mem_matroidHyperplaneFinsets M✶ B).mp hB)
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  rw [hg] at hga hgb
  change M.E.toFinset \ A = M.E.toFinset \ B at heq
  calc
    A = M.E.toFinset \ (M.E.toFinset \ A) := (Finset.sdiff_sdiff_eq_self hga).symm
    _ = M.E.toFinset \ (M.E.toFinset \ B) := by rw [heq]
    _ = B := Finset.sdiff_sdiff_eq_self hgb

/-- The actual weighted circuit term in the existing sphere identity. -/
def matroidCircuitCorrection {α : Type*} [Fintype α] (M : Matroid α) : ℕ :=
  ∑ C ∈ matroidCircuitFinsets M,
    (C.card - 1).choose 3 * matroidCircuitContractionCount M C

theorem matroidCircuitCorrection_dual_rank_two {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) :
    matroidCircuitCorrection M = 2 ^ M✶.loops.toFinset.card *
      ∑ P ∈ matroidRankFlatFinsets M✶ 1,
        (2 ^ (matroidParallelClassOfFlat M✶ P).card - 1) *
          (M.E.toFinset.card - M✶.loops.toFinset.card -
            (matroidParallelClassOfFlat M✶ P).card - 1).choose 3 := by
  rw [matroidCircuitCorrection, sum_matroidCircuits_eq_dual_hyperplanes,
    matroidHyperplaneFinsets_rank_two M✶ hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P hP
  have hPf := ((mem_matroidRankFlatFinsets M✶ 1 P).mp hP).1
  have hs := matroidFlatFinset_subset_ground M✶ P hPf
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  rw [hg] at hs
  rw [matroidContractionCount_rankOneFlat M P hP, Finset.card_sdiff_of_subset hs,
    matroidFlat_card_eq_loops_add_nonloop_part M✶ P hPf, Nat.sub_add_eq]
  ring

theorem matroidCircuitCorrection_dual_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) :
    matroidCircuitCorrection M = 2 ^ M✶.loops.toFinset.card *
      ∑ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineSigma M✶ H *
        (M.E.toFinset.card - M✶.loops.toFinset.card - matroidLineClassMass M✶ H - 1).choose 3 := by
  rw [matroidCircuitCorrection, sum_matroidCircuits_eq_dual_hyperplanes,
    matroidHyperplaneFinsets_rank_three M✶ hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H hH
  have hHf := ((mem_matroidRankFlatFinsets M✶ 2 H).mp hH).1
  have hs := matroidFlatFinset_subset_ground M✶ H hHf
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  rw [hg] at hs
  rw [matroidContractionCount_rankTwoFlat M H hH, Finset.card_sdiff_of_subset hs,
    matroidFlat_card_eq_loops_add_parallelClasses M✶ H hHf, Nat.sub_add_eq]
  simp only [matroidLineClassMass]
  ring

theorem matroidSphereCount_dual_rank_two_closed_correction {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      faceSizeSphereCount (matroidIndependenceFamily M) + 2 ^ M✶.loops.toFinset.card *
        ∑ P ∈ matroidRankFlatFinsets M✶ 1,
          (2 ^ (matroidParallelClassOfFlat M✶ P).card - 1) *
            (M.E.toFinset.card - M✶.loops.toFinset.card -
              (matroidParallelClassOfFlat M✶ P).card - 1).choose 3 := by
  rw [matroidExplicitGlobalSphereCount_circuitFormula]
  exact congrArg (faceSizeSphereCount (matroidIndependenceFamily M) + ·)
    (matroidCircuitCorrection_dual_rank_two M hr)

theorem matroidSphereCount_dual_rank_three_closed_correction {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      faceSizeSphereCount (matroidIndependenceFamily M) + 2 ^ M✶.loops.toFinset.card *
        ∑ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineSigma M✶ H *
          (M.E.toFinset.card - M✶.loops.toFinset.card - matroidLineClassMass M✶ H - 1).choose 3 := by
  rw [matroidExplicitGlobalSphereCount_circuitFormula]
  exact congrArg (faceSizeSphereCount (matroidIndependenceFamily M) + ·)
    (matroidCircuitCorrection_dual_rank_three M hr)

theorem matroidSphereCount_dual_rank_two_phi_closed_correction {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      faceSpherePolynomialValue (faceEnumerator (matroidIndependenceFamily M)) +
        ((2 ^ M✶.loops.toFinset.card *
          ∑ P ∈ matroidRankFlatFinsets M✶ 1,
            (2 ^ (matroidParallelClassOfFlat M✶ P).card - 1) *
              (M.E.toFinset.card - M✶.loops.toFinset.card -
                (matroidParallelClassOfFlat M✶ P).card - 1).choose 3 : ℕ) : ℚ) := by
  rw [matroidSphereCount_dual_rank_two_closed_correction M hr, Nat.cast_add,
    faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed
      (matroidIndependenceFamily_downClosed M) (matroidIndependenceFamily_nonempty M)]

theorem matroidSphereCount_dual_rank_three_phi_closed_correction {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      faceSpherePolynomialValue (faceEnumerator (matroidIndependenceFamily M)) +
        ((2 ^ M✶.loops.toFinset.card *
          ∑ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineSigma M✶ H *
            (M.E.toFinset.card - M✶.loops.toFinset.card - matroidLineClassMass M✶ H - 1).choose 3 : ℕ) : ℚ) := by
  rw [matroidSphereCount_dual_rank_three_closed_correction M hr, Nat.cast_add,
    faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed
      (matroidIndependenceFamily_downClosed M) (matroidIndependenceFamily_nonempty M)]

theorem matroidScaleTwoRipsIntegralH3_finrank_dual_rank_two_closed_correction
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) =
      faceSizeSphereCount (matroidIndependenceFamily M) + 2 ^ M✶.loops.toFinset.card *
        ∑ P ∈ matroidRankFlatFinsets M✶ 1,
          (2 ^ (matroidParallelClassOfFlat M✶ P).card - 1) *
            (M.E.toFinset.card - M✶.loops.toFinset.card -
              (matroidParallelClassOfFlat M✶ P).card - 1).choose 3 := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_dual_rank_two_closed_correction M hr

theorem matroidScaleTwoRipsIntegralH3_finrank_dual_rank_three_closed_correction
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) =
      faceSizeSphereCount (matroidIndependenceFamily M) + 2 ^ M✶.loops.toFinset.card *
        ∑ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineSigma M✶ H *
          (M.E.toFinset.card - M✶.loops.toFinset.card - matroidLineClassMass M✶ H - 1).choose 3 := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_dual_rank_three_closed_correction M hr

end

end DaisyRips
