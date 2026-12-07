/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.FlatCompression

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

def matroidPointLineDegree {α : Type*} [Fintype α] (N : Matroid α) (P : Finset α) : ℕ :=
  ((matroidRankFlatFinsets N 2).filter (fun H => P ⊆ H)).card

def matroidFlatIncidenceEta {α : Type*} [Fintype α] (N : Matroid α) : ℚ :=
  1 - ((matroidRankFlatFinsets N 2).card : ℚ) +
    ∑ P ∈ matroidRankFlatFinsets N 1, ((matroidPointLineDegree N P : ℚ) - 1)

theorem matroidRankStratumPolynomial_one_compressed {α : Type*} [Fintype α] (N : Matroid α) :
    matroidRankStratumPolynomial N 1 =
      (∑ P ∈ matroidRankFlatFinsets N 1, matroidFlatWeight N P) -
        ((matroidRankFlatFinsets N 1).card : Polynomial ℚ) * matroidLoopFiberPolynomial N := by
  rw [matroidRankStratumPolynomial_eq_sum_closureFibers]
  calc
    _ = ∑ P ∈ matroidRankFlatFinsets N 1,
        (matroidFlatWeight N P - matroidLoopFiberPolynomial N) := by
      apply Finset.sum_congr rfl
      intro P hP
      obtain ⟨hPf, hPr⟩ := (mem_matroidRankFlatFinsets N 1 P).mp hP
      have h := matroidFlatWeight_rank_one N P hPf hPr
      linear_combination -h
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- The incidence multiplicity is the actual number of containing lines,
derived by finite reindexing, not an assumed incidence/count premise. -/
theorem matroidLinePointFiber_sum {α : Type*} [Fintype α] (N : Matroid α) :
    (∑ H ∈ matroidRankFlatFinsets N 2,
      ∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
        matroidClosureFiberPolynomial N P) =
      ∑ P ∈ matroidRankFlatFinsets N 1,
        (matroidPointLineDegree N P : Polynomial ℚ) * matroidClosureFiberPolynomial N P := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, matroidPointLineDegree]

theorem matroidRankStratumPolynomial_two_compressed {α : Type*} [Fintype α] (N : Matroid α) :
    matroidRankStratumPolynomial N 2 =
      (∑ H ∈ matroidRankFlatFinsets N 2, matroidFlatWeight N H) -
      (∑ P ∈ matroidRankFlatFinsets N 1,
        (matroidPointLineDegree N P : Polynomial ℚ) * matroidFlatWeight N P) +
      ((∑ P ∈ matroidRankFlatFinsets N 1, (matroidPointLineDegree N P : Polynomial ℚ)) -
        ((matroidRankFlatFinsets N 2).card : Polynomial ℚ)) * matroidLoopFiberPolynomial N := by
  have hcost : (∑ P ∈ matroidRankFlatFinsets N 1,
      (matroidPointLineDegree N P : Polynomial ℚ) * matroidClosureFiberPolynomial N P) =
      (∑ P ∈ matroidRankFlatFinsets N 1,
        (matroidPointLineDegree N P : Polynomial ℚ) * matroidFlatWeight N P) -
      (∑ P ∈ matroidRankFlatFinsets N 1, (matroidPointLineDegree N P : Polynomial ℚ)) *
        matroidLoopFiberPolynomial N := by
    calc
      _ = ∑ P ∈ matroidRankFlatFinsets N 1, (matroidPointLineDegree N P : Polynomial ℚ) *
          (matroidFlatWeight N P - matroidLoopFiberPolynomial N) := by
        apply Finset.sum_congr rfl
        intro P hP
        obtain ⟨hPf, hPr⟩ := (mem_matroidRankFlatFinsets N 1 P).mp hP
        have h := matroidFlatWeight_rank_one N P hPf hPr
        rw [h]
        ring
      _ = _ := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum : (∑ H ∈ matroidRankFlatFinsets N 2, matroidFlatWeight N H) =
      ((matroidRankFlatFinsets N 2).card : Polynomial ℚ) * matroidLoopFiberPolynomial N +
      (∑ H ∈ matroidRankFlatFinsets N 2,
        ∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
          matroidClosureFiberPolynomial N P) + matroidRankStratumPolynomial N 2 := by
    calc
      _ = ∑ H ∈ matroidRankFlatFinsets N 2,
          (matroidLoopFiberPolynomial N +
            (∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
              matroidClosureFiberPolynomial N P) + matroidClosureFiberPolynomial N H) := by
        apply Finset.sum_congr rfl
        intro H hH
        obtain ⟨hHf, hHr⟩ := (mem_matroidRankFlatFinsets N 2 H).mp hH
        exact matroidFlatWeight_rank_two N H hHf hHr
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          matroidRankStratumPolynomial_eq_sum_closureFibers]
  rw [matroidLinePointFiber_sum, hcost] at hsum
  linear_combination -hsum

theorem matroidFlatIncidenceEta_map {α : Type*} [Fintype α] (N : Matroid α) :
    Polynomial.C (matroidFlatIncidenceEta N) =
      1 - ((matroidRankFlatFinsets N 2).card : Polynomial ℚ) +
        (∑ P ∈ matroidRankFlatFinsets N 1, (matroidPointLineDegree N P : Polynomial ℚ)) -
        ((matroidRankFlatFinsets N 1).card : Polynomial ℚ) := by
  simp only [matroidFlatIncidenceEta, map_add, map_sub, map_one, map_natCast, map_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

theorem matroidIndependencePolynomial_dual_rank_two_compressed {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) :
    faceEnumerator (matroidIndependenceFamily M) =
      (1 + Polynomial.X : Polynomial ℚ) ^ M.E.toFinset.card -
      (∑ P ∈ matroidRankFlatFinsets M✶ 1, matroidFlatWeight M✶ P) +
      (((matroidRankFlatFinsets M✶ 1).card : Polynomial ℚ) - 1) *
        matroidLoopFiberPolynomial M✶ := by
  rw [matroidIndependencePolynomial_dual_rank_two M hr,
    matroidDualComplementRankLayer_eq_stratum, matroidDualComplementRankLayer_eq_stratum,
    matroidRankStratumPolynomial_zero, matroidRankStratumPolynomial_one_compressed]
  ring

theorem matroidIndependencePolynomial_dual_rank_three_compressed {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) :
    faceEnumerator (matroidIndependenceFamily M) =
      (1 + Polynomial.X : Polynomial ℚ) ^ M.E.toFinset.card -
      (∑ H ∈ matroidRankFlatFinsets M✶ 2, matroidFlatWeight M✶ H) +
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        ((matroidPointLineDegree M✶ P : Polynomial ℚ) - 1) * matroidFlatWeight M✶ P) -
      Polynomial.C (matroidFlatIncidenceEta M✶) * matroidLoopFiberPolynomial M✶ := by
  have hpoint : (∑ P ∈ matroidRankFlatFinsets M✶ 1,
      ((matroidPointLineDegree M✶ P : Polynomial ℚ) - 1) * matroidFlatWeight M✶ P) =
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        (matroidPointLineDegree M✶ P : Polynomial ℚ) * matroidFlatWeight M✶ P) -
      (∑ P ∈ matroidRankFlatFinsets M✶ 1, matroidFlatWeight M✶ P) := by
    simp_rw [sub_mul, one_mul]
    rw [Finset.sum_sub_distrib]
  rw [matroidIndependencePolynomial_dual_rank_three M hr,
    matroidDualComplementRankLayer_eq_stratum, matroidDualComplementRankLayer_eq_stratum,
    matroidDualComplementRankLayer_eq_stratum, matroidRankStratumPolynomial_zero,
    matroidRankStratumPolynomial_one_compressed, matroidRankStratumPolynomial_two_compressed,
    hpoint, matroidFlatIncidenceEta_map]
  ring

theorem matroidLoopFiberPolynomial_closed {α : Type*} [Fintype α] (N : Matroid α) :
    matroidLoopFiberPolynomial N =
      (Polynomial.X : Polynomial ℚ) ^ (N.E.toFinset.card - N.loops.toFinset.card) *
        (1 + Polynomial.X) ^ N.loops.toFinset.card := by
  have h := matroidDualComplementRankLayer_zero N✶
  rw [matroidDualComplementRankLayer_eq_stratum, Matroid.dual_dual,
    matroidRankStratumPolynomial_zero] at h
  have hg : N✶.E.toFinset = N.E.toFinset := Set.toFinset_congr N.dual_ground
  simpa only [Matroid.dual_dual, hg] using h

theorem matroidRankOneFlatWeight_parallelClass {α : Type*} [Fintype α]
    (N : Matroid α) (P : Finset α) (hP : P ∈ matroidRankFlatFinsets N 1) :
    matroidFlatWeight N P =
      (Polynomial.X : Polynomial ℚ) ^
        (N.E.toFinset.card - (N.loops.toFinset.card + (matroidParallelClassOfFlat N P).card)) *
      (1 + Polynomial.X) ^ (N.loops.toFinset.card + (matroidParallelClassOfFlat N P).card) := by
  unfold matroidFlatWeight
  rw [matroidFlat_card_eq_loops_add_nonloop_part N P ((mem_matroidRankFlatFinsets N 1 P).mp hP).1]

def matroidLineClassMass {α : Type*} [Fintype α] (N : Matroid α) (H : Finset α) : ℕ :=
  ∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
    (matroidParallelClassOfFlat N P).card

theorem matroidRankTwoFlatWeight_lineClassMass {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) (hH : H ∈ matroidRankFlatFinsets N 2) :
    matroidFlatWeight N H =
      (Polynomial.X : Polynomial ℚ) ^
        (N.E.toFinset.card - (N.loops.toFinset.card + matroidLineClassMass N H)) *
      (1 + Polynomial.X) ^ (N.loops.toFinset.card + matroidLineClassMass N H) := by
  unfold matroidFlatWeight matroidLineClassMass
  rw [matroidFlat_card_eq_loops_add_parallelClasses N H ((mem_matroidRankFlatFinsets N 2 H).mp hH).1]

/-- Fully closed corank-two independence polynomial, indexed by actual
loop-inclusive rank-one flats representing the nonloop parallel classes. -/
theorem matroidIndependencePolynomial_dual_rank_two_parallelClasses
    {α : Type*} [Fintype α] (M : Matroid α) (hr : M✶.eRank = 2) :
    faceEnumerator (matroidIndependenceFamily M) =
      (1 + Polynomial.X : Polynomial ℚ) ^ M.E.toFinset.card -
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        (Polynomial.X : Polynomial ℚ) ^ (M.E.toFinset.card - P.card) * (1 + Polynomial.X) ^ P.card) +
      (((matroidRankFlatFinsets M✶ 1).card : Polynomial ℚ) - 1) *
        ((Polynomial.X : Polynomial ℚ) ^ (M.E.toFinset.card - M✶.loops.toFinset.card) *
          (1 + Polynomial.X) ^ M✶.loops.toFinset.card) := by
  have h := matroidIndependencePolynomial_dual_rank_two_compressed M hr
  rw [matroidLoopFiberPolynomial_closed] at h
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  simpa only [matroidFlatWeight, hg] using h

/-- Fully closed corank-three independence polynomial with actual line
incidences; no rank strata or closure-fiber sums remain on its right side. -/
theorem matroidIndependencePolynomial_dual_rank_three_lineIncidence
    {α : Type*} [Fintype α] (M : Matroid α) (hr : M✶.eRank = 3) :
    faceEnumerator (matroidIndependenceFamily M) =
      (1 + Polynomial.X : Polynomial ℚ) ^ M.E.toFinset.card -
      (∑ H ∈ matroidRankFlatFinsets M✶ 2,
        (Polynomial.X : Polynomial ℚ) ^ (M.E.toFinset.card - H.card) * (1 + Polynomial.X) ^ H.card) +
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        ((matroidPointLineDegree M✶ P : Polynomial ℚ) - 1) *
          ((Polynomial.X : Polynomial ℚ) ^ (M.E.toFinset.card - P.card) * (1 + Polynomial.X) ^ P.card)) -
      Polynomial.C (matroidFlatIncidenceEta M✶) *
        ((Polynomial.X : Polynomial ℚ) ^ (M.E.toFinset.card - M✶.loops.toFinset.card) *
          (1 + Polynomial.X) ^ M✶.loops.toFinset.card) := by
  have h := matroidIndependencePolynomial_dual_rank_three_compressed M hr
  rw [matroidLoopFiberPolynomial_closed] at h
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  simpa only [matroidFlatWeight, hg] using h

theorem matroidFlatWeight_eval_one {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) : (matroidFlatWeight N F).eval 1 = (2 : ℚ) ^ F.card := by
  norm_num [matroidFlatWeight, Polynomial.eval_mul, Polynomial.eval_pow]

theorem matroidLoopFiberPolynomial_eval_one {α : Type*} [Fintype α] (N : Matroid α) :
    (matroidLoopFiberPolynomial N).eval 1 = (2 : ℚ) ^ N.loops.toFinset.card := by
  rw [matroidLoopFiberPolynomial_closed]
  norm_num

def matroidFlatIncidenceEtaInt {α : Type*} [Fintype α] (N : Matroid α) : ℤ :=
  1 - ((matroidRankFlatFinsets N 2).card : ℤ) +
    ∑ P ∈ matroidRankFlatFinsets N 1, ((matroidPointLineDegree N P : ℤ) - 1)

theorem matroidFlatIncidenceEtaInt_cast {α : Type*} [Fintype α] (N : Matroid α) :
    (matroidFlatIncidenceEtaInt N : ℚ) = matroidFlatIncidenceEta N := by
  simp [matroidFlatIncidenceEtaInt, matroidFlatIncidenceEta]

theorem matroidIndependentSetCount_dual_rank_two_parallelClasses_rat {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) :
    (matroidIndependentSetCount M : ℚ) = (2 : ℚ) ^ M.E.toFinset.card -
      (∑ P ∈ matroidRankFlatFinsets M✶ 1, (2 : ℚ) ^ P.card) +
      (((matroidRankFlatFinsets M✶ 1).card : ℚ) - 1) * (2 : ℚ) ^ M✶.loops.toFinset.card := by
  have h := congrArg (fun F : Polynomial ℚ => F.eval 1)
    (matroidIndependencePolynomial_dual_rank_two_compressed M hr)
  simp only [faceEnumerator_eval_one, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_natCast, matroidFlatWeight_eval_one,
    matroidLoopFiberPolynomial_eval_one] at h
  norm_num only at h
  exact h

theorem matroidIndependentSetCount_dual_rank_three_lineIncidence_rat {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) :
    (matroidIndependentSetCount M : ℚ) = (2 : ℚ) ^ M.E.toFinset.card -
      (∑ H ∈ matroidRankFlatFinsets M✶ 2, (2 : ℚ) ^ H.card) +
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        ((matroidPointLineDegree M✶ P : ℚ) - 1) * (2 : ℚ) ^ P.card) -
      matroidFlatIncidenceEta M✶ * (2 : ℚ) ^ M✶.loops.toFinset.card := by
  have h := congrArg (fun F : Polynomial ℚ => F.eval 1)
    (matroidIndependencePolynomial_dual_rank_three_compressed M hr)
  simp only [faceEnumerator_eval_one, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_natCast, Polynomial.eval_C, matroidFlatWeight_eval_one,
    matroidLoopFiberPolynomial_eval_one] at h
  norm_num only at h
  exact h

theorem matroidIndependentSetCount_dual_rank_two_parallelClasses {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) :
    (matroidIndependentSetCount M : ℤ) = (2 : ℤ) ^ M.E.toFinset.card -
      (∑ P ∈ matroidRankFlatFinsets M✶ 1, (2 : ℤ) ^ P.card) +
      (((matroidRankFlatFinsets M✶ 1).card : ℤ) - 1) * (2 : ℤ) ^ M✶.loops.toFinset.card := by
  exact_mod_cast matroidIndependentSetCount_dual_rank_two_parallelClasses_rat M hr

theorem matroidIndependentSetCount_dual_rank_three_lineIncidence {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) :
    (matroidIndependentSetCount M : ℤ) = (2 : ℤ) ^ M.E.toFinset.card -
      (∑ H ∈ matroidRankFlatFinsets M✶ 2, (2 : ℤ) ^ H.card) +
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        ((matroidPointLineDegree M✶ P : ℤ) - 1) * (2 : ℤ) ^ P.card) -
      matroidFlatIncidenceEtaInt M✶ * (2 : ℤ) ^ M✶.loops.toFinset.card := by
  have h := matroidIndependentSetCount_dual_rank_three_lineIncidence_rat M hr
  rw [← matroidFlatIncidenceEtaInt_cast] at h
  exact_mod_cast h

theorem matroidTuttePolynomial_eval_two_one_dual_rank_two_parallelClasses
    {α : Type*} [Fintype α] (M : Matroid α) (hr : M✶.eRank = 2) :
    MvPolynomial.eval (fun b => cond b (1 : ℤ) 2) (matroidTuttePolynomial M) =
      (2 : ℤ) ^ M.E.toFinset.card -
      (∑ P ∈ matroidRankFlatFinsets M✶ 1, (2 : ℤ) ^ P.card) +
      (((matroidRankFlatFinsets M✶ 1).card : ℤ) - 1) * (2 : ℤ) ^ M✶.loops.toFinset.card := by
  rw [matroidTuttePolynomial_eval_two_one]
  exact matroidIndependentSetCount_dual_rank_two_parallelClasses M hr

theorem matroidTuttePolynomial_eval_two_one_dual_rank_three_lineIncidence
    {α : Type*} [Fintype α] (M : Matroid α) (hr : M✶.eRank = 3) :
    MvPolynomial.eval (fun b => cond b (1 : ℤ) 2) (matroidTuttePolynomial M) =
      (2 : ℤ) ^ M.E.toFinset.card -
      (∑ H ∈ matroidRankFlatFinsets M✶ 2, (2 : ℤ) ^ H.card) +
      (∑ P ∈ matroidRankFlatFinsets M✶ 1,
        ((matroidPointLineDegree M✶ P : ℤ) - 1) * (2 : ℤ) ^ P.card) -
      matroidFlatIncidenceEtaInt M✶ * (2 : ℤ) ^ M✶.loops.toFinset.card := by
  rw [matroidTuttePolynomial_eval_two_one]
  exact matroidIndependentSetCount_dual_rank_three_lineIncidence M hr

end

end DaisyRips
