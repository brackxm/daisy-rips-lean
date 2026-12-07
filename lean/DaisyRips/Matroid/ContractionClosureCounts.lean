/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CircuitGirth

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The elements additionally deleted on contracting a closure are actual
loops after contracting the set. Hence the actual independent predicates agree. -/
theorem matroidContractClosure_indep_iff {α : Type*} (M : Matroid α)
    (C S : Set α) : (M ／ M.closure C).Indep S ↔ (M ／ C).Indep S := by
  rw [M.contract_closure_eq_contract_delete, Matroid.delete_indep_iff]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    simpa only [M.contract_loops_eq] using h.disjoint_loops

theorem matroidIndependentSetCount_contractClosure {α : Type*} [Fintype α]
    (M : Matroid α) (C : Set α) :
    matroidIndependentSetCount (M ／ M.closure C) = matroidIndependentSetCount (M ／ C) := by
  unfold matroidIndependentSetCount matroidIndependenceFamily
  congr 1
  ext S
  simpa only [Set.mem_toFinset, Set.mem_ofPred_eq] using
    matroidContractClosure_indep_iff M C (S : Set α)

/-- Actual spanning subsets of an actual flat restriction are exactly the
actual closure fiber, not an assumed correspondence of cardinalities. -/
theorem matroidRestrictFlat_spanning_iff_closureFiber {α : Type*} [Fintype α]
    (N : Matroid α) (F S : Finset α) (hF : N.IsFlat (F : Set α)) :
    (N ↾ (F : Set α)).Spanning (S : Set α) ↔ S ∈ matroidClosureFiberFinsets N F := by
  have hFE := matroidFlatFinset_subset_ground N F hF
  constructor
  · intro hS
    have hSF : S ⊆ F := hS.subset_ground
    have hFS := (N.restrict_spanning_iff (show (S : Set α) ⊆ (F : Set α) from hSF)
      (show (F : Set α) ⊆ N.E from hF.subset_ground)).mp hS
    apply (mem_matroidClosureFiberFinsets N F S).mpr
    refine ⟨Finset.Subset.trans hSF hFE, Finset.Subset.antisymm
      (matroidClosureFinset_subset_flat N S F hF hSF) ?_⟩
    intro e he
    exact Set.mem_toFinset.mpr (hFS he)
  · intro hS
    have hSF := matroidClosureFiber_subset N F S hS
    apply (N.restrict_spanning_iff (show (S : Set α) ⊆ (F : Set α) from hSF)
      (show (F : Set α) ⊆ N.E from hF.subset_ground)).mpr
    have hc := ((mem_matroidClosureFiberFinsets N F S).mp hS).2
    intro e he
    have hem : e ∈ matroidClosureFinset N S := by rwa [hc]
    exact Set.mem_toFinset.mp hem

theorem matroidSpanningSetCount_restrict_flat {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α)) :
    matroidSpanningSetCount (N ↾ (F : Set α)) = (matroidClosureFiberFinsets N F).card := by
  rw [matroidSpanningSetCount]
  have h := Nat.card_congr (Equiv.subtypeEquivRight
    (matroidRestrictFlat_spanning_iff_closureFiber N F · hF))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h

/-- For an actual dual flat F, contraction by its actual-ground complement
has dual equal to the actual restriction to F. -/
theorem matroidDual_contract_complement_flat {α : Type*} [Fintype α]
    (M : Matroid α) (F : Finset α) (hF : M✶.IsFlat (F : Set α)) :
    (M ／ (M.E.toFinset \ F : Set α))✶ = M✶ ↾ (F : Set α) := by
  rw [Matroid.dual_contract, Matroid.delete_eq_restrict]
  congr 1
  rw [Matroid.dual_ground]
  simp only [Set.coe_toFinset]
  exact Set.sdiff_sdiff_cancel_left (by simpa only [Matroid.dual_ground] using hF.subset_ground)

/-- Generic actual closure-contraction coefficient equals the actual dual
flat closure-fiber size. This does not assume that its complement is a circuit. -/
theorem matroidContractionCount_complement_flat {α : Type*} [Fintype α]
    (M : Matroid α) (F : Finset α) (hF : M✶.IsFlat (F : Set α)) :
    matroidIndependentSetCount (M ／ M.closure (M.E.toFinset \ F : Set α)) =
      (matroidClosureFiberFinsets M✶ F).card := by
  rw [matroidIndependentSetCount_contractClosure]
  have h := matroidSpanningSetCount_eq_dualIndependentSetCount (M ／ (M.E.toFinset \ F : Set α))✶
  rw [Matroid.dual_dual] at h
  rw [← h, matroidDual_contract_complement_flat M F hF,
    matroidSpanningSetCount_restrict_flat M✶ F hF]

theorem matroidClosureFiberPolynomial_eval_one {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) :
    (matroidClosureFiberPolynomial N F).eval 1 = ((matroidClosureFiberFinsets N F).card : ℚ) := by
  simp only [matroidClosureFiberPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem matroidClosureFiberCount_rank_one {α : Type*} [Fintype α]
    (N : Matroid α) (P : Finset α) (hP : P ∈ matroidRankFlatFinsets N 1) :
    ((matroidClosureFiberFinsets N P).card : ℤ) =
      (2 : ℤ) ^ N.loops.toFinset.card * ((2 : ℤ) ^ (matroidParallelClassOfFlat N P).card - 1) := by
  obtain ⟨hPf, hPr⟩ := (mem_matroidRankFlatFinsets N 1 P).mp hP
  have h := congrArg (Polynomial.eval (1 : ℚ)) (matroidFlatWeight_rank_one N P hPf hPr)
  rw [Polynomial.eval_add, matroidFlatWeight_eval_one, matroidLoopFiberPolynomial_eval_one,
    matroidClosureFiberPolynomial_eval_one, matroidFlat_card_eq_loops_add_nonloop_part N P hPf,
    pow_add] at h
  have hi : ((matroidClosureFiberFinsets N P).card : ℚ) =
      (2 : ℚ) ^ N.loops.toFinset.card * ((2 : ℚ) ^ (matroidParallelClassOfFlat N P).card - 1) := by
    linear_combination -h
  exact_mod_cast hi

private theorem natCast_two_pow_sub_one (a : ℕ) :
    ((2 ^ a - 1 : ℕ) : ℤ) = (2 : ℤ) ^ a - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow a 2 (by decide))]
  norm_num

theorem matroidClosureFiberCount_rank_one_nat {α : Type*} [Fintype α]
    (N : Matroid α) (P : Finset α) (hP : P ∈ matroidRankFlatFinsets N 1) :
    (matroidClosureFiberFinsets N P).card =
      2 ^ N.loops.toFinset.card * (2 ^ (matroidParallelClassOfFlat N P).card - 1) := by
  have h := matroidClosureFiberCount_rank_one N P hP
  rw [← natCast_two_pow_sub_one] at h
  exact_mod_cast h

theorem matroidClosureFiberCount_rank_two {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) (hH : H ∈ matroidRankFlatFinsets N 2) :
    ((matroidClosureFiberFinsets N H).card : ℤ) =
      (2 : ℤ) ^ N.loops.toFinset.card * ((2 : ℤ) ^ matroidLineClassMass N H - 1 -
        ∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
          ((2 : ℤ) ^ (matroidParallelClassOfFlat N P).card - 1)) := by
  obtain ⟨hHf, hHr⟩ := (mem_matroidRankFlatFinsets N 2 H).mp hH
  have h := congrArg (Polynomial.eval (1 : ℚ)) (matroidFlatWeight_rank_two N H hHf hHr)
  simp only [Polynomial.eval_add, Polynomial.eval_finsetSum, matroidFlatWeight_eval_one,
    matroidLoopFiberPolynomial_eval_one, matroidClosureFiberPolynomial_eval_one] at h
  have hs : (∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
      ((matroidClosureFiberFinsets N P).card : ℚ)) =
      (2 : ℚ) ^ N.loops.toFinset.card *
        ∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
          ((2 : ℚ) ^ (matroidParallelClassOfFlat N P).card - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P hP
    exact_mod_cast matroidClosureFiberCount_rank_one N P (Finset.mem_filter.mp hP).1
  rw [hs, matroidFlat_card_eq_loops_add_parallelClasses N H hHf] at h
  change (2 : ℚ) ^ (N.loops.toFinset.card + matroidLineClassMass N H) = _ at h
  rw [pow_add] at h
  have hi : ((matroidClosureFiberFinsets N H).card : ℚ) =
      (2 : ℚ) ^ N.loops.toFinset.card * ((2 : ℚ) ^ matroidLineClassMass N H - 1 -
        ∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
          ((2 : ℚ) ^ (matroidParallelClassOfFlat N P).card - 1)) := by
    linear_combination -h
  exact_mod_cast hi

/-- The displayed line factor in integers, before any natural subtraction. -/
def matroidLineSigmaInt {α : Type*} [Fintype α] (N : Matroid α) (H : Finset α) : ℤ :=
  (2 : ℤ) ^ matroidLineClassMass N H - 1 -
    ∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
      ((2 : ℤ) ^ (matroidParallelClassOfFlat N P).card - 1)

theorem matroidLineSigmaInt_nonneg {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) (hH : H ∈ matroidRankFlatFinsets N 2) :
    0 ≤ matroidLineSigmaInt N H := by
  have h := matroidClosureFiberCount_rank_two N H hH
  change ((matroidClosureFiberFinsets N H).card : ℤ) =
    (2 : ℤ) ^ N.loops.toFinset.card * matroidLineSigmaInt N H at h
  have hprod : 0 ≤ (2 : ℤ) ^ N.loops.toFinset.card * matroidLineSigmaInt N H := by
    rw [← h]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by positivity)

/-- The same explicit factor in natural numbers. Its subtraction is proved
exact by the integer nonnegativity theorem derived from actual fiber counts. -/
def matroidLineSigma {α : Type*} [Fintype α] (N : Matroid α) (H : Finset α) : ℕ :=
  2 ^ matroidLineClassMass N H - 1 -
    ∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
      (2 ^ (matroidParallelClassOfFlat N P).card - 1)

theorem matroidLineSigma_cast {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) (hH : H ∈ matroidRankFlatFinsets N 2) :
    (matroidLineSigma N H : ℤ) = matroidLineSigmaInt N H := by
  have hs : ((∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
      (2 ^ (matroidParallelClassOfFlat N P).card - 1) : ℕ) : ℤ) =
      ∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
        ((2 : ℤ) ^ (matroidParallelClassOfFlat N P).card - 1) := by
    simp only [Nat.cast_sum, natCast_two_pow_sub_one]
  have hb : (∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
      (2 ^ (matroidParallelClassOfFlat N P).card - 1)) ≤ 2 ^ matroidLineClassMass N H - 1 := by
    apply Int.ofNat_le.mp
    rw [hs, natCast_two_pow_sub_one]
    exact sub_nonneg.mp (matroidLineSigmaInt_nonneg N H hH)
  simp only [matroidLineSigma, Nat.cast_sub hb, hs, natCast_two_pow_sub_one,
    matroidLineSigmaInt]

theorem matroidClosureFiberCount_rank_two_nat {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) (hH : H ∈ matroidRankFlatFinsets N 2) :
    (matroidClosureFiberFinsets N H).card =
      2 ^ N.loops.toFinset.card * matroidLineSigma N H := by
  have h := matroidClosureFiberCount_rank_two N H hH
  change ((matroidClosureFiberFinsets N H).card : ℤ) =
    (2 : ℤ) ^ N.loops.toFinset.card * matroidLineSigmaInt N H at h
  rw [← matroidLineSigma_cast N H hH] at h
  exact_mod_cast h

end

end DaisyRips
