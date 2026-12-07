/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.Tutte
import Mathlib.Algebra.MvPolynomial.Rename

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Finite-set rank has its actual extended-rank value under the natural cast. -/
theorem matroidFinsetRank_natCast {α : Type*} (M : Matroid α) (S : Finset α) :
    (matroidFinsetRank M S : ℕ∞) = M.eRk (S : Set α) :=
  ENat.natCast_toNat (M.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne

theorem matroidRank_natCast {α : Type*} [Fintype α] (M : Matroid α) :
    (M.eRank.toNat : ℕ∞) = M.eRank :=
  ENat.natCast_toNat ((M.eRank_ne_top_iff).mpr inferInstance)

/-- The library dual-rank identity, transported to genuine finite ranks. -/
theorem matroidFinsetRank_dual_add_rank {α : Type*} [Fintype α]
    (M : Matroid α) (S : Finset α) (hS : S ⊆ M.E.toFinset) :
    matroidFinsetRank M✶ S + M.eRank.toNat =
      matroidFinsetRank M (M.E.toFinset \ S) + S.card := by
  have hg : (S : Set α) ⊆ M.E := by
    intro a ha
    exact Set.mem_toFinset.mp (hS ha)
  have he : (matroidFinsetRank M✶ S : ℕ∞) + (M.eRank.toNat : ℕ∞) =
      (matroidFinsetRank M (M.E.toFinset \ S) : ℕ∞) + (S.card : ℕ∞) := by
    rw [matroidFinsetRank_natCast, matroidRank_natCast, matroidFinsetRank_natCast]
    simpa only [Finset.coe_sdiff, Set.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] using
      M.eRk_dual_add_eRank (S : Set α) hg
  exact_mod_cast he

theorem matroidRank_add_dual_rank {α : Type*} [Fintype α] (M : Matroid α) :
    M.eRank.toNat + M✶.eRank.toNat = M.E.toFinset.card := by
  have he : (M.eRank.toNat : ℕ∞) + (M✶.eRank.toNat : ℕ∞) =
      (M.E.toFinset.card : ℕ∞) := by
    rw [matroidRank_natCast, matroidRank_natCast]
    exact M.eRank_add_eRank_dual.trans (Set.encard_eq_coe_toFinset_card M.E)
  exact_mod_cast he

/-- Complementing inside the actual ground swaps rank defect and nullity. -/
theorem matroidFinset_dual_defects {α : Type*} [Fintype α]
    (M : Matroid α) (S : Finset α) (hS : S ⊆ M.E.toFinset) :
    (M✶.eRank.toNat - matroidFinsetRank M✶ S =
      (M.E.toFinset \ S).card - matroidFinsetRank M (M.E.toFinset \ S)) ∧
    (S.card - matroidFinsetRank M✶ S =
      M.eRank.toNat - matroidFinsetRank M (M.E.toFinset \ S)) := by
  have hd := matroidFinsetRank_dual_add_rank M S hS
  have ht := matroidRank_add_dual_rank M
  have hc := Finset.card_sdiff_add_card_eq_card hS
  have hr := matroidFinsetRank_le_rank M (M.E.toFinset \ S)
  have hdr := matroidFinsetRank_le_rank M✶ S
  omega

/-- Genuine polynomial duality: T_(M*)(x,y) = T_M(y,x), including loops,
coloops, empty ground and ambient elements outside the ground. -/
theorem matroidTuttePolynomial_dual {α : Type*} [Fintype α] (M : Matroid α) :
    matroidTuttePolynomial M✶ =
      MvPolynomial.rename Bool.not (matroidTuttePolynomial M) := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  unfold matroidTuttePolynomial
  rw [hg, map_sum]
  refine Finset.sum_nbij' (fun S => M.E.toFinset \ S)
    (fun S => M.E.toFinset \ S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro S hS
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro S hS
    rw [Finset.sdiff_sdiff_self_left, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]
  · intro S hS
    rw [Finset.sdiff_sdiff_self_left, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]
  · intro S hS
    obtain ⟨hd, hn⟩ := matroidFinset_dual_defects M S (Finset.mem_powerset.mp hS)
    rw [hd, hn]
    simp [MvPolynomial.rename_X, mul_comm]

/-- The duality identity holds at every integer evaluation, not only at a
particular counting specialization. -/
theorem matroidTuttePolynomial_eval_dual {α : Type*} [Fintype α]
    (M : Matroid α) (x y : ℤ) :
    MvPolynomial.eval (fun b => cond b y x) (matroidTuttePolynomial M✶) =
      MvPolynomial.eval (fun b => cond b x y) (matroidTuttePolynomial M) := by
  rw [matroidTuttePolynomial_dual, MvPolynomial.eval_rename]
  have hf : ((fun b => cond b y x) ∘ Bool.not) = (fun b => cond b x y) := by
    funext b
    cases b <;> rfl
  rw [hf]

/-- Actual spanning-set cardinality, defined from the library predicate. -/
def matroidSpanningSetCount {α : Type*} [Fintype α] (M : Matroid α) : ℕ :=
  Nat.card {S : Finset α // M.Spanning (S : Set α)}

/-- Ground complementation is an actual equivalence between independent
sets of the dual and spanning sets of the primal matroid. -/
def matroidDualIndependentSpanningEquiv {α : Type*} [Fintype α] (M : Matroid α) :
    {S : Finset α // M✶.Indep (S : Set α)} ≃
      {S : Finset α // M.Spanning (S : Set α)} where
  toFun S := ⟨M.E.toFinset \ S.1, by
    simpa only [Finset.coe_sdiff, Set.coe_toFinset] using
      (Matroid.Coindep.compl_spanning (show M.Coindep (S.1 : Set α) from S.2))⟩
  invFun S := ⟨M.E.toFinset \ S.1, by
    simpa only [Finset.coe_sdiff, Set.coe_toFinset] using S.2.compl_coindep⟩
  left_inv S := by
    apply Subtype.ext
    dsimp
    rw [Finset.sdiff_sdiff_self_left, Finset.inter_eq_right.mpr ?_]
    intro a ha
    exact Set.mem_toFinset.mpr (by simpa only [Matroid.dual_ground] using S.2.subset_ground ha)
  right_inv S := by
    apply Subtype.ext
    dsimp
    rw [Finset.sdiff_sdiff_self_left, Finset.inter_eq_right.mpr ?_]
    intro a ha
    exact Set.mem_toFinset.mpr (S.2.subset_ground ha)

theorem matroidSpanningSetCount_eq_dualIndependentSetCount
    {α : Type*} [Fintype α] (M : Matroid α) :
    matroidSpanningSetCount M = matroidIndependentSetCount M✶ := by
  rw [matroidSpanningSetCount, matroidIndependentSetCount_eq_natCard]
  exact Nat.card_congr (matroidDualIndependentSpanningEquiv M).symm

/-- The (1,2) specialization counts actual spanning ground subsets, derived
from polynomial duality and the already proved independent-set evaluation. -/
theorem matroidTuttePolynomial_eval_one_two {α : Type*} [Fintype α] (M : Matroid α) :
    MvPolynomial.eval (fun b => cond b (2 : ℤ) 1) (matroidTuttePolynomial M) =
      (matroidSpanningSetCount M : ℤ) := by
  rw [matroidSpanningSetCount_eq_dualIndependentSetCount]
  have h := matroidTuttePolynomial_eval_dual M 2 1
  rw [matroidTuttePolynomial_eval_two_one] at h
  exact h.symm

end

end DaisyRips
