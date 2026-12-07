/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.TutteDeletionContractionRank
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- A single rank/nullity summand in the independently defined polynomial. -/
def matroidTutteSubsetTerm {α : Type*} (M : Matroid α) (S : Finset α) :
    MvPolynomial Bool ℤ :=
  (MvPolynomial.X false - 1) ^ (M.eRank.toNat - matroidFinsetRank M S) *
  (MvPolynomial.X true - 1) ^ (S.card - matroidFinsetRank M S)

theorem matroidTuttePolynomial_eq_sumTerm {α : Type*} [Fintype α] (M : Matroid α) :
    matroidTuttePolynomial M = ∑ S ∈ M.E.toFinset.powerset, matroidTutteSubsetTerm M S := rfl

theorem matroidTutteSubsetTerm_deleteElem {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (S : Finset α) (hS : S ⊆ M.E.toFinset \ {e}) :
    matroidTutteSubsetTerm M S =
      (MvPolynomial.X false - 1) ^ (M.eRank.toNat - (M ＼ {e}).eRank.toNat) *
        matroidTutteSubsetTerm (M ＼ {e}) S := by
  have hd := matroidFinsetRank_deleteElem M e S hS
  have hs := matroidFinsetRank_le_rank (M ＼ {e}) S
  rw [hd] at hs
  have ht : (M ＼ {e}).eRank.toNat ≤ M.eRank.toNat := by
    rw [matroidRank_deleteElem]
    exact matroidFinsetRank_le_rank M _
  have hr : M.eRank.toNat - matroidFinsetRank M S =
      (M.eRank.toNat - (M ＼ {e}).eRank.toNat) +
        ((M ＼ {e}).eRank.toNat - matroidFinsetRank M S) := by omega
  unfold matroidTutteSubsetTerm
  rw [hd, hr, pow_add]
  ring

theorem matroidTutteSubsetTerm_insert_contractElem {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : e ∈ M.E)
    (S : Finset α) (hS : S ⊆ M.E.toFinset \ {e}) :
    matroidTutteSubsetTerm M (insert e S) =
      (MvPolynomial.X true - 1) ^ (1 - matroidFinsetRank M {e}) *
        matroidTutteSubsetTerm (M ／ {e}) S := by
  have hc := matroidFinsetRank_contractElem_add_singleton M e he S hS
  have ht := matroidRank_contractElem_add_singleton M e he
  have hs := matroidFinsetRank_le_card (M ／ {e}) S
  have hr := matroidFinsetRank_le_rank (M ／ {e}) S
  have he1 : matroidFinsetRank M {e} ≤ 1 := by
    simpa using matroidFinsetRank_le_card M {e}
  have heS : e ∉ S := by
    intro h
    exact (Finset.mem_sdiff.mp (hS h)).2 (by simp)
  have hcard := Finset.card_insert_of_notMem heS
  have hdef : M.eRank.toNat - matroidFinsetRank M (insert e S) =
      (M ／ {e}).eRank.toNat - matroidFinsetRank (M ／ {e}) S := by omega
  have hnull : (insert e S).card - matroidFinsetRank M (insert e S) =
      (S.card - matroidFinsetRank (M ／ {e}) S) + (1 - matroidFinsetRank M {e}) := by omega
  unfold matroidTutteSubsetTerm
  rw [hdef, hnull, pow_add]
  ring

/-- The universal subset split for an actual ground element. Ordinary,
loop and coloop recurrences follow by the proved rank losses. -/
theorem matroidTuttePolynomial_delete_contraction_split {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : e ∈ M.E) :
    matroidTuttePolynomial M =
      (MvPolynomial.X false - 1) ^ (M.eRank.toNat - (M ＼ {e}).eRank.toNat) *
        matroidTuttePolynomial (M ＼ {e}) +
      (MvPolynomial.X true - 1) ^ (1 - matroidFinsetRank M {e}) *
        matroidTuttePolynomial (M ／ {e}) := by
  have hE : insert e (M.E.toFinset \ {e}) = M.E.toFinset := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase (Set.mem_toFinset.mpr he)]
  rw [matroidTuttePolynomial_eq_sumTerm M, ← hE,
    Finset.sum_powerset_insert (by simp), matroidTuttePolynomial_eq_sumTerm (M ＼ {e}),
    matroidTuttePolynomial_eq_sumTerm (M ／ {e}), matroidDeleteElem_groundFinset,
    matroidContractElem_groundFinset, Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (fun a b : MvPolynomial Bool ℤ => a + b)
  · apply Finset.sum_congr rfl
    intro S hS
    exact matroidTutteSubsetTerm_deleteElem M e S (Finset.mem_powerset.mp hS)
  · apply Finset.sum_congr rfl
    intro S hS
    exact matroidTutteSubsetTerm_insert_contractElem M e he S (Finset.mem_powerset.mp hS)

theorem matroidRank_deleteElem_of_not_isColoop {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : ¬ M.IsColoop e) :
    (M ＼ {e}).eRank.toNat = M.eRank.toNat := by
  have hs : M.Spanning (M.E \ {e}) := by
    rwa [Matroid.isColoop_iff_sdiff_not_spanning, not_not] at he
  exact congrArg ENat.toNat hs.eRank_restrict

theorem matroidFinsetRank_singleton_of_isLoop {α : Type*}
    (M : Matroid α) (e : α) (he : M.IsLoop e) : matroidFinsetRank M {e} = 0 := by
  simp only [matroidFinsetRank, Finset.coe_singleton, he.eRk_eq, ENat.toNat_zero]

theorem matroidFinsetRank_singleton_of_isNonloop {α : Type*}
    (M : Matroid α) (e : α) (he : M.IsNonloop e) : matroidFinsetRank M {e} = 1 := by
  simp only [matroidFinsetRank, Finset.coe_singleton, he.eRk_eq, ENat.toNat_one]

/-- Ordinary deletion-contraction for the rank-defined actual Tutte polynomial.
The ground hypothesis excludes ambient elements that are absent from M. -/
theorem matroidTuttePolynomial_delete_contraction {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : e ∈ M.E)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) :
    matroidTuttePolynomial M =
      matroidTuttePolynomial (M ＼ {e}) + matroidTuttePolynomial (M ／ {e}) := by
  have hn : M.IsNonloop e := (Matroid.not_isLoop_iff he).mp hl
  rw [matroidTuttePolynomial_delete_contraction_split M e he,
    matroidRank_deleteElem_of_not_isColoop M e hc,
    matroidFinsetRank_singleton_of_isNonloop M e hn]
  simp

/-- A genuine loop contributes the y factor. -/
theorem matroidTuttePolynomial_loop {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : M.IsLoop e) :
    matroidTuttePolynomial M =
      MvPolynomial.X true * matroidTuttePolynomial (M ＼ {e}) := by
  have hcd : M ／ {e} = M ＼ {e} :=
    M.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr he)
  rw [matroidTuttePolynomial_delete_contraction_split M e he.mem_ground,
    matroidRank_deleteElem_of_not_isColoop M e he.not_isColoop,
    matroidFinsetRank_singleton_of_isLoop M e he, hcd]
  simp only [Nat.sub_self, Nat.sub_zero, pow_zero, pow_one, one_mul]
  ring

/-- A genuine coloop contributes the x factor. -/
theorem matroidTuttePolynomial_coloop {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : M.IsColoop e) :
    matroidTuttePolynomial M =
      MvPolynomial.X false * matroidTuttePolynomial (M ／ {e}) := by
  have hcd : M ／ {e} = M ＼ {e} :=
    M.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr he)
  have hr := matroidRank_contractElem_add_singleton M e he.mem_ground
  rw [matroidFinsetRank_singleton_of_isNonloop M e he.isNonloop, hcd] at hr
  have hd : M.eRank.toNat - (M ＼ {e}).eRank.toNat = 1 := by omega
  rw [matroidTuttePolynomial_delete_contraction_split M e he.mem_ground,
    hd, matroidFinsetRank_singleton_of_isNonloop M e he.isNonloop, hcd]
  simp only [Nat.sub_self, pow_zero, pow_one, one_mul]
  ring

/-- Deleting an ambient point outside the actual ground leaves T unchanged. -/
theorem matroidTuttePolynomial_deleteElem_of_notMem_ground {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : e ∉ M.E) :
    matroidTuttePolynomial (M ＼ {e}) = matroidTuttePolynomial M := by
  rw [M.deleteElem_eq_self he]

/-- Contracting an ambient point outside the actual ground leaves T unchanged. -/
theorem matroidTuttePolynomial_contractElem_of_notMem_ground {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : e ∉ M.E) :
    matroidTuttePolynomial (M ／ {e}) = matroidTuttePolynomial M := by
  rw [M.contractElem_eq_self he]

theorem matroidTuttePolynomial_eval_delete_contraction {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : e ∈ M.E)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) (x y : ℤ) :
    MvPolynomial.eval (fun b => cond b y x) (matroidTuttePolynomial M) =
      MvPolynomial.eval (fun b => cond b y x) (matroidTuttePolynomial (M ＼ {e})) +
      MvPolynomial.eval (fun b => cond b y x) (matroidTuttePolynomial (M ／ {e})) := by
  rw [matroidTuttePolynomial_delete_contraction M e he hl hc, map_add]

theorem matroidTuttePolynomial_eval_loop {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : M.IsLoop e) (x y : ℤ) :
    MvPolynomial.eval (fun b => cond b y x) (matroidTuttePolynomial M) =
      y * MvPolynomial.eval (fun b => cond b y x) (matroidTuttePolynomial (M ＼ {e})) := by
  rw [matroidTuttePolynomial_loop M e he, map_mul, MvPolynomial.eval_X]
  rfl

theorem matroidTuttePolynomial_eval_coloop {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : M.IsColoop e) (x y : ℤ) :
    MvPolynomial.eval (fun b => cond b y x) (matroidTuttePolynomial M) =
      x * MvPolynomial.eval (fun b => cond b y x) (matroidTuttePolynomial (M ／ {e})) := by
  rw [matroidTuttePolynomial_coloop M e he, map_mul, MvPolynomial.eval_X]
  rfl

/-- The evaluation theorem yields an identity for actual independent-set
cardinalities. This includes coloops and does not assert sphere-count additivity. -/
theorem matroidIndependentSetCount_delete_contraction {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : M.IsNonloop e) :
    matroidIndependentSetCount M = matroidIndependentSetCount (M ＼ {e}) +
      matroidIndependentSetCount (M ／ {e}) := by
  by_cases hc : M.IsColoop e
  · have h := matroidTuttePolynomial_eval_coloop M e hc 2 1
    simp_rw [matroidTuttePolynomial_eval_two_one] at h
    have hcd : M ／ {e} = M ＼ {e} :=
      M.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr hc)
    rw [hcd] at h ⊢
    exact_mod_cast (by linarith [h] :
      (matroidIndependentSetCount M : ℤ) =
        (matroidIndependentSetCount (M ＼ {e}) : ℤ) +
        (matroidIndependentSetCount (M ＼ {e}) : ℤ))
  · have h := matroidTuttePolynomial_eval_delete_contraction M e he.mem_ground
      he.not_isLoop hc 2 1
    simp_rw [matroidTuttePolynomial_eval_two_one] at h
    exact_mod_cast h

theorem matroidIndependentSetCount_delete_loop {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : M.IsLoop e) :
    matroidIndependentSetCount M = matroidIndependentSetCount (M ＼ {e}) := by
  have h := matroidTuttePolynomial_eval_loop M e he 2 1
  simp_rw [matroidTuttePolynomial_eval_two_one] at h
  simpa only [one_mul, Int.natCast_inj] using h

end

end DaisyRips
