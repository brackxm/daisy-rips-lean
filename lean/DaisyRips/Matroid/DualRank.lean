/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.TutteDuality

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Actual independent sets in a fixed cardinality layer. -/
def matroidIndependentLayerFinsets {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    Finset (Finset α) :=
  (matroidIndependenceFamily M).toFinset.filter (fun S => S.card = k)

theorem mem_matroidIndependentLayerFinsets {α : Type*} [Fintype α]
    (M : Matroid α) (k : ℕ) (S : Finset α) :
    S ∈ matroidIndependentLayerFinsets M k ↔ M.Indep (S : Set α) ∧ S.card = k := by
  simp [matroidIndependentLayerFinsets]

def matroidIndependentLayerCount {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) : ℕ :=
  (matroidIndependentLayerFinsets M k).card

theorem matroidIndep_card_le_rank {α : Type*} [Fintype α]
    (M : Matroid α) (S : Finset α) (hS : M.Indep (S : Set α)) :
    S.card ≤ M.eRank.toNat := by
  have h := matroidFinsetRank_le_rank M S
  rwa [(matroidFinsetRank_eq_card_iff M S).mpr hS] at h

theorem matroidIndependentSetCount_eq_sum_layers {α : Type*} [Fintype α]
    (M : Matroid α) :
    matroidIndependentSetCount M =
      ∑ k ∈ Finset.range (M.eRank.toNat + 1), matroidIndependentLayerCount M k := by
  unfold matroidIndependentSetCount matroidIndependentLayerCount matroidIndependentLayerFinsets
  apply Finset.card_eq_sum_card_fiberwise
  intro S hS
  apply Finset.mem_range.mpr
  have hSI : S ∈ matroidIndependenceFamily M := Set.mem_toFinset.mp hS
  exact Nat.lt_succ_of_le (matroidIndep_card_le_rank M S hSI)

theorem matroidIndependentLayerCount_zero {α : Type*} [Fintype α] (M : Matroid α) :
    matroidIndependentLayerCount M 0 = 1 := by
  have h : matroidIndependentLayerFinsets M 0 = {∅} := by
    ext S
    simp only [mem_matroidIndependentLayerFinsets, Finset.mem_singleton, Finset.card_eq_zero]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    simpa only [h, Finset.coe_empty] using M.empty_indep
  simp [matroidIndependentLayerCount, h]

theorem matroidIndependentLayerCount_eq_zero_of_rank_lt {α : Type*} [Fintype α]
    (M : Matroid α) (k : ℕ) (hk : M.eRank.toNat < k) :
    matroidIndependentLayerCount M k = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨hI, hcard⟩ := (mem_matroidIndependentLayerFinsets M k S).mp hS
  have h := matroidIndep_card_le_rank M S hI
  omega

theorem matroidIndependentLayerCount_one {α : Type*} [Fintype α] (M : Matroid α) :
    matroidIndependentLayerCount M 1 =
      (Finset.univ.filter (fun e : α => M.IsNonloop e)).card := by
  unfold matroidIndependentLayerCount
  symm
  refine Finset.card_bij (fun e _ => {e}) ?_ ?_ ?_
  · intro e he
    apply (mem_matroidIndependentLayerFinsets M 1 {e}).mpr
    exact ⟨by simpa only [Finset.coe_singleton] using
      (Finset.mem_filter.mp he).2.indep, by simp⟩
  · intro e he f hf h
    exact Finset.singleton_injective h
  · intro S hS
    obtain ⟨hI, hcard⟩ := (mem_matroidIndependentLayerFinsets M 1 S).mp hS
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩, rfl⟩
    exact Matroid.indep_singleton.mp (by simpa only [Finset.coe_singleton] using hI)

theorem matroidIndependentSetCount_rank_two {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M.eRank = 2) :
    matroidIndependentSetCount M = 1 + (Finset.univ.filter (fun e : α => M.IsNonloop e)).card +
      matroidIndependentLayerCount M 2 := by
  rw [matroidIndependentSetCount_eq_sum_layers]
  norm_num [hr, Finset.sum_range_succ, matroidIndependentLayerCount_zero,
    matroidIndependentLayerCount_one]

theorem matroidIndependentSetCount_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M.eRank = 3) :
    matroidIndependentSetCount M = 1 + (Finset.univ.filter (fun e : α => M.IsNonloop e)).card +
      matroidIndependentLayerCount M 2 + matroidIndependentLayerCount M 3 := by
  rw [matroidIndependentSetCount_eq_sum_layers]
  norm_num [hr, Finset.sum_range_succ, matroidIndependentLayerCount_zero,
    matroidIndependentLayerCount_one]

/-- Actual spanning is equivalent to containing an actual independent set
of full rank, with no supplied basis or spanning-count premise. -/
theorem matroidSpanning_iff_exists_indep_card {α : Type*} [Fintype α]
    (M : Matroid α) (X : Finset α) (hX : X ⊆ M.E.toFinset) :
    M.Spanning (X : Set α) ↔
      ∃ B : Finset α, B ⊆ X ∧ M.Indep (B : Set α) ∧ B.card = M.eRank.toNat := by
  have hXE : (X : Set α) ⊆ M.E := fun a ha => Set.mem_toFinset.mp (hX ha)
  constructor
  · intro hsp
    obtain ⟨B, hB⟩ := M.exists_isBasis (X : Set α)
    refine ⟨B.toFinset, ?_, ?_, ?_⟩
    · intro a ha
      exact hB.subset (Set.mem_toFinset.mp ha)
    · simpa only [Set.coe_toFinset] using hB.indep
    · have he := hB.encard_eq_eRk.trans hsp.eRk_eq
      simpa only [Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast] using
        congrArg ENat.toNat he
  · rintro ⟨B, hBX, hB, hcard⟩
    have hbase : M.IsBase (B : Set α) := hB.isBase_of_eRk_ge B.finite_toSet (by
      rw [← matroidRank_natCast M, ← matroidFinsetRank_natCast M B,
        (matroidFinsetRank_eq_card_iff M B).mpr hB, hcard])
    exact hbase.spanning_of_superset hBX hXE

/-- Duality characterizes actual primal independence by full dual rank of
the complement inside the actual ground. -/
theorem matroidIndep_iff_dual_complement_rank {α : Type*} [Fintype α]
    (M : Matroid α) (S : Finset α) (hS : S ⊆ M.E.toFinset) :
    M.Indep (S : Set α) ↔
      matroidFinsetRank M✶ (M.E.toFinset \ S) = M✶.eRank.toNat := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hd := matroidFinsetRank_dual_add_rank M✶ S (by rwa [hg])
  rw [Matroid.dual_dual] at hd
  rw [hg] at hd
  rw [← matroidFinsetRank_eq_card_iff M S]
  omega

theorem matroidIndep_iff_dual_complement_contains_basis {α : Type*} [Fintype α]
    (M : Matroid α) (S : Finset α) (hS : S ⊆ M.E.toFinset) :
    M.Indep (S : Set α) ↔
      ∃ B : Finset α, B ⊆ M.E.toFinset \ S ∧ M✶.Indep (B : Set α) ∧
        B.card = M✶.eRank.toNat := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hs := matroidSpanning_iff_exists_indep_card M✶ (M.E.toFinset \ S)
    (by rw [hg]; exact Finset.sdiff_subset)
  rw [← hs]
  have h := M✶.spanning_iff_compl_coindep (S := (M.E.toFinset \ S : Finset α)) (by
    intro a ha
    simpa only [Matroid.dual_ground] using Set.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1)
  simp only [Finset.coe_sdiff, Set.coe_toFinset, Matroid.dual_ground,
    Set.sdiff_sdiff_cancel_left (show (S : Set α) ⊆ M.E from
      fun a ha => Set.mem_toFinset.mp (hS ha)), Matroid.coindep_def, Matroid.dual_dual] at h
  simpa only [Finset.coe_sdiff, Set.coe_toFinset] using h.symm

theorem matroidIndep_of_dual_rank_two_iff {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) (S : Finset α) (hS : S ⊆ M.E.toFinset) :
    M.Indep (S : Set α) ↔
      ∃ B : Finset α, B ⊆ M.E.toFinset \ S ∧ M✶.Indep (B : Set α) ∧ B.card = 2 := by
  simpa only [hr, ENat.toNat_ofNat] using matroidIndep_iff_dual_complement_contains_basis M S hS

theorem matroidIndep_of_dual_rank_three_iff {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) (S : Finset α) (hS : S ⊆ M.E.toFinset) :
    M.Indep (S : Set α) ↔
      ∃ B : Finset α, B ⊆ M.E.toFinset \ S ∧ M✶.Indep (B : Set α) ∧ B.card = 3 := by
  simpa only [hr, ENat.toNat_ofNat] using matroidIndep_iff_dual_complement_contains_basis M S hS

theorem matroidLoopsFinset_subset_ground {α : Type*} [Fintype α] (M : Matroid α) :
    M.loops.toFinset ⊆ M.E.toFinset := by
  intro a ha
  exact Set.mem_toFinset.mpr (M.loops_subset_ground (Set.mem_toFinset.mp ha))

theorem matroidFinsetRank_eq_zero_iff_subset_loops {α : Type*} [Fintype α]
    (M : Matroid α) (S : Finset α) (hS : S ⊆ M.E.toFinset) :
    matroidFinsetRank M S = 0 ↔ (S : Set α) ⊆ M.loops := by
  have hSE : (S : Set α) ⊆ M.E := fun a ha => Set.mem_toFinset.mp (hS ha)
  constructor
  · intro h
    apply (M.eRk_eq_zero_iff hSE).mp
    rw [← matroidFinsetRank_natCast M S, h]
    rfl
  · intro h
    have hr : M.eRk (S : Set α) = 0 := (M.eRk_eq_zero_iff hSE).mpr h
    simp only [matroidFinsetRank, hr, ENat.toNat_zero]

/-- The corank-two dual rank formula in subtraction-free natural arithmetic. -/
theorem matroidFinsetRank_of_dual_rank_two {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) (S : Finset α) (hS : S ⊆ M.E.toFinset) :
    matroidFinsetRank M S + 2 = S.card + matroidFinsetRank M✶ (M.E.toFinset \ S) := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have h := matroidFinsetRank_dual_add_rank M✶ S (by rwa [hg])
  rw [Matroid.dual_dual, hg, hr] at h
  simpa only [ENat.toNat_ofNat, Nat.add_comm] using h

theorem matroidFinsetRank_of_dual_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) (S : Finset α) (hS : S ⊆ M.E.toFinset) :
    matroidFinsetRank M S + 3 = S.card + matroidFinsetRank M✶ (M.E.toFinset \ S) := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have h := matroidFinsetRank_dual_add_rank M✶ S (by rwa [hg])
  rw [Matroid.dual_dual, hg, hr] at h
  simpa only [ENat.toNat_ofNat, Nat.add_comm] using h

theorem matroidTuttePolynomial_eval_two_one_rank_two {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M.eRank = 2) :
    MvPolynomial.eval (fun b => cond b (1 : ℤ) 2) (matroidTuttePolynomial M) =
      ((1 + (Finset.univ.filter (fun e : α => M.IsNonloop e)).card +
        matroidIndependentLayerCount M 2 : ℕ) : ℤ) := by
  rw [matroidTuttePolynomial_eval_two_one, matroidIndependentSetCount_rank_two M hr]

theorem matroidTuttePolynomial_eval_two_one_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M.eRank = 3) :
    MvPolynomial.eval (fun b => cond b (1 : ℤ) 2) (matroidTuttePolynomial M) =
      ((1 + (Finset.univ.filter (fun e : α => M.IsNonloop e)).card +
        matroidIndependentLayerCount M 2 + matroidIndependentLayerCount M 3 : ℕ) : ℤ) := by
  rw [matroidTuttePolynomial_eval_two_one, matroidIndependentSetCount_rank_three M hr]

end

end DaisyRips
