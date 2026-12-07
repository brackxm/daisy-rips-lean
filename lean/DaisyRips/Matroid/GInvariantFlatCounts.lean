/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CyclicFlats
import DaisyRips.Matroid.GInvariant
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Flat counts from the G-invariant

For a three-step weak chain `B ⊆ A ⊆ C`, requiring full rank loss from `A`
to `B` makes `A \ B` a subset of the coloops of the restriction to `A`.
Requiring equal rank for `A` and `C` makes `C \ A` a subset of the
closure difference. Summing with signs over that second subset isolates
flats, and the polynomial weight on the first subset records the number
of coloops.
-/

open Finset Set
open scoped Classical Matroid Polynomial

namespace DaisyRips

noncomputable section

private def restrictionColoopFinset {α : Type*} [Fintype α] (M : Matroid α) (A : Finset α) :
    Finset α :=
  (M ↾ (A : Set α)).coloops.toFinset

private theorem coe_restrictionColoopFinset {α : Type*} [Fintype α]
    (M : Matroid α) (A : Finset α) :
    (↑(restrictionColoopFinset M A) : Set α) = (M ↾ (A : Set α)).coloops :=
  Set.coe_toFinset _

private theorem restrictionColoopFinset_subset {α : Type*} [Fintype α]
    (M : Matroid α) (A : Finset α) :
    restrictionColoopFinset M A ⊆ A := by
  apply Finset.coe_subset.mp
  rw [coe_restrictionColoopFinset]
  exact (M ↾ (A : Set α)).coloops_subset_ground

/-- Deleting a subset of a restriction loses the maximum possible rank
exactly when the deleted elements are all coloops of the restriction. -/
theorem matroidFinsetRank_eq_add_sdiff_card_iff {α : Type*} [Fintype α]
    (M : Matroid α) {A B : Finset α} (hBA : B ⊆ A) (hA : (A : Set α) ⊆ M.E) :
    matroidFinsetRank M A = matroidFinsetRank M B + (A \ B).card ↔
      (↑(A \ B) : Set α) ⊆ (M ↾ (A : Set α)).coloops := by
  have hBs := Finset.coe_subset.mpr hBA
  have count_basis {S : Finset α} {I : Set α} (hI : M.IsBasis I (S : Set α)) :
      I.ncard = matroidFinsetRank M S :=
    congrArg ENat.toNat hI.encard_eq_eRk
  rw [Finset.coe_sdiff]
  constructor
  · intro hr e he
    apply Matroid.isColoop_iff_forall_mem_isBase.mpr
    intro D hD
    have hDA : M.IsBasis D (A : Set α) := (Matroid.isBase_restrict_iff hA).mp hD
    have hle : (D ∩ (B : Set α)).ncard ≤ matroidFinsetRank M B := by
      exact ENat.toNat_le_toNat
        ((hDA.indep.subset Set.inter_subset_left).encard_le_eRk_of_subset Set.inter_subset_right)
        (by rw [← matroidFinsetRank_natCast M B]; exact ENat.natCast_ne_top _)
    have hsub : D \ (B : Set α) ⊆ (A : Set α) \ (B : Set α) :=
      Set.sdiff_subset_sdiff_left hDA.subset
    have hcard := Set.ncard_inter_add_ncard_sdiff_eq_ncard D (B : Set α) (Set.toFinite D)
    have hDiff : ((A : Set α) \ (B : Set α)).ncard = (A \ B).card := by
      rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
    have hEq : D \ (B : Set α) = (A : Set α) \ (B : Set α) := by
      apply Set.eq_of_subset_of_ncard_le hsub
      rw [count_basis hDA, hr] at hcard
      rw [hDiff]
      omega
    exact (show e ∈ D \ (B : Set α) from hEq ▸ he).1
  · intro hc
    obtain ⟨I, hI⟩ := M.exists_isBasis (B : Set α) (hBs.trans hA)
    obtain ⟨D, hD, hDB⟩ := hI.exists_isBasis_inter_eq_of_superset hBs hA
    have hcoloops := ((Matroid.isBase_restrict_iff hA).mpr hD).coloops_subset
    have hd : D \ (B : Set α) = (A : Set α) \ (B : Set α) :=
      (Set.sdiff_subset_sdiff_left hD.subset).antisymm fun e he => ⟨hcoloops (hc he), he.2⟩
    have hcount := Set.ncard_inter_add_ncard_sdiff_eq_ncard D (B : Set α) (Set.toFinite D)
    rw [hDB, hd, ← Finset.coe_sdiff, Set.ncard_coe_finset, count_basis hI, count_basis hD] at hcount
    exact hcount.symm

private theorem finsetRank_eq_iff_subset_closure {α : Type*} [Fintype α]
    (M : Matroid α) {A C : Finset α} (hAC : A ⊆ C) (hC : (C : Set α) ⊆ M.E) :
    matroidFinsetRank M C = matroidFinsetRank M A ↔ (C : Set α) ⊆ M.closure (A : Set α) := by
  have hA : M.eRk (A : Set α) ≠ ⊤ := by
    rw [← matroidFinsetRank_natCast M A]
    exact ENat.natCast_ne_top _
  constructor
  · intro h
    have hr : M.eRk (C : Set α) = M.eRk (A : Set α) := by
      rw [← matroidFinsetRank_natCast M C, ← matroidFinsetRank_natCast M A, h]
    have hc := (Matroid.eRk_ne_top_iff.mp hA).closure_eq_closure_of_subset_of_eRk_ge_eRk
      (Finset.coe_subset.mpr hAC) hr.le
    rw [hc]
    exact M.subset_closure _ hC
  · intro h
    have hr := M.eRk_mono h
    rw [M.eRk_closure_eq] at hr
    exact congrArg ENat.toNat (hr.antisymm (M.eRk_mono (Finset.coe_subset.mpr hAC)))

private def closureFinset {α : Type*} [Fintype α] (M : Matroid α) (A : Finset α) :
    Finset α :=
  (M.closure (A : Set α)).toFinset

private theorem closureFinset_subset_ground {α : Type*} [Fintype α] (M : Matroid α) (A : Finset α) :
    closureFinset M A ⊆ M.E.toFinset := by
  intro x hx
  exact Set.mem_toFinset.mpr (M.closure_subset_ground _ (Set.mem_toFinset.mp hx))

private theorem subset_closureFinset {α : Type*} [Fintype α] (M : Matroid α) {A : Finset α}
    (hA : A ⊆ M.E.toFinset) : A ⊆ closureFinset M A := by
  intro x hx
  exact Set.mem_toFinset.mpr (M.subset_closure _ (by simpa using hA) hx)

private def rankSizeSubsets {α : Type*} [Fintype α] (M : Matroid α) (s r : ℕ) :
    Finset (Finset α) :=
  M.E.toFinset.powerset.filter fun A => A.card = s ∧ matroidFinsetRank M A = r

private theorem mem_rankSizeSubsets {α : Type*} [Fintype α] {M : Matroid α}
    {s r : ℕ} {A : Finset α} :
    A ∈ rankSizeSubsets M s r ↔ A ⊆ M.E.toFinset ∧ A.card = s ∧ matroidFinsetRank M A = r := by
  rw [rankSizeSubsets, Finset.mem_filter, Finset.mem_powerset]

private def coloopChainProfile (s r : ℕ) (p : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Prop :=
  p.1 1 = s ∧ p.2 1 = r ∧ p.2 1 = p.2 0 + (p.1 1 - p.1 0) ∧ p.2 2 = p.2 1

private def coloopChains {α : Type*} [Fintype α] (M : Matroid α) (s r : ℕ) :
    Finset (Fin 3 → Finset α) :=
  (matroidWeakChains M 3).filter fun A => coloopChainProfile s r (matroidChainRankProfile M A)

private theorem mem_coloopChains {α : Type*} [Fintype α] {M : Matroid α}
    {s r : ℕ} {A : Fin 3 → Finset α} :
    A ∈ coloopChains M s r ↔
      A 0 ⊆ A 1 ∧ A 1 ⊆ A 2 ∧ A 1 ∈ rankSizeSubsets M s r ∧
        A 1 \ A 0 ⊆ restrictionColoopFinset M (A 1) ∧ A 2 ⊆ closureFinset M (A 1) := by
  have hC (hA : A 2 ⊆ M.E.toFinset) : (A 2 : Set α) ⊆ M.E := by
    simpa only [Finset.coe_subset, Set.coe_toFinset] using Finset.coe_subset.mpr hA
  have hG (hA : A 1 ⊆ M.E.toFinset) : (A 1 : Set α) ⊆ M.E := by
    simpa only [Finset.coe_subset, Set.coe_toFinset] using Finset.coe_subset.mpr hA
  constructor
  · intro h
    obtain ⟨hc, hp⟩ := Finset.mem_filter.mp h
    obtain ⟨hm, hg⟩ := (Finset.mem_filter.mp hc).2
    have h01 : A 0 ⊆ A 1 := hm (by decide)
    have h12 : A 1 ⊆ A 2 := hm (by decide)
    change (A 1).card = s ∧ matroidFinsetRank M (A 1) = r ∧
      matroidFinsetRank M (A 1) = matroidFinsetRank M (A 0) + ((A 1).card - (A 0).card) ∧
      matroidFinsetRank M (A 2) = matroidFinsetRank M (A 1) at hp
    refine ⟨h01, h12, mem_rankSizeSubsets.mpr ⟨hg 1, hp.1, hp.2.1⟩, ?_, ?_⟩
    · apply Finset.coe_subset.mp
      rw [coe_restrictionColoopFinset]
      apply (matroidFinsetRank_eq_add_sdiff_card_iff M h01 (hG (hg 1))).mp
      rw [Finset.card_sdiff_of_subset h01]
      exact hp.2.2.1
    · intro a ha
      exact Set.mem_toFinset.mpr ((finsetRank_eq_iff_subset_closure M h12 (hC (hg 2))).mp hp.2.2.2 ha)
  · rintro ⟨h01, h12, ha, hr, hc⟩
    obtain ⟨hg, hs, hR⟩ := mem_rankSizeSubsets.mp ha
    have hE := hc.trans (closureFinset_subset_ground M (A 1))
    have hm : Monotone A := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact Finset.Subset.rfl | exact h01 | exact h12 | exact h01.trans h12 | contradiction
    have hA (i : Fin 3) : A i ⊆ M.E.toFinset := by
      fin_cases i
      · exact h01.trans hg
      · exact hg
      · exact hE
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hA⟩, ?_⟩
    refine ⟨hs, hR, ?_, ?_⟩
    · change matroidFinsetRank M (A 1) = matroidFinsetRank M (A 0) + ((A 1).card - (A 0).card)
      rw [← Finset.card_sdiff_of_subset h01]
      apply (matroidFinsetRank_eq_add_sdiff_card_iff M h01 (hG hg)).mpr
      rw [← coe_restrictionColoopFinset]
      exact Finset.coe_subset.mpr hr
    · apply (finsetRank_eq_iff_subset_closure M h12 (hC hE)).mpr
      intro a ha
      exact Set.mem_toFinset.mp (hc ha)

private def chainDifferences {α : Type*} [Fintype α] (M : Matroid α) (s r : ℕ) :
    Finset (Σ _ : Finset α, Finset α × Finset α) :=
  (rankSizeSubsets M s r).sigma fun A =>
    (restrictionColoopFinset M A).powerset ×ˢ (closureFinset M A \ A).powerset

private def chainFromDifferences {α : Type*}
    (p : Σ _ : Finset α, Finset α × Finset α) : Fin 3 → Finset α :=
  ![p.1 \ p.2.1, p.1, p.1 ∪ p.2.2]

private theorem chainDifference_mem_parts {α : Type*} [Fintype α] {M : Matroid α} {s r : ℕ}
    {p : Σ _ : Finset α, Finset α × Finset α} (hp : p ∈ chainDifferences M s r) :
    p.1 ∈ rankSizeSubsets M s r ∧ p.2.1 ⊆ restrictionColoopFinset M p.1 ∧
      p.2.2 ⊆ closureFinset M p.1 \ p.1 := by
  rw [chainDifferences, Finset.mem_sigma, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
  exact hp

private theorem chainFromDifferences_mem {α : Type*} [Fintype α] {M : Matroid α} {s r : ℕ}
    {p : Σ _ : Finset α, Finset α × Finset α} (hp : p ∈ chainDifferences M s r) :
    chainFromDifferences p ∈ coloopChains M s r := by
  obtain ⟨hp0, hp1, hp2⟩ := chainDifference_mem_parts hp
  have hJ : p.2.1 ⊆ p.1 := hp1.trans (restrictionColoopFinset_subset M p.1)
  have hA : p.1 ⊆ closureFinset M p.1 := subset_closureFinset M (mem_rankSizeSubsets.mp hp0).1
  apply mem_coloopChains.mpr
  change p.1 \ p.2.1 ⊆ p.1 ∧ p.1 ⊆ p.1 ∪ p.2.2 ∧ p.1 ∈ rankSizeSubsets M s r ∧
    p.1 \ (p.1 \ p.2.1) ⊆ restrictionColoopFinset M p.1 ∧ p.1 ∪ p.2.2 ⊆ closureFinset M p.1
  rw [Finset.sdiff_sdiff_eq_self hJ]
  exact ⟨Finset.sdiff_subset, Finset.subset_union_left, hp0, hp1,
    Finset.union_subset hA (hp2.trans Finset.sdiff_subset)⟩

private theorem disjoint_closure_difference {α : Type*} [Fintype α]
    (M : Matroid α) (A : Finset α) : Disjoint A (closureFinset M A \ A) :=
  Finset.disjoint_left.mpr fun _ ha hc => (Finset.mem_sdiff.mp hc).2 ha

private theorem chainFromDifferences_injOn {α : Type*} [Fintype α] (M : Matroid α) (s r : ℕ) :
    Set.InjOn chainFromDifferences (↑(chainDifferences M s r) : Set (Σ _ : Finset α, Finset α × Finset α)) := by
  rintro ⟨A, J, K⟩ hp ⟨A', J', K'⟩ hp' h
  have hA : A = A' := congrFun h 1
  subst A'
  obtain ⟨_, hJ, hK⟩ := chainDifference_mem_parts hp
  obtain ⟨_, hJ', hK'⟩ := chainDifference_mem_parts hp'
  have hj : A \ J = A \ J' := congrFun h 0
  have hk : A ∪ K = A ∪ K' := congrFun h 2
  have heJ := congrArg (fun S : Finset α => A \ S) hj
  rw [Finset.sdiff_sdiff_eq_self (hJ.trans (restrictionColoopFinset_subset M A)),
    Finset.sdiff_sdiff_eq_self (hJ'.trans (restrictionColoopFinset_subset M A))] at heJ
  have heK := congrArg (fun S : Finset α => S \ A) hk
  change K ⊆ closureFinset M A \ A at hK
  change K' ⊆ closureFinset M A \ A at hK'
  have hd := disjoint_closure_difference M A
  rw [Finset.union_sdiff_cancel_left (hd.mono_right hK),
    Finset.union_sdiff_cancel_left (hd.mono_right hK')] at heK
  change J = J' at heJ
  subst J'
  subst K'
  rfl

private theorem chainFromDifferences_surjOn {α : Type*} [Fintype α] (M : Matroid α) (s r : ℕ) :
    Set.SurjOn chainFromDifferences (↑(chainDifferences M s r) : Set (Σ _ : Finset α, Finset α × Finset α))
      (↑(coloopChains M s r) : Set (Fin 3 → Finset α)) := by
  intro A hA
  obtain ⟨h01, h12, ha, hr, hc⟩ := mem_coloopChains.mp hA
  refine ⟨⟨A 1, A 1 \ A 0, A 2 \ A 1⟩, ?_, ?_⟩
  · exact Finset.mem_sigma.mpr ⟨ha, Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hr,
      Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left (A 1) hc)⟩⟩
  · funext i
    fin_cases i
    · exact Finset.sdiff_sdiff_eq_self h01
    · rfl
    · change A 1 ∪ (A 2 \ A 1) = A 2
      rw [Finset.union_comm, Finset.sdiff_union_of_subset h12]

private def chainWeight (p : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Polynomial ℤ :=
  (Polynomial.X - 1) ^ (p.1 1 - p.1 0) * (-1) ^ (p.1 2 - p.1 1)

private theorem sum_coloopChains_eq_differences {α : Type*} [Fintype α] (M : Matroid α) (s r : ℕ) :
    (∑ A ∈ coloopChains M s r, chainWeight (matroidChainRankProfile M A)) =
      ∑ A ∈ rankSizeSubsets M s r, ∑ J ∈ (restrictionColoopFinset M A).powerset,
        ∑ K ∈ (closureFinset M A \ A).powerset,
          (Polynomial.X - 1 : Polynomial ℤ) ^ J.card * (-1) ^ K.card := by
  simp only [← Finset.sum_product', Finset.sum_sigma']
  change _ = ∑ p ∈ chainDifferences M s r, (Polynomial.X - 1) ^ p.2.1.card * (-1) ^ p.2.2.card
  symm
  apply Finset.sum_bij (fun p _ => chainFromDifferences p)
  · exact fun _ hp => chainFromDifferences_mem hp
  · exact fun _ hp _ hq h => chainFromDifferences_injOn M s r hp hq h
  · intro A hA
    obtain ⟨p, hp, he⟩ := chainFromDifferences_surjOn M s r hA
    exact ⟨p, hp, he⟩
  · intro p hp
    obtain ⟨_, hJ, hK⟩ := chainDifference_mem_parts hp
    have hJ' : p.2.1 ⊆ p.1 := hJ.trans (restrictionColoopFinset_subset M p.1)
    have hd := disjoint_closure_difference M p.1
    have hK' := hd.mono_right hK
    change (Polynomial.X - 1 : Polynomial ℤ) ^ p.2.1.card * (-1) ^ p.2.2.card =
      (Polynomial.X - 1) ^ (p.1.card - (p.1 \ p.2.1).card) *
        (-1) ^ ((p.1 ∪ p.2.2).card - p.1.card)
    rw [Finset.card_sdiff_of_subset hJ', Finset.card_union_of_disjoint hK',
      Nat.sub_sub_self (Finset.card_le_card hJ'), Nat.add_sub_cancel_left]

private def flatRankSizeFinsets {α : Type*} [Fintype α] (M : Matroid α) (s r : ℕ) :
    Finset (Finset α) :=
  (rankSizeSubsets M s r).filter fun A => M.IsFlat (A : Set α)

/-- The number of flats of size `s` and rank `r` with `c` coloops in their restrictions. -/
def matroidFlatColoopCount {α : Type*} [Fintype α] (M : Matroid α) (s r c : ℕ) : ℕ :=
  ((flatRankSizeFinsets M s r).filter fun A => (restrictionColoopFinset M A).card = c).card

private def flatColoopEnumerator {α : Type*} [Fintype α] (M : Matroid α) (s r : ℕ) :
    Polynomial ℤ :=
  ∑ A ∈ flatRankSizeFinsets M s r, Polynomial.X ^ (restrictionColoopFinset M A).card

private theorem sum_pow_card_add_one {R α : Type*} [CommSemiring R] (x : R) (S : Finset α) :
    ∑ A ∈ S.powerset, x ^ A.card = (x + 1) ^ S.card := by
  simpa only [one_pow, mul_one] using Finset.sum_pow_mul_eq_add_pow x 1 S

private theorem mem_rankSizeSubsets_sdiff_empty_iff_flat {α : Type*} [Fintype α]
    {M : Matroid α} {s r : ℕ} {A : Finset α} (ha : A ∈ rankSizeSubsets M s r) :
    closureFinset M A \ A = ∅ ↔ M.IsFlat (A : Set α) := by
  rw [Finset.sdiff_eq_empty_iff_subset, Matroid.isFlat_iff_closure_eq]
  have hA := subset_closureFinset M (mem_rankSizeSubsets.mp ha).1
  have hc : (closureFinset M A : Set α) = M.closure (A : Set α) := Set.coe_toFinset _
  constructor
  · intro hn
    rw [← hc, Finset.coe_inj]
    exact hn.antisymm hA
  · intro h
    apply Finset.coe_subset.mp
    rw [hc, h]

private theorem sum_coloopChains_eq_flatEnumerator {α : Type*} [Fintype α]
    (M : Matroid α) (s r : ℕ) :
    (∑ A ∈ coloopChains M s r, chainWeight (matroidChainRankProfile M A)) =
      flatColoopEnumerator M s r := by
  rw [sum_coloopChains_eq_differences, flatColoopEnumerator, flatRankSizeFinsets, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A hA
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_pow_card_add_one, sum_pow_card_add_one, sub_add_cancel, neg_add_cancel]
  by_cases h : closureFinset M A \ A = ∅
  · simp [h, (mem_rankSizeSubsets_sdiff_empty_iff_flat hA).mp h]
  · have hpos : 0 < (closureFinset M A \ A).card := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    have hf : ¬ M.IsFlat (A : Set α) :=
      fun hF => h ((mem_rankSizeSubsets_sdiff_empty_iff_flat hA).mpr hF)
    rw [ite_eq_right hf, zero_pow hpos.ne', mul_zero]

private theorem flatColoopEnumerator_eq_of_GInvariant_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (h : matroidGInvariant M = matroidGInvariant N) (s r : ℕ) :
    flatColoopEnumerator M s r = flatColoopEnumerator N s r := by
  rw [← sum_coloopChains_eq_flatEnumerator M, ← sum_coloopChains_eq_flatEnumerator N]
  simpa only [coloopChains, Finset.sum_filter] using
    matroidChainWeightedSum_eq_of_GInvariant_eq M N h 3
      (fun p => if coloopChainProfile s r p then chainWeight p else 0)

private theorem flatColoopEnumerator_coeff {α : Type*} [Fintype α] (M : Matroid α) (s r c : ℕ) :
    (flatColoopEnumerator M s r).coeff c = (matroidFlatColoopCount M s r c : ℤ) := by
  simp only [flatColoopEnumerator, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    matroidFlatColoopCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, eq_comm]
  apply Finset.sum_congr rfl
  intro A _
  split
  · simp_all only [Nat.cast_one]
  · simp_all only [Nat.cast_zero]

/-- Derksen's G-invariant determines the flat counts with prescribed size, rank,
and number of restriction coloops (Bonin and Kung, Proposition 5.5). -/
theorem matroidFlatColoopCount_eq_of_GInvariant_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (h : matroidGInvariant M = matroidGInvariant N) (s r c : ℕ) :
    matroidFlatColoopCount M s r c = matroidFlatColoopCount N s r c := by
  have hc := congrArg (fun P : Polynomial ℤ => P.coeff c)
    (flatColoopEnumerator_eq_of_GInvariant_eq M N h s r)
  rw [flatColoopEnumerator_coeff, flatColoopEnumerator_coeff] at hc
  exact_mod_cast hc

private abbrev FlatColoopProfile {α : Type*} (M : Matroid α) (s r c : ℕ) (A : Set α) : Prop :=
  M.IsFlat A ∧ A.ncard = s ∧ (M.eRk A).toNat = r ∧ (M ↾ A).coloops.ncard = c

private theorem mem_flatColoopProfileFinset {α : Type*} [Fintype α] (M : Matroid α) (s r c : ℕ)
    (A : Finset α) :
    A ∈ (flatRankSizeFinsets M s r).filter (fun A => (restrictionColoopFinset M A).card = c) ↔
      FlatColoopProfile M s r c A := by
  have hc : (restrictionColoopFinset M A).card = (M ↾ (A : Set α)).coloops.ncard := by
    rw [← Set.ncard_coe_finset, coe_restrictionColoopFinset]
  rw [Finset.mem_filter, flatRankSizeFinsets, Finset.mem_filter, mem_rankSizeSubsets, hc]
  simp only [FlatColoopProfile, Set.ncard_coe_finset, matroidFinsetRank]
  constructor
  · rintro ⟨⟨⟨_, hs, hr⟩, hF⟩, hc⟩
    exact ⟨hF, hs, hr, hc⟩
  · rintro ⟨hF, hs, hr, hc⟩
    have hg : A ⊆ M.E.toFinset := Finset.coe_subset.mp (by simpa only [Set.coe_toFinset] using hF.subset_ground)
    exact ⟨⟨⟨hg, hs, hr⟩, hF⟩, hc⟩

private theorem matroidFlatColoopCount_eq_card {α : Type*} [Fintype α]
    (M : Matroid α) (s r c : ℕ) :
    matroidFlatColoopCount M s r c = Nat.card {A : Set α // FlatColoopProfile M s r c A} := by
  let S := (flatRankSizeFinsets M s r).filter (fun A => (restrictionColoopFinset M A).card = c)
  let e : ↥S ≃ {A : Set α // FlatColoopProfile M s r c A} :=
    { toFun := fun A => ⟨(A.val : Set α), (mem_flatColoopProfileFinset M s r c A.val).mp A.prop⟩
      invFun := fun A => ⟨A.val.toFinite.toFinset,
        (mem_flatColoopProfileFinset M s r c _).mpr (by simpa only [Set.Finite.coe_toFinset] using A.prop)⟩
      left_inv := fun A => by
        apply Subtype.ext
        apply Finset.coe_injective
        exact Set.Finite.coe_toFinset _
      right_inv := fun A => Subtype.ext (Set.Finite.coe_toFinset _) }
  change S.card = _
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

private theorem matroidMapEmbedding_restrict_coloops_image {α β : Type*}
    (M : Matroid α) (f : α ↪ β) {A : Set α} (hA : A ⊆ M.E) :
    ((M.mapEmbedding f) ↾ (f '' A)).coloops = f '' (M ↾ A).coloops := by
  let N := M.mapEmbedding f
  have hIA : f '' A ⊆ N.E := Set.image_mono hA
  have hc (e : α) : (N ↾ (f '' A)).IsColoop (f e) ↔ (M ↾ A).IsColoop e := by
    have hcl : f e ∈ N.closure ((f '' A) \ {f e}) ↔ e ∈ M.closure (A \ {e}) := by
      change f e ∈ (M.mapEmbedding f).closure ((f '' A) \ {f e}) ↔ _
      rw [← Set.image_singleton, ← Set.image_sdiff f.injective, matroidMapEmbedding_closure_image]
      exact f.injective.mem_set_image
    rw [Matroid.restrict_isColoop_iff hIA, Matroid.restrict_isColoop_iff hA]
    exact and_congr (not_congr hcl) f.injective.mem_set_image
  ext x
  change (N ↾ (f '' A)).IsColoop x ↔ x ∈ f '' (M ↾ A).coloops
  constructor
  · intro hx
    have hxA : x ∈ f '' A := hx.mem_ground
    obtain ⟨e, _, he⟩ := hxA
    rw [← he] at hx ⊢
    exact ⟨e, (hc e).mp hx, rfl⟩
  · rintro ⟨e, he, hex⟩
    rw [← hex]
    exact (hc e).mpr he

private def flatColoopProfileMapEmbeddingEquiv {α β : Type*} (M : Matroid α)
    (f : α ↪ β) (s r c : ℕ) :
    {A : Set α // FlatColoopProfile M s r c A} ≃
      {A : Set β // FlatColoopProfile (M.mapEmbedding f) s r c A} := by
  let N := M.mapEmbedding f
  have image_iff (A : Set α) (hA : A ⊆ M.E) :
      FlatColoopProfile N s r c (f '' A) ↔ FlatColoopProfile M s r c A := by
    have hf : N.IsFlat (f '' A) ↔ M.IsFlat A := by
      rw [Matroid.isFlat_iff_closure_eq, Matroid.isFlat_iff_closure_eq]
      change (M.mapEmbedding f).closure (f '' A) = f '' A ↔ _
      rw [matroidMapEmbedding_closure_image, f.injective.image_injective.eq_iff]
    have hr : N.eRk (f '' A) = M.eRk A := M.eRk_map f.injective.injOn hA
    have hc : (N ↾ (f '' A)).coloops.ncard = (M ↾ A).coloops.ncard := by
      change ((M.mapEmbedding f) ↾ (f '' A)).coloops.ncard = _
      rw [matroidMapEmbedding_restrict_coloops_image M f hA]
      exact congrArg ENat.toNat (f.injective.encard_image _)
    change N.IsFlat (f '' A) ∧ (f '' A).ncard = s ∧
      (N.eRk (f '' A)).toNat = r ∧ (N ↾ (f '' A)).coloops.ncard = c ↔ _
    rw [hf, show (f '' A).ncard = A.ncard from congrArg ENat.toNat (f.injective.encard_image A), hr, hc]
  have image_preimage (A : Set β) (hA : N.IsFlat A) : f '' (f ⁻¹' A) = A :=
    Set.image_preimage_eq_of_subset (hA.subset_ground.trans (Set.image_subset_range _ _))
  have preimage_ground (A : Set β) (hA : N.IsFlat A) : f ⁻¹' A ⊆ M.E := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hA.subset_ground hx
    exact f.injective he ▸ hy
  exact
    { toFun := fun A => ⟨f '' A.val, (image_iff A.val A.prop.1.subset_ground).mpr A.prop⟩
      invFun := fun A => ⟨f ⁻¹' A.val,
        (image_iff _ (preimage_ground A.val A.prop.1)).mp (by
          rw [image_preimage A.val A.prop.1]
          exact A.prop)⟩
      left_inv := fun A => Subtype.ext (Set.preimage_image_eq _ f.injective)
      right_inv := fun A => Subtype.ext (image_preimage A.val A.prop.1) }

/-- The number of flats on the actual ground with prescribed size, rank,
and number of restriction coloops. The ambient type may be infinite. -/
def finiteMatroidFlatColoopCount {α : Type*} (M : Matroid α) (s r c : ℕ) : ℕ :=
  Nat.card {A : Set α // FlatColoopProfile M s r c A}

private theorem finiteMatroidFlatColoopCount_eq_groundSubtype {α : Type*}
    (M : Matroid α) [M.Finite] (s r c : ℕ) :
    finiteMatroidFlatColoopCount M s r c =
      let : Fintype M.E := M.ground_finite.fintype
      matroidFlatColoopCount (M.restrictSubtype M.E) s r c := by
  let : Fintype M.E := M.ground_finite.fintype
  let f : M.E ↪ α := Function.Embedding.subtype _
  have h : (M.restrictSubtype M.E).mapEmbedding f = M := M.map_val_restrictSubtype_ground_eq
  change Nat.card {A : Set α // FlatColoopProfile M s r c A} = _
  rw [matroidFlatColoopCount_eq_card]
  calc
    _ = Nat.card {A : Set α // FlatColoopProfile ((M.restrictSubtype M.E).mapEmbedding f) s r c A} :=
      congrArg (fun P => Nat.card {A : Set α // FlatColoopProfile P s r c A}) h.symm
    _ = _ := Nat.card_congr (flatColoopProfileMapEmbeddingEquiv (M.restrictSubtype M.E) f s r c).symm

theorem finiteMatroidFlatColoopCount_eq_of_GInvariant_eq {α β : Type*}
    (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite]
    (h : finiteMatroidGInvariant M = finiteMatroidGInvariant N) (s r c : ℕ) :
    finiteMatroidFlatColoopCount M s r c = finiteMatroidFlatColoopCount N s r c := by
  rw [finiteMatroidFlatColoopCount_eq_groundSubtype, finiteMatroidFlatColoopCount_eq_groundSubtype]
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact matroidFlatColoopCount_eq_of_GInvariant_eq _ _ h s r c

/-- Cyclic flats of a given size and rank are the zero-coloop layer of the flat counts. -/
theorem finiteMatroidFlatColoopCount_zero_eq_cyclicFlatCard {α : Type*}
    (M : Matroid α) [M.Finite] (s r : ℕ) :
    finiteMatroidFlatColoopCount M s r 0 =
      Nat.card {A : Set α // matroidIsCyclicFlat M A ∧ A.ncard = s ∧ (M.eRk A).toNat = r} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  have hc (A : Set α) (hA : M.IsFlat A) :
      (M ↾ A).coloops.ncard = 0 ↔ matroidIsCyclic M A := by
    have hs : (M ↾ A).coloops ⊆ A := (M ↾ A).coloops_subset_ground
    rw [Set.ncard_eq_zero (M.ground_finite.subset (hs.trans hA.subset_ground)),
      matroidIsCyclic_iff_cyclicCore_eq hA.subset_ground, matroidCyclicCore, _root_.sdiff_eq_self_iff_disjoint]
    constructor
    · intro he
      rw [he]
      exact Set.disjoint_left.mpr fun _ hn _ => hn
    · intro hd
      exact Set.eq_empty_iff_forall_notMem.mpr fun e he => Set.disjoint_left.mp hd he (hs he)
  intro A
  exact ⟨fun h => ⟨⟨h.1, (hc A h.1).mp h.2.2.2⟩, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.1.1, h.2.1, h.2.2, (hc A h.1.1).mpr h.1.2⟩⟩

end

end DaisyRips
