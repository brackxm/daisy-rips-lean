/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.ChamberDomains
import DaisyRips.Matroid.CorankThree.SmallCaps

/-! Weight profiles and their unbounded count domains for rank-three duals. -/

open Finset
open scoped Classical Matroid

namespace DaisyRips.CorankThreeWeightedProfile

open CorankThreeCapTen (Chamber chambers classCounts smallerMass point_mass_eq_count_mass)

def residualMaxWeight (A f : ℕ) : ℕ :=
  if f = A / 2 then A / 2 else A - f

def residualMassThreshold (A f : ℕ) : ℕ :=
  if f = A / 2 then A + 4 else A + 4 - f

/-- Classify the counts left after removing the unique point heavier than half
the line cap, when such a point exists. The family with no heavy point
contains a nonsingleton point. -/
theorem point_profile_in_family {α : Type*} (A : ℕ) (hA : 4 ≤ A)
    (S : Finset α) (a : α → ℕ) (u : ℕ)
    (hcard : 2 ≤ S.card) (hpos : ∀ i ∈ S, 0 < a i)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i + a j ≤ A)
    (hmass : ∑ i ∈ S, a i = u + (A + 4))
    (hn : ∃ i ∈ S, 1 < a i) :
    ∃ f : ℕ, ∃ S' : Finset α, A / 2 ≤ f ∧ f < A ∧
      (if f = A / 2 then S' = S else ∃ i ∈ S, a i = f ∧ S' = S.erase i) ∧
      (∀ i ∈ S', a i ≤ residualMaxWeight A f) ∧
      classCounts S' a 1 + smallerMass (classCounts S' a) (residualMaxWeight A f) =
        u + residualMassThreshold A f ∧
      (f = A / 2 → ∃ j, 2 ≤ j ∧ j ≤ A / 2 ∧ 0 < classCounts S' a j) := by
  by_cases h : ∀ i ∈ S, a i ≤ A / 2
  · have hm := point_mass_eq_count_mass S a (show 1 ≤ A / 2 by omega) h
    obtain ⟨i, hi, hlt⟩ := hn
    have hc : 0 < classCounts S a (a i) :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    refine ⟨A / 2, S, le_rfl, by omega, by simp, ?_, ?_,
      fun _ => ⟨a i, hlt, h i hi, hc⟩⟩
    · simpa only [residualMaxWeight, ite_true] using h
    · simpa only [residualMaxWeight, residualMassThreshold, ite_true] using hm.symm.trans hmass
  · push Not at h
    obtain ⟨i, hi, hw⟩ := h
    have hcard' : 0 < (S.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard'
    have hwa := hpair i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
    have hf' : a i < A := by have := hpos j (Finset.mem_of_mem_erase hj); omega
    have hf : ¬ a i = A / 2 := by omega
    have hb (j : α) (hj : j ∈ S.erase i) : a j ≤ A - a i := by
      have := hpair i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
      omega
    have hm := point_mass_eq_count_mass (S.erase i) a (show 1 ≤ A - a i by omega) hb
    have hn' := Finset.sum_erase_add _ hi (f := a)
    refine ⟨a i, S.erase i, by omega, hf', ?_, ?_, ?_, fun he => (hf he).elim⟩
    · rw [ite_eq_right hf]
      exact ⟨i, hi, rfl, rfl⟩
    · simpa only [residualMaxWeight, ite_eq_right hf] using hb
    · simp only [residualMaxWeight, residualMassThreshold, ite_eq_right hf]
      omega

/-- The families are listed in descending order of weight. -/
def families (A : ℕ) : List ℕ :=
  ((List.range (A - A / 2)).map (A / 2 + ·)).reverse

theorem mem_families_iff {A f : ℕ} : f ∈ families A ↔ A / 2 ≤ f ∧ f < A := by
  simp only [families, List.mem_reverse, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨f - A / 2, by omega, by omega⟩

/-- The weight-one family needs just one fixed cell. The remaining families
use the same threshold recursion, with the all-singleton cell omitted in
the family with no heavy point. -/
def familyChambers (A f : ℕ) : List Chamber :=
  let w := residualMaxWeight A f
  let r := residualMassThreshold A f
  if f = A / 2 then (chambers w r).filter Chamber.hasNonSingleton
  else if w = 1 then [⟨0, 0, r, []⟩] else chambers w r

def gapChambers (A : ℕ) : List (ℕ × Chamber) :=
  (families A).flatMap fun f => (familyChambers A f).map (f, ·)

private theorem mem_gapChambers {A f : ℕ} {C : Chamber}
    (h : (f, C) ∈ gapChambers A) :
    A / 2 ≤ f ∧ f < A ∧ C ∈ familyChambers A f := by
  obtain ⟨f', hf, hC⟩ := List.mem_flatMap.mp h
  obtain ⟨C', hC', he⟩ := List.mem_map.mp hC
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨(mem_families_iff.mp hf).1, (mem_families_iff.mp hf).2, hC'⟩

/-- Enumerated gap rows only use families in the weighted profile range. -/
theorem family_range_of_mem_gapChambers {A f : ℕ} {C : Chamber}
    (h : (f, C) ∈ gapChambers A) : A / 2 ≤ f ∧ f < A :=
  let hf := mem_gapChambers h
  ⟨hf.1, hf.2.1⟩

/-- Each parameterization satisfies its original weight-mass equation. -/
theorem gapChambers_sound {A f : ℕ} {C : Chamber} (h : (f, C) ∈ gapChambers A)
    (x : ℕ → ℕ) :
    C.singletons x + smallerMass (C.count x) (residualMaxWeight A f) =
      C.girthOffset x + residualMassThreshold A f := by
  obtain ⟨_, hf', hC⟩ := mem_gapChambers h
  have hr : 0 < residualMassThreshold A f := by
    unfold residualMassThreshold
    split <;> omega
  by_cases hbase : f = A / 2
  · rw [familyChambers, ite_eq_left hbase] at hC
    exact CorankThreeCapTen.chambers_sound hr (List.mem_filter.mp hC).1 x
  rw [familyChambers, ite_eq_right hbase] at hC
  by_cases hone : residualMaxWeight A f = 1
  · have hc : C = ⟨0, 0, residualMassThreshold A f, []⟩ := by simpa [hone] using hC
    subst C
    simp [Chamber.singletons, Chamber.girthOffset, hone, smallerMass]
  rw [ite_eq_right hone] at hC
  exact CorankThreeCapTen.chambers_sound hr hC x

/-- A residual count tuple lies in at most one chamber of its family. -/
theorem gapChambers_disjoint {A f : ℕ} {C D : Chamber}
    (hC : (f, C) ∈ gapChambers A) (hD : (f, D) ∈ gapChambers A) (x y : ℕ → ℕ)
    (h : ∀ i, 2 ≤ i → i ≤ residualMaxWeight A f → C.count x i = D.count y i) : C = D := by
  obtain ⟨_, _, hc⟩ := mem_gapChambers hC
  obtain ⟨_, _, hd⟩ := mem_gapChambers hD
  by_cases hbase : f = A / 2
  · rw [familyChambers, ite_eq_left hbase] at hc hd
    exact CorankThreeCapTen.chambers_disjoint (List.mem_filter.mp hc).1 (List.mem_filter.mp hd).1 x y h
  rw [familyChambers, ite_eq_right hbase] at hc hd
  by_cases hone : residualMaxWeight A f = 1
  · have hc' : C = ⟨0, 0, residualMassThreshold A f, []⟩ := by simpa [hone] using hc
    have hd' : D = ⟨0, 0, residualMassThreshold A f, []⟩ := by simpa [hone] using hd
    exact hc'.trans hd'.symm
  rw [ite_eq_right hone] at hc hd
  exact CorankThreeCapTen.chambers_disjoint hc hd x y h

private theorem hasNonSingleton_of_count {C : Chamber} {x : ℕ → ℕ} {i : ℕ}
    (hi : 2 ≤ i) (hx : 0 < C.count x i) : C.hasNonSingleton = true := by
  by_cases ht : C.tailWeight = 0
  · have hi0 : i ≠ 0 := by omega
    simp only [Chamber.count, ht, Nat.not_lt_zero, hi0, ite_false] at hx
    cases h : C.fixedCounts.lookup i with
    | none => simp [h] at hx
    | some c =>
      obtain ⟨l₁, l₂, hlist, _⟩ := List.lookup_eq_some_iff.mp h
      have hc : 0 < c := by simpa [h] using hx
      have hsome : C.fixedCounts.any (fun (_, n) => n > 0) = true :=
        List.any_eq_true.mpr ⟨(i, c), by simp [hlist], decide_eq_true hc⟩
      simp [Chamber.hasNonSingleton, hsome]
  · simp [Chamber.hasNonSingleton, ht]

/-- Cover all admissible count profiles with nonnegative free coordinates. -/
theorem gapChambers_cover (A f p u : ℕ) (counts : ℕ → ℕ)
    (hA : 4 ≤ A) (hf : A / 2 ≤ f) (hf' : f < A)
    (hm : p + smallerMass counts (residualMaxWeight A f) = u + residualMassThreshold A f)
    (hn : f = A / 2 → ∃ j, 2 ≤ j ∧ j ≤ A / 2 ∧ 0 < counts j) :
    ∃ C, (f, C) ∈ gapChambers A ∧ ∃ x, C.singletons x = p ∧ C.girthOffset x = u ∧
      ∀ i, 2 ≤ i → i ≤ residualMaxWeight A f → C.count x i = counts i := by
  suffices hh : ∃ C ∈ familyChambers A f, ∃ x, C.singletons x = p ∧ C.girthOffset x = u ∧
      ∀ i, 2 ≤ i → i ≤ residualMaxWeight A f → C.count x i = counts i by
    obtain ⟨C, hC, x, hp, hu, hx⟩ := hh
    exact ⟨C, List.mem_flatMap.mpr ⟨f, mem_families_iff.mpr ⟨hf, hf'⟩,
      List.mem_map.mpr ⟨C, hC, rfl⟩⟩, x, hp, hu, hx⟩
  by_cases hbase : f = A / 2
  · have hmass : p + smallerMass counts (A / 2) = u + (A + 4) := by
      simpa only [residualMaxWeight, residualMassThreshold, hbase, ite_true] using hm
    obtain ⟨C, hC, x, hp, hu, hx⟩ :=
      CorankThreeCapTen.chambers_cover (A / 2) (A + 4) p u counts (by omega) (by omega) hmass
    obtain ⟨i, hi, hle, hc⟩ := hn hbase
    have hnon := hasNonSingleton_of_count hi (by rwa [hx i hi hle])
    have hmem : C ∈ familyChambers A f := by
      simpa only [familyChambers, residualMaxWeight, residualMassThreshold, hbase, ite_true]
        using (List.mem_filter.mpr ⟨hC, hnon⟩ : C ∈ (chambers (A / 2) (A + 4)).filter Chamber.hasNonSingleton)
    exact ⟨C, hmem, x, hp, hu, fun i hi hle' => hx i hi (by simpa [residualMaxWeight, hbase] using hle')⟩
  rw [familyChambers, ite_eq_right hbase]
  by_cases hone : residualMaxWeight A f = 1
  · rw [ite_eq_left hone]
    refine ⟨⟨0, 0, residualMassThreshold A f, []⟩, by simp, fun _ => u, ?_, rfl, ?_⟩
    · simpa [Chamber.singletons, hone, smallerMass] using hm.symm
    · intro i hi hle
      omega
  rw [ite_eq_right hone]
  have hw : 2 ≤ residualMaxWeight A f := by
    have hw' : 1 ≤ A - f := by omega
    rw [residualMaxWeight, ite_eq_right hbase] at hone ⊢
    omega
  have hr : 0 < residualMassThreshold A f := by
    rw [residualMassThreshold, ite_eq_right hbase]
    omega
  exact CorankThreeCapTen.chambers_cover _ _ p u counts hw hr hm

/-- Actual dual class counts at any line cap at least four admit one
of the recursively generated positive-threshold substitutions. -/
theorem matroid_profile_in_gapChamber {α : Type*} [Fintype α] (M : Matroid α)
    (hr : M✶.eRank = 3) (g A : ℕ) (hg : 4 ≤ g) (hA : 4 ≤ A)
    (hG : matroidGirth M = (g : ℕ∞))
    (hcap : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) = A)
    (hn : ∃ P ∈ matroidRankFlatFinsets M✶ 1, 1 < (matroidParallelClassOfFlat M✶ P).card) :
    let S := matroidRankFlatFinsets M✶ 1
    let a := fun P => (matroidParallelClassOfFlat M✶ P).card
    ∃ f : ℕ, ∃ S' : Finset (Finset α), ∃ C : Chamber, (f, C) ∈ gapChambers A ∧
      (if f = A / 2 then S' = S else ∃ i ∈ S, a i = f ∧ S' = S.erase i) ∧
      (∀ i ∈ S', a i ≤ residualMaxWeight A f) ∧
      ∃ x, C.singletons x = classCounts S' a 1 ∧ C.girthOffset x = g - 4 ∧
        ∀ j, 2 ≤ j → j ≤ residualMaxWeight A f → C.count x j = classCounts S' a j := by
  let S := matroidRankFlatFinsets M✶ 1
  let a := fun P => (matroidParallelClassOfFlat M✶ P).card
  have hn' := (matroidCorankThree_actual_cap_data M hr g hG).2
  rw [hcap] at hn'
  have hm := matroidParallelClassSizeParts_sum M✶
  change (∑ P ∈ S, a P) = M✶.E.toFinset.card - M✶.loops.toFinset.card at hm
  rw [Matroid.dual_ground] at hm
  have hmass : (∑ P ∈ S, a P) = (g - 4) + (A + 4) := by omega
  have hline H (hH : H ∈ matroidRankFlatFinsets M✶ 2) : matroidLineClassMass M✶ H ≤ A :=
    (Finset.le_sup (f := matroidLineClassMass M✶) hH).trans hcap.le
  obtain ⟨f, S', hf, hf', hS', hb, hm', hn'⟩ :=
    point_profile_in_family A hA S a (g - 4) (matroidRankThree_point_count_ge_two M✶ hr)
      (matroidParallelClass_card_pos M✶)
      (fun P hP Q hQ hne => matroidClass_pair_mass_le_cap M✶ A hline P Q hP hQ hne) hmass hn
  obtain ⟨C, hC, x, hp, hu, hx⟩ :=
    gapChambers_cover A f _ _ _ hA hf hf' hm' hn'
  refine ⟨f, S', C, hC, ?_, hb, x, hp, hu, hx⟩
  by_cases hfbase : f = A / 2
  · simpa only [ite_eq_left hfbase] using hS'
  · rw [ite_eq_right hfbase] at hS' ⊢
    obtain ⟨i, hi, hif, rfl⟩ := hS'
    refine ⟨i, hi, hif, ?_⟩
    ext j
    simp only [Finset.mem_erase]
    rfl

/-- The cap-ten family sizes and total from the common recursion. -/
theorem capTenChamberCounts :
    ((families 10).map fun f => (familyChambers 10 f).length) = [1, 4, 11, 19, 88] ∧
    (gapChambers 10).length = 123 := by decide +kernel

/-- The cap-eleven family sizes and total from the common recursion. -/
theorem capElevenChamberCounts :
    ((families 11).map fun f => (familyChambers 11 f).length) = [1, 4, 11, 19, 33, 105] ∧
    (gapChambers 11).length = 173 := by decide +kernel

end DaisyRips.CorankThreeWeightedProfile
