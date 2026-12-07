/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.SphereCountCombinatorics
import Mathlib.Tactic

open Finset Set
open scoped Classical

namespace DaisyRips

/-- Every nonface contains a nonface of size at most d. On a finite ground
set this is the usual bound on the sizes of minimal nonfaces. -/
def SmallNonfaceWitnesses {α : Type*} [DecidableEq α]
    (D : Set (Finset α)) (d : ℕ) : Prop :=
  ∀ T : Finset α, T ∉ D → ∃ C : Finset α, C ⊆ T ∧ C ∉ D ∧ C.card ≤ d

/-- An illegal insertion can be repaired only by removing an element of
its small nonface witness other than the inserted coordinate. -/
theorem eligibleSwapCount_lt_of_small_nonfaces
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {d : ℕ} (hD : DownClosed D)
    (hw : SmallNonfaceWitnesses D d) {S : Finset α} {j : α}
    (hS : S ∈ D) (hj : j ∉ S) (hbad : insert j S ∉ D) :
    eligibleSwapCount D S j < d := by
  classical
  obtain ⟨C, hsub, hC, hsize⟩ := hw (insert j S) hbad
  have hjC : j ∈ C := by
    by_contra hn
    apply hC
    apply hD hS
    intro x hx
    rcases Finset.mem_insert.mp (hsub hx) with rfl | hxS
    · exact (hn hx).elim
    · exact hxS
  have heligible : eligibleSwapIndices D S j ⊆ C.erase j := by
    intro i hi
    have hel := (mem_eligibleSwapIndices D S j i).mp hi
    have hiC : i ∈ C := by
      by_contra hnot
      apply hC
      apply hD hel.2.2
      intro x hx
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxS
      · exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_erase.mpr
        exact ⟨by intro h; exact hnot (h ▸ hx), hxS⟩
    exact Finset.mem_erase.mpr ⟨ne_of_gt hel.2.1, hiC⟩
  have hc : eligibleSwapCount D S j ≤ (C.erase j).card := Finset.card_le_card heligible
  rw [Finset.card_erase_of_mem hjC] at hc
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨j, hjC⟩
  omega

/-- The obstruction hierarchy stops strictly below the minimal-nonface bound. -/
theorem illegalInsertionObstructionCount_eq_zero_of_small_nonfaces
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {d a : ℕ} (hD : DownClosed D)
    (hw : SmallNonfaceWitnesses D d) (ha : d ≤ a) :
    illegalInsertionObstructionCount D a = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h := Finset.mem_filter.mp hp
  have hpair := (mem_illegalInsertionPairs D p.1 p.2).mp h.1
  have hlt := eligibleSwapCount_lt_of_small_nonfaces hD hw hpair.1 hpair.2.1 hpair.2.2
  omega

/-- With nonface witnesses of size at most three, all illegal-insertion
weights vanish. -/
theorem illegalInsertionWeightedCount_eq_zero_of_degree_three
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hw : SmallNonfaceWitnesses D 3) :
    illegalInsertionWeightedCount D = 0 := by
  unfold illegalInsertionWeightedCount
  apply Finset.sum_eq_zero
  intro p hp
  have hpair := (mem_illegalInsertionPairs D p.1 p.2).mp hp
  have hlt := eligibleSwapCount_lt_of_small_nonfaces hD hw hpair.1 hpair.2.1 hpair.2.2
  exact insertionWeight_eq_zero_of_le_two (by omega)

/-- The degree-three face-size formula is a theorem about independently
specified eligible-replacement and face-size statistics. -/
theorem explicitGlobalSphereCount_eq_faceSize_of_degree_three
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hw : SmallNonfaceWitnesses D 3) :
    explicitGlobalSphereCount D = faceSizeSphereCount D := by
  rw [explicitGlobalSphereCount_eq_faceSize_add_illegal hD,
    illegalInsertionWeightedCount_eq_zero_of_degree_three hD hw, add_zero]

/-- For degree four, precisely the illegal insertions with three eligible
replacement coordinates contribute, each with weight one. -/
theorem illegalInsertionWeightedCount_eq_degree_four_correction
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hw : SmallNonfaceWitnesses D 4) :
    illegalInsertionWeightedCount D = illegalInsertionObstructionCount D 3 := by
  classical
  unfold illegalInsertionWeightedCount illegalInsertionObstructionCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hpair := (mem_illegalInsertionPairs D p.1 p.2).mp hp
  have hlt := eligibleSwapCount_lt_of_small_nonfaces hD hw hpair.1 hpair.2.1 hpair.2.2
  by_cases he : eligibleSwapCount D p.1 p.2 = 3
  · simp [he]
  · have hz := insertionWeight_eq_zero_of_le_two (a := eligibleSwapCount D p.1 p.2) (by omega)
    simp [he, hz]

theorem explicitGlobalSphereCount_eq_degree_four_correction
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hw : SmallNonfaceWitnesses D 4) :
    explicitGlobalSphereCount D = faceSizeSphereCount D + illegalInsertionObstructionCount D 3 := by
  rw [explicitGlobalSphereCount_eq_faceSize_add_illegal hD,
    illegalInsertionWeightedCount_eq_degree_four_correction hD hw]

end DaisyRips
