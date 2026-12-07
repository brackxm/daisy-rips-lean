/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.GraphCounts
import DaisyRips.Combinatorics.SphereCountCombinatorics
import DaisyRips.Combinatorics.Active
import Mathlib.Tactic

open Finset Set SimpleGraph
open scoped symmDiff

namespace DaisyRips

/-- On an actual outside coordinate, the auxiliary adjacency is exactly
an eligible ordered one-element replacement. -/
theorem auxGraph_adj_outside_iff_eligibleSwap
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} {j i : α}
    (hj : j ∉ S) (hi : i ∈ S) :
    (auxGraph D S).Adj (some j) (some i) ↔
      i ∈ eligibleSwapIndices D S j := by
  classical
  have hji : j ≠ i := by intro h; exact hj (h ▸ hi)
  have hswap : S ∆ {j, i} = insert j (S.erase i) := by
    ext x
    by_cases hxi : x = i <;> by_cases hxj : x = j <;>
      simp_all [Finset.mem_symmDiff]
  change (j ≠ i ∧ max j i ∈ S ∧ (S ∆ {j, i}) ∈ D) ↔ _
  rw [hswap]
  simp only [eligibleSwapIndices, Finset.mem_filter]
  constructor
  · rintro ⟨_, hm, hd⟩
    have hlt : j < i := by
      by_contra hn
      have hle : i ≤ j := le_of_not_gt hn
      have : j ∈ S := by simpa [max_eq_left hle] using hm
      exact hj this
    exact ⟨hi, hlt, hd⟩
  · rintro ⟨_, hlt, hd⟩
    exact ⟨hji, by simpa [max_eq_right hlt.le] using hi, hd⟩

/-- An outside vertex survives removal of isolates precisely when its
actual eligible-replacement count is positive. -/
theorem some_mem_auxSupport_iff_eligibleSwapCount_pos
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} {j : α}
    (hj : j ∉ S) :
    some j ∈ (auxGraph D S).support ↔ 0 < eligibleSwapCount D S j := by
  classical
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := (auxGraph D S).mem_support.mp hs
    cases x with
    | none => exact (hj hx).elim
    | some i =>
      have hi : i ∈ S := by
        change j ≠ i ∧ max j i ∈ S ∧ (S ∆ {j, i}) ∈ D at hx
        rcases le_total j i with h | h
        · simpa [max_eq_right h] using hx.2.1
        · exact (hj (by simpa [max_eq_left h] using hx.2.1)).elim
      have he := (auxGraph_adj_outside_iff_eligibleSwap hj hi).mp hx
      exact Finset.card_pos.mpr ⟨i, he⟩
  · intro hp
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
    have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
    exact (auxGraph D S).mem_support.mpr
      ⟨some i, (auxGraph_adj_outside_iff_eligibleSwap hj hiS).mpr hi⟩

/-- All vertices in the clique part are active when S is nonempty. -/
theorem coreSet_subset_auxSupport
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α} (hne : S.Nonempty) :
    coreSet S ⊆ (auxGraph D S).support := by
  intro x hx
  cases x with
  | none =>
    obtain ⟨i, hi⟩ := hne
    exact (auxGraph D S).mem_support.mpr ⟨some i, hi⟩
  | some i =>
    exact (auxGraph D S).mem_support.mpr ⟨none, hx⟩

/-- The actual support-restricted clique part has one special vertex and
one vertex for each element of S. -/
noncomputable def activeAuxCoreEquiv
    {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α} (hne : S.Nonempty) :
    {x : (auxGraph D S).support // x.val ∈ coreSet S} ≃ Option {i // i ∈ S} where
  toFun x := by
    rcases x with ⟨⟨x,hx⟩,hc⟩
    cases x with
    | none => exact none
    | some i => exact some ⟨i,hc⟩
  invFun x := match x with
    | none => ⟨⟨none, coreSet_subset_auxSupport hne trivial⟩, trivial⟩
    | some i => ⟨⟨some i.val, coreSet_subset_auxSupport hne i.property⟩, i.property⟩
  left_inv x := by
    rcases x with ⟨⟨x, hx⟩, hc⟩
    cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- The cardinality of the active clique is |S|+1. -/
theorem activeAuxCore_card
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hne : S.Nonempty) :
    Nat.card {x : (auxGraph D S).support // x.val ∈ coreSet S} = S.card + 1 := by
  classical
  rw [Nat.card_congr (activeAuxCoreEquiv hne)]
  simp [Nat.card_eq_fintype_card]

/-- Deleting isolated auxiliary vertices does not alter the adjacency
between an outside vertex and one of its eligible replacement indices. -/
noncomputable def activeAuxOutsideNeighborEquiv
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} {j : α}
    (hj : j ∉ S) (hs : some j ∈ (auxGraph D S).support) :
    (activeAuxGraph D S).neighborSet ⟨some j, hs⟩ ≃
      {i // i ∈ eligibleSwapIndices D S j} where
  toFun x := by
    rcases x with ⟨⟨x, hx⟩, ha⟩
    cases x with
    | none => exact (hj ha).elim
    | some i =>
      have hi : i ∈ S := by
        change j ≠ i ∧ max j i ∈ S ∧ (S ∆ {j, i}) ∈ D at ha
        rcases le_total j i with h | h
        · simpa [max_eq_right h] using ha.2.1
        · exact (hj (by simpa [max_eq_left h] using ha.2.1)).elim
      exact ⟨i, (auxGraph_adj_outside_iff_eligibleSwap hj hi).mp ha⟩
  invFun i := by
    have hiS : i.val ∈ S := ((mem_eligibleSwapIndices D S j i.val).mp i.property).1
    have ha := (auxGraph_adj_outside_iff_eligibleSwap hj hiS).mpr i.property
    exact ⟨⟨some i.val, ha.mem_support_right⟩, ha⟩
  left_inv x := by
    rcases x with ⟨⟨x, hx⟩, ha⟩
    cases x with
    | none => exact (hj ha).elim
    | some i => rfl
  right_inv i := by rfl

/-- Thus the degree entering the split-graph count is exactly a_S(j). -/
theorem activeAuxOutside_neighbor_card
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} {j : α}
    (hj : j ∉ S) (hs : some j ∈ (auxGraph D S).support) :
    Nat.card ((activeAuxGraph D S).neighborSet ⟨some j, hs⟩) =
      eligibleSwapCount D S j := by
  classical
  rw [Nat.card_congr (activeAuxOutsideNeighborEquiv hj hs)]
  change Nat.card {i // i ∈ eligibleSwapIndices D S j}=(eligibleSwapIndices D S j).card
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]

end DaisyRips
