/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.LocalSphereCounts
import DaisyRips.Combinatorics.SplitGraphCounts

open Finset Set SimpleGraph
open scoped Classical symmDiff

namespace DaisyRips

/-- The actual clique part of the support-restricted auxiliary graph. -/
def activeAuxCoreSet {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) : Set (auxGraph D S).support :=
  {x | x.val ∈ coreSet S}

theorem auxCore_isClique {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D) :
    (auxGraph D S).IsClique (coreSet S) := by
  intro x hx y hy hxy
  cases x with
  | none =>
    cases y with
    | none => exact (hxy rfl).elim
    | some j => exact hy
  | some i =>
    cases y with
    | none => exact hx
    | some j =>
      have hi : i ∈ S := hx
      have hj : j ∈ S := hy
      have hij : i ≠ j := by intro h; exact hxy (congrArg some h)
      refine ⟨hij, ?_, hD hS ?_⟩
      · rcases le_total i j with h | h
        · simpa [max_eq_right h] using hj
        · simpa [max_eq_left h] using hi
      · intro z hz
        rcases Finset.mem_symmDiff.mp hz with h | h
        · exact h.1
        · have hp : z = i ∨ z = j := by simpa using h.1
          rcases hp with rfl | rfl
          · exact (h.2 hi).elim
          · exact (h.2 hj).elim

theorem auxCore_compl_isIndepSet {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) :
    (auxGraph D S).IsIndepSet (coreSet S)ᶜ := by
  intro x hx y hy _ hadj
  cases x with
  | none => exact hx trivial
  | some i =>
    cases y with
    | none => exact hy trivial
    | some j =>
      change i ≠ j ∧ max i j ∈ S ∧ (S ∆ {i, j}) ∈ D at hadj
      change i ∉ S at hx
      change j ∉ S at hy
      rcases le_total i j with h | h
      · exact hy (by simpa [max_eq_right h] using hadj.2.1)
      · exact hx (by simpa [max_eq_left h] using hadj.2.1)

/-- Every active independent-side vertex is precisely an outside coordinate
with positive eligible-replacement count. -/
noncomputable def activeAuxOutsideEquiv
    {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (S : Finset α) :
    ↥((activeAuxCoreSet D S)ᶜ) ≃ {j : α // j ∉ S ∧ 0 < eligibleSwapCount D S j} where
  toFun x := by
    rcases x with ⟨⟨x, hs⟩, hc⟩
    cases x with
    | none => exact (hc trivial).elim
    | some j =>
      have hj : j ∉ S := hc
      exact ⟨j, hj, (some_mem_auxSupport_iff_eligibleSwapCount_pos hj).mp hs⟩
  invFun j :=
    ⟨⟨some j.val, (some_mem_auxSupport_iff_eligibleSwapCount_pos j.property.1).mpr j.property.2⟩,
      j.property.1⟩
  left_inv x := by
    rcases x with ⟨⟨x, hs⟩, hc⟩
    cases x with
    | none => exact (hc trivial).elim
    | some j => rfl
  right_inv j := by rfl

theorem activeAux_outside_weighted_sum
    {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (S : Finset α) :
    (∑ x ∈ (activeAuxCoreSet D S)ᶜ.toFinset,
      ((Nat.card ((activeAuxGraph D S).neighborSet x))-1).choose 2) =
      ∑ j ∈ (Finset.univ \ S), (eligibleSwapCount D S j-1).choose 2 := by
  classical
  let I := (Finset.univ \ S).filter (fun j => 0 < eligibleSwapCount D S j)
  have hm (j : α) : j ∈ I ↔ j ∉ S ∧ 0 < eligibleSwapCount D S j := by
    simp [I]
  rw [← Finset.sum_set_coe]
  calc
    _ = ∑ j : {j : α // j ∉ S ∧ 0 < eligibleSwapCount D S j},
        (eligibleSwapCount D S j.val-1).choose 2 := by
      exact Fintype.sum_equiv (activeAuxOutsideEquiv D S)
        (fun x => ((Nat.card ((activeAuxGraph D S).neighborSet x.val))-1).choose 2)
        (fun j => (eligibleSwapCount D S j.val-1).choose 2) (by
          intro x
          rcases x with ⟨⟨x, hs⟩, hc⟩
          cases x with
          | none => exact (hc trivial).elim
          | some j =>
            have hj : j ∉ S := hc
            rw [activeAuxOutside_neighbor_card hj hs]
            rfl)
    _ = ∑ j ∈ I, (eligibleSwapCount D S j-1).choose 2 :=
      (Finset.sum_subtype I hm (fun j => (eligibleSwapCount D S j-1).choose 2)).symm
    _ = ∑ j ∈ (Finset.univ \ S), (eligibleSwapCount D S j-1).choose 2 := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hn
      have hz : eligibleSwapCount D S j = 0 := by
        have hn' : ¬ 0 < eligibleSwapCount D S j := by
          intro hp
          exact hn (Finset.mem_filter.mpr ⟨hj, hp⟩)
        omega
      simp [hz]

/-- The active auxiliary graph's Euler count equals the explicit local sphere
count. The triangle/edge/vertex statistics and the replacement
statistic are defined independently and identified here. -/
theorem activeAux_graphTwoEuler_eq_explicitLocalSphereCount
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    graphTwoEuler (activeAuxGraph D S) = (explicitLocalSphereCount D S : ℤ) := by
  classical
  let C := activeAuxCoreSet D S
  have hC : (activeAuxGraph D S).IsClique C := by
    intro x hx y hy hxy
    apply auxCore_isClique hD hS hx hy
    exact fun h => hxy (Subtype.ext h)
  have hI : (activeAuxGraph D S).IsIndepSet Cᶜ := by
    intro x hx y hy hxy hadj
    exact auxCore_compl_isIndepSet D S hx hy
      (fun h => hxy (Subtype.ext h)) hadj
  have hcard : Nat.card C = S.card+1 := activeAuxCore_card hne
  have hpos : ∀ x ∈ Cᶜ.toFinset, 0 < Nat.card ((activeAuxGraph D S).neighborSet x) := by
    intro x hx
    have hout : x.val ∉ coreSet S := Set.mem_toFinset.mp hx
    rcases x with ⟨x, hs⟩
    cases x with
    | none => exact (hout trivial).elim
    | some j =>
      have hj : j ∉ S := hout
      rw [activeAuxOutside_neighbor_card hj hs]
      exact (some_mem_auxSupport_iff_eligibleSwapCount_pos hj).mp hs
  have he := graphTwoEuler_split (activeAuxGraph D S) C hC hI S.card hcard hpos
  have hw := activeAux_outside_weighted_sum D S
  change (∑ x ∈ Cᶜ.toFinset,
    ((Nat.card ((activeAuxGraph D S).neighborSet x))-1).choose 2) = _ at hw
  rw [← Nat.cast_sum, hw] at he
  simpa only [explicitLocalSphereCount, Nat.cast_add] using he

/-- The natural count has no truncation ambiguity, because the actual
Euler statistic above equals an explicit nonnegative integer. -/
theorem activeAux_graphTwoSphereCount_eq_explicitLocalSphereCount
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    graphTwoSphereCount (activeAuxGraph D S) = explicitLocalSphereCount D S := by
  rw [graphTwoSphereCount, activeAux_graphTwoEuler_eq_explicitLocalSphereCount hD hS hne,
    Int.toNat_natCast]

end DaisyRips
