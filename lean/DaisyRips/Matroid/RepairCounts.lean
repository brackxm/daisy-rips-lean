/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.SphereCountDefs
import Mathlib.Tactic

open Finset Set
open scoped Classical

namespace DaisyRips

theorem matroidIndependenceFamily_downClosed {α : Type*} (M : Matroid α) :
    DownClosed (matroidIndependenceFamily M) := by
  intro S T hS hTS
  exact hS.subset (by simpa using hTS)

@[simp] theorem matroidIndependenceFamily_empty {α : Type*} (M : Matroid α) :
    (∅ : Finset α) ∈ matroidIndependenceFamily M := by
  simp

theorem matroidIndependenceFamily_nonempty {α : Type*} (M : Matroid α) :
    (matroidIndependenceFamily M).Nonempty :=
  ⟨∅, matroidIndependenceFamily_empty M⟩

/-- An ambient element outside the actual ground cannot belong to any
independent replacement, so it contributes no eligible position. -/
theorem matroidEligibleSwapIndices_of_notMem_ground {α : Type*} [LinearOrder α]
    (M : Matroid α) (S : Finset α) (j : α) (hj : j ∉ M.E) :
    eligibleSwapIndices (matroidIndependenceFamily M) S j = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (mem_eligibleSwapIndices (matroidIndependenceFamily M) S j i).mp hi
  have hrep : M.Indep ((insert j (S.erase i) : Finset α) : Set α) := h.2.2
  exact hj (hrep.subset_ground (by simp))

@[simp] theorem matroidEligibleSwapCount_of_notMem_ground {α : Type*} [LinearOrder α]
    (M : Matroid α) (S : Finset α) (j : α) (hj : j ∉ M.E) :
    eligibleSwapCount (matroidIndependenceFamily M) S j = 0 := by
  simp [eligibleSwapCount, matroidEligibleSwapIndices_of_notMem_ground M S j hj]

/-- The closure condition is derived from actual illegal in-ground insertion. -/
theorem matroidIllegalInsertion_mem_closure {α : Type*} [DecidableEq α]
    (M : Matroid α) (S : Finset α) (j : α) (hS : M.Indep (S : Set α))
    (hj : j ∉ S) (hjE : j ∈ M.E) (hdep : ¬ M.Indep (insert j (S : Set α))) :
    j ∈ M.closure (S : Set α) := by
  by_contra hcl
  exact hdep ((hS.notMem_closure_iff_of_notMem hj hjE).mp hcl)

/-- This is equality of actual replacement sets; distinctness is essential. -/
theorem matroidReplacement_coe {α : Type*} [DecidableEq α]
    (S : Finset α) (j i : α) (hji : j ≠ i) :
    ((insert j (S.erase i) : Finset α) : Set α) =
      insert j (S : Set α) \ {i} := by
  ext x
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase,
    mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  aesop

/-- Genuine fundamental-circuit membership detects actual independent
replacement, by the pinned matroid exchange theorem. -/
theorem matroid_mem_fundCircuit_iff_replacement {α : Type*} [LinearOrder α]
    (M : Matroid α) (S : Finset α) (j i : α) (hS : M.Indep (S : Set α))
    (hj : j ∉ S) (hcl : j ∈ M.closure (S : Set α)) (hji : j < i) :
    i ∈ M.fundCircuit j (S : Set α) ↔
      insert j (S.erase i) ∈ matroidIndependenceFamily M := by
  rw [mem_matroidIndependenceFamily, matroidReplacement_coe S j i (ne_of_lt hji)]
  exact hS.mem_fundCircuit_iff hcl hj

/-- Actual higher eligible indices are precisely the higher elements of
the genuine fundamental circuit. No circuit or repair-count axiom is used. -/
theorem matroidEligibleSwapIndices_eq_fundCircuit {α : Type*}
    [LinearOrder α] [Fintype α] (M : Matroid α) (S : Finset α) (j : α)
    (hS : M.Indep (S : Set α)) (hj : j ∉ S) (hcl : j ∈ M.closure (S : Set α)) :
    eligibleSwapIndices (matroidIndependenceFamily M) S j =
      (M.fundCircuit j (S : Set α)).toFinset.filter (fun i => j < i) := by
  classical
  ext i
  simp only [mem_eligibleSwapIndices, Finset.mem_filter, Set.mem_toFinset]
  constructor
  · rintro ⟨hi, hji, hrep⟩
    exact ⟨(matroid_mem_fundCircuit_iff_replacement M S j i hS hj hcl hji).mpr hrep, hji⟩
  · rintro ⟨hi, hji⟩
    have hi' := M.fundCircuit_subset_insert j (S : Set α) hi
    have hiS : i ∈ S := by
      rcases hi' with heq | hiS
      · exact False.elim ((ne_of_lt hji) heq.symm)
      · exact hiS
    exact ⟨hiS, hji, (matroid_mem_fundCircuit_iff_replacement M S j i hS hj hcl hji).mp hi⟩

theorem matroidEligibleSwapCount_eq_fundCircuit {α : Type*}
    [LinearOrder α] [Fintype α] (M : Matroid α) (S : Finset α) (j : α)
    (hS : M.Indep (S : Set α)) (hj : j ∉ S) (hcl : j ∈ M.closure (S : Set α)) :
    eligibleSwapCount (matroidIndependenceFamily M) S j =
      ((M.fundCircuit j (S : Set α)).toFinset.filter (fun i => j < i)).card := by
  unfold eligibleSwapCount
  rw [matroidEligibleSwapIndices_eq_fundCircuit M S j hS hj hcl]

end DaisyRips
