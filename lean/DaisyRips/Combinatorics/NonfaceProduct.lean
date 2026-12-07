/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.SphereCountCombinatorics
import Mathlib.Data.Finset.Sum

open Finset
open scoped Classical

namespace DaisyRips

/-- A face on disjoint coordinates consists of one face from each family. -/
def disjointFaceProduct {α β : Type*} (D : Set (Finset α)) (E : Set (Finset β)) :
    Set (Finset (α ⊕ β)) :=
  {T | (Finset.sumEquiv T).1 ∈ D ∧ (Finset.sumEquiv T).2 ∈ E}

private theorem mem_disjointFaceProduct {α β : Type*} (D : Set (Finset α))
    (E : Set (Finset β)) (T : Finset α) (U : Finset β) :
    T.disjSum U ∈ disjointFaceProduct D E ↔ T ∈ D ∧ U ∈ E := by
  change (Finset.sumEquiv (Finset.sumEquiv.symm (T, U))).1 ∈ D ∧
    (Finset.sumEquiv (Finset.sumEquiv.symm (T, U))).2 ∈ E ↔ _
  rw [OrderIso.apply_symm_apply]

/-- The deletion contribution of the nonfaces, independent of coordinate order. -/
noncomputable def nonfaceDeletionCorrection {α : Type*} [Fintype α] (D : Set (Finset α)) : ℕ :=
  ∑ T : Finset α, if T ∈ D then 0 else ((faceDeletionIndices D T).card - 1).choose 3

private theorem faceDeletionIndices_disjSum {α β : Type*} (D : Set (Finset α))
    (E : Set (Finset β)) (T : Finset α) (U : Finset β) :
    @faceDeletionIndices (α ⊕ β) (Classical.decEq _) (disjointFaceProduct D E) (T.disjSum U) =
      (if U ∈ E then faceDeletionIndices D T else ∅).disjSum
        (if T ∈ D then faceDeletionIndices E U else ∅) := by
  let : DecidableEq (α ⊕ β) := Classical.decEq _
  have hl (i : α) : (T.disjSum U).erase (.inl i) = (T.erase i).disjSum U := by
    ext x
    cases x <;> simp [Finset.mem_erase]
  have hr (j : β) : (T.disjSum U).erase (.inr j) = T.disjSum (U.erase j) := by
    ext x
    cases x <;> simp [Finset.mem_erase]
  ext x
  cases x with
  | inl i =>
    by_cases h : U ∈ E <;>
      simp [mem_faceDeletionIndices, hl, mem_disjointFaceProduct, h]
  | inr j =>
    by_cases h : T ∈ D <;>
      simp [mem_faceDeletionIndices, hr, mem_disjointFaceProduct, h]

/-- A repair of a nonface in a disjoint product repairs exactly one factor. -/
theorem nonfaceDeletionCorrection_disjointFaceProduct {α β : Type*} [Fintype α] [Fintype β]
    (D : Set (Finset α)) (E : Set (Finset β)) :
    nonfaceDeletionCorrection (disjointFaceProduct D E) =
      E.toFinset.card * nonfaceDeletionCorrection D +
      D.toFinset.card * nonfaceDeletionCorrection E := by
  classical
  let d (T : Finset α) := if T ∈ D then 0 else ((faceDeletionIndices D T).card - 1).choose 3
  let e (U : Finset β) := if U ∈ E then 0 else ((faceDeletionIndices E U).card - 1).choose 3
  change _ = E.toFinset.card * (∑ T, d T) + D.toFinset.card * (∑ U, e U)
  unfold nonfaceDeletionCorrection
  rw [← Fintype.sum_equiv Finset.sumEquiv.symm.toEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hsum (T : Finset α) (U : Finset β) :
      Finset.sumEquiv.symm.toEquiv (T, U) = T.disjSum U := rfl
  simp only [hsum]
  calc
    _ = ∑ T : Finset α, ∑ U : Finset β,
        ((if U ∈ E then d T else 0) + (if T ∈ D then e U else 0)) := by
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intro U _
      rw [mem_disjointFaceProduct, faceDeletionIndices_disjSum, Finset.card_disjSum]
      by_cases hT : T ∈ D <;> by_cases hU : U ∈ E <;> simp [d, e, hT, hU]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1
        ext U
        simp
      · rw [Finset.sum_comm]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1
        ext T
        simp

end DaisyRips
