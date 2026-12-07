/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.SphereCountDefs
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Algebra.MvPolynomial.Eval

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The library rank of a finite subset, expressed as a natural number. -/
def matroidFinsetRank {α : Type*} (M : Matroid α) (S : Finset α) : ℕ :=
  (M.eRk (S : Set α)).toNat

theorem matroidFinsetRank_le_card {α : Type*} (M : Matroid α) (S : Finset α) :
    matroidFinsetRank M S ≤ S.card := by
  apply ENat.toNat_le_of_le_natCast
  simpa using M.eRk_le_encard (S : Set α)

/-- On a finite ambient type the rank-defect exponent uses an actual rank
difference; natural subtraction does not truncate a negative integer. -/
theorem matroidFinsetRank_le_rank {α : Type*} [Fintype α]
    (M : Matroid α) (S : Finset α) :
    matroidFinsetRank M S ≤ M.eRank.toNat :=
  ENat.toNat_le_toNat (M.eRk_le_eRank (S : Set α))
    ((M.eRank_ne_top_iff).mpr inferInstance)

theorem matroidFinsetRank_eq_card_iff {α : Type*} (M : Matroid α) (S : Finset α) :
    matroidFinsetRank M S = S.card ↔ M.Indep (S : Set α) := by
  rw [M.indep_iff_eRk_eq_encard_of_finite S.finite_toSet]
  have hf : M.eRk (S : Set α) ≠ ⊤ :=
    (M.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne
  constructor
  · intro h
    rw [← ENat.natCast_toNat hf]
    simpa [matroidFinsetRank] using congrArg (fun n : ℕ => (n : ℕ∞)) h
  · intro h
    simpa [matroidFinsetRank] using congrArg ENat.toNat h

theorem matroidFinsetNullity_eq_zero_iff {α : Type*} (M : Matroid α) (S : Finset α) :
    S.card - matroidFinsetRank M S = 0 ↔ M.Indep (S : Set α) := by
  rw [Nat.sub_eq_zero_iff_le]
  exact ⟨fun h => (matroidFinsetRank_eq_card_iff M S).mp
    (le_antisymm (matroidFinsetRank_le_card M S) h),
    fun h => ((matroidFinsetRank_eq_card_iff M S).mpr h).ge⟩

/-- The genuine bivariate Tutte polynomial over the integers, defined by its
rank/nullity subset expansion. `false` is x and `true` is y. The sum is over
subsets of the actual ground, so extra ambient elements are never counted. -/
def matroidTuttePolynomial {α : Type*} [Fintype α] (M : Matroid α) :
    MvPolynomial Bool ℤ :=
  ∑ S ∈ M.E.toFinset.powerset,
    (MvPolynomial.X false - 1) ^ (M.eRank.toNat - matroidFinsetRank M S) *
    (MvPolynomial.X true - 1) ^ (S.card - matroidFinsetRank M S)

theorem matroidTuttePolynomial_eval {α : Type*} [Fintype α]
    (M : Matroid α) (x y : ℤ) :
    MvPolynomial.eval (fun b => cond b y x) (matroidTuttePolynomial M) =
      ∑ S ∈ M.E.toFinset.powerset,
        (x - 1) ^ (M.eRank.toNat - matroidFinsetRank M S) *
        (y - 1) ^ (S.card - matroidFinsetRank M S) := by
  simp [matroidTuttePolynomial]

/-- At (2,1), a subset contributes exactly one if it is independent and zero
otherwise. This follows from the actual rank, not from a counting definition. -/
theorem matroidTuttePolynomial_eval_two_one {α : Type*} [Fintype α]
    (M : Matroid α) :
    MvPolynomial.eval (fun b => cond b (1 : ℤ) 2) (matroidTuttePolynomial M) =
      (matroidIndependentSetCount M : ℤ) := by
  rw [matroidTuttePolynomial_eval]
  have hterm (S : Finset α) :
      ((2 : ℤ) - 1) ^ (M.eRank.toNat - matroidFinsetRank M S) *
        ((1 : ℤ) - 1) ^ (S.card - matroidFinsetRank M S) =
        if M.Indep (S : Set α) then 1 else 0 := by
    by_cases h : M.Indep (S : Set α)
    · simp [h, (matroidFinsetNullity_eq_zero_iff M S).mpr h]
    · have hn := mt (matroidFinsetNullity_eq_zero_iff M S).mp h
      simp [h, zero_pow hn]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hsets : (M.E.toFinset.powerset.filter (fun S : Finset α => M.Indep (S : Set α))) =
      (matroidIndependenceFamily M).toFinset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Set.mem_toFinset,
      mem_matroidIndependenceFamily]
    exact ⟨fun h => h.2, fun h => ⟨by
      intro a ha
      exact Set.mem_toFinset.mpr (h.subset_ground ha), h⟩⟩
  rw [hsets]
  simp [matroidIndependentSetCount]

/-- The subset expansion also counts all actual ground subsets at (2,2). -/
theorem matroidTuttePolynomial_eval_two_two {α : Type*} [Fintype α]
    (M : Matroid α) :
    MvPolynomial.eval (fun _ => (2 : ℤ)) (matroidTuttePolynomial M) =
      (2 : ℤ) ^ M.E.toFinset.card := by
  simpa using matroidTuttePolynomial_eval M 2 2

/-- The coefficient in the circuit formula is the proved Tutte evaluation of
the actual contraction, including loop circuits and proper ambient grounds. -/
theorem matroidCircuitContractionCount_eq_tutte_eval {α : Type*} [Fintype α]
    (M : Matroid α) (C : Finset α) :
    (matroidCircuitContractionCount M C : ℤ) =
      MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
        (matroidTuttePolynomial (M ／ M.closure (C : Set α))) :=
  (matroidTuttePolynomial_eval_two_one _).symm

/-- Empty ground has polynomial one, even in a nonempty ambient type. -/
@[simp] theorem matroidTuttePolynomial_emptyOn {α : Type*} [Fintype α] :
    matroidTuttePolynomial (Matroid.emptyOn α) = 1 := by
  have hE : (Matroid.emptyOn α).E.toFinset = (∅ : Finset α) :=
    (Set.toFinset_congr Matroid.emptyOn_ground).trans Set.toFinset_empty
  rw [matroidTuttePolynomial, hE]
  simp [matroidFinsetRank]

/-- A single actual loop contributes y; all other ambient points are absent. -/
@[simp] theorem matroidTuttePolynomial_single_loop {α : Type*} [Fintype α] (a : α) :
    matroidTuttePolynomial (Matroid.loopyOn ({a} : Set α)) = MvPolynomial.X true := by
  have hE : (Matroid.loopyOn ({a} : Set α)).E.toFinset = ({a} : Finset α) :=
    (Set.toFinset_congr (Matroid.loopyOn_ground _)).trans (Set.toFinset_singleton a)
  rw [matroidTuttePolynomial, hE]
  rw [show ({a} : Finset α) = insert a ∅ from rfl, Finset.powerset_insert]
  simp [matroidFinsetRank]

/-- A single actual coloop contributes x; extra ambient points are absent. -/
@[simp] theorem matroidTuttePolynomial_single_coloop {α : Type*} [Fintype α] (a : α) :
    matroidTuttePolynomial (Matroid.freeOn ({a} : Set α)) = MvPolynomial.X false := by
  have hr : (Matroid.freeOn ({a} : Set α)).eRk ({a} : Set α) = 1 := by simp
  have hE : (Matroid.freeOn ({a} : Set α)).E.toFinset = ({a} : Finset α) :=
    (Set.toFinset_congr Matroid.freeOn_ground).trans (Set.toFinset_singleton a)
  rw [matroidTuttePolynomial, hE]
  rw [show ({a} : Finset α) = insert a ∅ from rfl, Finset.powerset_insert]
  simp [matroidFinsetRank, hr]

end

end DaisyRips
