/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.PartitionQConcavity
import DaisyRips.Combinatorics.CappedPartitionOptimization

open Finset Set Multiset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

theorem cappedCanonicalParts_add_cap (g A : ℕ) (hA : 0 < A) :
    cappedCanonicalParts (g + A) A = Multiset.replicate (g / A + 1) A +
      if g % A = 0 then 0 else {g % A} := by
  have hd : (g + A) / A = g / A + 1 := by
    simpa only [mul_one] using Nat.add_mul_div_left g 1 hA
  simp only [cappedCanonicalParts, hd, Nat.add_mod_right]

theorem matroidPartitionQ_all_capped_partitions_minimum (n ell A g m : ℕ)
    (hg : 4 ≤ g) (hn : n = ell + A + g) (hA : 0 < A)
    (p : Nat.Partition m) (hc : ∀ a ∈ p.parts, a ≤ A) :
    ((m / A : ℕ) : ℚ) * matroidPartitionQ n ell A + matroidPartitionQ n ell (m % A) ≤
        cappedPartitionCost (matroidPartitionQ n ell) p.parts ∧
      (((m / A : ℕ) : ℚ) * matroidPartitionQ n ell A + matroidPartitionQ n ell (m % A) =
        cappedPartitionCost (matroidPartitionQ n ell) p.parts ↔
        p.parts = cappedCanonicalParts m A) := by
  have h := strictTransfer_cappedPartition_minimum (matroidPartitionQ n ell)
    (matroidPartitionQ_zero n ell) m A hA
    (fun x y hx hxy hy => matroidPartitionQ_strict_transfer n ell A g x y hg hn hx hxy hy) p hc
  rwa [cappedCanonicalParts_cost _ (matroidPartitionQ_zero n ell)] at h

/-- The sharp fixed-loop capped-partition bound and its exact unique multiset.
Every Q inequality is derived from its actual polynomial certificate. -/
theorem matroidPartitionQ_capped_partition_minimum (n ell A g : ℕ)
    (hg : 4 ≤ g) (hn : n = ell + A + g) (hA : 0 < A)
    (p : Nat.Partition (g + A)) (hc : ∀ a ∈ p.parts, a ≤ A) :
    ((g / A + 1 : ℕ) : ℚ) * matroidPartitionQ n ell A + matroidPartitionQ n ell (g % A) ≤
        cappedPartitionCost (matroidPartitionQ n ell) p.parts ∧
      (((g / A + 1 : ℕ) : ℚ) * matroidPartitionQ n ell A + matroidPartitionQ n ell (g % A) =
        cappedPartitionCost (matroidPartitionQ n ell) p.parts ↔
        p.parts = Multiset.replicate (g / A + 1) A + if g % A = 0 then 0 else {g % A}) := by
  have h := matroidPartitionQ_all_capped_partitions_minimum n ell A g (g + A) hg hn hA p hc
  have hd : (g + A) / A = g / A + 1 := by
    simpa only [mul_one] using Nat.add_mul_div_left g 1 hA
  rw [hd, Nat.add_mod_right,
    cappedCanonicalParts_add_cap g A hA] at h
  exact h

def matroidParallelClassSizeParts {α : Type*} [Fintype α] (N : Matroid α) : Multiset ℕ :=
  (matroidRankFlatFinsets N 1).val.map (fun P => (matroidParallelClassOfFlat N P).card)

def matroidMaxParallelClassSize {α : Type*} [Fintype α] (N : Matroid α) : ℕ :=
  (matroidRankFlatFinsets N 1).sup (fun P => (matroidParallelClassOfFlat N P).card)

theorem matroidParallelClassSizeParts_pos_le {α : Type*} [Fintype α] (N : Matroid α) :
    ∀ a ∈ matroidParallelClassSizeParts N, 0 < a ∧ a ≤ matroidMaxParallelClassSize N := by
  intro a ha
  obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp ha
  have hPr := (mem_matroidRankFlatFinsets N 1 P).mp hP
  exact ⟨Finset.card_pos.mpr (matroidRankOneFlat_parallelClass_nonempty N P hPr.1 hPr.2),
    Finset.le_sup (f := fun P => (matroidParallelClassOfFlat N P).card) hP⟩

theorem matroidParallelClassSizeParts_sum {α : Type*} [Fintype α] (N : Matroid α) :
    (matroidParallelClassSizeParts N).sum = N.E.toFinset.card - N.loops.toFinset.card := by
  have hflat : N.IsFlat (N.E.toFinset : Set α) := by
    simpa only [Set.coe_toFinset] using N.ground_isFlat
  have h := matroidFlat_card_eq_loops_add_parallelClasses N N.E.toFinset hflat
  have hf : (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ N.E.toFinset) =
      matroidRankFlatFinsets N 1 := by
    apply Finset.filter_eq_self.mpr
    intro P hP
    exact matroidFlatFinset_subset_ground N P ((mem_matroidRankFlatFinsets N 1 P).mp hP).1
  rw [hf] at h
  change (∑ P ∈ matroidRankFlatFinsets N 1, (matroidParallelClassOfFlat N P).card) = _
  omega

theorem matroidParallelClassSizeParts_cost {α : Type*} [Fintype α]
    (N : Matroid α) (f : ℕ → ℚ) :
    cappedPartitionCost f (matroidParallelClassSizeParts N) =
      ∑ P ∈ matroidRankFlatFinsets N 1, f (matroidParallelClassOfFlat N P).card := by
  simp only [cappedPartitionCost, matroidParallelClassSizeParts, Multiset.map_map]
  rfl

theorem matroidMaxParallelClassSize_rank_two_pos {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 2) : 0 < matroidMaxParallelClassSize N := by
  have hne := (matroidHyperplaneFinsets_nonempty_iff_rank_pos N).mpr (by simp [hr])
  rw [matroidHyperplaneFinsets_rank_two N hr] at hne
  obtain ⟨P, hP⟩ := hne
  have hPr := (mem_matroidRankFlatFinsets N 1 P).mp hP
  have hp := Finset.card_pos.mpr (matroidRankOneFlat_parallelClass_nonempty N P hPr.1 hPr.2)
  exact lt_of_lt_of_le hp (Finset.le_sup (f := fun P => (matroidParallelClassOfFlat N P).card) hP)

theorem matroidLoops_add_maxParallelClassSize_le_ground {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 2) :
    N.loops.toFinset.card + matroidMaxParallelClassSize N ≤ N.E.toFinset.card := by
  have h := matroidRankOneFlats_max_card_eq_loops_add_max_class N hr
  unfold matroidMaxParallelClassSize
  rw [← h]
  apply Finset.sup_le
  intro P hP
  exact Finset.card_le_card (matroidFlatFinset_subset_ground N P
    ((mem_matroidRankFlatFinsets N 1 P).mp hP).1)

/-- Ground, loops, maximal class and girth relation is derived from the actual
girth formula, not supplied as a rank/count/cap premise. -/
theorem matroidCorankTwo_ground_eq_loops_add_cap_add_girth {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) (g : ℕ) (hG : matroidGirth M = (g : ℕ∞)) :
    M.E.toFinset.card = M✶.loops.toFinset.card + matroidMaxParallelClassSize M✶ + g := by
  have hg := matroidGirth_dual_rank_two M hr
  rw [hG] at hg
  have hn : g = M.E.toFinset.card - M✶.loops.toFinset.card - matroidMaxParallelClassSize M✶ := by
    exact_mod_cast hg
  have hb := matroidLoops_add_maxParallelClassSize_le_ground M✶ hr
  have hground : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  rw [hground] at hb
  omega

/-- The exact rational value of the canonical coarsest fixed-loop partition. -/
def matroidFixedLoopCanonicalValue (n ell A g : ℕ) : ℚ :=
  matroidBooleanBeta n - matroidFlatContribution n ell +
    ((g / A + 1 : ℕ) : ℚ) * matroidPartitionQ n ell A + matroidPartitionQ n ell (g % A)

theorem matroidSphereCount_corank_two_fixed_loop_minimum {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    let A := matroidMaxParallelClassSize M✶
    let B := matroidFixedLoopCanonicalValue M.E.toFinset.card M✶.loops.toFinset.card A g
    B ≤ (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
      (B = (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ↔
        matroidParallelClassSizeParts M✶ = Multiset.replicate (g / A + 1) A +
          if g % A = 0 then 0 else {g % A}) := by
  dsimp only
  let A := matroidMaxParallelClassSize M✶
  have hA : 0 < A := matroidMaxParallelClassSize_rank_two_pos M✶ hr
  have hn := matroidCorankTwo_ground_eq_loops_add_cap_add_girth M hr g hG
  have hsum : (matroidParallelClassSizeParts M✶).sum = g + A := by
    rw [matroidParallelClassSizeParts_sum]
    have hground : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
    rw [hground, hn]
    omega
  let p : Nat.Partition (g + A) := ⟨matroidParallelClassSizeParts M✶,
    fun {a} ha => (matroidParallelClassSizeParts_pos_le M✶ a ha).1, hsum⟩
  have h := matroidPartitionQ_capped_partition_minimum M.E.toFinset.card M✶.loops.toFinset.card A g
    hg hn hA p (fun a ha => (matroidParallelClassSizeParts_pos_le M✶ a ha).2)
  dsimp only [p] at h
  rw [matroidParallelClassSizeParts_cost] at h
  rw [matroidSphereCount_dual_rank_two_partition M hr]
  unfold matroidFixedLoopCanonicalValue
  constructor
  · linarith [h.1]
  · constructor
    · intro he
      apply h.2.mp
      linarith
    · intro he
      have hv := h.2.mpr he
      linarith

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_two_fixed_loop_minimum
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 2)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    let A := matroidMaxParallelClassSize M✶
    let B := matroidFixedLoopCanonicalValue M.E.toFinset.card M✶.loops.toFinset.card A g
    B ≤ (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) ∧
      (B = (Module.finrank ℤ (integralSingularHomology 3
        (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) ↔
        matroidParallelClassSizeParts M✶ = Multiset.replicate (g / A + 1) A +
          if g % A = 0 then 0 else {g % A}) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_corank_two_fixed_loop_minimum M hr g hg hG

end

end DaisyRips
