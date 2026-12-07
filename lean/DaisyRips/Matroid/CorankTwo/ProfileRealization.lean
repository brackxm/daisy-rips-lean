/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.UniformFreeRepresentative
import DaisyRips.Matroid.GroundRipsModels

/-!
# Realization of rank-two dual partition profiles

Take a rank-two uniform matroid with the prescribed loops and pull it back
along the map from the desired parallel classes to their labels.
-/

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- A labeled ground for the nonloop parallel classes and the loops. -/
abbrev CorankTwoProfileGround {q : ℕ} (size : Fin q → ℕ) (ell : ℕ) :=
  (Σ i : Fin q, Fin (size i)) ⊕ Fin ell

private def profileLabel {q ell : ℕ} {size : Fin q → ℕ} :
    CorankTwoProfileGround size ell → Fin q ⊕ Fin ell
  | .inl x => .inl x.1
  | .inr j => .inr j

private theorem profileLabel_surjective {q ell : ℕ} {size : Fin q → ℕ}
    (hsize : ∀ i, 0 < size i) :
    Function.Surjective (profileLabel (size := size) (ell := ell)) := by
  rintro (i | j)
  · exact ⟨Sum.inl ⟨i, ⟨0, hsize i⟩⟩, rfl⟩
  · exact ⟨Sum.inr j, rfl⟩

/-- A rank-two dual with one nonloop parallel class of each given size. -/
def matroidRankTwoProfileDual {q : ℕ} (size : Fin q → ℕ) (ell : ℕ) :
    Matroid (CorankTwoProfileGround size ell) :=
  (matroidRankTwoLoopRepresentative q ell).comap profileLabel

@[simp] theorem matroidRankTwoProfileDual_ground {q : ℕ} (size : Fin q → ℕ) (ell : ℕ) :
    (matroidRankTwoProfileDual size ell).E = Set.univ := by
  simp [matroidRankTwoProfileDual]

theorem matroidRankTwoProfileDual_eRank {q : ℕ} (size : Fin q → ℕ) (ell : ℕ)
    (hq : 2 ≤ q) (hsize : ∀ i, 0 < size i) :
    (matroidRankTwoProfileDual size ell).eRank = 2 := by
  rw [matroidRankTwoProfileDual, ← Matroid.eRk_ground, Matroid.eRk_comap,
    Matroid.comap_ground_eq, (profileLabel_surjective hsize).image_preimage,
    Matroid.eRk_ground, matroidRankTwoLoopRepresentative_eRank _ _ hq]

private theorem profileDual_loops {q : ℕ} (size : Fin q → ℕ) (ell : ℕ) :
    (matroidRankTwoProfileDual size ell).loops = Set.range Sum.inr := by
  rw [matroidRankTwoProfileDual, ← Matroid.closure_empty, Matroid.comap_closure_eq,
    Set.image_empty, Matroid.closure_empty, matroidRankTwoLoopRepresentative_loops]
  ext x
  cases x <;> simp [profileLabel]

theorem matroidRankTwoProfileDual_loop_card {q : ℕ} (size : Fin q → ℕ) (ell : ℕ) :
    (matroidRankTwoProfileDual size ell).loops.toFinset.card = ell := by
  rw [← Set.ncard_eq_toFinset_card', profileDual_loops, Set.ncard_range_of_injective Sum.inr_injective]
  simp

private theorem profileBase_closure {q ell : ℕ} (i : Fin q) :
    (matroidRankTwoLoopRepresentative q ell).closure {Sum.inl i} =
      insert (Sum.inl i) (Set.range Sum.inr) := by
  let R := matroidRankTwoLoopRepresentative q ell
  have hn : R.IsNonloop (Sum.inl i) := (matroidRankTwoLoopRepresentative_nonloop_iff _ _ _).mpr (by simp)
  have hloops : R.loops = Set.range Sum.inr := by
    simpa only [Set.image_univ] using matroidRankTwoLoopRepresentative_loops q ell
  change R.closure {Sum.inl i} = _
  ext x
  cases x with
  | inl j =>
    by_cases hj : j = i
    · subst j
      simp only [Set.mem_insert_iff, true_or, iff_true]
      exact R.mem_closure_self _
    · have hnj : R.IsNonloop (Sum.inl j) := (matroidRankTwoLoopRepresentative_nonloop_iff _ _ _).mpr (by simp)
      have hd : Sum.inl j ≠ (Sum.inl i : Fin q ⊕ Fin ell) := fun h => hj (Sum.inl.inj h)
      have hI := matroidRankTwoLoopRepresentative_nonloopPairs q ell _ _ hnj hn hd
      constructor
      · intro hx
        have h := (hn.indep.mem_closure_iff_of_notMem (by simpa using hd)).mp hx
        exact (h.not_indep hI).elim
      · simp [hd]
  | inr j =>
    simp only [Set.mem_insert_iff, Sum.inr_ne_inl, false_or, Set.mem_range_self, iff_true]
    apply R.closure_mono (Set.empty_subset _)
    rw [Matroid.closure_empty, hloops]
    exact Set.mem_range_self j

private def profileClassFinset {q ell : ℕ} (size : Fin q → ℕ) (i : Fin q) :
    Finset (CorankTwoProfileGround size ell) :=
  Finset.univ.map ⟨fun j : Fin (size i) => Sum.inl ⟨i, j⟩,
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2⟩

private def profileFlatFinset {q ell : ℕ} (size : Fin q → ℕ) (i : Fin q) :
    Finset (CorankTwoProfileGround size ell) :=
  profileClassFinset size i ∪ (matroidRankTwoProfileDual size ell).loops.toFinset

private theorem mem_profileClassFinset_inl {q ell : ℕ} {size : Fin q → ℕ}
    (x : Σ i : Fin q, Fin (size i)) (i : Fin q) :
    Sum.inl x ∈ profileClassFinset (ell := ell) size i ↔ x.1 = i := by
  rcases x with ⟨j, x⟩
  constructor
  · intro hx
    obtain ⟨v, _, h⟩ := Finset.mem_map.mp hx
    exact (congrArg Sigma.fst (Sum.inl.inj h)).symm
  · intro h
    change j = i at h
    subst j
    exact Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩

private theorem notMem_profileClassFinset_inr {q ell : ℕ} {size : Fin q → ℕ}
    (x : Fin ell) (i : Fin q) : Sum.inr x ∉ profileClassFinset size i := by
  intro h
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp h
  cases hv

private theorem profileDual_closureFinset {q ell : ℕ} (size : Fin q → ℕ)
    (x : Σ i : Fin q, Fin (size i)) :
    matroidClosureFinset (matroidRankTwoProfileDual size ell) {Sum.inl x} =
      profileFlatFinset size x.1 := by
  apply Finset.coe_injective
  rw [matroidClosureFinset, Set.coe_toFinset, Finset.coe_singleton, profileFlatFinset,
    Finset.coe_union, Set.coe_toFinset, profileDual_loops, matroidRankTwoProfileDual,
    Matroid.comap_closure_eq, Set.image_singleton]
  change profileLabel ⁻¹' (matroidRankTwoLoopRepresentative q ell).closure {Sum.inl x.1} =
    (profileClassFinset (ell := ell) size x.1 : Set (CorankTwoProfileGround size ell)) ∪ Set.range Sum.inr
  rw [profileBase_closure x.1]
  ext y
  cases y with
  | inl y =>
    simp [profileLabel, mem_profileClassFinset_inl]
  | inr y =>
    simp [profileLabel]

private theorem profileDual_nonloop_inl {q ell : ℕ} (size : Fin q → ℕ)
    (x : Σ i : Fin q, Fin (size i)) :
    (matroidRankTwoProfileDual size ell).IsNonloop (Sum.inl x) := by
  apply (Matroid.not_isLoop_iff (by simp)).mp
  simp [Matroid.isLoop_iff, profileDual_loops]

private theorem profileDual_nonloop_is_inl {q ell : ℕ} {size : Fin q → ℕ}
    {x : CorankTwoProfileGround size ell} (hx : (matroidRankTwoProfileDual size ell).IsNonloop x) :
    ∃ y, x = Sum.inl y := by
  cases x with
  | inl y => exact ⟨y, rfl⟩
  | inr y =>
    have h := hx.not_isLoop
    simp [Matroid.isLoop_iff, profileDual_loops] at h

private def profileFlatEmbedding {q ell : ℕ} {size : Fin q → ℕ} (hsize : ∀ i, 0 < size i) :
    Fin q ↪ Finset (CorankTwoProfileGround size ell) where
  toFun := profileFlatFinset size
  inj' i j he := by
    let x : Σ k : Fin q, Fin (size k) := ⟨i, ⟨0, hsize i⟩⟩
    have hi : Sum.inl x ∈ profileFlatFinset (ell := ell) size i :=
      Finset.mem_union_left _ ((mem_profileClassFinset_inl x i).mpr rfl)
    rw [he] at hi
    have hclass : Sum.inl x ∈ profileClassFinset (ell := ell) size j := by
      rcases Finset.mem_union.mp hi with h | h
      · exact h
      · simp [profileDual_loops] at h
    exact (mem_profileClassFinset_inl x j).mp hclass

private theorem profileDual_rankOneFlats {q ell : ℕ} {size : Fin q → ℕ} (hsize : ∀ i, 0 < size i) :
    matroidRankFlatFinsets (matroidRankTwoProfileDual size ell) 1 =
      Finset.univ.map (profileFlatEmbedding hsize) := by
  let N := matroidRankTwoProfileDual size ell
  ext P
  rw [mem_matroidRankFlatFinsets, Finset.mem_map]
  constructor
  · rintro ⟨hP, hr⟩
    obtain ⟨e, _, hn, he, _⟩ := matroidRankOneFlat_parallelClass_rep N P hP hr
    obtain ⟨x, rfl⟩ := profileDual_nonloop_is_inl hn
    rw [profileDual_closureFinset] at he
    exact ⟨x.1, Finset.mem_univ _, he⟩
  · rintro ⟨i, _, rfl⟩
    let x : Σ j : Fin q, Fin (size j) := ⟨i, ⟨0, hsize i⟩⟩
    change N.IsFlat (profileFlatFinset (ell := ell) size i : Set (CorankTwoProfileGround size ell)) ∧
      matroidFinsetRank N (profileFlatFinset size i) = 1
    rw [← profileDual_closureFinset size x]
    refine ⟨matroidClosureFinset_isFlat N _, ?_⟩
    rw [matroidClosureFinset_rank]
    exact matroidFinsetRank_singleton_of_isNonloop N _ (profileDual_nonloop_inl size x)

private theorem profileDual_class_card {q ell : ℕ} (size : Fin q → ℕ) (i : Fin q) :
    (matroidParallelClassOfFlat (matroidRankTwoProfileDual size ell) (profileFlatFinset size i)).card =
      size i := by
  have he : matroidParallelClassOfFlat (matroidRankTwoProfileDual size ell)
      (profileFlatFinset size i) = profileClassFinset (ell := ell) size i := by
    ext x
    simp only [matroidParallelClassOfFlat, profileFlatFinset, Finset.mem_sdiff, Finset.mem_union]
    by_cases h : x ∈ (matroidRankTwoProfileDual size ell).loops.toFinset
    · have hnot : x ∉ profileClassFinset (ell := ell) size i := by
        cases x with
        | inl x => simp [profileDual_loops] at h
        | inr x => exact notMem_profileClassFinset_inr x i
      simp only [h, not_true_eq_false, and_false, hnot]
    · simp [h]
  rw [he, profileClassFinset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every prescribed positive size occurs once in the multiset of
actual nonloop parallel classes. -/
theorem matroidRankTwoProfileDual_classSizes {q : ℕ} (size : Fin q → ℕ) (ell : ℕ)
    (hsize : ∀ i, 0 < size i) :
    matroidParallelClassSizeParts (matroidRankTwoProfileDual size ell) = Finset.univ.val.map size := by
  rw [matroidParallelClassSizeParts, profileDual_rankOneFlats hsize, Finset.map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  exact profileDual_class_card size i

private def partitionClassSizes {m : ℕ} (p : Nat.Partition m) : Fin p.parts.toList.length → ℕ :=
  p.parts.toList.get

private theorem partitionClassSizes_pos {m : ℕ} (p : Nat.Partition m)
    (i : Fin p.parts.toList.length) : 0 < partitionClassSizes p i :=
  p.parts_pos (Multiset.mem_toList.mp (List.get_mem _ _))

/-- The ground type realizing the given nonloop partition and loop count of the dual. -/
abbrev CorankTwoPartitionGround {m : ℕ} (ell : ℕ) (p : Nat.Partition m) :=
  CorankTwoProfileGround (partitionClassSizes p) ell

/-- The primal matroid of the given rank-two dual partition profile. -/
def matroidCorankTwoPartitionPrimal {m : ℕ} (ell : ℕ) (p : Nat.Partition m) :
    Matroid (CorankTwoPartitionGround ell p) :=
  (matroidRankTwoProfileDual (partitionClassSizes p) ell)✶

theorem matroidCorankTwoPartitionPrimal_classSizes {m : ℕ} (ell : ℕ) (p : Nat.Partition m) :
    matroidParallelClassSizeParts (matroidCorankTwoPartitionPrimal ell p)✶ = p.parts := by
  rw [matroidCorankTwoPartitionPrimal, Matroid.dual_dual, matroidRankTwoProfileDual_classSizes _ _ (partitionClassSizes_pos p),
    Fin.univ_val_map, partitionClassSizes, List.ofFn_get, Multiset.coe_toList]

theorem matroidCorankTwoPartitionPrimal_ground_card {m : ℕ} (ell : ℕ) (p : Nat.Partition m) :
    (matroidCorankTwoPartitionPrimal ell p).E.toFinset.card = ell + m := by
  have hground : (matroidCorankTwoPartitionPrimal ell p).E.toFinset = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    apply Set.mem_toFinset.mpr
    rw [matroidCorankTwoPartitionPrimal, Matroid.dual_ground, matroidRankTwoProfileDual_ground]
    exact Set.mem_univ _
  rw [hground, Finset.card_univ]
  have hs : (∑ i : Fin p.parts.toList.length, partitionClassSizes p i) = m := by
    change ((Finset.univ : Finset (Fin p.parts.toList.length)).val.map (partitionClassSizes p)).sum = m
    rw [Fin.univ_val_map, partitionClassSizes, List.ofFn_get, Multiset.coe_toList, p.parts_sum]
  change Fintype.card ((Σ i : Fin p.parts.toList.length, Fin (partitionClassSizes p i)) ⊕ Fin ell) = ell + m
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin, hs, Nat.add_comm]

theorem matroidCorankTwoPartitionPrimal_dualRank {m : ℕ} (ell : ℕ) (p : Nat.Partition m)
    (hq : 2 ≤ p.parts.card) : (matroidCorankTwoPartitionPrimal ell p)✶.eRank = 2 := by
  rw [matroidCorankTwoPartitionPrimal, Matroid.dual_dual]
  exact matroidRankTwoProfileDual_eRank _ _ (by rwa [Multiset.length_toList]) (partitionClassSizes_pos p)

theorem matroidCorankTwoPartitionPrimal_loop_card {m : ℕ} (ell : ℕ) (p : Nat.Partition m) :
    (matroidCorankTwoPartitionPrimal ell p)✶.loops.toFinset.card = ell := by
  rw [matroidCorankTwoPartitionPrimal, Matroid.dual_dual, matroidRankTwoProfileDual_loop_card]

private theorem partition_two_le_card_of_cap_lt_mass {m A : ℕ} (p : Nat.Partition m)
    (hc : ∀ a ∈ p.parts, a ≤ A) (hm : A < m) : 2 ≤ p.parts.card := by
  by_contra! h
  have he : p.parts.card = 0 ∨ p.parts.card = 1 := by omega
  rcases he with he | he
  · have hs := p.parts_sum
    rw [Multiset.card_eq_zero.mp he, Multiset.sum_zero] at hs
    omega
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp he
    have hs := p.parts_sum
    rw [ha, Multiset.sum_singleton] at hs
    have hle := hc a (by simp [ha])
    omega

private theorem partitionProfile_cap {m A : ℕ} (ell : ℕ) (p : Nat.Partition m)
    (hc : ∀ a ∈ p.parts, a ≤ A) (hA : A ∈ p.parts) :
    matroidMaxParallelClassSize (matroidCorankTwoPartitionPrimal ell p)✶ = A := by
  let N := (matroidCorankTwoPartitionPrimal ell p)✶
  have hp := matroidCorankTwoPartitionPrimal_classSizes ell p
  apply le_antisymm
  · apply Finset.sup_le
    intro P hP
    have hm : (matroidParallelClassOfFlat N P).card ∈ matroidParallelClassSizeParts N :=
      Multiset.mem_map.mpr ⟨P, hP, rfl⟩
    exact hc _ ((congrArg (fun parts : Multiset ℕ => (matroidParallelClassOfFlat N P).card ∈ parts) hp).mp hm)
  · exact (matroidParallelClassSizeParts_pos_le N A (hp.symm ▸ hA)).2

/-- The realized dual has exactly the required largest class and the primal
girth is the nonloop mass minus that largest size. -/
theorem matroidCorankTwoPartitionPrimal_cap_girth {m A : ℕ} (ell : ℕ) (p : Nat.Partition m)
    (hc : ∀ a ∈ p.parts, a ≤ A) (hA : A ∈ p.parts) (hm : A < m) :
    matroidMaxParallelClassSize (matroidCorankTwoPartitionPrimal ell p)✶ = A ∧
      matroidGirth (matroidCorankTwoPartitionPrimal ell p) = (↑(m - A) : ℕ∞) := by
  have hcap := partitionProfile_cap ell p hc hA
  refine ⟨hcap, ?_⟩
  rw [matroidGirth_dual_rank_two _ (matroidCorankTwoPartitionPrimal_dualRank ell p
    (partition_two_le_card_of_cap_lt_mass p hc hm)),
    matroidCorankTwoPartitionPrimal_ground_card, matroidCorankTwoPartitionPrimal_loop_card,
    ← matroidMaxParallelClassSize, hcap, Nat.add_sub_cancel_left]

/-- Every positive rank-two dual partition with at least two classes realizes
the exact profile value in the corank-two formula. -/
theorem matroidCorankTwoPartitionPrimal_sphereCount {m : ℕ} (ell : ℕ) (p : Nat.Partition m)
    (hq : 2 ≤ p.parts.card) :
    (finiteMatroidSphereCount (matroidCorankTwoPartitionPrimal ell p) : ℚ) =
      matroidBooleanBeta (ell + m) - matroidFlatContribution (ell + m) ell +
        cappedPartitionCost (matroidPartitionQ (ell + m) ell) p.parts := by
  let : LinearOrder (CorankTwoPartitionGround ell p) := finiteSumEnumerationOrder _ _
  rw [finiteMatroidSphereCount_eq_explicit,
    matroidSphereCount_dual_rank_two_partition _ (matroidCorankTwoPartitionPrimal_dualRank ell p hq),
    matroidCorankTwoPartitionPrimal_ground_card, matroidCorankTwoPartitionPrimal_loop_card,
    ← matroidParallelClassSizeParts_cost, matroidCorankTwoPartitionPrimal_classSizes]

/-- The canonical fixed-cap minimum is attained by an actual matroid with
the specified size, corank, girth, and largest dual class. -/
theorem matroidCorankTwoCanonicalPrimal_attains (ell g A : ℕ) (hg : 4 ≤ g) (hA : 0 < A) :
    let p := cappedCanonicalPartition (g + A) A hA
    let M := matroidCorankTwoPartitionPrimal ell p
    M.E.toFinset.card = ell + g + A ∧ M✶.eRank = 2 ∧
      matroidMaxParallelClassSize M✶ = A ∧ matroidGirth M = (g : ℕ∞) ∧
      (finiteMatroidSphereCount M : ℚ) = matroidFixedLoopCanonicalValue (ell + g + A) ell A g := by
  let p := cappedCanonicalPartition (g + A) A hA
  change (matroidCorankTwoPartitionPrimal ell p).E.toFinset.card = ell + g + A ∧
    (matroidCorankTwoPartitionPrimal ell p)✶.eRank = 2 ∧
    matroidMaxParallelClassSize (matroidCorankTwoPartitionPrimal ell p)✶ = A ∧
    matroidGirth (matroidCorankTwoPartitionPrimal ell p) = (g : ℕ∞) ∧ _
  have hc : ∀ a ∈ p.parts, a ≤ A := fun a ha => (cappedCanonicalParts_pos_le _ _ hA a ha).2
  have ha : A ∈ p.parts := by
    change A ∈ cappedCanonicalParts (g + A) A
    rw [cappedCanonicalParts_add_cap g A hA]
    apply Multiset.mem_add.mpr
    left
    exact Multiset.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩
  have hq := partition_two_le_card_of_cap_lt_mass p hc (by omega)
  obtain ⟨hcap, hgirth⟩ := matroidCorankTwoPartitionPrimal_cap_girth ell p hc ha (by omega)
  rw [Nat.add_sub_cancel] at hgirth
  have hn := matroidCorankTwoPartitionPrimal_ground_card ell p
  refine ⟨by simpa only [Nat.add_assoc] using hn,
    matroidCorankTwoPartitionPrimal_dualRank ell p hq, hcap, hgirth, ?_⟩
  rw [matroidCorankTwoPartitionPrimal_sphereCount ell p hq]
  change _ - _ + cappedPartitionCost _ (cappedCanonicalParts (g + A) A) = _
  rw [cappedCanonicalParts_cost _ (matroidPartitionQ_zero _ _)]
  have hd : (g + A) / A = g / A + 1 := by
    simpa only [mul_one] using Nat.add_mul_div_left g 1 hA
  simp only [matroidFixedLoopCanonicalValue, hd, Nat.add_mod_right, add_assoc]

end
end DaisyRips
