/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.ScaleThreeReplacementCount
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The order-free scale-three count

Group the replacement layers by the set before a deletion and the
repair triple. Averaging over coordinate permutations gives the
rational contribution of each triple.
-/

open Finset
open scoped Classical

namespace DaisyRips

section
variable {α : Type*} [DecidableEq α]

/-- The coordinates whose single deletion turns the set into a face. -/
def scaleThreeRepairCoordinates (D : Set (Finset α)) [DecidablePred (· ∈ D)]
    (T : Finset α) : Finset α :=
  T.filter fun i => T.erase i ∈ D

/-- Triples all three of whose pair deletions turn the set into a face. -/
def scaleThreeRepairTriples (D : Set (Finset α)) [DecidablePred (· ∈ D)]
    (T : Finset α) : Finset (Finset α) :=
  (T.powersetCard 3).filter fun B => ∀ P ∈ B.powersetCard 2, T \ P ∈ D

/-- The contribution of a repair triple to the order-free four-sphere count.
Lean's convention for division gives zero when there are no repair coordinates. -/
def scaleThreeOrderFreeTerm (R B : Finset α) : ℚ :=
  let p : ℚ := R.card
  let q : ℚ := (B ∩ R).card
  (p - q) * (p - q - 1) / (p * (q + 1))

/-- The rational expression for the four-sphere multiplicity, defined with no coordinate order. -/
def scaleThreeOrderFreeCount [Fintype α] (D : Set (Finset α)) [DecidablePred (· ∈ D)] : ℚ :=
  ∑ T, ∑ B ∈ scaleThreeRepairTriples D T,
    scaleThreeOrderFreeTerm (scaleThreeRepairCoordinates D T) B
end

variable {α : Type*} [LinearOrder α]

private noncomputable def lastIndicator (σ : Equiv.Perm α) (S : Finset α) (j : α) : ℚ :=
  if ∀ i ∈ S, σ i ≤ σ j then 1 else 0

private theorem sum_lastIndicator (σ : Equiv.Perm α) (S : Finset α) (hS : S.Nonempty) :
    ∑ j ∈ S, lastIndicator σ S j = 1 := by
  let M := (S.map σ.toEmbedding).max' hS.map
  have hM : M ∈ S.map σ.toEmbedding := max'_mem _ _
  obtain ⟨j, hj, hjM⟩ := Finset.mem_map.mp hM
  have hmax (i : α) (hi : i ∈ S) : σ i ≤ σ j := by
    rw [show σ j = M from hjM]
    exact le_max' (S.map σ.toEmbedding) _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  rw [Finset.sum_eq_single j]
  · exact ite_eq_left hmax
  · intro i hi hne
    have hn : ¬ ∀ k ∈ S, σ k ≤ σ i := fun h =>
      hne (σ.injective (le_antisymm (hmax i hi) (h j hj)))
    simp [lastIndicator, hn]
  · exact fun h => (h hj).elim

private theorem swap_mem_iff {α : Type*} [DecidableEq α]
    {S : Finset α} {i j : α} (hi : i ∈ S) (hj : j ∈ S) (k : α) :
    Equiv.swap i j k ∈ S ↔ k ∈ S := by
  by_cases hki : k = i
  · subst k
    simp [hi, hj]
  by_cases hkj : k = j
  · subst k
    simp [hi, hj]
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem sum_lastIndicator_eq [Fintype α] {S : Finset α} {i j : α}
    (hi : i ∈ S) (hj : j ∈ S) :
    (∑ σ : Equiv.Perm α, lastIndicator σ S i) =
      ∑ σ : Equiv.Perm α, lastIndicator σ S j := by
  let e : Equiv.Perm (Equiv.Perm α) := Equiv.mulRight (Equiv.swap i j)
  calc
    _ = ∑ σ : Equiv.Perm α, lastIndicator (e σ) S i :=
      (Equiv.sum_comp e (fun σ => lastIndicator σ S i)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      unfold lastIndicator
      congr 1
      apply propext
      change (∀ k ∈ S, σ (Equiv.swap i j k) ≤ σ (Equiv.swap i j i)) ↔
        (∀ k ∈ S, σ k ≤ σ j)
      rw [Equiv.swap_apply_left]
      constructor
      · intro h k hk
        have h' := h _ ((swap_mem_iff hi hj k).mpr hk)
        simpa using h'
      · intro h k hk
        exact h _ ((swap_mem_iff hi hj k).mpr hk)

private theorem sum_lastIndicator_perm [Fintype α] {S : Finset α} {j : α} (hj : j ∈ S) :
    (∑ σ : Equiv.Perm α, lastIndicator σ S j) = (Fintype.card (Equiv.Perm α) : ℚ) / S.card := by
  have h : (∑ i ∈ S, ∑ σ : Equiv.Perm α, lastIndicator σ S i) =
      (Fintype.card (Equiv.Perm α) : ℚ) := by
    rw [Finset.sum_comm]
    simp_rw [sum_lastIndicator _ _ ⟨j, hj⟩]
    simp
  have hc : (S.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨j, hj⟩)
  apply (eq_div_iff hc).mpr
  rw [mul_comm]
  rw [← h]
  calc
    _ = ∑ _ ∈ S, ∑ σ : Equiv.Perm α, lastIndicator σ S j := by simp
    _ = _ := Finset.sum_congr rfl fun i hi => (sum_lastIndicator_eq hi hj).symm

private noncomputable def groupedCount [Fintype α] (D : Set (Finset α))
    [DecidablePred (· ∈ D)] (σ : Equiv.Perm α) : ℚ :=
  ∑ T, ∑ B ∈ scaleThreeRepairTriples D T,
    let R := scaleThreeRepairCoordinates D T
    ∑ j ∈ R \ B, (lastIndicator σ (insert j (B ∩ R)) j - lastIndicator σ R j)

private theorem sum_groupedTerm [Fintype α] (R B : Finset α) :
    (∑ σ : Equiv.Perm α, ∑ j ∈ R \ B,
      (lastIndicator σ (insert j (B ∩ R)) j - lastIndicator σ R j)) =
      (Fintype.card (Equiv.Perm α) : ℚ) * scaleThreeOrderFreeTerm R B := by
  let N : ℚ := Fintype.card (Equiv.Perm α)
  let p : ℚ := R.card
  let q : ℚ := (B ∩ R).card
  have hcard : ((R \ B).card : ℚ) = p - q := by
    have h := Finset.card_sdiff_add_card_inter R B
    rw [inter_comm] at h
    have h' : ((R \ B).card : ℚ) + ((B ∩ R).card : ℚ) = R.card := by exact_mod_cast h
    exact eq_sub_of_add_eq h'
  rw [Finset.sum_comm]
  have heq : ∀ j ∈ R \ B, (∑ σ : Equiv.Perm α,
      (lastIndicator σ (insert j (B ∩ R)) j - lastIndicator σ R j)) =
      N / (q + 1) - N / p := by
    intro j hj
    have hj' := Finset.mem_sdiff.mp hj
    have hn : j ∉ B ∩ R := fun h => hj'.2 (Finset.mem_inter.mp h).1
    rw [Finset.sum_sub_distrib, sum_lastIndicator_perm (Finset.mem_insert_self _ _),
      sum_lastIndicator_perm hj'.1, Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, hcard]
  change (p - q) * (N / (q + 1) - N / p) = N * ((p - q) * (p - q - 1) / (p * (q + 1)))
  by_cases hp : p = 0
  · have hp' : (R.card : ℚ) = 0 := hp
    have hR : R = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast hp')
    have hq : q = 0 := by simp [q, hR]
    simp [hp, hq]
  have hq : q + 1 ≠ 0 := by
    change ((B ∩ R).card : ℚ) + 1 ≠ 0
    exact_mod_cast (Nat.succ_ne_zero (B ∩ R).card)
  field_simp
  ring

private theorem sum_groupedCount [Fintype α] (D : Set (Finset α)) [DecidablePred (· ∈ D)] :
    (∑ σ : Equiv.Perm α, groupedCount D σ) =
      (Fintype.card (Equiv.Perm α) : ℚ) * scaleThreeOrderFreeCount D := by
  unfold groupedCount scaleThreeOrderFreeCount
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => sum_groupedTerm _ _

private theorem replacementSingletons_erase (D : Set (Finset α)) [DecidablePred (· ∈ D)]
    {T : Finset α} {j : α} (hj : j ∈ T) :
    scaleThreeReplacementSingletons D (T.erase j) j =
      (scaleThreeRepairCoordinates D T).filter (j < ·) := by
  ext i
  simp only [scaleThreeReplacementSingletons, scaleThreeRepairCoordinates, Finset.mem_filter,
    Finset.mem_erase]
  by_cases h : j < i
  · have hne : i ≠ j := ne_of_gt h
    have hset : insert j ((T.erase j).erase i) = T.erase i := by
      have hcomm : (T.erase j).erase i = (T.erase i).erase j := by
        ext k
        simp only [Finset.mem_erase]
        tauto
      rw [hcomm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hj⟩)]
    rw [hset]
    simp [h, hne, and_comm]
  · simp [h]

private theorem replacementTriples_erase (D : Set (Finset α)) [DecidablePred (· ∈ D)]
    {T : Finset α} {j : α} (hj : j ∈ T) :
    scaleThreeReplacementTriples D (T.erase j) j =
      (scaleThreeRepairTriples D T).filter fun B =>
        j ∉ B ∧ Disjoint B ((scaleThreeRepairCoordinates D T).filter (j < ·)) := by
  ext B
  simp only [scaleThreeReplacementTriples, scaleThreeRepairTriples,
    replacementSingletons_erase D hj, Finset.mem_filter, Finset.mem_powersetCard]
  have hsub : B ⊆ T.erase j ↔ B ⊆ T ∧ j ∉ B := by
    constructor
    · exact fun h => ⟨h.trans (Finset.erase_subset _ _), fun hm => Finset.notMem_erase _ _ (h hm)⟩
    · rintro ⟨h, hn⟩ i hi
      exact Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hi), h hi⟩
  rw [hsub]
  have hpair (hn : j ∉ B) {P : Finset α} (hP : P ⊆ B) :
      insert j (T.erase j \ P) = T \ P := by
    rw [Finset.erase_sdiff_comm, Finset.insert_erase]
    exact Finset.mem_sdiff.mpr ⟨hj, fun hm => hn (hP hm)⟩
  constructor
  · rintro ⟨⟨⟨hBT, hn⟩, hc⟩, hd, hp⟩
    exact ⟨⟨⟨hBT, hc⟩, fun P hP => hpair hn hP.1 ▸ hp P hP⟩, hn, hd⟩
  · rintro ⟨⟨⟨hBT, hc⟩, hp⟩, hn, hd⟩
    exact ⟨⟨⟨hBT, hn⟩, hc⟩, hd, fun P hP => (hpair hn hP.1).symm ▸ hp P hP⟩

private theorem lastIndicator_sub (R B : Finset α) (j : α) :
    lastIndicator (Equiv.refl α) (insert j (B ∩ R)) j -
        lastIndicator (Equiv.refl α) R j =
      if (R.filter (j < ·)).Nonempty ∧ Disjoint B (R.filter (j < ·)) then 1 else 0 := by
  have hsmall : (∀ i ∈ insert j (B ∩ R), i ≤ j) ↔ Disjoint B (R.filter (j < ·)) := by
    simp only [Finset.disjoint_left, Finset.mem_filter]
    constructor
    · intro h i hi hR
      exact (not_lt_of_ge (h i (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hi, hR.1⟩)))) hR.2
    · intro h i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · obtain ⟨hB, hR⟩ := Finset.mem_inter.mp hi
        exact le_of_not_gt fun hlt => h hB ⟨hR, hlt⟩
  have hlarge : (∀ i ∈ R, i ≤ j) ↔ ¬ (R.filter (j < ·)).Nonempty := by
    simp only [Finset.Nonempty, Finset.mem_filter, not_exists, not_and, not_lt]
  have hsub : (¬ (R.filter (j < ·)).Nonempty) → Disjoint B (R.filter (j < ·)) := fun h =>
    Finset.disjoint_left.mpr fun i _ hi => h ⟨i, hi⟩
  simp only [lastIndicator, Equiv.refl_apply, hsmall, hlarge]
  by_cases h : (R.filter (j < ·)).Nonempty
  · simp [h]
  · simp [h, hsub h]

private theorem replacementCount_sum_repairs [Fintype α] (D : Set (Finset α))
    [DecidablePred (· ∈ D)] :
    (scaleThreeReplacementCount D : ℚ) =
      ∑ T, ∑ j ∈ scaleThreeRepairCoordinates D T,
        (scaleThreeReplacementLayerCount D (T.erase j) j : ℚ) := by
  let faces : Finset (Finset α) := univ.filter (· ∈ D)
  let X := (faces ×ˢ (univ : Finset α)).filter fun p => p.2 ∉ p.1
  let Y := ((univ : Finset (Finset α)) ×ˢ (univ : Finset α)).filter fun p =>
    p.2 ∈ scaleThreeRepairCoordinates D p.1
  have hX (p : Finset α × α) : p ∈ X ↔ p.1 ∈ faces ∧ p.2 ∈ univ \ p.1 := by
    simp [X]
  have hY (p : Finset α × α) : p ∈ Y ↔ p.1 ∈ univ ∧ p.2 ∈ scaleThreeRepairCoordinates D p.1 := by
    simp [Y]
  calc
    _ = ∑ p ∈ X, (scaleThreeReplacementLayerCount D p.1 p.2 : ℚ) := by
      rw [Finset.sum_finset_product' X faces (fun A => univ \ A) hX
        (f := fun A j => (scaleThreeReplacementLayerCount D A j : ℚ))]
      unfold scaleThreeReplacementCount scaleThreeReplacementLinkCount
      push_cast
      apply Finset.sum_congr rfl
      intro A _
      symm
      apply Finset.sum_subset (Finset.sdiff_subset)
      intro j _ hj
      have h : j ∈ A := by simpa using hj
      simp [scaleThreeReplacementLayerCount, h]
    _ = ∑ p ∈ Y, (scaleThreeReplacementLayerCount D (p.1.erase p.2) p.2 : ℚ) := by
      apply Finset.sum_bij (fun p _ => (insert p.2 p.1, p.2))
      · rintro ⟨A, j⟩ h
        have hA := (hX (A, j)).mp h
        have hj : j ∉ A := by simpa using hA.2
        have hD : A ∈ D := (Finset.mem_filter.mp hA.1).2
        exact (hY _).mpr ⟨Finset.mem_univ _, by
          simp [scaleThreeRepairCoordinates, Finset.erase_insert hj, hD]⟩
      · rintro ⟨A, j⟩ hA ⟨B, k⟩ hB h
        simp only [Prod.mk.injEq] at h
        obtain ⟨he, rfl⟩ := h
        have hjA : j ∉ A := by simpa using ((hX _).mp hA).2
        have hjB : j ∉ B := by simpa using ((hX _).mp hB).2
        have hAB : A = B := by
          simpa only [Finset.erase_insert hjA, Finset.erase_insert hjB] using
            congrArg (fun S : Finset α => S.erase j) he
        subst B
        rfl
      · rintro ⟨T, j⟩ h
        have hj := Finset.mem_filter.mp ((hY _).mp h).2
        exact ⟨(T.erase j, j), (hX _).mpr ⟨by simp [faces, hj.2], by simp⟩,
          congrArg (fun S : Finset α => (S, j)) (Finset.insert_erase hj.1)⟩
      · rintro ⟨A, j⟩ h
        have hj : j ∉ A := by simpa using ((hX _).mp h).2
        simp [Finset.erase_insert hj]
    _ = _ := Finset.sum_finset_product' Y univ (scaleThreeRepairCoordinates D) hY
      (f := fun T j => (scaleThreeReplacementLayerCount D (T.erase j) j : ℚ))

private theorem groupedCount_refl [Fintype α] (D : Set (Finset α)) [DecidablePred (· ∈ D)] :
    groupedCount D (Equiv.refl α) = (scaleThreeReplacementCount D : ℚ) := by
  rw [replacementCount_sum_repairs]
  unfold groupedCount
  apply Finset.sum_congr rfl
  intro T _
  let R := scaleThreeRepairCoordinates D T
  let triples := scaleThreeRepairTriples D T
  have h (B : Finset α) (j : α) : B ∈ triples ∧ j ∈ R \ B ↔
      B ∈ triples.filter (fun B => j ∉ B) ∧ j ∈ R := by
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [Finset.sum_comm' h]
  apply Finset.sum_congr rfl
  intro j hjR
  have hj : j ∈ T := (Finset.mem_filter.mp hjR).1
  change (∑ B ∈ triples.filter (fun B => j ∉ B), _) =
    (scaleThreeReplacementLayerCount D (T.erase j) j : ℚ)
  simp_rw [lastIndicator_sub]
  simp only [scaleThreeReplacementLayerCount, Finset.notMem_erase, not_false_eq_true, true_and,
    replacementSingletons_erase D hj, replacementTriples_erase D hj]
  by_cases hn : ((scaleThreeRepairCoordinates D T).filter (j < ·)).Nonempty
  · rw [ite_eq_left hn]
    simp only [hn, true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.filter_filter]
  · simp [hn]

private theorem repairCoordinates_relabel (D : Set (Finset α)) [DecidablePred (· ∈ D)]
    (σ : Equiv.Perm α) (T : Finset α) :
    scaleThreeRepairCoordinates (σ.finsetCongr.symm ⁻¹' D) (σ.finsetCongr T) =
      (scaleThreeRepairCoordinates D T).map σ.toEmbedding := by
  have herase (i : α) : (σ.finsetCongr T).erase (σ i) = σ.finsetCongr (T.erase i) :=
    (Finset.map_erase σ.toEmbedding T i).symm
  ext i
  obtain ⟨i, rfl⟩ := σ.surjective i
  unfold scaleThreeRepairCoordinates
  rw [Finset.mem_filter, herase]
  have hmem : σ.finsetCongr (T.erase i) ∈ (σ.finsetCongr.symm ⁻¹' D) ↔ T.erase i ∈ D := by
    change σ.finsetCongr.symm (σ.finsetCongr (T.erase i)) ∈ D ↔ _
    rw [Equiv.symm_apply_apply]
  rw [hmem]
  simp [Equiv.finsetCongr_apply, Finset.mem_filter]

private theorem repairTriples_relabel (D : Set (Finset α)) [DecidablePred (· ∈ D)]
    (σ : Equiv.Perm α) (T : Finset α) :
    scaleThreeRepairTriples (σ.finsetCongr.symm ⁻¹' D) (σ.finsetCongr T) =
      (scaleThreeRepairTriples D T).map σ.finsetCongr.toEmbedding := by
  have hcard (B : Finset α) : (σ.finsetCongr B).card = B.card := Finset.card_map _
  have hsub (B C : Finset α) : σ.finsetCongr B ⊆ σ.finsetCongr C ↔ B ⊆ C :=
    Finset.map_subset_map
  have hdiff (P : Finset α) : σ.finsetCongr T \ σ.finsetCongr P = σ.finsetCongr (T \ P) :=
    (Finset.map_sdiff T P).symm
  have hmem (P : Finset α) : σ.finsetCongr T \ σ.finsetCongr P ∈ (σ.finsetCongr.symm ⁻¹' D) ↔
      T \ P ∈ D := by
    rw [hdiff]
    change σ.finsetCongr.symm (σ.finsetCongr (T \ P)) ∈ D ↔ _
    rw [Equiv.symm_apply_apply]
  ext B
  obtain ⟨B, rfl⟩ := σ.finsetCongr.surjective B
  simp only [scaleThreeRepairTriples, Finset.mem_map, Equiv.toEmbedding_apply,
    Equiv.apply_eq_iff_eq, exists_eq_right, Finset.mem_filter, Finset.mem_powersetCard,
    hsub, hcard]
  apply and_congr_right
  intro _
  constructor
  · intro h P hP
    have h' := h (σ.finsetCongr P) ⟨(hsub _ _).mpr hP.1, (hcard _).trans hP.2⟩
    exact (hmem P).mp h'
  · intro h P hP
    obtain ⟨P, rfl⟩ := σ.finsetCongr.surjective P
    exact (hmem P).mpr (h P ⟨(hsub _ _).mp hP.1, (hcard _).symm.trans hP.2⟩)

private theorem lastIndicator_relabel (σ : Equiv.Perm α) (S : Finset α) (j : α) :
    lastIndicator (Equiv.refl α) (S.map σ.toEmbedding) (σ j) = lastIndicator σ S j := by
  simp only [lastIndicator, Equiv.refl_apply]
  congr 1
  apply propext
  constructor
  · intro h i hi
    exact h _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  · intro h i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    exact h k hk

private theorem groupedCount_relabel [Fintype α] (D : Set (Finset α)) [DecidablePred (· ∈ D)]
    (σ : Equiv.Perm α) :
    groupedCount (σ.finsetCongr.symm ⁻¹' D) (Equiv.refl α) = groupedCount D σ := by
  unfold groupedCount
  symm
  apply Fintype.sum_equiv σ.finsetCongr
  intro T
  rw [repairTriples_relabel D σ T, Finset.sum_map, repairCoordinates_relabel D σ T]
  apply Finset.sum_congr rfl
  intro B _
  change (∑ j ∈ scaleThreeRepairCoordinates D T \ B, _) =
    ∑ j ∈ ((scaleThreeRepairCoordinates D T).map σ.toEmbedding \ B.map σ.toEmbedding), _
  rw [← Finset.map_sdiff, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Equiv.toEmbedding_apply, Equiv.finsetCongr_apply]
  have hinsert : (insert j (B ∩ scaleThreeRepairCoordinates D T)).map σ.toEmbedding =
      insert (σ j) ((B ∩ scaleThreeRepairCoordinates D T).map σ.toEmbedding) :=
    Finset.map_insert _ _ _
  rw [← Finset.map_inter, ← hinsert, lastIndicator_relabel, lastIndicator_relabel]

/-- Averaging the ordered replacement count over relabelings gives the order-free expression. -/
theorem scaleThreeReplacementCount_sum_relabel [Fintype α]
    (D : Set (Finset α)) [DecidablePred (· ∈ D)] :
    (∑ σ : Equiv.Perm α, (scaleThreeReplacementCount (σ.finsetCongr.symm ⁻¹' D) : ℚ)) =
      (Fintype.card (Equiv.Perm α) : ℚ) * scaleThreeOrderFreeCount D := by
  simp_rw [← groupedCount_refl, groupedCount_relabel]
  exact sum_groupedCount D

end DaisyRips
