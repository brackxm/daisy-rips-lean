/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.ScaleThreeCube

open Finset

namespace DaisyRips

variable {α : Type*} [LinearOrder α]

open scoped Classical

private theorem sum_choose_card_filter_lt (S : Finset α) (k : ℕ) :
    (∑ j ∈ S, (S.filter (· < j)).card.choose k) = S.card.choose (k + 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S hlt ih =>
    have hx : x ∉ S := fun h => (lt_irrefl x) (hlt x h)
    have hfirst : (insert x S).filter (· < x) = S := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl x), Finset.filter_eq_self.mpr hlt]
    have hrest (j : α) (hj : j ∈ S) : (insert x S).filter (· < j) = S.filter (· < j) := by
      rw [Finset.filter_insert, ite_eq_right (not_lt_of_ge (hlt j hj).le)]
    rw [Finset.sum_insert hx, hfirst, Finset.sum_congr rfl (fun j hj => by rw [hrest j hj]),
      ih, Finset.card_insert_of_notMem hx, Nat.choose_succ_succ, Nat.add_comm]

private def flagCountAt (T : Finset α) (j : α) : ℕ :=
  if (T.filter (j < ·)).Nonempty then (T.filter (· < j)).card.choose 3 else 0

private theorem sum_flagCountAt (T : Finset α) :
    (∑ j ∈ T, flagCountAt T j) = (T.card - 1).choose 4 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  let m := T.max' hT
  have hm : m ∈ T := Finset.max'_mem T hT
  have hzero : flagCountAt T m = 0 := by
    refine ite_eq_right ?_
    rintro ⟨j, hj⟩
    obtain ⟨hjT, hjlt⟩ := Finset.mem_filter.mp hj
    exact (not_lt_of_ge (Finset.le_max' T j hjT)) hjlt
  rw [← Finset.sum_erase_add _ _ hm, hzero, Nat.add_zero, ← Finset.card_erase_of_mem hm,
    ← sum_choose_card_filter_lt (T.erase m) 3]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j < m := T.lt_max'_of_mem_erase_max' (H := hT) hj
  have hupper : (T.filter (j < ·)).Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hjm⟩⟩
  rw [flagCountAt, ite_eq_left hupper, Finset.filter_erase,
    Finset.erase_eq_of_notMem (by simp [not_lt_of_ge hjm.le])]

private theorem flagLayerCount_eq {D : Set (Finset α)} (hD : DownClosed D)
    (hflag : MinimalNonfaceSizeBound D 2) {A : Finset α} (hA : A ∈ D) (j : α) :
    scaleThreeFlagLinkLayerSphereCount D A j =
      if j ∉ A ∧ insert j A ∈ D then flagCountAt (insert j A) j else 0 := by
  have hallowed : (({j} : Finset α) ∈ D ∧ flagLayerForbiddenNeighbors D A j = ∅) ↔
      insert j A ∈ D := by
    rw [flagDownset_insert_mem_iff hD hflag hA]
    simp [flagLayerForbiddenNeighbors, Finset.filter_eq_empty_iff]
  by_cases hj : j ∈ A <;> by_cases hi : insert j A ∈ D <;>
    simp [scaleThreeFlagLinkLayerSphereCount, scaleThreeLinkLayerSphereCount, hallowed,
      flagCountAt, Finset.filter_insert, hj, hi]

/-- The four-sphere count for a flag downset depends only on the sizes of its faces. -/
theorem scaleThreeFlagSphereCount_eq_sum_choose [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hflag : MinimalNonfaceSizeBound D 2) :
    scaleThreeFlagSphereCount D = ∑ T ∈ D.toFinset, (T.card - 1).choose 4 := by
  unfold scaleThreeFlagSphereCount scaleThreeFlagTranslatedLinkSphereCount
  calc
    _ = ∑ A ∈ D.toFinset, ∑ j ∈ univ.filter (fun j => j ∉ A ∧ insert j A ∈ D),
          flagCountAt (insert j A) j := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun j _ => flagLayerCount_eq hD hflag (Set.mem_toFinset.mp hA) j)
    _ = ∑ T ∈ D.toFinset, ∑ j ∈ T, flagCountAt T j := by
      simp only [Finset.sum_sigma']
      apply Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩)
      · rintro ⟨A, j⟩ hp
        have hj := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        exact Finset.mem_sigma.mpr ⟨Set.mem_toFinset.mpr hj.2, Finset.mem_insert_self _ _⟩
      · rintro ⟨A, j⟩ hp ⟨B, k⟩ hq he
        have hj := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1
        have hk := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2.1
        have hjk : j = k := congrArg (fun p : Σ _ : Finset α, α => p.2) he
        subst k
        have hAB : A = B := by
          simpa only [Finset.erase_insert hj, Finset.erase_insert hk] using
            congrArg (fun p : Σ _ : Finset α, α => p.1.erase p.2) he
        subst B
        rfl
      · rintro ⟨T, j⟩ hT
        obtain ⟨hTD, hj⟩ := Finset.mem_sigma.mp hT
        have herase := Finset.insert_erase hj
        refine ⟨⟨T.erase j, j⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Set.mem_toFinset.mpr (hD (Set.mem_toFinset.mp hTD) (Finset.erase_subset _ _))
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _,
            herase.symm ▸ Set.mem_toFinset.mp hTD⟩
        · simp only [herase]
      · intros
        rfl
    _ = _ := Finset.sum_congr rfl (fun T _ => sum_flagCountAt T)

private theorem replacementLabel_mem_iff {D : Set (Finset α)} (hD : DownClosed D)
    (hflag : MinimalNonfaceSizeBound D 2) {A P : Finset α} (hA : A ∈ D) (j : α) :
    insert j (A \ P) ∈ D ↔ ({j} : Finset α) ∈ D ∧ flagLayerForbiddenNeighbors D A j ⊆ P := by
  rw [flagDownset_insert_mem_iff hD hflag (hD hA Finset.sdiff_subset)]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    obtain ⟨hiA, hiBad⟩ := Finset.mem_filter.mp hi
    by_contra hP
    exact hiBad (h i (Finset.mem_sdiff.mpr ⟨hiA, hP⟩))
  · intro h i hi
    obtain ⟨hiA, hiP⟩ := Finset.mem_sdiff.mp hi
    by_contra hiBad
    exact hiP (h (Finset.mem_filter.mpr ⟨hiA, hiBad⟩))

/-- In a flag downset the replacement-layer count agrees with the flag layer count. -/
theorem scaleThreeReplacementLayerCount_eq_flag {D : Set (Finset α)} [DecidablePred (· ∈ D)]
    (hD : DownClosed D) (hflag : MinimalNonfaceSizeBound D 2)
    {A : Finset α} (hA : A ∈ D) (j : α) :
    scaleThreeReplacementLayerCount D A j = scaleThreeFlagLinkLayerSphereCount D A j := by
  by_cases hj : j ∈ A
  · simp [scaleThreeReplacementLayerCount, scaleThreeFlagLinkLayerSphereCount,
      scaleThreeLinkLayerSphereCount, hj]
  have hl (P : Finset α) := replacementLabel_mem_iff (P := P) hD hflag hA j
  by_cases hFree : ({j} : Finset α) ∈ D ∧ flagLayerForbiddenNeighbors D A j = ∅
  · have hAllowed (P : Finset α) : insert j (A \ P) ∈ D :=
      (hl P).mpr ⟨hFree.1, by rw [hFree.2]; exact Finset.empty_subset _⟩
    have hSingle : scaleThreeReplacementSingletons D A j = A.filter (j < ·) := by
      ext i
      simp [scaleThreeReplacementSingletons, ← Finset.sdiff_singleton_eq_erase, hAllowed]
    have hTriples : scaleThreeReplacementTriples D A j = (A.filter (· < j)).powersetCard 3 := by
      ext B
      simp only [scaleThreeReplacementTriples, hSingle, Finset.mem_filter, Finset.mem_powersetCard,
        hAllowed, forall_true_iff, and_true]
      constructor
      · rintro ⟨⟨hBA, hCard⟩, hDisj⟩
        refine ⟨fun i hi => Finset.mem_filter.mpr ⟨hBA hi, ?_⟩, hCard⟩
        have hne : i ≠ j := fun h => hj (h ▸ hBA hi)
        exact lt_of_le_of_ne (le_of_not_gt (fun h =>
          (Finset.disjoint_left.mp hDisj) hi (Finset.mem_filter.mpr ⟨hBA hi, h⟩))) hne
      · rintro ⟨hB, hCard⟩
        refine ⟨⟨hB.trans (Finset.filter_subset _ _), hCard⟩, Finset.disjoint_left.mpr ?_⟩
        intro i hi hUp
        exact (Finset.mem_filter.mp (hB hi)).2.asymm (Finset.mem_filter.mp hUp).2
    simp [scaleThreeReplacementLayerCount, scaleThreeFlagLinkLayerSphereCount,
      scaleThreeLinkLayerSphereCount, hFree, hSingle, hTriples, hj]
  · have hEmpty : scaleThreeReplacementTriples D A j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain ⟨hB, _, hPairs⟩ := Finset.mem_filter.mp hB
      have hCard := (Finset.mem_powersetCard.mp hB).2
      have hPairsNonempty : (B.powersetCard 2).Nonempty := Finset.card_pos.mp (by simp [hCard])
      obtain ⟨P, hP⟩ := hPairsNonempty
      have hConstraints := (hl P).mp (hPairs P hP)
      refine hFree ⟨hConstraints.1, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro i hi
      have hiB := (Finset.mem_powersetCard.mp hP).1 (hConstraints.2 hi)
      have hErase : B.erase i ∈ B.powersetCard 2 := Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hiB, hCard]⟩
      have hiErase := ((hl _).mp (hPairs _ hErase)).2 hi
      exact Finset.notMem_erase _ _ hiErase
    simp [scaleThreeReplacementLayerCount, scaleThreeFlagLinkLayerSphereCount, hEmpty, hFree]

/-- For a flag downset, the replacement count is the order-free four-sphere count. -/
theorem scaleThreeReplacementCount_eq_sum_choose_of_flag [Fintype α]
    {D : Set (Finset α)} [DecidablePred (· ∈ D)]
    (hD : DownClosed D) (hflag : MinimalNonfaceSizeBound D 2) :
    scaleThreeReplacementCount D = ∑ T ∈ D.toFinset, (T.card - 1).choose 4 := by
  have hFaces {inst : Fintype D} :
      (univ : Finset (Finset α)).filter (· ∈ D) = @Set.toFinset _ D inst := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
  calc
    scaleThreeReplacementCount D = scaleThreeFlagSphereCount D := by
      unfold scaleThreeReplacementCount scaleThreeReplacementLinkCount
        scaleThreeFlagSphereCount scaleThreeFlagTranslatedLinkSphereCount
      rw [← hFaces]
      refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun j _ => ?_
      exact scaleThreeReplacementLayerCount_eq_flag hD hflag (Finset.mem_filter.mp hA).2 j
    _ = _ := by simpa only [← hFaces] using scaleThreeFlagSphereCount_eq_sum_choose hD hflag

end DaisyRips
