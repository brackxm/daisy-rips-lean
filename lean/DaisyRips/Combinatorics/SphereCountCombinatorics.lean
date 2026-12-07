/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Core
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Colex

open Finset Set
open scoped Classical

namespace DaisyRips

/-- Actual higher replacement positions eligible for insertion of j. -/
noncomputable def eligibleSwapIndices {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) (j : α) : Finset α :=
  S.filter (fun i=>j < i ∧ insert j (S.erase i)∈D)

noncomputable def eligibleSwapCount {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) (j : α) : ℕ :=
  (eligibleSwapIndices D S j).card

@[simp] theorem mem_eligibleSwapIndices {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) (j i : α) :
    i∈eligibleSwapIndices D S j ↔ i∈S ∧ j < i ∧ insert j (S.erase i)∈D := by
  simp [eligibleSwapIndices]

theorem eligibleSwapCount_le_card {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) (j : α) : eligibleSwapCount D S j≤S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- The nonnegative local sphere-count expression, defined independently of any
bouquet multiplicity. The topology/count bridge is a separate theorem. -/
noncomputable def explicitLocalSphereCount {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (S : Finset α) : ℕ :=
  S.card.choose 3+∑ j∈(Finset.univ\S),(eligibleSwapCount D S j-1).choose 2

noncomputable def explicitGlobalSphereCount {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) : ℕ :=
  ∑ S∈D.toFinset,explicitLocalSphereCount D S

@[simp] theorem eligibleSwapCount_empty {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (j : α) : eligibleSwapCount D ∅ j=0 := by
  simp [eligibleSwapCount,eligibleSwapIndices]

@[simp] theorem explicitLocalSphereCount_empty {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) : explicitLocalSphereCount D ∅=0 := by
  simp [explicitLocalSphereCount]

/-- For a legal insertion, downclosedness makes every higher old element
eligible, so the count is independent of additional membership tests. -/
theorem eligibleSwapIndices_of_legal {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} (hD : DownClosed D) (S : Finset α) (j : α)
    (hlegal : insert j S∈D) : eligibleSwapIndices D S j=S.filter (fun i=>j < i) := by
  ext i
  simp only [mem_eligibleSwapIndices,Finset.mem_filter]
  constructor
  · exact fun h=>⟨h.1,h.2.1⟩
  · rintro ⟨hi,hji⟩
    refine ⟨hi,hji,hD hlegal ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hx)

theorem eligibleSwapCount_of_legal {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} (hD : DownClosed D) (S : Finset α) (j : α)
    (hlegal : insert j S∈D) : eligibleSwapCount D S j=(S.filter (fun i=>j < i)).card := by
  unfold eligibleSwapCount
  rw [eligibleSwapIndices_of_legal hD S j hlegal]

/-- The legal-insertion hockey-stick identity on an arbitrary finite
linearly ordered set. This is proved by adding its actual least element. -/
theorem sum_choose_higher_count_sub_one {α : Type*} [LinearOrder α] (S : Finset α) :
    (∑ j∈S,((S.filter (fun i=>j < i)).card-1).choose 2)=(S.card-1).choose 3 := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S hmin ih =>
    have ha : a∉S := by intro h;exact (lt_irrefl a) (hmin a h)
    have hnew : (insert a S).filter (fun i=>a < i)=S := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hei|hi,hlt⟩
        · exact False.elim (hlt.ne hei.symm)
        · exact hi
      · intro hi
        exact ⟨Or.inr hi,hmin i hi⟩
    have hold (j : α) (hj : j∈S) :
        (insert a S).filter (fun i=>j < i)=S.filter (fun i=>j < i) := by
      rw [Finset.filter_insert]
      simp only [not_lt_of_ge (hmin j hj).le,ite_false]
    rw [Finset.sum_insert ha,hnew]
    have heq : (∑ j∈S,(((insert a S).filter (fun i=>j < i)).card-1).choose 2)=
        ∑ j∈S,((S.filter (fun i=>j < i)).card-1).choose 2 :=
      Finset.sum_congr rfl (fun j hj=>by rw [hold j hj])
    rw [heq,ih,Finset.card_insert_of_notMem ha]
    by_cases hs : S.card=0
    · simp [hs]
    · have hpos : 1≤S.card := Nat.one_le_iff_ne_zero.mpr hs
      have hsucc : S.card-1+1=S.card := Nat.sub_add_cancel hpos
      have hp := Nat.choose_succ_succ (S.card-1) 2
      simpa only [Nat.succ_eq_add_one,hsucc,Nat.add_sub_cancel_right] using hp.symm

/-- Actual face/outside-coordinate pairs, before legal/illegal splitting. -/
noncomputable def outsideInsertionPairs {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) : Finset (Finset α×α) :=
  (D.toFinset×ˢFinset.univ).filter (fun p=>p.2∉p.1)

noncomputable def legalInsertionPairs {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) : Finset (Finset α×α) :=
  (outsideInsertionPairs D).filter (fun p=>insert p.2 p.1∈D)

noncomputable def illegalInsertionPairs {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) : Finset (Finset α×α) :=
  (outsideInsertionPairs D).filter (fun p=>insert p.2 p.1∉D)

/-- Actual face/marked-element pairs used to reindex legal insertions. -/
noncomputable def markedFacePairs {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) : Finset (Finset α×α) :=
  (D.toFinset×ˢFinset.univ).filter (fun p=>p.2∈p.1)

@[simp] theorem mem_outsideInsertionPairs {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (S : Finset α) (j : α) :
    (S,j)∈outsideInsertionPairs D ↔ S∈D ∧ j∉S := by
  simp [outsideInsertionPairs]

@[simp] theorem mem_legalInsertionPairs {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (S : Finset α) (j : α) :
    (S,j)∈legalInsertionPairs D ↔ S∈D ∧ j∉S ∧ insert j S∈D := by
  simp [legalInsertionPairs,and_assoc]

@[simp] theorem mem_illegalInsertionPairs {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (S : Finset α) (j : α) :
    (S,j)∈illegalInsertionPairs D ↔ S∈D ∧ j∉S ∧ insert j S∉D := by
  simp [illegalInsertionPairs,and_assoc]

@[simp] theorem mem_markedFacePairs {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (T : Finset α) (j : α) :
    (T,j)∈markedFacePairs D ↔ T∈D ∧ j∈T := by
  simp [markedFacePairs]

theorem sum_outsideInsertionPairs {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (f : Finset α→α→ℕ) :
    (∑ p∈outsideInsertionPairs D,f p.1 p.2)=
      ∑ S∈D.toFinset,∑ j∈(Finset.univ\S),f S j := by
  simp only [outsideInsertionPairs,Finset.sum_filter,Finset.sum_product,
    Finset.sdiff_eq_filter]

theorem sum_markedFacePairs {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (f : Finset α→α→ℕ) :
    (∑ p∈markedFacePairs D,f p.1 p.2)=∑ T∈D.toFinset,∑ j∈T,f T j := by
  simp only [markedFacePairs,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro T _
  rw [←Finset.sum_filter]
  have heq : Finset.univ.filter (fun j=>j∈T)=T := by ext j;simp
  rw [heq]

/-- Legal insertion pairs really biject with a face and one of its elements.
The replacement counts are transported through that actual bijection. -/
theorem legalInsertion_weighted_reindex {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) :
    (∑ p∈legalInsertionPairs D,(eligibleSwapCount D p.1 p.2-1).choose 2)=
      ∑ p∈markedFacePairs D,((p.1.filter (fun i=>p.2 < i)).card-1).choose 2 := by
  apply Finset.sum_bij (fun p _=>(insert p.2 p.1,p.2))
  · intro p hp
    have h := (mem_legalInsertionPairs D p.1 p.2).mp hp
    exact (mem_markedFacePairs D _ _).mpr ⟨h.2.2,Finset.mem_insert_self _ _⟩
  · intro p hp q hq heq
    have hp' := (mem_legalInsertionPairs D p.1 p.2).mp hp
    have hq' := (mem_legalInsertionPairs D q.1 q.2).mp hq
    have hsnd := congrArg (fun z : Finset α×α=>z.2) heq
    apply Prod.ext
    · have he := congrArg (fun z : Finset α×α=>z.1.erase z.2) heq
      simpa [hp'.2.1,hq'.2.1] using he
    · exact hsnd
  · intro p hp
    have h := (mem_markedFacePairs D p.1 p.2).mp hp
    refine ⟨(p.1.erase p.2,p.2),?_,?_⟩
    · apply (mem_legalInsertionPairs D _ _).mpr
      exact ⟨hD h.1 (Finset.erase_subset _ _),by simp,
        by simpa only [Finset.insert_erase h.2] using h.1⟩
    · exact Prod.ext (Finset.insert_erase h.2) rfl
  · intro p hp
    have h := (mem_legalInsertionPairs D p.1 p.2).mp hp
    rw [eligibleSwapCount_of_legal hD p.1 p.2 h.2.2]
    simp [Finset.filter_insert]

/-- Summing legal replacement contributions over actual insertion pairs
produces the second face-size term, by a proved hockey-stick identity. -/
theorem legalInsertion_weighted_sum {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) :
    (∑ p∈legalInsertionPairs D,(eligibleSwapCount D p.1 p.2-1).choose 2)=
      ∑ T∈D.toFinset,(T.card-1).choose 3 := by
  rw [legalInsertion_weighted_reindex hD,
    sum_markedFacePairs D (fun T j=>((T.filter (fun i=>j < i)).card-1).choose 2)]
  exact Finset.sum_congr rfl (fun T _=>sum_choose_higher_count_sub_one T)

noncomputable def faceSizeSphereCount {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) : ℕ :=
  ∑ S∈D.toFinset,(S.card.choose 3+(S.card-1).choose 3)

noncomputable def illegalInsertionWeightedCount {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) : ℕ :=
  ∑ p∈illegalInsertionPairs D,(eligibleSwapCount D p.1 p.2-1).choose 2

/-- The explicit local formula globally splits into face-size data and the
actual illegal-insertion correction. Neither side defines the other. -/
theorem explicitGlobalSphereCount_eq_faceSize_add_illegal {α : Type*}
    [LinearOrder α] [Fintype α] {D : Set (Finset α)} (hD : DownClosed D) :
    explicitGlobalSphereCount D=faceSizeSphereCount D+illegalInsertionWeightedCount D := by
  have hs := Finset.sum_filter_add_sum_filter_not (outsideInsertionPairs D)
    (fun p=>insert p.2 p.1∈D) (fun p=>(eligibleSwapCount D p.1 p.2-1).choose 2)
  have hsplit : (∑ p∈outsideInsertionPairs D,(eligibleSwapCount D p.1 p.2-1).choose 2)=
      (∑ p∈legalInsertionPairs D,(eligibleSwapCount D p.1 p.2-1).choose 2)+
        illegalInsertionWeightedCount D := hs.symm
  have hout := sum_outsideInsertionPairs D (fun S j=>(eligibleSwapCount D S j-1).choose 2)
  unfold explicitGlobalSphereCount explicitLocalSphereCount
  rw [Finset.sum_add_distrib,←hout,hsplit,legalInsertion_weighted_sum hD]
  simp only [faceSizeSphereCount,Finset.sum_add_distrib,add_assoc]

/-- The obstruction histogram counts ACTUAL illegal pairs with the indicated
replacement count; it is independent of the weighted sum. -/
noncomputable def illegalInsertionObstructionCount {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (a : ℕ) : ℕ :=
  ((illegalInsertionPairs D).filter (fun p=>eligibleSwapCount D p.1 p.2=a)).card

theorem illegalInsertion_weighted_histogram {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) :
    illegalInsertionWeightedCount D=
      ∑ a∈Finset.range (Fintype.card α+1),(a-1).choose 2*illegalInsertionObstructionCount D a := by
  have hmap : ∀ p∈illegalInsertionPairs D,
      eligibleSwapCount D p.1 p.2∈Finset.range (Fintype.card α+1) := by
    intro p _
    have hle := (eligibleSwapCount_le_card D p.1 p.2).trans (Finset.card_le_univ p.1)
    exact Finset.mem_range.mpr (by omega)
  have hs := Finset.sum_fiberwise_of_maps_to' hmap (fun a : ℕ=>(a-1).choose 2)
  unfold illegalInsertionWeightedCount
  rw [←hs]
  apply Finset.sum_congr rfl
  intro a _
  simp [illegalInsertionObstructionCount,Nat.mul_comm]

theorem insertionWeight_eq_zero_of_le_two {a : ℕ} (ha : a≤2) : (a-1).choose 2=0 :=
  Nat.choose_eq_zero_of_lt (by omega)

/-- The terms a=0,1,2 vanish and every actual a is bounded by the ground size. -/
theorem illegalInsertion_weighted_histogram_from_three {α : Type*}
    [LinearOrder α] [Fintype α] (D : Set (Finset α)) :
    illegalInsertionWeightedCount D=
      ∑ a∈Finset.Icc 3 (Fintype.card α),(a-1).choose 2*illegalInsertionObstructionCount D a := by
  rw [illegalInsertion_weighted_histogram]
  have hfilter : (Finset.range (Fintype.card α+1)).filter (fun a=>3≤a)=
      Finset.Icc 3 (Fintype.card α) := by ext a;simp;omega
  rw [←hfilter]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a ha hnot
  have hsmall : a≤2 := by
    have hh : ¬3≤a := fun h=>hnot (Finset.mem_filter.mpr ⟨ha,h⟩)
    omega
  rw [insertionWeight_eq_zero_of_le_two hsmall,zero_mul]

/-- Full global face-size plus illegal-insertion obstruction hierarchy. The
weighted local expression, marked-face reindexing and actual histogram counts
are independently defined and identified by the proof above. -/
theorem explicitGlobalSphereCount_eq_faceSize_add_obstructions {α : Type*}
    [LinearOrder α] [Fintype α] {D : Set (Finset α)} (hD : DownClosed D) :
    explicitGlobalSphereCount D=faceSizeSphereCount D+
      ∑ a∈Finset.Icc 3 (Fintype.card α),(a-1).choose 2*illegalInsertionObstructionCount D a := by
  rw [explicitGlobalSphereCount_eq_faceSize_add_illegal hD,
    illegalInsertion_weighted_histogram_from_three]

/-- Coordinates whose deletion from a set leaves a face. -/
noncomputable def faceDeletionIndices {α : Type*} [DecidableEq α]
    (D : Set (Finset α)) (T : Finset α) : Finset α :=
  T.filter (fun i => T.erase i ∈ D)

@[simp] theorem mem_faceDeletionIndices {α : Type*} [DecidableEq α]
    (D : Set (Finset α)) (T : Finset α) (i : α) :
    i ∈ faceDeletionIndices D T ↔ i ∈ T ∧ T.erase i ∈ D := by
  simp [faceDeletionIndices]

theorem faceDeletionIndices_of_face {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) {T : Finset α} (hT : T ∈ D) :
    faceDeletionIndices D T = T := by
  ext i
  simp [hD hT (Finset.erase_subset _ _)]

private theorem eligibleSwapIndices_eq_filter_faceDeletionIndices {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) (j : α) :
    eligibleSwapIndices D S j = (faceDeletionIndices D (insert j S)).filter (fun i => j < i) := by
  ext i
  simp only [mem_eligibleSwapIndices, Finset.mem_filter, mem_faceDeletionIndices]
  by_cases h : j < i
  · simp [h, h.ne, h.ne', Finset.erase_insert_of_ne]
  · simp [h]

private theorem sum_outsideInsertionPairs_by_deletion {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (f : Finset α → α → ℕ) :
    (∑ p ∈ outsideInsertionPairs D, f (insert p.2 p.1) p.2) =
      ∑ T : Finset α, ∑ j ∈ faceDeletionIndices D T, f T j := by
  let marked := ((Finset.univ : Finset (Finset α)) ×ˢ (Finset.univ : Finset α)).filter
    (fun p => p.2 ∈ faceDeletionIndices D p.1)
  have hmarked (p : Finset α × α) : p ∈ marked ↔ p.2 ∈ p.1 ∧ p.1.erase p.2 ∈ D := by
    simp [marked]
  calc
    _ = ∑ p ∈ marked, f p.1 p.2 := by
      apply Finset.sum_bij (fun p _ => (insert p.2 p.1, p.2))
      · intro p hp
        have h := (mem_outsideInsertionPairs D p.1 p.2).mp hp
        exact (hmarked _).mpr ⟨Finset.mem_insert_self _ _, by simpa [h.2] using h.1⟩
      · intro p hp q hq he
        have hp' := (mem_outsideInsertionPairs D p.1 p.2).mp hp
        have hq' := (mem_outsideInsertionPairs D q.1 q.2).mp hq
        apply Prod.ext
        · simpa [hp'.2, hq'.2] using congrArg (fun z : Finset α × α => z.1.erase z.2) he
        · have hsnd := congrArg (fun z : Finset α × α => z.2) he
          exact hsnd
      · intro p hp
        have h := (hmarked p).mp hp
        exact ⟨(p.1.erase p.2, p.2), (mem_outsideInsertionPairs D _ _).mpr ⟨h.2, by simp⟩,
          Prod.ext (Finset.insert_erase h.1) rfl⟩
      · intros
        rfl
    _ = _ := by
      simp only [marked, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The scale-two sphere count reindexed by the order-free deletion sets. -/
theorem explicitGlobalSphereCount_eq_faceDeletion {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) :
    explicitGlobalSphereCount D =
      (∑ S ∈ D.toFinset, S.card.choose 3) +
        ∑ T : Finset α, ((faceDeletionIndices D T).card - 1).choose 3 := by
  unfold explicitGlobalSphereCount explicitLocalSphereCount
  rw [Finset.sum_add_distrib, ← sum_outsideInsertionPairs]
  congr 1
  calc
    _ = ∑ p ∈ outsideInsertionPairs D,
          (((faceDeletionIndices D (insert p.2 p.1)).filter (fun i => p.2 < i)).card - 1).choose 2 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [eligibleSwapCount, eligibleSwapIndices_eq_filter_faceDeletionIndices]
    _ = ∑ T : Finset α, ∑ j ∈ faceDeletionIndices D T,
          (((faceDeletionIndices D T).filter (fun i => j < i)).card - 1).choose 2 :=
      sum_outsideInsertionPairs_by_deletion D (fun T j =>
        (((faceDeletionIndices D T).filter (fun i => j < i)).card - 1).choose 2)
    _ = _ := Finset.sum_congr rfl (fun T _ => sum_choose_higher_count_sub_one _)

private theorem sum_higher_count_indicator {α : Type*} [LinearOrder α]
    (S : Finset α) (a : ℕ) :
    (∑ j ∈ S, if (S.filter (fun i => j < i)).card = a then 1 else 0 : ℕ) =
      if a < S.card then 1 else 0 := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert x S hmin ih =>
    have hx : x ∉ S := fun h => (lt_irrefl x) (hmin x h)
    have hfirst : (insert x S).filter (fun i => x < i) = S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hi, hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact hi
      · exact fun hi => ⟨Or.inr hi, hmin i hi⟩
    have hlater (j : α) (hj : j ∈ S) :
        (insert x S).filter (fun i => j < i) = S.filter (fun i => j < i) := by
      rw [Finset.filter_insert]
      simp [not_lt_of_ge (hmin j hj).le]
    rw [Finset.sum_insert hx, hfirst, Finset.card_insert_of_notMem hx]
    rw [Finset.sum_congr rfl (fun j hj => by rw [hlater j hj]), ih]
    by_cases hlt : a < S.card
    · simp [hlt, (ne_of_gt hlt), hlt.le]
    · by_cases he : S.card = a
      · simp [he]
      · have hnot : ¬ a ≤ S.card := by omega
        simp [hlt, he, hnot]

/-- The insertion histogram counts nonfaces with more than a valid deletions. -/
theorem illegalInsertionObstructionCount_eq_card_faceDeletion {α : Type*}
    [LinearOrder α] [Fintype α] (D : Set (Finset α)) (a : ℕ) :
    illegalInsertionObstructionCount D a =
      ((Finset.univ : Finset (Finset α)).filter
        (fun T => T ∉ D ∧ a < (faceDeletionIndices D T).card)).card := by
  let weight (T : Finset α) (j : α) : ℕ :=
    if T ∉ D ∧ ((faceDeletionIndices D T).filter (fun i => j < i)).card = a then 1 else 0
  have hleft : illegalInsertionObstructionCount D a =
      ∑ p ∈ outsideInsertionPairs D, weight (insert p.2 p.1) p.2 := by
    rw [illegalInsertionObstructionCount, illegalInsertionPairs, Finset.filter_filter,
      Finset.card_filter]
    apply Finset.sum_congr rfl
    intro p _
    simp [weight, eligibleSwapCount, eligibleSwapIndices_eq_filter_faceDeletionIndices]
  rw [hleft, sum_outsideInsertionPairs_by_deletion D weight, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hT : T ∈ D
  · simp [weight, hT]
  · simpa [weight, hT] using sum_higher_count_indicator (faceDeletionIndices D T) a

/-- Every eligible higher-to-lower replacement is strictly earlier in colex,
including when the inserted coordinate already belonged to the old face. -/
theorem eligibleReplacement_colex_lt {α : Type*} [LinearOrder α]
    (T : Finset α) (j i : α) (hi : i∈T) (hji : j < i) :
    toColex (insert j (T.erase i)) < toColex T := by
  apply Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
  refine ⟨i,hi,?_,?_⟩
  · simp [Ne.symm hji.ne]
  · intro b hb hbT
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact hji
    · exact False.elim (hbT (Finset.mem_of_mem_erase hb))

/-- Removing the colex-greatest family member changes NONE of the actual
eligible replacement sets at surviving stages; every replacement is earlier
than the face it replaces, hence cannot be the removed maximum. -/
theorem eligibleSwapIndices_delete_colex_greatest {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α)
    (hmax : ∀ T∈D,toColex T≤toColex S)
    (T : Finset α) (hT : T∈D) (j : α) :
    eligibleSwapIndices {U | U∈D ∧ U≠S} T j=eligibleSwapIndices D T j := by
  ext i
  simp only [mem_eligibleSwapIndices,Set.mem_ofPred_eq]
  constructor
  · exact fun h=>⟨h.1,h.2.1,h.2.2.1⟩
  · rintro ⟨hi,hji,hU⟩
    refine ⟨hi,hji,hU,?_⟩
    intro hUS
    have hlt := eligibleReplacement_colex_lt T j i hi hji
    rw [hUS] at hlt
    exact (not_lt_of_ge (hmax T hT)) hlt

theorem eligibleSwapCount_delete_colex_greatest {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α)
    (hmax : ∀ T∈D,toColex T≤toColex S)
    (T : Finset α) (hT : T∈D) (j : α) :
    eligibleSwapCount {U | U∈D ∧ U≠S} T j=eligibleSwapCount D T j := by
  unfold eligibleSwapCount
  rw [eligibleSwapIndices_delete_colex_greatest D S hmax T hT j]

theorem explicitLocalSphereCount_delete_colex_greatest {α : Type*}
    [LinearOrder α] [Fintype α] (D : Set (Finset α)) (S : Finset α)
    (hmax : ∀ T∈D,toColex T≤toColex S)
    (T : Finset α) (hT : T∈D) :
    explicitLocalSphereCount {U | U∈D ∧ U≠S} T=explicitLocalSphereCount D T := by
  unfold explicitLocalSphereCount
  simp_rw [eligibleSwapCount_delete_colex_greatest D S hmax T hT]

/-- The independent explicit global count satisfies the exact same actual
colex-maximum deletion recurrence as the counted topological attachment. -/
theorem explicitGlobalSphereCount_delete_colex_greatest {α : Type*}
    [LinearOrder α] [Fintype α] (D : Set (Finset α)) (S : Finset α) (hS : S∈D)
    (hmax : ∀ T∈D,toColex T≤toColex S) :
    explicitGlobalSphereCount D=
      explicitGlobalSphereCount {U | U∈D ∧ U≠S}+explicitLocalSphereCount D S := by
  let E : Set (Finset α) := {U | U∈D ∧ U≠S}
  have hold : explicitGlobalSphereCount E=
      ∑ T∈D.toFinset.erase S,explicitLocalSphereCount D T := by
    unfold explicitGlobalSphereCount
    apply Finset.sum_congr
    · ext T
      simp [E,and_comm]
    · intro T hT
      have hTD : T∈D := (by simpa [E,and_comm] using hT : T∈D ∧ T≠S).1
      exact explicitLocalSphereCount_delete_colex_greatest D S hmax T hTD
  change explicitGlobalSphereCount D=explicitGlobalSphereCount E+explicitLocalSphereCount D S
  rw [hold]
  exact (Finset.sum_erase_add D.toFinset (explicitLocalSphereCount D)
    (by simpa using hS)).symm

end DaisyRips
