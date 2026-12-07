/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CrossLoopComparison
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exact size of the corank-two partition search

Removing one largest class of size `A` leaves a partition of the girth
with parts at most `A`. The finite count uses capped partition numbers,
computed by the include-or-exclude recurrence for the largest part.
-/

open Finset Multiset
open scoped Classical

namespace DaisyRips

noncomputable section

/-- Positive integer partitions with all parts at most `A`. -/
abbrev CappedNatPartition (m A : ℕ) :=
  {p : Nat.Partition m // ∀ a ∈ p.parts, a ≤ A}

private abbrev CappedPartitionWithTop (m A : ℕ) :=
  {p : Nat.Partition m // (∀ a ∈ p.parts, a ≤ A) ∧ A ∈ p.parts}

private def removeLargestPart {m A : ℕ} (hA : 0 < A) (hm : A ≤ m) :
    CappedPartitionWithTop m A ≃ CappedNatPartition (m - A) A where
  toFun p :=
    ⟨{ parts := p.val.parts.erase A
       parts_pos := fun ha => p.val.parts_pos (Multiset.mem_of_mem_erase ha)
       parts_sum := by
         have h := congrArg Multiset.sum (Multiset.cons_erase p.prop.2)
         rw [Multiset.sum_cons, p.val.parts_sum] at h
         omega },
      fun a ha => p.prop.1 a (Multiset.mem_of_mem_erase ha)⟩
  invFun p :=
    ⟨{ parts := A ::ₘ p.val.parts
       parts_pos := fun ha => (Multiset.mem_cons.mp ha).elim
         (fun he => he ▸ hA) p.val.parts_pos
       parts_sum := by rw [Multiset.sum_cons, p.val.parts_sum]; omega },
      fun a ha => (Multiset.mem_cons.mp ha).elim (fun he => he ▸ le_rfl) (p.prop a),
      Multiset.mem_cons_self _ _⟩
  left_inv p := Subtype.ext (Nat.Partition.ext (Multiset.cons_erase p.prop.2))
  right_inv p := Subtype.ext (Nat.Partition.ext (Multiset.erase_cons_head _ _))

/-- The corank-two dual class profiles with largest class `A` and girth `g`
are in bijection with capped partitions of `g`. -/
theorem corankTwoProfiles_card (g A : ℕ) (hA : 0 < A) :
    Nat.card {p : Nat.Partition (g + A) // (∀ a ∈ p.parts, a ≤ A) ∧ A ∈ p.parts} =
      Nat.card (CappedNatPartition g A) := by
  simpa only [Nat.add_sub_cancel] using Nat.card_congr (removeLargestPart hA
    (Nat.le_add_left A g : A ≤ g + A))

private abbrev cappedCount (m A : ℕ) := Nat.card (CappedNatPartition m A)

private theorem cappedCount_zero (m : ℕ) : cappedCount m 0 = if m = 0 then 1 else 0 := by
  have hp (p : CappedNatPartition m 0) : p.val.parts = 0 :=
    Multiset.eq_zero_of_forall_notMem fun a ha => (p.val.parts_pos ha).not_ge (p.prop a ha)
  by_cases hm : m = 0
  · subst m
    rw [ite_eq_left rfl, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun p q => Subtype.ext (Nat.Partition.ext ((hp p).trans (hp q).symm))⟩,
      ⟨⟨⟨0, by simp, by simp⟩, by simp⟩⟩⟩
  · rw [ite_eq_right hm]
    have : IsEmpty (CappedNatPartition m 0) := ⟨fun p => hm (by
      have h := p.val.parts_sum
      rwa [hp p, Multiset.sum_zero, eq_comm] at h)⟩
    exact Nat.card_of_isEmpty

private theorem cappedCount_succ (m A : ℕ) :
    cappedCount m (A + 1) = cappedCount m A +
      if A + 1 ≤ m then cappedCount (m - (A + 1)) (A + 1) else 0 := by
  by_cases hm : A + 1 ≤ m
  · rw [ite_eq_left hm, ← Nat.card_sum]
    apply Nat.card_congr
    let hasTop (p : CappedNatPartition m (A + 1)) : Prop := A + 1 ∈ p.val.parts
    let noTop : {p : CappedNatPartition m (A + 1) // ¬ hasTop p} ≃ CappedNatPartition m A :=
      { toFun := fun p => ⟨p.val.val, fun a ha => by
          have h := p.val.prop a ha
          have hn : a ≠ A + 1 := fun he => p.prop
            ((congrArg (fun k : ℕ => k ∈ p.val.val.parts) he).mp ha)
          omega⟩
        invFun := fun p => ⟨⟨p.val, fun a ha => (p.prop a ha).trans (Nat.le_succ A)⟩,
          fun ha => Nat.not_succ_le_self A (p.prop _ ha)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let yesTop : {p : CappedNatPartition m (A + 1) // hasTop p} ≃ CappedPartitionWithTop m (A + 1) :=
      { toFun := fun p => ⟨p.val.val, p.val.prop, p.prop⟩
        invFun := fun p => ⟨⟨p.val, p.prop.1⟩, p.prop.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Equiv.sumCompl (fun p => ¬ hasTop p)).symm.trans
      (Equiv.sumCongr noTop
        ((Equiv.subtypeEquivRight fun _ => not_not).trans (yesTop.trans (removeLargestPart (by omega) hm))))
  · rw [ite_eq_right hm, add_zero]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro p
    exact ⟨fun _ a ha => (p.le_of_mem_parts ha).trans (by omega),
      fun h a ha => (h a ha).trans (Nat.le_succ A)⟩

private def extendPartitionRow (A : ℕ) (prev : Array ℕ) : ℕ → Array ℕ
  | 0 => #[]
  | len + 1 =>
    let row := extendPartitionRow A prev len
    row.push (prev[len]?.getD 0 + if A ≤ len then row[len - A]?.getD 0 else 0)

private theorem extendPartitionRow_size (A : ℕ) (prev : Array ℕ) (len : ℕ) :
    (extendPartitionRow A prev len).size = len := by
  induction len with
  | zero => rfl
  | succ len ih => rw [extendPartitionRow, Array.size_push, ih]

private theorem extendPartitionRow_get (A : ℕ) (prev : Array ℕ) (len : ℕ) (hA : 0 < A)
    (hprev : ∀ i < len, prev[i]?.getD 0 = cappedCount i (A - 1)) :
    ∀ i < len, (extendPartitionRow A prev len)[i]?.getD 0 = cappedCount i A := by
  induction len with
  | zero => omega
  | succ len ih =>
    intro i hi
    have old := ih (fun j hj => hprev j (by omega))
    have hsize := extendPartitionRow_size A prev len
    have hsize' := extendPartitionRow_size A prev (len + 1)
    rw [getElem?_pos (extendPartitionRow A prev (len + 1)) i (by omega)]
    simp only [extendPartitionRow, Array.getElem_push]
    by_cases h : i < len
    · have h' : i < (extendPartitionRow A prev len).size := by omega
      simp only [h', dite_true, Option.getD_some]
      have hold := old i h
      rw [getElem?_pos (extendPartitionRow A prev len) i h', Option.getD_some] at hold
      exact hold
    · have he : i = len := by omega
      subst i
      have h' : ¬ len < (extendPartitionRow A prev len).size := by omega
      simp only [h', dite_false, Option.getD_some]
      rw [hprev len (by omega)]
      have hc := cappedCount_succ len (A - 1)
      rw [show A - 1 + 1 = A by omega] at hc
      by_cases ha : A ≤ len
      · rw [ite_eq_left ha, old (len - A) (by omega), hc, ite_eq_left ha]
      · rw [ite_eq_right ha, hc, ite_eq_right ha]

private def partitionCountTable (bound : ℕ) : ℕ → Array (Array ℕ)
  | 0 => #[Array.ofFn fun i : Fin (bound + 1) => if i.val = 0 then 1 else 0]
  | A + 1 =>
    let table := partitionCountTable bound A
    table.push (extendPartitionRow (A + 1) (table[A]?.getD #[]) (bound + 1))

private theorem partitionCountTable_size (bound A : ℕ) :
    (partitionCountTable bound A).size = A + 1 := by
  induction A with
  | zero => rfl
  | succ A ih => rw [partitionCountTable, Array.size_push, ih]

private theorem partitionCountTable_get (bound A : ℕ) :
    ∀ a ≤ A, ∀ m ≤ bound,
      ((partitionCountTable bound A)[a]?.getD #[])[m]?.getD 0 = cappedCount m a := by
  induction A with
  | zero =>
    intro a ha m hm
    have he : a = 0 := by omega
    subst a
    let row := Array.ofFn fun i : Fin (bound + 1) => if i.val = 0 then 1 else 0
    change row[m]?.getD 0 = cappedCount m 0
    have hrow : m < row.size := by simpa [row] using Nat.lt_succ_of_le hm
    rw [getElem?_pos row m hrow, Option.getD_some]
    simp only [row, Array.getElem_ofFn, cappedCount_zero]
  | succ A ih =>
    intro a ha m hm
    have hsize := partitionCountTable_size bound A
    have hsize' := partitionCountTable_size bound (A + 1)
    rw [getElem?_pos (partitionCountTable bound (A + 1)) a (by omega)]
    simp only [partitionCountTable, Array.getElem_push]
    by_cases h : a ≤ A
    · have h' : a < (partitionCountTable bound A).size := by omega
      simp only [h', dite_true, Option.getD_some]
      have hold := ih a h m hm
      rw [getElem?_pos (partitionCountTable bound A) a h', Option.getD_some] at hold
      exact hold
    · have he : a = A + 1 := by omega
      subst a
      have h' : ¬ A + 1 < (partitionCountTable bound A).size := by omega
      simp only [h', dite_false, Option.getD_some]
      exact extendPartitionRow_get (A + 1) ((partitionCountTable bound A)[A]?.getD #[])
        (bound + 1) (by omega)
        (fun k hk => by simpa only [Nat.add_sub_cancel] using ih A le_rfl k (by omega))
        m (by omega)

/-- The uniform/free reference bounds every partition profile in the
enumeration. This uses the all-cap inequality and has no ground-size cutoff. -/
theorem corankTwoPartitionProfile_value_ge_reference (n g A : ℕ)
    (hg : 4 ≤ g) (hA : 0 < A) (hn : g + A ≤ n) (p : CappedNatPartition (g + A) A) :
    matroidCorankTwoGlobalReference n g ≤
      matroidBooleanBeta n - matroidFlatContribution n (n - g - A) +
        cappedPartitionCost (matroidPartitionQ n (n - g - A)) p.val.parts := by
  let ell := n - g - A
  have he : n = ell + A + g := by dsimp [ell]; omega
  have hmin := (matroidPartitionQ_capped_partition_minimum n ell A g hg he hA p.val p.prop).1
  have hcan : matroidFixedLoopCanonicalValue n ell A g ≤
      matroidBooleanBeta n - matroidFlatContribution n ell +
        cappedPartitionCost (matroidPartitionQ n ell) p.val.parts := by
    unfold matroidFixedLoopCanonicalValue
    linarith
  refine le_trans ?_ hcan
  by_cases ha : A = 1
  · subst A
    rfl
  · exact (matroidFixedLoopCanonicalValue_cross_loop_strict n ell A g hg (by omega) he).le

/-- Counts the admissible rank-two dual class profiles in the finite search.
The number of loops is determined by `n - g - A`. -/
def corankTwoPartitionProfileCount (bound : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 6 bound, ∑ g ∈ Finset.Icc 4 (n - 2),
    ∑ A ∈ Finset.Icc 1 (n - g),
      Nat.card {p : Nat.Partition (g + A) // (∀ a ∈ p.parts, a ≤ A) ∧ A ∈ p.parts}

private def corankTwoPartitionProfileCountComputed (bound : ℕ) : ℕ :=
  let table := partitionCountTable bound bound
  ∑ n ∈ Finset.Icc 6 bound, ∑ g ∈ Finset.Icc 4 (n - 2),
    ∑ A ∈ Finset.Icc 1 (n - g), (table[A]?.getD #[])[g]?.getD 0

private theorem corankTwoPartitionProfileCount_eq_computed (bound : ℕ) :
    corankTwoPartitionProfileCount bound = corankTwoPartitionProfileCountComputed bound := by
  unfold corankTwoPartitionProfileCount corankTwoPartitionProfileCountComputed
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn₀, hn₁⟩ := Finset.mem_Icc.mp hn
  apply Finset.sum_congr rfl
  intro g hg
  obtain ⟨hg₀, hg₁⟩ := Finset.mem_Icc.mp hg
  apply Finset.sum_congr rfl
  intro A hA
  obtain ⟨hA₀, hA₁⟩ := Finset.mem_Icc.mp hA
  rw [corankTwoProfiles_card g A (by omega), partitionCountTable_get bound bound A (by omega) g (by omega)]

/-- The exact number of admissible partition profiles in the search through
28 ground elements. -/
theorem corankTwoPartitionProfileCount_twentyEight : corankTwoPartitionProfileCount 28 = 83911 := by
  rw [corankTwoPartitionProfileCount_eq_computed]
  decide +kernel

/-- Counts canonical parameter triples, one for each admissible `(n, g, A)`. -/
def corankTwoCanonicalParameterCount (bound : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 6 bound, ∑ g ∈ Finset.Icc 4 (n - 2), (Finset.Icc 1 (n - g)).card

/-- The number of canonical triples through any bound of at least six. -/
theorem corankTwoCanonicalParameterCount_eq_choose (bound : ℕ) (hb : 6 ≤ bound) :
    corankTwoCanonicalParameterCount bound = (bound - 2).choose 3 - (bound - 4) := by
  have hrow (n : ℕ) (hn : 6 ≤ n) :
      (∑ g ∈ Finset.Icc 4 (n - 2), (Finset.Icc 1 (n - g)).card) + 1 = (n - 3).choose 2 := by
    have hreindex :
        (∑ g ∈ Finset.Icc 4 (n - 2), (Finset.Icc 1 (n - g)).card) =
          ∑ j ∈ Finset.Icc 2 (n - 4), j.choose 1 := by
      apply Finset.sum_bij (fun g _ => n - g)
      · intro g hg
        simp only [Finset.mem_Icc] at hg ⊢
        omega
      · intro g hg j hj he
        simp only [Finset.mem_Icc] at hg hj
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro g _
        simp [Nat.card_Icc]
    rw [hreindex]
    have hsum := Nat.sum_Icc_choose (n - 4) 1
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (show 1 ≤ n - 4 by omega),
      Finset.sum_insert (by simp)] at hsum
    simpa [show n - 4 + 1 = n - 3 by omega, Nat.add_comm] using hsum
  have hreindex :
      (∑ n ∈ Finset.Icc 6 bound, (n - 3).choose 2) =
        ∑ j ∈ Finset.Icc 3 (bound - 3), j.choose 2 := by
    apply Finset.sum_bij (fun n _ => n - 3)
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro n hn m hm he
      simp only [Finset.mem_Icc] at hn hm
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intros
      rfl
  have hsum := Nat.sum_Icc_choose (bound - 3) 2
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (show 2 ≤ bound - 3 by omega),
    Finset.sum_insert (by simp)] at hsum
  change 1 + (∑ j ∈ Finset.Icc 3 (bound - 3), j.choose 2) = (bound - 3 + 1).choose 3 at hsum
  have hrows :
      (∑ n ∈ Finset.Icc 6 bound, ((∑ g ∈ Finset.Icc 4 (n - 2), (Finset.Icc 1 (n - g)).card) + 1)) =
        corankTwoCanonicalParameterCount bound + (bound + 1 - 6) := by
    simp [corankTwoCanonicalParameterCount, Finset.sum_add_distrib, Nat.card_Icc]
  rw [← hreindex, ← Finset.sum_congr rfl (fun n hn => hrow n (Finset.mem_Icc.mp hn).1),
    hrows, show bound - 3 + 1 = bound - 2 by omega] at hsum
  omega

/-- The exact number of canonical parameter triples through 200 ground elements. -/
theorem corankTwoCanonicalParameterCount_twoHundred : corankTwoCanonicalParameterCount 200 = 1274000 := by
  rw [corankTwoCanonicalParameterCount_eq_choose 200 (by omega)]
  have h := Nat.add_one_mul_choose_eq 197 2
  norm_num [Nat.choose_two_right] at h
  simp only [Nat.reduceSub]
  omega

end

end DaisyRips
