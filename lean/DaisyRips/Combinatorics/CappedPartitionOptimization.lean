/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Tactic

@[expose] public section

open Multiset
open scoped Classical

namespace DaisyRips

noncomputable section

/-- The canonical coarsest positive multiset of total m at a positive cap A. -/
def cappedCanonicalParts (m A : ℕ) : Multiset ℕ :=
  Multiset.replicate (m / A) A + if m % A = 0 then 0 else {m % A}

def cappedPartitionCost (f : ℕ → ℚ) (s : Multiset ℕ) : ℚ := (s.map f).sum

theorem cappedCanonicalParts_sum (m A : ℕ) (_hA : 0 < A) :
    (cappedCanonicalParts m A).sum = m := by
  have h := Nat.mod_add_div m A
  rw [Nat.mul_comm A] at h
  simp only [cappedCanonicalParts, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  split_ifs with hr
  · simp only [Multiset.sum_zero, add_zero]
    nlinarith
  · simp only [Multiset.sum_singleton]
    nlinarith

theorem cappedCanonicalParts_pos_le (m A : ℕ) (hA : 0 < A) :
    ∀ a ∈ cappedCanonicalParts m A, 0 < a ∧ a ≤ A := by
  intro a ha
  simp only [cappedCanonicalParts, Multiset.mem_add, Multiset.mem_replicate] at ha
  rcases ha with h | h
  · rcases h with ⟨_, rfl⟩
    exact ⟨hA, le_rfl⟩
  · split_ifs at h with hr
    · simp at h
    · have he : a = m % A := by simpa using h
      subst a
      exact ⟨Nat.pos_of_ne_zero hr, (Nat.mod_lt m hA).le⟩

def cappedCanonicalPartition (m A : ℕ) (hA : 0 < A) : Nat.Partition m where
  parts := cappedCanonicalParts m A
  parts_pos ha := (cappedCanonicalParts_pos_le m A hA _ ha).1
  parts_sum := cappedCanonicalParts_sum m A hA

theorem cappedCanonicalParts_cost (f : ℕ → ℚ) (h0 : f 0 = 0) (m A : ℕ) :
    cappedPartitionCost f (cappedCanonicalParts m A) = (m / A : ℕ) * f A + f (m % A) := by
  simp only [cappedPartitionCost, cappedCanonicalParts, Multiset.map_add,
    Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  split_ifs with hr
  · simp [hr, h0]
  · simp

private theorem cost_filter_zero (f : ℕ → ℚ) (h0 : f 0 = 0) (s : Multiset ℕ) :
    cappedPartitionCost f (s.filter (· ≠ 0)) = cappedPartitionCost f s := by
  induction s using Multiset.induction_on with
  | empty => simp [cappedPartitionCost]
  | cons a s ih =>
    by_cases ha : a = 0
    · subst a
      simpa [cappedPartitionCost, h0] using ih
    · simpa [cappedPartitionCost, ha] using congrArg (f a + ·) ih

private theorem multiset_shape_of_no_two_partial (s : Multiset ℕ) (A : ℕ) (hA : 0 < A)
    (hp : ∀ a ∈ s, 0 < a) (hc : ∀ a ∈ s, a ≤ A)
    (hn : ∀ x y r, s = x ::ₘ y ::ₘ r → x < A → y < A → False) :
    ∃ k r, r < A ∧ s = Multiset.replicate k A + if r = 0 then 0 else {r} := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, hA, by simp⟩
  | cons a s ih =>
    have ha : 0 < a := hp a (by simp)
    have haA : a ≤ A := hc a (by simp)
    by_cases he : a = A
    · subst a
      obtain ⟨k, r, hr, hs⟩ := ih (fun b hb => hp b (by simp [hb]))
        (fun b hb => hc b (by simp [hb])) (by
          intro x y r hx hxa hya
          apply hn x y (A ::ₘ r)
          · rw [hx]
            simp only [Multiset.cons_swap]
          · exact hxa
          · exact hya)
      refine ⟨k + 1, r, hr, ?_⟩
      rw [hs, Multiset.replicate_succ]
      simp
    · have hs : s = Multiset.replicate s.card A := Multiset.eq_replicate_card.mpr (by
        intro b hb
        have hbA := hc b (by simp [hb])
        by_contra hbne
        obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hb
        exact hn a b r (by rw [hr]) (by omega) (by omega))
      refine ⟨s.card, a, by omega, ?_⟩
      rw [ite_eq_right (by omega : a ≠ 0), hs]
      rw [add_comm, Multiset.singleton_add]
      simp only [Multiset.card_replicate]

private theorem canonical_of_no_two_partial (m A : ℕ) (hA : 0 < A)
    (p : Nat.Partition m) (hc : ∀ a ∈ p.parts, a ≤ A)
    (hn : ∀ x y r, p.parts = x ::ₘ y ::ₘ r → x < A → y < A → False) :
    p.parts = cappedCanonicalParts m A := by
  obtain ⟨k, r, hr, hs⟩ := multiset_shape_of_no_two_partial p.parts A hA
    (fun a ha => p.parts_pos ha) hc hn
  have hm : m = r + A * k := by
    have h := p.parts_sum
    rw [hs] at h
    simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at h
    split_ifs at h with hz
    · simp only [Multiset.sum_zero, add_zero] at h
      rw [hz]
      nlinarith
    · simp only [Multiset.sum_singleton] at h
      nlinarith
  have hdiv : m / A = k := by
    rw [hm, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hr, zero_add]
  have hmod : m % A = r := by
    rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  simpa only [cappedCanonicalParts, hdiv, hmod] using hs

private theorem minimizing_partition_canonical (f : ℕ → ℚ) (h0 : f 0 = 0)
    (m A : ℕ) (hA : 0 < A)
    (ht : ∀ x y, 0 < x → x ≤ y → y < A → f (x - 1) + f (y + 1) < f x + f y)
    (p : Nat.Partition m) (hc : ∀ a ∈ p.parts, a ≤ A)
    (hmin : ∀ q : Nat.Partition m, (∀ a ∈ q.parts, a ≤ A) →
      cappedPartitionCost f p.parts ≤ cappedPartitionCost f q.parts) :
    p.parts = cappedCanonicalParts m A := by
  apply canonical_of_no_two_partial m A hA p hc
  have hpair : ∀ x y r, p.parts = x ::ₘ y ::ₘ r → x ≤ y → x < A → y < A → False := by
    intro x y r hp hxy hxA hyA
    have hx : 0 < x := p.parts_pos (hp ▸ (by simp))
    have hsum : ((x - 1) ::ₘ (y + 1) ::ₘ r).sum = m := by
      have h := p.parts_sum
      rw [hp] at h
      simp only [Multiset.sum_cons] at h ⊢
      omega
    let q := Nat.Partition.ofSums m ((x - 1) ::ₘ (y + 1) ::ₘ r) hsum
    have hqc : ∀ a ∈ q.parts, a ≤ A := by
      intro a ha
      have hmem : a ∈ (x - 1) ::ₘ (y + 1) ::ₘ r := (Multiset.mem_filter.mp ha).1
      simp only [Multiset.mem_cons] at hmem
      rcases hmem with h | h | h
      · omega
      · omega
      · exact hc a (hp ▸ (by simp [h]))
    have hm := hmin q hqc
    change cappedPartitionCost f p.parts ≤
      cappedPartitionCost f (((x - 1) ::ₘ (y + 1) ::ₘ r).filter (· ≠ 0)) at hm
    rw [cost_filter_zero f h0, hp] at hm
    simp only [cappedPartitionCost, Multiset.map_cons, Multiset.sum_cons] at hm
    have hlt := ht x y hx hxy hyA
    linarith
  intro x y r hp hxA hyA
  by_cases hxy : x ≤ y
  · exact hpair x y r hp hxy hxA hyA
  · exact hpair y x r (by rw [hp, Multiset.cons_swap]) (by omega) hyA hxA

/-- A strictly improving two-part transfer gives a sharp global capped-partition
minimum and the exact unique minimizing multiset. No terminating algorithm is assumed. -/
theorem strictTransfer_cappedPartition_minimum (f : ℕ → ℚ) (h0 : f 0 = 0)
    (m A : ℕ) (hA : 0 < A)
    (ht : ∀ x y, 0 < x → x ≤ y → y < A → f (x - 1) + f (y + 1) < f x + f y)
    (p : Nat.Partition m) (hc : ∀ a ∈ p.parts, a ≤ A) :
    cappedPartitionCost f (cappedCanonicalParts m A) ≤ cappedPartitionCost f p.parts ∧
      (cappedPartitionCost f (cappedCanonicalParts m A) = cappedPartitionCost f p.parts ↔
        p.parts = cappedCanonicalParts m A) := by
  let s : Finset (Nat.Partition m) := Finset.univ.filter (fun q => ∀ a ∈ q.parts, a ≤ A)
  have hs : s.Nonempty := by
    refine ⟨cappedCanonicalPartition m A hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact fun a ha => (cappedCanonicalParts_pos_le m A hA a ha).2
  obtain ⟨q, hqs, hmin⟩ := s.exists_min_image (fun q => cappedPartitionCost f q.parts) hs
  have hqc : ∀ a ∈ q.parts, a ≤ A := (Finset.mem_filter.mp hqs).2
  have hmin' : ∀ r : Nat.Partition m, (∀ a ∈ r.parts, a ≤ A) →
      cappedPartitionCost f q.parts ≤ cappedPartitionCost f r.parts := by
    intro r hr
    exact hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  have hq := minimizing_partition_canonical f h0 m A hA ht q hqc hmin'
  have hle := hmin' p hc
  rw [hq] at hle
  refine ⟨hle, ?_⟩
  constructor
  · intro he
    apply minimizing_partition_canonical f h0 m A hA ht p hc
    intro r hr
    rw [← he, ← hq]
    exact hmin' r hr
  · intro he
    rw [he]

end

end DaisyRips
