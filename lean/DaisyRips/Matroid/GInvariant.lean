/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GroundNullityOne
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.TakeDrop

/-!
# Derksen's G-invariant and weak chains

The rank sequence records the successive rank increments along an ordering.
Projecting to prefix ranks counts weak chains of prescribed sizes and ranks.
The multiplicity is the product of the factorials of the successive block sizes.
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- All orderings of a finite ground set. -/
def groundOrderings {α : Type*} (S : Finset α) : Finset (List α) :=
  S.toList.permutations.toFinset

theorem mem_groundOrderings {α : Type*} {S : Finset α} {l : List α} :
    l ∈ groundOrderings S ↔ l.Nodup ∧ l.toFinset = S := by
  rw [groundOrderings, List.mem_toFinset, List.mem_permutations]
  refine ⟨fun h => ⟨h.nodup_iff.mpr S.nodup_toList, ?_⟩, fun h => ?_⟩
  · ext a
    simpa using h.mem_iff (a := a)
  · apply List.perm_of_nodup_nodup_toFinset_eq h.1 S.nodup_toList
    simpa using h.2

private theorem card_groundOrderings {α : Type*} (S : Finset α) :
    (groundOrderings S).card = S.card.factorial := by
  rw [groundOrderings, List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
    List.length_permutations, Finset.length_toList]

/-- The elements in the first k positions of an ordering. -/
def matroidOrderingPrefix {α : Type*} (l : List α) (k : ℕ) : Finset α :=
  (l.take k).toFinset

theorem matroidOrderingPrefix_subset {α : Type*} (l : List α) {i j : ℕ} (h : i ≤ j) :
    matroidOrderingPrefix l i ⊆ matroidOrderingPrefix l j := by
  intro a ha
  exact List.mem_toFinset.mpr ((List.take_sublist_take_left (l := l) h).subset (List.mem_toFinset.mp ha))

private theorem card_matroidOrderingPrefix {α : Type*} (l : List α) (k : ℕ) (hl : l.Nodup) :
    (matroidOrderingPrefix l k).card = min k l.length := by
  rw [matroidOrderingPrefix, List.toFinset_card_of_nodup hl.take, List.length_take]

private theorem matroidOrderingPrefix_full {α : Type*} (l : List α) {k : ℕ} (hk : l.length ≤ k) :
    matroidOrderingPrefix l k = l.toFinset := by
  rw [matroidOrderingPrefix, List.take_of_length_le hk]

private theorem toFinset_drop {α : Type*} (l : List α) (k : ℕ) (hl : l.Nodup) :
    (l.drop k).toFinset = l.toFinset \ matroidOrderingPrefix l k := by
  have hd : (l.take k).Disjoint (l.drop k) :=
    List.disjoint_of_nodup_append (by rwa [List.take_append_drop])
  have he : matroidOrderingPrefix l k ∪ (l.drop k).toFinset = l.toFinset := by
    rw [matroidOrderingPrefix, ← List.toFinset_append, List.take_append_drop]
  ext a
  rw [← he, Finset.mem_sdiff, Finset.mem_union, matroidOrderingPrefix]
  simp only [List.mem_toFinset]
  exact ⟨fun ha => ⟨Or.inr ha, fun ht => hd ht ha⟩, fun ⟨ha, hn⟩ => ha.resolve_left hn⟩

/-- Permutations of a prescribed prefix can be varied independently of the
order of its complement. The predicate tests only the order of the prefix. -/
private theorem groundOrdering_prefixFiber_card {α : Type*} {B S : Finset α}
    (hBS : B ⊆ S) (P : List α → Prop) [DecidablePred P] :
    ((groundOrderings S).filter
      (fun l => matroidOrderingPrefix l B.card = B ∧ P (l.take B.card))).card =
    ((groundOrderings B).filter P).card * (S.card - B.card).factorial := by
  let T := (groundOrderings B).filter P ×ˢ groundOrderings (S \ B)
  have hc : T.card = ((groundOrderings B).filter P).card * (S.card - B.card).factorial := by
    dsimp only [T]
    rw [Finset.card_product, card_groundOrderings, Finset.card_sdiff_of_subset hBS]
  rw [← hc]
  symm
  have length_prefix (l : List α) (hl : l ∈ groundOrderings B) : l.length = B.card := by
    obtain ⟨hnd, hB⟩ := mem_groundOrderings.mp hl
    exact (List.toFinset_card_of_nodup hnd).symm.trans (congrArg Finset.card hB)
  apply Finset.card_bij (fun p _ => p.1 ++ p.2)
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨ha, hP⟩ := Finset.mem_filter.mp ha
    have hl := length_prefix a ha
    obtain ⟨hndA, hA⟩ := mem_groundOrderings.mp ha
    obtain ⟨hndB, hB⟩ := mem_groundOrderings.mp hb
    have ht : (a ++ b).take B.card = a := by rw [← hl, List.take_left]
    refine Finset.mem_filter.mpr ⟨mem_groundOrderings.mpr ⟨?_, ?_⟩, ?_, ht.symm ▸ hP⟩
    · exact hndA.append hndB (by
        intro x hx hy
        exact (Finset.mem_sdiff.mp (hB ▸ List.mem_toFinset.mpr hy)).2
          (hA ▸ List.mem_toFinset.mpr hx))
    · rw [List.toFinset_append, hA, hB, Finset.union_sdiff_of_subset hBS]
    · rw [matroidOrderingPrefix, ht, hA]
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' heq
    have ha := length_prefix a (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
    have ha' := length_prefix a' (Finset.mem_filter.mp (Finset.mem_product.mp hp').1).1
    change a ++ b = a' ++ b' at heq
    have hprefix := congrArg (List.take B.card) heq
    have ht (x y : List α) (hx : x.length = B.card) : (x ++ y).take B.card = x := by
      rw [← hx, List.take_left]
    rw [ht a b ha, ht a' b' ha'] at hprefix
    subst a'
    rw [List.append_cancel_left heq]
  · intro l hl
    obtain ⟨hl, hB, hP⟩ := Finset.mem_filter.mp hl
    obtain ⟨hnd, hS⟩ := mem_groundOrderings.mp hl
    refine ⟨(l.take B.card, l.drop B.card), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨mem_groundOrderings.mpr ⟨hnd.take, hB⟩, hP⟩
    · apply mem_groundOrderings.mpr
      refine ⟨hnd.drop, ?_⟩
      rw [toFinset_drop _ _ hnd, hS, hB]
    · exact List.take_append_drop B.card l

/-- Each ordering in a chain fiber concatenates freely ordered blocks. The
sizes are listed from the largest prescribed prefix to the smallest. -/
def chainOrderingMultiplicity (n : ℕ) : List ℕ → ℕ
  | [] => n.factorial
  | s :: smaller => chainOrderingMultiplicity s smaller * (n - s).factorial

private theorem chainOrderingMultiplicity_pos (n : ℕ) (s : List ℕ) :
    0 < chainOrderingMultiplicity n s := by
  induction s generalizing n with
  | nil => exact Nat.factorial_pos n
  | cons a t ih => exact Nat.mul_pos (ih a) (Nat.factorial_pos (n - a))

private theorem groundOrdering_prefixChain_card {α : Type*} (S : Finset α)
    (A : List (Finset α)) (h : (S :: A).Pairwise (fun X Y => Y ⊆ X)) :
    ((groundOrderings S).filter
      (fun l => ∀ B ∈ A, matroidOrderingPrefix l B.card = B)).card =
      chainOrderingMultiplicity S.card (A.map Finset.card) := by
  induction A generalizing S with
  | nil => simp [chainOrderingMultiplicity, card_groundOrderings]
  | cons B A ih =>
    obtain ⟨hS, hchain⟩ := List.pairwise_cons.mp h
    have hBS := hS B (List.mem_cons_self)
    have hsub := (List.pairwise_cons.mp hchain).1
    have he (l : List α) :
        (∀ C ∈ B :: A, matroidOrderingPrefix l C.card = C) ↔
          (matroidOrderingPrefix l B.card = B ∧
            ∀ C ∈ A, matroidOrderingPrefix (l.take B.card) C.card = C) := by
      have ht (C : Finset α) (hC : C ∈ A) :
          matroidOrderingPrefix (l.take B.card) C.card = matroidOrderingPrefix l C.card := by
        simp only [matroidOrderingPrefix, List.take_take,
          min_eq_left (Finset.card_le_card (hsub C hC))]
      rw [List.forall_mem_cons]
      refine and_congr_right (fun _ => ⟨?_, ?_⟩)
      · exact fun h C hC => (ht C hC).trans (h C hC)
      · exact fun h C hC => (ht C hC).symm.trans (h C hC)
    let P (l : List α) := ∀ C ∈ A, matroidOrderingPrefix l C.card = C
    calc
      _ = ((groundOrderings B).filter P).card * (S.card - B.card).factorial := by
        rw [← groundOrdering_prefixFiber_card hBS P]
        apply congrArg Finset.card
        ext l
        simp only [Finset.mem_filter, he, P]
      _ = _ := congrArg (· * (S.card - B.card).factorial) (ih B hchain)

private theorem groundOrdering_prefixPair_card {α : Type*} {A B S : Finset α}
    (hAB : A ⊆ B) (hBS : B ⊆ S) :
    ((groundOrderings S).filter
      (fun l => matroidOrderingPrefix l A.card = A ∧ matroidOrderingPrefix l B.card = B)).card =
    A.card.factorial * (B.card - A.card).factorial * (S.card - B.card).factorial := by
  have hc : [S, B, A].Pairwise (fun X Y => Y ⊆ X) := by
    simp [hAB, hBS, hAB.trans hBS]
  simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and,
    List.map_cons, List.map_nil, chainOrderingMultiplicity, and_comm] using
    groundOrdering_prefixChain_card S [B, A] hc

private theorem eRk_coe_finset_ne_top {α : Type*} (M : Matroid α) (S : Finset α) :
    M.eRk (S : Set α) ≠ ⊤ := by
  have hb := M.eRk_le_encard (S : Set α)
  rw [Set.encard_coe_eq_coe_finsetCard] at hb
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hb

private theorem prefixRank_mono {α : Type*} (M : Matroid α) (l : List α) :
    Monotone (fun k => matroidFinsetRank M (matroidOrderingPrefix l k)) := by
  intro i j hij
  exact ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr (matroidOrderingPrefix_subset l hij)))
    (eRk_coe_finset_ne_top M _)

/-- Every weak chain of ground subsets occurs among the prefixes of an ordering. -/
theorem exists_groundOrdering_prefixChain {α : Type*} (S : Finset α)
    (A : List (Finset α)) (h : (S :: A).Pairwise (fun X Y => Y ⊆ X)) :
    ∃ l ∈ groundOrderings S, ∀ B ∈ A, matroidOrderingPrefix l B.card = B := by
  have hp := groundOrdering_prefixChain_card S A h
  have hpos := chainOrderingMultiplicity_pos S.card (A.map Finset.card)
  rw [← hp, Finset.card_pos] at hpos
  obtain ⟨l, hl⟩ := hpos
  exact ⟨l, (Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2⟩

/-- Derksen's rank sequence records the successive increases of rank along an ordering. -/
def matroidRankSequence {α : Type*} (M : Matroid α) (l : List α) : List ℕ :=
  (List.range l.length).map fun k =>
    matroidFinsetRank M (matroidOrderingPrefix l (k + 1)) - matroidFinsetRank M (matroidOrderingPrefix l k)

theorem matroidRankSequence_length {α : Type*} (M : Matroid α) (l : List α) :
    (matroidRankSequence M l).length = l.length := by
  simp [matroidRankSequence]

theorem matroidRankSequence_entry_le_one {α : Type*} (M : Matroid α) (l : List α)
    {i : ℕ} (hi : i < (matroidRankSequence M l).length) :
    (matroidRankSequence M l)[i]'hi ≤ 1 := by
  have hil : i < l.length := matroidRankSequence_length M l ▸ hi
  have hprefix : matroidOrderingPrefix l (i + 1) = insert l[i] (matroidOrderingPrefix l i) := by
    rw [matroidOrderingPrefix, List.take_add_one, List.getElem?_eq_getElem hil, Option.toList_some,
      List.toFinset_append]
    simp [matroidOrderingPrefix]
  simp only [matroidRankSequence, List.getElem_map, List.getElem_range]
  rw [hprefix]
  let S := matroidOrderingPrefix l i
  have h := ENat.toNat_le_toNat (M.eRk_insert_le_add_one l[i] (S : Set α))
    (by simp [eRk_coe_finset_ne_top M S])
  rw [ENat.toNat_add (eRk_coe_finset_ne_top M S) (by simp)] at h
  have h' : matroidFinsetRank M (insert l[i] S) ≤ matroidFinsetRank M S + 1 := by
    simpa [matroidFinsetRank, Finset.coe_insert] using h
  change matroidFinsetRank M (insert l[i] S) - matroidFinsetRank M S ≤ 1
  omega

theorem matroidRankSequence_take_sum {α : Type*} (M : Matroid α) (l : List α) (k : ℕ) :
    ((matroidRankSequence M l).take k).sum = matroidFinsetRank M (matroidOrderingPrefix l k) := by
  rw [matroidRankSequence, ← List.map_take, List.take_range]
  have hsum (i : ℕ) :
      ((List.range i).map (fun j => matroidFinsetRank M (matroidOrderingPrefix l (j + 1)) -
        matroidFinsetRank M (matroidOrderingPrefix l j))).sum = matroidFinsetRank M (matroidOrderingPrefix l i) := by
    induction i with
    | zero => simp [matroidOrderingPrefix, matroidFinsetRank]
    | succ i ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact Nat.add_sub_of_le (prefixRank_mono M l (Nat.le_succ i))
  rw [hsum]
  congr 1
  unfold matroidOrderingPrefix
  rw [← List.take_take, List.take_length]

private theorem matroidRankSequence_sum_of_groundOrdering {α : Type*} [Fintype α]
    (M : Matroid α) {l : List α} (hl : l ∈ groundOrderings M.E.toFinset) :
    (matroidRankSequence M l).sum = M.eRank.toNat := by
  have he := matroidRankSequence_take_sum M l l.length
  rw [← matroidRankSequence_length M l, List.take_length, matroidRankSequence_length M l,
    matroidOrderingPrefix_full l le_rfl, (mem_groundOrderings.mp hl).2, matroidFinsetRank,
    Set.coe_toFinset, M.eRk_ground] at he
  exact he

/-- Derksen's G-invariant as the finitely supported multiplicities of rank sequences. -/
def matroidGInvariant {α : Type*} [Fintype α] (M : Matroid α) : List ℕ →₀ ℕ :=
  ∑ l ∈ groundOrderings M.E.toFinset, Finsupp.single (matroidRankSequence M l) 1

/-- A coefficient counts the orderings with the prescribed rank sequence. -/
theorem matroidGInvariant_apply {α : Type*} [Fintype α] (M : Matroid α) (s : List ℕ) :
    matroidGInvariant M s =
      ((groundOrderings M.E.toFinset).filter (fun l => matroidRankSequence M l = s)).card := by
  simp only [matroidGInvariant, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.card_eq_sum_ones, Finset.sum_filter]

/-- A coefficient of the G-invariant counts orderings of the entire ground
that realize the specified rank sequence. -/
theorem matroidGInvariant_apply_eq_card {α : Type*} [Fintype α] (M : Matroid α) (s : List ℕ) :
    matroidGInvariant M s = Nat.card {l : List α //
      l.Nodup ∧ (↑l.toFinset : Set α) = M.E ∧ matroidRankSequence M l = s} := by
  rw [matroidGInvariant_apply]
  let e : ↥((groundOrderings M.E.toFinset).filter (fun l => matroidRankSequence M l = s)) ≃
      {l : List α // l.Nodup ∧ (↑l.toFinset : Set α) = M.E ∧ matroidRankSequence M l = s} :=
    { toFun := fun l => by
        obtain ⟨hl, hs⟩ := Finset.mem_filter.mp l.prop
        obtain ⟨hn, he⟩ := mem_groundOrderings.mp hl
        exact ⟨l.val, hn, by rw [he, Set.coe_toFinset], hs⟩
      invFun := fun l => ⟨l.val, Finset.mem_filter.mpr ⟨mem_groundOrderings.mpr
        ⟨l.prop.1, Finset.coe_injective (by rw [l.prop.2.1, Set.coe_toFinset])⟩, l.prop.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

theorem matroidGInvariant_size_rank_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (h : matroidGInvariant M = matroidGInvariant N) :
    M.E.toFinset.card = N.E.toFinset.card ∧ M.eRank.toNat = N.eRank.toNat := by
  let l := M.E.toFinset.toList
  have hl : l ∈ groundOrderings M.E.toFinset := mem_groundOrderings.mpr
    ⟨M.E.toFinset.nodup_toList, M.E.toFinset.toList_toFinset⟩
  let s := matroidRankSequence M l
  have hpos : 0 < matroidGInvariant M s := by
    rw [matroidGInvariant_apply]
    exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, rfl⟩⟩
  rw [h, matroidGInvariant_apply] at hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨hp, heq⟩ := Finset.mem_filter.mp hp
  have hlen := congrArg List.length heq
  rw [matroidRankSequence_length, show s.length = l.length from matroidRankSequence_length M l] at hlen
  have hpcard := List.toFinset_card_of_nodup (mem_groundOrderings.mp hp).1
  rw [(mem_groundOrderings.mp hp).2, hlen, show l.length = M.E.toFinset.card from
    Finset.length_toList _] at hpcard
  exact ⟨hpcard.symm, (matroidRankSequence_sum_of_groundOrdering M hl).symm.trans
    ((congrArg List.sum heq).symm.trans (matroidRankSequence_sum_of_groundOrdering N hp))⟩

/-- Pairs (B, A) with A contained in B, of prescribed sizes and ranks. -/
def matroidChainRankPairs {α : Type*} [Fintype α] (M : Matroid α) (i j p q : ℕ) :
    Finset (Finset α × Finset α) :=
  (M.E.toFinset.powersetCard j ×ˢ M.E.toFinset.powersetCard i).filter fun BA =>
    BA.2 ⊆ BA.1 ∧ matroidFinsetRank M BA.2 = p ∧ matroidFinsetRank M BA.1 = q

/-- Summing G-coefficients by the two cumulative ranks counts weak chains of
the indicated sizes and ranks, each with its factorial ordering multiplicity. -/
theorem matroidGInvariant_rankPair_card {α : Type*} [Fintype α] (M : Matroid α)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M.E.toFinset.card) (p q : ℕ) :
    (Finsupp.mapDomain (fun s : List ℕ => ((s.take i).sum, (s.take j).sum))
      (matroidGInvariant M)) (p, q) =
      (matroidChainRankPairs M i j p q).card *
        (i.factorial * (j - i).factorial * (M.E.toFinset.card - j).factorial) := by
  rw [matroidGInvariant, Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Prod.mk.injEq, matroidRankSequence_take_sum]
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  let f (l : List α) := (matroidOrderingPrefix l j, matroidOrderingPrefix l i)
  have he : ∀ l ∈ groundOrderings M.E.toFinset,
      f l ∈ matroidChainRankPairs M i j p q ↔
      matroidFinsetRank M (matroidOrderingPrefix l i) = p ∧ matroidFinsetRank M (matroidOrderingPrefix l j) = q := by
    intro l hl
    obtain ⟨hnd, hground⟩ := mem_groundOrderings.mp hl
    have hfull : M.E.toFinset.card = l.length := hground ▸ List.toFinset_card_of_nodup hnd
    have hsub : matroidOrderingPrefix l j ⊆ M.E.toFinset := by
      rw [← hground, ← matroidOrderingPrefix_full l (k := l.length) le_rfl]
      exact matroidOrderingPrefix_subset l (hfull ▸ hj)
    have hji := matroidOrderingPrefix_subset l hij
    have hcardj : (matroidOrderingPrefix l j).card = j := by
      rw [card_matroidOrderingPrefix l j hnd, min_eq_left (hfull ▸ hj)]
    have hcardi : (matroidOrderingPrefix l i).card = i := by
      rw [card_matroidOrderingPrefix l i hnd, min_eq_left (hij.trans (hfull ▸ hj))]
    simp [matroidChainRankPairs, f, Finset.mem_powersetCard, hsub, hji.trans hsub,
      hji, hcardj, hcardi]
  rw [← Finset.filter_congr he, ← Finset.sum_card_fiberwise_eq_card_filter _ _ f]
  apply Finset.sum_const_nat
  intro BA hBA
  simp only [matroidChainRankPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hBA
  obtain ⟨⟨⟨hB, hcB⟩, ⟨_, hcA⟩⟩, hAB, _, _⟩ := hBA
  rcases BA with ⟨B, A⟩
  simpa only [f, Prod.mk.injEq, and_comm, hcA, hcB] using groundOrdering_prefixPair_card hAB hB

private theorem matroidChainRankPairs_card_eq_zero {γ : Type*} [Fintype γ]
    (P : Matroid γ) {i j p q : ℕ}
    (hp : ¬ (i ≤ j ∧ j ≤ P.E.toFinset.card)) :
    (matroidChainRankPairs P i j p q).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro BA hBA
  simp only [matroidChainRankPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powersetCard] at hBA
  obtain ⟨⟨⟨hB, hcB⟩, ⟨_, hcA⟩⟩, hAB, _, _⟩ := hBA
  exact hp ⟨by simpa only [hcA, hcB] using Finset.card_le_card hAB,
    by simpa only [hcB] using Finset.card_le_card hB⟩

private theorem matroidChainRankPairs_card_eq_of_GInvariant_eq
    {α β : Type*} [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (h : matroidGInvariant M = matroidGInvariant N) (i j p q : ℕ) :
    (matroidChainRankPairs M i j p q).card = (matroidChainRankPairs N i j p q).card := by
  have hn := (matroidGInvariant_size_rank_eq M N h).1
  by_cases hb : i ≤ j ∧ j ≤ M.E.toFinset.card
  · have hN := matroidGInvariant_rankPair_card N hb.1 (hn ▸ hb.2) p q
    have hM := matroidGInvariant_rankPair_card M hb.1 hb.2 p q
    rw [← h, ← hn, hM] at hN
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hN
  · rw [matroidChainRankPairs_card_eq_zero M hb, matroidChainRankPairs_card_eq_zero N (hn ▸ hb)]

private theorem chainExponents_eq_iff {α : Type*} [Fintype α] (M : Matroid α)
    (A B : Finset α) (d : (Bool × Bool) →₀ ℕ) :
    matroidChainExponents M A B = d ↔
      d (false, false) ≤ M.eRank.toNat ∧ d (true, false) ≤ M.eRank.toNat ∧
        A.card = M.eRank.toNat - d (false, false) + d (false, true) ∧
        B.card = M.eRank.toNat - d (true, false) + d (true, true) ∧
        matroidFinsetRank M A = M.eRank.toNat - d (false, false) ∧
        matroidFinsetRank M B = M.eRank.toNat - d (true, false) := by
  have hra := matroidFinsetRank_le_rank M A
  have hrb := matroidFinsetRank_le_rank M B
  have hca := matroidFinsetRank_le_card M A
  have hcb := matroidFinsetRank_le_card M B
  constructor
  · rintro rfl
    simp [matroidChainExponents]
    omega
  · rintro ⟨ha, hb, hA, hB, hpa, hpb⟩
    ext x
    rcases x with ⟨a, b⟩
    cases a <;> cases b <;> simp [matroidChainExponents] <;> omega

private theorem matroidSecondChainWhitney_coeff_eq_card {α : Type*} [Fintype α]
    (M : Matroid α) (d : (Bool × Bool) →₀ ℕ) :
    (matroidSecondChainWhitney M).coeff d =
      if d (false, false) ≤ M.eRank.toNat ∧ d (true, false) ≤ M.eRank.toNat then
        ((matroidChainRankPairs M
          (M.eRank.toNat - d (false, false) + d (false, true))
          (M.eRank.toNat - d (true, false) + d (true, true))
          (M.eRank.toNat - d (false, false)) (M.eRank.toNat - d (true, false))).card : ℤ)
      else 0 := by
  simp only [matroidSecondChainWhitney, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one, matroidChainRankPairs, Finset.sum_filter, Finset.sum_product]
    let i := M.eRank.toNat - d (false, false) + d (false, true)
    let j := M.eRank.toNat - d (true, false) + d (true, true)
    let p := M.eRank.toNat - d (false, false)
    let q := M.eRank.toNat - d (true, false)
    have hexp (A B : Finset α) :
        matroidChainExponents M A B = d ↔ A.card = i ∧ B.card = j ∧
          matroidFinsetRank M A = p ∧ matroidFinsetRank M B = q := by
      rw [chainExponents_eq_iff]
      simp only [h.1, h.2, true_and, i, j, p, q]
    change (∑ B ∈ M.E.toFinset.powerset, ∑ A ∈ B.powerset,
      if matroidChainExponents M A B = d then (1 : ℤ) else 0) =
      ∑ B ∈ M.E.toFinset.powersetCard j, ∑ A ∈ M.E.toFinset.powersetCard i,
        if A ⊆ B ∧ matroidFinsetRank M A = p ∧ matroidFinsetRank M B = q then 1 else 0
    calc
      _ = ∑ B ∈ M.E.toFinset.powersetCard j, ∑ A ∈ B.powerset,
          if matroidChainExponents M A B = d then (1 : ℤ) else 0 := by
        symm
        apply Finset.sum_subset (fun B hB => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hB).1)
        intro B hB hnot
        apply Finset.sum_eq_zero
        intro A _
        apply ite_eq_right
        intro he
        exact hnot (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hB, ((hexp A B).mp he).2.1⟩)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro B hB
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hB
        let v (A : Finset α) : ℤ := if matroidFinsetRank M A = p ∧ matroidFinsetRank M B = q then 1 else 0
        have hfilter : (M.E.toFinset.powersetCard i).filter (· ⊆ B) = B.powersetCard i := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun hA => ⟨hA.2, hA.1.2⟩, fun hA => ⟨⟨hA.1.trans hsub, hA.2⟩, hA.1⟩⟩
        calc
          _ = ∑ A ∈ B.powersetCard i, v A := by
            symm
            calc
              _ = ∑ A ∈ B.powersetCard i, if matroidChainExponents M A B = d then (1 : ℤ) else 0 := by
                apply Finset.sum_congr rfl
                intro A hA
                simp only [hexp, (Finset.mem_powersetCard.mp hA).2, hcard, true_and, v]
              _ = _ := by
                apply Finset.sum_subset (fun A hA => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1)
                intro A hA hnot
                apply ite_eq_right
                intro he
                exact hnot (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hA, ((hexp A B).mp he).1⟩)
          _ = _ := by
            rw [← hfilter, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro A _
            by_cases hA : A ⊆ B <;> simp [hA, v]
  · refine Finset.sum_eq_zero fun B _ => Finset.sum_eq_zero fun A _ => ?_
    exact ite_eq_right fun he => h ⟨((chainExponents_eq_iff M A B d).mp he).1,
      ((chainExponents_eq_iff M A B d).mp he).2.1⟩

/-- Derksen's G-invariant determines the entire second chain Whitney polynomial. -/
theorem matroidSecondChainWhitney_eq_of_GInvariant_eq
    {α β : Type*} [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (h : matroidGInvariant M = matroidGInvariant N) :
    matroidSecondChainWhitney M = matroidSecondChainWhitney N := by
  ext d
  rw [matroidSecondChainWhitney_coeff_eq_card, matroidSecondChainWhitney_coeff_eq_card,
    (matroidGInvariant_size_rank_eq M N h).2,
    matroidChainRankPairs_card_eq_of_GInvariant_eq M N h]

theorem matroidSphereCount_eq_of_GInvariant_eq
    {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (M : Matroid α) (N : Matroid β) (h : matroidGInvariant M = matroidGInvariant N) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      explicitGlobalSphereCount (matroidIndependenceFamily N) := by
  apply matroidSphereCount_eq_of_secondChainTutte_eq
  rw [matroidSecondChainTutte, matroidSecondChainTutte, matroidSecondChainWhitney_eq_of_GInvariant_eq M N h]

theorem matroidCircuitPolynomial_eq_of_GInvariant_eq
    {α β : Type*} [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (h : matroidGInvariant M = matroidGInvariant N) :
    matroidCircuitPolynomial M = matroidCircuitPolynomial N := by
  have hc := congrArg (matroidCircuitPolynomialFromSecondChainWhitney M.eRank.toNat)
    (matroidSecondChainWhitney_eq_of_GInvariant_eq M N h)
  rw [matroidCircuitPolynomialFromSecondChainWhitney_apply M, (matroidGInvariant_size_rank_eq M N h).2,
    matroidCircuitPolynomialFromSecondChainWhitney_apply N] at hc
  exact Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective hc

/-- For nested ground subsets, one basis of the final subset simultaneously
restricts to a basis at every earlier position. -/
theorem matroid_exists_isBasis_inter_prefix_chain {α : Type*} (M : Matroid α)
    (X : ℕ → Set α) (hX : Monotone X) (k : ℕ) (hk : X k ⊆ M.E) :
    ∃ B, M.IsBasis B (X k) ∧ ∀ j ≤ k, M.IsBasis (B ∩ X j) (X j) := by
  induction k with
  | zero =>
    obtain ⟨B, hB⟩ := M.exists_isBasis (X 0) hk
    refine ⟨B, hB, fun j hj => ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simpa only [Set.inter_eq_left.mpr hB.subset] using hB
  | succ k ih =>
    have hstep := hX (Nat.le_succ k)
    obtain ⟨A, hA, hp⟩ := ih (hstep.trans hk)
    obtain ⟨B, hB, hBA⟩ := hA.exists_isBasis_inter_eq_of_superset hstep hk
    refine ⟨B, hB, fun j hj => ?_⟩
    rcases Nat.le_succ_iff.mp hj with hj' | hj'
    · have hinter : B ∩ X j = (B ∩ X k) ∩ X j := by
        rw [Set.inter_assoc, Set.inter_eq_right.mpr (hX hj')]
      rw [hinter, hBA]
      exact hp j hj'
    · subst j
      simpa only [Set.inter_eq_left.mpr hB.subset] using hB

/-- A greedy basis attains the rank of every prefix of an ordering of the ground set. -/
theorem matroid_exists_isBase_inter_orderingPrefix {α : Type*} [Fintype α] (M : Matroid α)
    (l : List α) (hl : l.toFinset = M.E.toFinset) :
    ∃ B : Finset α, M.IsBase (B : Set α) ∧ ∀ k : ℕ,
      (B ∩ matroidOrderingPrefix l k).card = matroidFinsetRank M (matroidOrderingPrefix l k) := by
  let X (k : ℕ) := (matroidOrderingPrefix l k : Set α)
  have he : X l.length = M.E := by
    simp [X, matroidOrderingPrefix_full l le_rfl, hl]
  have hmono : Monotone X := fun _ _ h => Finset.coe_subset.mpr (matroidOrderingPrefix_subset l h)
  obtain ⟨B, hB, hp⟩ := matroid_exists_isBasis_inter_prefix_chain M X hmono l.length he.subset
  refine ⟨B.toFinset, ?_, ?_⟩
  · simpa only [he, Set.coe_toFinset, Matroid.isBasis_ground_iff] using hB
  · intro k
    have hcap : matroidOrderingPrefix l (min k l.length) = matroidOrderingPrefix l k := by
      unfold matroidOrderingPrefix
      rw [← List.take_take, List.take_length]
    have hr := congrArg ENat.toNat (hp (min k l.length) (min_le_right _ _)).eRk_eq_encard
    change matroidFinsetRank M (matroidOrderingPrefix l (min k l.length)) =
      (B ∩ X (min k l.length)).encard.toNat at hr
    dsimp only [X] at hr
    rw [hcap] at hr
    rw [hr]
    have hset : ((B.toFinset ∩ matroidOrderingPrefix l k : Finset α) : Set α) =
        B ∩ (matroidOrderingPrefix l k : Set α) := by
      rw [Finset.coe_inter, Set.coe_toFinset]
    rw [← hset, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]

private theorem listToFinset_map_embedding {α β : Type*} (f : α ↪ β) (l : List α) :
    (l.map f).toFinset = l.toFinset.map f := by
  ext b
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map]

private theorem groundOrderings_map_embedding {α β : Type*} (f : α ↪ β) (S : Finset α) :
    groundOrderings (S.map f) = (groundOrderings S).map
      ⟨List.map f, List.map_injective_iff.mpr f.injective⟩ := by
  ext l
  constructor
  · intro hl
    obtain ⟨hdup, hS⟩ := mem_groundOrderings.mp hl
    have hRange (b : β) (hb : b ∈ l) : b ∈ Set.range f := by
      have hb' : b ∈ S.map f := hS ▸ List.mem_toFinset.mpr hb
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hb'
      exact ⟨a, rfl⟩
    let L := l.attachWith (· ∈ Set.range f) hRange
    let m := L.map fun b => b.prop.choose
    have hm : m.map f = l := by
      rw [List.map_map]
      calc
        _ = L.map Subtype.val := List.map_congr_left fun b _ => b.prop.choose_spec
        _ = l := List.attachWith_map_subtype_val _
    have hmS : m.toFinset = S := by
      apply Finset.map_injective f
      rwa [← listToFinset_map_embedding, hm]
    exact Finset.mem_map.mpr ⟨m, mem_groundOrderings.mpr
      ⟨List.Nodup.of_map f (hm.symm ▸ hdup), hmS⟩, hm⟩
  · rintro hl
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨hdup, hS⟩ := mem_groundOrderings.mp hm
    exact mem_groundOrderings.mpr ⟨hdup.map f.injective,
      (listToFinset_map_embedding f m).trans (congrArg (Finset.map f) hS)⟩

/-- Relabeling an ordering and its matroid together preserves the rank sequence. -/
theorem matroidRankSequence_mapEmbedding {α β : Type*} [Fintype α]
    (M : Matroid α) (f : α ↪ β) (l : List α) (hl : l.toFinset = M.E.toFinset) :
    matroidRankSequence (M.mapEmbedding f) (l.map f) = matroidRankSequence M l := by
  have hPrefix (k : ℕ) :
      matroidFinsetRank (M.mapEmbedding f) (matroidOrderingPrefix (l.map f) k) =
        matroidFinsetRank M (matroidOrderingPrefix l k) := by
    have hs : (matroidOrderingPrefix l k : Set α) ⊆ M.E := by
      rw [← Set.coe_toFinset M.E, Finset.coe_subset, ← hl]
      exact fun _ ha => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp ha))
    unfold matroidOrderingPrefix matroidFinsetRank Matroid.mapEmbedding
    rw [← List.map_take, listToFinset_map_embedding, Finset.coe_map]
    exact congrArg ENat.toNat (M.eRk_map f.injective.injOn hs)
  simp only [matroidRankSequence, List.length_map, hPrefix]

private theorem matroidGInvariant_mapEmbedding {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (f : α ↪ β) : matroidGInvariant (M.mapEmbedding f) = matroidGInvariant M := by
  have hGround : (M.mapEmbedding f).E.toFinset = M.E.toFinset.map f := by
    apply Finset.coe_injective
    rw [Set.coe_toFinset, Finset.coe_map, Set.coe_toFinset]
    rfl
  unfold matroidGInvariant
  rw [hGround, groundOrderings_map_embedding, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro l hl
  change Finsupp.single (matroidRankSequence (M.mapEmbedding f) (l.map f)) 1 =
    Finsupp.single (matroidRankSequence M l) 1
  rw [matroidRankSequence_mapEmbedding M f l (mem_groundOrderings.mp hl).2]

theorem MatroidGroundIso.GInvariant_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (i : MatroidGroundIso M N) :
    matroidGInvariant M = matroidGInvariant N := by
  have hM := matroidGInvariant_mapEmbedding (M.restrictSubtype M.E)
    (⟨Subtype.val, Subtype.val_injective⟩ : M.E ↪ α)
  have hN := matroidGInvariant_mapEmbedding (N.restrictSubtype N.E)
    (⟨Subtype.val, Subtype.val_injective⟩ : N.E ↪ β)
  simp only [Matroid.mapEmbedding, Function.Embedding.coeFn_mk,
    Matroid.map_val_restrictSubtype_ground_eq] at hM hN
  have h := matroidGInvariant_mapEmbedding (M.restrictSubtype M.E) i.toEquiv.toEmbedding
  change matroidGInvariant ((M.restrictSubtype M.E).mapEquiv i.toEquiv) = _ at h
  rw [i.map_eq] at h
  exact hM.trans (h.symm.trans hN.symm)

/-- Derksen's invariant counts orderings of the actual finite ground. -/
def finiteMatroidGInvariant {α : Type*} (M : Matroid α) [M.Finite] : List ℕ →₀ ℕ :=
  letI : Fintype M.E := M.ground_finite.fintype
  matroidGInvariant (M.restrictSubtype M.E)

theorem finiteMatroidGInvariant_eq_ambient {α : Type*} [Fintype α]
    (M : Matroid α) : finiteMatroidGInvariant M = matroidGInvariant M := by
  let : Fintype M.E := M.ground_finite.fintype
  exact (matroidGroundRestrictionIso M).GInvariant_eq.symm

theorem MatroidGroundIso.finiteMatroidGInvariant_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (i : MatroidGroundIso M N) :
    finiteMatroidGInvariant M = finiteMatroidGInvariant N := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact ((matroidGroundRestrictionIso M).symm.trans
    (i.trans (matroidGroundRestrictionIso N))).GInvariant_eq

theorem finiteMatroidSecondChainWhitney_eq_of_GInvariant_eq {α β : Type*}
    (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite]
    (h : finiteMatroidGInvariant M = finiteMatroidGInvariant N) :
    finiteMatroidSecondChainWhitney M = finiteMatroidSecondChainWhitney N := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact matroidSecondChainWhitney_eq_of_GInvariant_eq _ _ h

theorem finiteMatroidCircuitPolynomial_eq_of_GInvariant_eq {α β : Type*}
    (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite]
    (h : finiteMatroidGInvariant M = finiteMatroidGInvariant N) :
    finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact matroidCircuitPolynomial_eq_of_GInvariant_eq _ _ h

theorem finiteMatroidNullityOneProfile_eq_of_GInvariant_eq {α β : Type*}
    (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite]
    (h : finiteMatroidGInvariant M = finiteMatroidGInvariant N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  have hr := (matroidGInvariant_size_rank_eq (M.restrictSubtype M.E) (N.restrictSubtype N.E) h).2
  rw [matroidGroundRestriction_eRank, matroidGroundRestriction_eRank] at hr
  apply MvPolynomial.map_injective (f := Nat.castRingHom ℤ) Int.ofNat_injective
  rw [finiteMatroidNullityOneProfile_eq_chainSpecialization,
    finiteMatroidNullityOneProfile_eq_chainSpecialization, hr,
    finiteMatroidSecondChainWhitney_eq_of_GInvariant_eq M N h]

theorem finiteMatroidSphereCount_eq_of_GInvariant_eq {α β : Type}
    (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite]
    (h : finiteMatroidGInvariant M = finiteMatroidGInvariant N) :
    finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  apply finiteMatroidSphereCount_eq_of_secondChainTutte_eq
  exact congrArg (MvPolynomial.eval₂Hom MvPolynomial.C (fun x => MvPolynomial.X x - 1))
    (finiteMatroidSecondChainWhitney_eq_of_GInvariant_eq M N h)

theorem finiteMatroidScaleTwoRipsIntegralH3_finrank_eq_of_GInvariant_eq
    {α β : Type} [DecidableEq α] [DecidableEq β] (M : Matroid α) (N : Matroid β)
    [M.Finite] [N.Finite] (h : finiteMatroidGInvariant M = finiteMatroidGInvariant N) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) =
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily N)))) := by
  rw [finiteMatroidScaleTwoRipsIntegralH3_finrank, finiteMatroidScaleTwoRipsIntegralH3_finrank]
  exact finiteMatroidSphereCount_eq_of_GInvariant_eq M N h

/-- Weak chains of any length, including repeated subsets and the empty chain. -/
def matroidWeakChains {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    Finset (Fin k → Finset α) :=
  Finset.univ.filter fun A => Monotone A ∧ ∀ i, A i ⊆ M.E.toFinset

/-- The cardinalities and ranks in a weak chain, in increasing order. -/
def matroidChainRankProfile {α : Type*} {k : ℕ}
    (M : Matroid α) (A : Fin k → Finset α) : (Fin k → ℕ) × (Fin k → ℕ) :=
  (fun i => (A i).card, fun i => matroidFinsetRank M (A i))

/-- The fiber of a prescribed cardinality and rank profile. -/
def matroidChainRankFinsets {α : Type*} [Fintype α] (M : Matroid α) {k : ℕ}
    (sizes ranks : Fin k → ℕ) : Finset (Fin k → Finset α) :=
  (matroidWeakChains M k).filter (fun A => matroidChainRankProfile M A = (sizes, ranks))

/-- Projecting the G-invariant to ranks at prescribed prefix sizes counts
all weak chains with that profile, with their common ordering multiplicity. -/
theorem matroidGInvariant_rankChain_card {α : Type*} [Fintype α] (M : Matroid α)
    {k : ℕ} (sizes ranks : Fin k → ℕ) (hs : Monotone sizes)
    (hE : ∀ i, sizes i ≤ M.E.toFinset.card) :
    (Finsupp.mapDomain (fun s : List ℕ => fun i => (s.take (sizes i)).sum)
      (matroidGInvariant M)) ranks =
    (matroidChainRankFinsets M sizes ranks).card *
      chainOrderingMultiplicity M.E.toFinset.card (List.ofFn fun i : Fin k => sizes i.rev) := by
  rw [matroidGInvariant, Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single, Finsupp.finsetSum_apply, Finsupp.single_apply,
    matroidRankSequence_take_sum]
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  let f (l : List α) (i : Fin k) := matroidOrderingPrefix l (sizes i)
  have he (l : List α) (hl : l ∈ groundOrderings M.E.toFinset) :
      f l ∈ matroidChainRankFinsets M sizes ranks ↔
        (fun i => matroidFinsetRank M (matroidOrderingPrefix l (sizes i))) = ranks := by
    obtain ⟨hnd, hground⟩ := mem_groundOrderings.mp hl
    have hlen : M.E.toFinset.card = l.length := hground ▸ List.toFinset_card_of_nodup hnd
    have hsub (i : Fin k) : f l i ⊆ M.E.toFinset := by
      rw [← hground, ← matroidOrderingPrefix_full l (k := l.length) le_rfl]
      exact matroidOrderingPrefix_subset l (hlen ▸ hE i)
    have hsize (i : Fin k) : (f l i).card = sizes i := by
      dsimp only [f]
      rw [card_matroidOrderingPrefix l _ hnd, min_eq_left (hlen ▸ hE i)]
    have hmono : Monotone (f l) := fun i j hij => matroidOrderingPrefix_subset l (hs hij)
    simp only [matroidChainRankFinsets, matroidWeakChains, Finset.mem_filter, Finset.mem_univ, true_and,
      hmono, hsub, implies_true, matroidChainRankProfile, Prod.mk.injEq, funext hsize, f]
  rw [← Finset.filter_congr he, ← Finset.sum_card_fiberwise_eq_card_filter _ _ f]
  apply Finset.sum_const_nat
  intro A hA
  simp only [matroidChainRankFinsets, matroidWeakChains, Finset.mem_filter, Finset.mem_univ, true_and,
    matroidChainRankProfile, Prod.mk.injEq] at hA
  obtain ⟨⟨hmono, hsub⟩, hsize, _⟩ := hA
  let L := List.ofFn fun i : Fin k => A i.rev
  have hc : (M.E.toFinset :: L).Pairwise (fun X Y => Y ⊆ X) := by
    dsimp only [L]
    rw [List.pairwise_cons, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
    exact ⟨fun i => hsub i.rev, fun i j hij => hmono (Fin.rev_le_rev.mpr hij.le)⟩
  have hL : L.map Finset.card = List.ofFn (fun i : Fin k => sizes i.rev) := by
    dsimp only [L]
    rw [← List.ofFn_comp']
    exact congrArg List.ofFn (funext fun i => congrFun hsize i.rev)
  rw [← hL, ← groundOrdering_prefixChain_card _ L hc]
  apply congrArg Finset.card
  ext l
  simp only [Finset.mem_filter, L, List.forall_mem_ofFn_iff]
  apply and_congr_right
  intro _
  constructor
  · intro hl j
    have h := congrFun hl j.rev
    simpa only [Fin.rev_rev, congrFun hsize, f] using h
  · intro hl
    funext j
    have h := hl j.rev
    simpa only [Fin.rev_rev, congrFun hsize, f] using h

private theorem matroidChainRankFinsets_card_eq_zero {α : Type*} [Fintype α]
    (M : Matroid α) {k : ℕ} (sizes ranks : Fin k → ℕ)
    (h : ¬ (Monotone sizes ∧ ∀ i, sizes i ≤ M.E.toFinset.card)) :
    (matroidChainRankFinsets M sizes ranks).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  simp only [matroidChainRankFinsets, matroidWeakChains, Finset.mem_filter, Finset.mem_univ, true_and,
    matroidChainRankProfile, Prod.mk.injEq] at hA
  obtain ⟨⟨hm, hsub⟩, hsize, _⟩ := hA
  apply h
  rw [← hsize]
  exact ⟨fun i j hij => Finset.card_le_card (hm hij), fun i => Finset.card_le_card (hsub i)⟩

/-- Equal G-invariants give equal numbers of chains of every rank profile. -/
theorem matroidChainRankFinsets_card_eq_of_GInvariant_eq
    {α β : Type*} [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (h : matroidGInvariant M = matroidGInvariant N) {k : ℕ} (sizes ranks : Fin k → ℕ) :
    (matroidChainRankFinsets M sizes ranks).card = (matroidChainRankFinsets N sizes ranks).card := by
  have hn := (matroidGInvariant_size_rank_eq M N h).1
  by_cases hs : Monotone sizes ∧ ∀ i, sizes i ≤ M.E.toFinset.card
  · have hM := matroidGInvariant_rankChain_card M sizes ranks hs.1 hs.2
    have hN := matroidGInvariant_rankChain_card N sizes ranks hs.1 (by simpa only [← hn] using hs.2)
    rw [← h, ← hn, hM] at hN
    exact Nat.eq_of_mul_eq_mul_right (chainOrderingMultiplicity_pos _ _) hN
  · rw [matroidChainRankFinsets_card_eq_zero M sizes ranks hs,
      matroidChainRankFinsets_card_eq_zero N sizes ranks (by simpa only [← hn] using hs)]

private theorem sum_rankProfile_fiber {α R : Type*} [Fintype α] [AddCommMonoid R]
    (M : Matroid α) {k : ℕ} (sizes ranks : Fin k → ℕ)
    (w : (Fin k → ℕ) × (Fin k → ℕ) → R) :
    (∑ A ∈ matroidChainRankFinsets M sizes ranks, w (matroidChainRankProfile M A)) =
      (matroidChainRankFinsets M sizes ranks).card • w (sizes, ranks) := by
  rw [← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro A hA
  exact congrArg w (Finset.mem_filter.mp hA).2

/-- Any sum of weights depending only on the cardinality-rank profile of
a fixed-length weak chain is determined by the G-invariant. -/
theorem matroidChainWeightedSum_eq_of_GInvariant_eq
    {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (M : Matroid α) (N : Matroid β) (h : matroidGInvariant M = matroidGInvariant N)
    (k : ℕ) (w : (Fin k → ℕ) × (Fin k → ℕ) → R) :
    (∑ A ∈ matroidWeakChains M k, w (matroidChainRankProfile M A)) =
      ∑ A ∈ matroidWeakChains N k, w (matroidChainRankProfile N A) := by
  let profiles := (matroidWeakChains M k).image (matroidChainRankProfile M) ∪
    (matroidWeakChains N k).image (matroidChainRankProfile N)
  have hM : ∀ A ∈ matroidWeakChains M k, matroidChainRankProfile M A ∈ profiles :=
    fun A hA => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA)
  have hN : ∀ A ∈ matroidWeakChains N k, matroidChainRankProfile N A ∈ profiles :=
    fun A hA => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hA)
  rw [← Finset.sum_fiberwise_of_maps_to hM, ← Finset.sum_fiberwise_of_maps_to hN]
  apply Finset.sum_congr rfl
  rintro ⟨sizes, ranks⟩ _
  change (∑ A ∈ matroidChainRankFinsets M sizes ranks, w (matroidChainRankProfile M A)) =
    ∑ A ∈ matroidChainRankFinsets N sizes ranks, w (matroidChainRankProfile N A)
  rw [sum_rankProfile_fiber, sum_rankProfile_fiber, matroidChainRankFinsets_card_eq_of_GInvariant_eq M N h]

/-- The order-k chain Whitney polynomial sums over every weak k-chain, with
one corank variable and one nullity variable at each position. -/
def matroidChainWhitney {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    MvPolynomial (Fin k × Bool) ℤ :=
  ∑ A ∈ matroidWeakChains M k, ∏ i : Fin k,
    MvPolynomial.X (i, false) ^ (M.eRank.toNat - matroidFinsetRank M (A i)) *
      MvPolynomial.X (i, true) ^ ((A i).card - matroidFinsetRank M (A i))

/-- The order-k chain Tutte polynomial is obtained by shifting each variable by one. -/
def matroidChainTutte {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    MvPolynomial (Fin k × Bool) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun x => MvPolynomial.X x - 1) (matroidChainWhitney M k)

theorem matroidChainWhitney_eq_of_GInvariant_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (h : matroidGInvariant M = matroidGInvariant N) (k : ℕ) :
    matroidChainWhitney M k = matroidChainWhitney N k := by
  rw [matroidChainWhitney, matroidChainWhitney, ← (matroidGInvariant_size_rank_eq M N h).2]
  exact matroidChainWeightedSum_eq_of_GInvariant_eq M N h k (fun v =>
    ∏ i : Fin k, MvPolynomial.X (i, false) ^ (M.eRank.toNat - v.2 i) *
      MvPolynomial.X (i, true) ^ (v.1 i - v.2 i))

/-- Derksen's invariant determines every order of Wakefield's chain Tutte polynomial. -/
theorem matroidChainTutte_eq_of_GInvariant_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (h : matroidGInvariant M = matroidGInvariant N) (k : ℕ) :
    matroidChainTutte M k = matroidChainTutte N k := by
  rw [matroidChainTutte, matroidChainTutte, matroidChainWhitney_eq_of_GInvariant_eq M N h]

theorem matroidChainTutte_eq_weakChain_sum {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    matroidChainTutte M k = ∑ A ∈ matroidWeakChains M k, ∏ i : Fin k,
      (MvPolynomial.X (i, false) - 1) ^ (M.eRank.toNat - matroidFinsetRank M (A i)) *
        (MvPolynomial.X (i, true) - 1) ^ ((A i).card - matroidFinsetRank M (A i)) := by
  simp only [matroidChainTutte, matroidChainWhitney, map_sum, map_prod, map_mul, map_pow,
    MvPolynomial.eval₂Hom_X']

/-- Order one is the usual two-variable Tutte polynomial. -/
theorem matroidChainTutte_one_rename {α : Type*} [Fintype α] (M : Matroid α) :
    MvPolynomial.rename (Prod.snd : Fin 1 × Bool → Bool) (matroidChainTutte M 1) =
      matroidTuttePolynomial M := by
  rw [matroidChainTutte_eq_weakChain_sum, map_sum, matroidTuttePolynomial]
  apply Finset.sum_bij (fun A _ => A 0)
  · intro A hA
    exact Finset.mem_powerset.mpr ((Finset.mem_filter.mp hA).2.2 0)
  · intro A _ B _ he
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    simpa only [hj] using he
  · intro A hA
    exact ⟨fun _ => A, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun _ _ _ => le_rfl, fun _ => Finset.mem_powerset.mp hA⟩, rfl⟩
  · intro A _
    simp only [Fin.prod_univ_one, map_mul, map_pow, map_sub, map_one, MvPolynomial.rename_X]

private theorem matroidWeakChains_two_sum {α R : Type*} [Fintype α] [AddCommMonoid R]
    (M : Matroid α) (w : Finset α → Finset α → R) :
    (∑ A ∈ matroidWeakChains M 2, w (A 0) (A 1)) =
      ∑ B ∈ M.E.toFinset.powerset, ∑ A ∈ B.powerset, w A B := by
  have hB (A : Fin 2 → Finset α) (hA : A ∈ matroidWeakChains M 2) :
      A 1 ∈ M.E.toFinset.powerset :=
    Finset.mem_powerset.mpr ((Finset.mem_filter.mp hA).2.2 1)
  rw [← Finset.sum_fiberwise_of_maps_to hB]
  apply Finset.sum_congr rfl
  intro B hB'
  apply Finset.sum_bij (fun A _ => A 0)
  · intro A hA
    obtain ⟨hC, hlast⟩ := Finset.mem_filter.mp hA
    have hmono := (Finset.mem_filter.mp hC).2.1
    exact Finset.mem_powerset.mpr (hlast ▸ hmono (show (0 : Fin 2) ≤ 1 by decide))
  · intro A hA C hC he
    have hlast := (Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hC).2.symm
    funext i
    fin_cases i
    · exact he
    · exact hlast
  · intro A hA
    let C : Fin 2 → Finset α := ![A, B]
    have hAB := Finset.mem_powerset.mp hA
    have hBE := Finset.mem_powerset.mp hB'
    have hm : Monotone C := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact hAB
      · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hij |>.elim
      · exact le_rfl
    have hsub (i : Fin 2) : C i ⊆ M.E.toFinset := by
      fin_cases i
      · exact hAB.trans hBE
      · exact hBE
    exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hm, hsub⟩, rfl⟩, rfl⟩
  · intro A hA
    rw [(Finset.mem_filter.mp hA).2]

/-- Match the existing Boolean labels for the two positions of a weak pair. -/
def matroidSecondChainVariable (x : Fin 2 × Bool) : Bool × Bool :=
  (x.1 == 1, x.2)

/-- Order two recovers the established second chain Whitney polynomial. -/
theorem matroidChainWhitney_two_rename {α : Type*} [Fintype α] (M : Matroid α) :
    MvPolynomial.rename matroidSecondChainVariable (matroidChainWhitney M 2) =
      matroidSecondChainWhitney M := by
  simp only [matroidChainWhitney, map_sum, Fin.prod_univ_two, map_mul, map_pow,
    MvPolynomial.rename_X, matroidSecondChainWhitney]
  let w (A B : Finset α) : MvPolynomial (Bool × Bool) ℤ :=
    (MvPolynomial.X (false, false) ^ (M.eRank.toNat - matroidFinsetRank M A) *
      MvPolynomial.X (false, true) ^ (A.card - matroidFinsetRank M A)) *
      (MvPolynomial.X (true, false) ^ (M.eRank.toNat - matroidFinsetRank M B) *
        MvPolynomial.X (true, true) ^ (B.card - matroidFinsetRank M B))
  change (∑ A ∈ matroidWeakChains M 2, w (A 0) (A 1)) = _
  rw [matroidWeakChains_two_sum M w]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro A _
  dsimp only [w]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    matroidChainExponents, add_assoc]

/-- The order-two shifted polynomial likewise uses the existing convention. -/
theorem matroidChainTutte_two_rename {α : Type*} [Fintype α] (M : Matroid α) :
    MvPolynomial.rename matroidSecondChainVariable (matroidChainTutte M 2) = matroidSecondChainTutte M := by
  let f := (MvPolynomial.rename (R := ℤ) matroidSecondChainVariable).toRingHom
  let shift (σ : Type) : MvPolynomial σ ℤ →+* MvPolynomial σ ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun x => MvPolynomial.X x - 1)
  have hc : f.comp (shift _) = (shift _).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [f, shift]
    · intro x
      simp [f, shift]
  change f (shift _ (matroidChainWhitney M 2)) =
    shift _ (matroidSecondChainWhitney M)
  rw [← matroidChainWhitney_two_rename M]
  exact DFunLike.congr_fun hc (matroidChainWhitney M 2)

/-- Chain Tutte polynomials of all orders, enumerated on the actual finite ground. -/
def finiteMatroidChainTutte {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ) :
    MvPolynomial (Fin k × Bool) ℤ :=
  letI : Fintype M.E := M.ground_finite.fintype
  matroidChainTutte (M.restrictSubtype M.E) k

theorem finiteMatroidChainTutte_eq_of_GInvariant_eq {α β : Type*}
    (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite]
    (h : finiteMatroidGInvariant M = finiteMatroidGInvariant N) (k : ℕ) :
    finiteMatroidChainTutte M k = finiteMatroidChainTutte N k := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact matroidChainTutte_eq_of_GInvariant_eq _ _ h k

theorem finiteMatroidChainTutte_eq_ambient {α : Type*} [Fintype α]
    (M : Matroid α) (k : ℕ) : finiteMatroidChainTutte M k = matroidChainTutte M k := by
  let : Fintype M.E := M.ground_finite.fintype
  exact matroidChainTutte_eq_of_GInvariant_eq _ _ (finiteMatroidGInvariant_eq_ambient M) k

theorem MatroidGroundIso.finiteMatroidChainTutte_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (e : MatroidGroundIso M N) (k : ℕ) :
    finiteMatroidChainTutte M k = finiteMatroidChainTutte N k :=
  finiteMatroidChainTutte_eq_of_GInvariant_eq M N e.finiteMatroidGInvariant_eq k

end
end DaisyRips
