/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.PolytopeValuations
import Mathlib.Order.Preorder.Chain

/-!
# A chain expansion of the matroid base-polytope indicator

The rank inequalities violated by a point are closed under intersection
with a minimum-slack set. Their alternating chain sum therefore vanishes
whenever there is a violation.
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- All inclusion chains in a finite family of subsets, including the empty chain. -/
def finsetInclusionChains {α : Type*} (P : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  P.powerset.filter fun C => IsChain (· ⊆ ·) (C : Set (Finset α))

private theorem mem_finsetInclusionChains {α : Type*} {P C : Finset (Finset α)} :
    C ∈ finsetInclusionChains P ↔ C ⊆ P ∧ IsChain (· ⊆ ·) (C : Set (Finset α)) := by
  simp only [finsetInclusionChains, mem_filter, mem_powerset]

private def toggleChainMember {κ : Type*} [DecidableEq κ] (a : κ) (C : Finset κ) : Finset κ :=
  if a ∈ C then C.erase a else insert a C

private theorem sum_pow_neg_one_of_toggle_closed {κ : Type*} [DecidableEq κ] (F : Finset (Finset κ)) (a : κ)
    (htoggle : ∀ C ∈ F, toggleChainMember a C ∈ F) :
    (∑ C ∈ F, (-1 : ℤ) ^ C.card) = 0 := by
  apply Finset.sum_involution (fun C _ => toggleChainMember a C)
  · intro C _
    by_cases h : a ∈ C
    · have hc : (C.erase a).card + 1 = C.card := Finset.card_erase_add_one h
      rw [show toggleChainMember a C = C.erase a from ite_eq_left h, ← hc, pow_succ]
      ring
    · rw [show toggleChainMember a C = insert a C from ite_eq_right h,
        Finset.card_insert_of_notMem h, pow_succ]
      ring
  · intro C _ _
    by_cases h : a ∈ C
    · intro he
      simp only [toggleChainMember, ite_eq_left h] at he
      apply Finset.notMem_erase a C
      rwa [he]
    · intro he
      simp only [toggleChainMember, ite_eq_right h] at he
      apply h
      rw [← he]
      exact Finset.mem_insert_self _ _
  · exact htoggle
  · intro C _
    by_cases h : a ∈ C
    · simp [toggleChainMember, h, Finset.insert_erase h]
    · simp [toggleChainMember, h, Finset.erase_insert h]

private theorem toggle_mem_inclusionChains {α : Type*} {P C : Finset (Finset α)} {A : Finset α}
    (hC : C ∈ finsetInclusionChains P) (hA : A ∈ P)
    (hcmp : ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) :
    toggleChainMember A C ∈ finsetInclusionChains P := by
  obtain ⟨hsub, hch⟩ := mem_finsetInclusionChains.mp hC
  apply mem_finsetInclusionChains.mpr
  by_cases h : A ∈ C
  · rw [toggleChainMember, ite_eq_left h]
    exact ⟨(Finset.erase_subset _ _).trans hsub,
      IsChain.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)) hch⟩
  · rw [toggleChainMember, ite_eq_right h, Finset.coe_insert]
    exact ⟨Finset.insert_subset_iff.mpr ⟨hA, hsub⟩, hch.insert (fun B hB _ => hcmp B hB)⟩

/-- If intersection with a fixed member stays in the family, the alternating
sum of all inclusion chains is zero. -/
theorem sum_inclusionChains_eq_zero_of_inter_mem {α : Type*} (P : Finset (Finset α)) (T : Finset α)
    (hT : T ∈ P) (hinter : ∀ A ∈ P, A ∩ T ∈ P) :
    (∑ C ∈ finsetInclusionChains P, (-1 : ℤ) ^ C.card) = 0 := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hs : ∀ A ∈ P, A ⊆ T
    · apply sum_pow_neg_one_of_toggle_closed _ T
      intro C hC
      exact toggle_mem_inclusionChains hC hT (fun B hB =>
        Or.inr (hs B ((mem_finsetInclusionChains.mp hC).1 hB)))
    · push Not at hs
      let F := P.filter (fun A => ¬ A ⊆ T)
      have hF : F.Nonempty := by
        obtain ⟨A, hA, ht⟩ := hs
        exact ⟨A, Finset.mem_filter.mpr ⟨hA, ht⟩⟩
      obtain ⟨A, hA, hmin⟩ := F.exists_min_image Finset.card hF
      obtain ⟨hAP, hAT⟩ := Finset.mem_filter.mp hA
      have hne : A ≠ T := fun h => hAT (h ▸ Finset.Subset.rfl)
      have hne' : A ≠ A ∩ T := fun h => hAT (h ▸ Finset.inter_subset_right)
      have hQT : T ∈ P.erase A := Finset.mem_erase.mpr ⟨hne.symm, hT⟩
      have hQ (B) (hB : B ∈ P.erase A) : B ∩ T ∈ P.erase A :=
        Finset.mem_erase.mpr ⟨fun h => hAT (h ▸ Finset.inter_subset_right),
          hinter B (Finset.mem_erase.mp hB).2⟩
      have hm (B : Finset α) (hB : B ∈ P) (hBA : B ⊆ A) (he : B ≠ A) : B ⊆ T := by
        by_contra hb
        have hlarge := hmin B (Finset.mem_filter.mpr ⟨hB, hb⟩)
        exact (not_le_of_gt (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, he⟩))) hlarge
      have hp : (∑ C ∈ (finsetInclusionChains P).filter (fun C => A ∈ C), (-1 : ℤ) ^ C.card) = 0 := by
        apply sum_pow_neg_one_of_toggle_closed _ (A ∩ T)
        intro C hC
        obtain ⟨hchain, hAC⟩ := Finset.mem_filter.mp hC
        have hsub := (mem_finsetInclusionChains.mp hchain).1
        have hch := (mem_finsetInclusionChains.mp hchain).2
        apply Finset.mem_filter.mpr
        refine ⟨toggle_mem_inclusionChains hchain (hinter A hAP) ?_, ?_⟩
        · intro B hB
          by_cases he : B = A
          · subst B
            exact Or.inl Finset.inter_subset_left
          · rcases hch hAC hB (Ne.symm he) with hab | hba
            · exact Or.inl (Finset.inter_subset_left.trans hab)
            · exact Or.inr (Finset.subset_inter hba (hm B (hsub hB) hba he))
        · unfold toggleChainMember
          split_ifs
          · exact Finset.mem_erase.mpr ⟨hne', hAC⟩
          · exact Finset.mem_insert_of_mem hAC
      have hpart : (finsetInclusionChains P).filter (fun C => A ∉ C) =
          finsetInclusionChains (P.erase A) := by
        ext C
        simp only [Finset.mem_filter, mem_finsetInclusionChains]
        exact ⟨fun ⟨⟨hsub, hch⟩, hnot⟩ =>
            ⟨fun B hB => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hB), hsub hB⟩, hch⟩,
          fun ⟨hsub, hch⟩ => ⟨⟨hsub.trans (Finset.erase_subset _ _), hch⟩,
            fun h => Finset.notMem_erase _ _ (hsub h)⟩⟩
      rw [← Finset.sum_filter_add_sum_filter_not (s := finsetInclusionChains P) (p := fun C => A ∈ C),
        hp, hpart, ih _ (Finset.erase_ssubset hAP) hQT hQ, add_zero]

private theorem matroidRankSlack_submodular {α : Type*} [Fintype α]
    (M : Matroid α) (x : α → ℝ) (A B : Finset α) :
    (matroidFinsetRank M (A ∩ B) : ℝ) - (∑ a ∈ A ∩ B, x a) +
        ((matroidFinsetRank M (A ∪ B) : ℝ) - ∑ a ∈ A ∪ B, x a) ≤
      ((matroidFinsetRank M A : ℝ) - ∑ a ∈ A, x a) +
        ((matroidFinsetRank M B : ℝ) - ∑ a ∈ B, x a) := by
  have hf (S : Set α) : M.eRk S ≠ ⊤ :=
    ne_top_of_le_ne_top (M.eRank_ne_top_iff.mpr inferInstance) (M.eRk_le_eRank _)
  have he := ENat.toNat_le_toNat (M.eRk_submod (A : Set α) (B : Set α))
    (by simp [hf])
  rw [ENat.toNat_add (hf _) (hf _), ENat.toNat_add (hf _) (hf _),
    ← Finset.coe_inter, ← Finset.coe_union] at he
  have hn : matroidFinsetRank M (A ∩ B) + matroidFinsetRank M (A ∪ B) ≤
      matroidFinsetRank M A + matroidFinsetRank M B := he
  have hr : (matroidFinsetRank M (A ∩ B) : ℝ) + matroidFinsetRank M (A ∪ B) ≤
      matroidFinsetRank M A + matroidFinsetRank M B := by exact_mod_cast hn
  have hs := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := x)
  linarith

/-- On the fixed-sum ground hyperplane the polytope indicator is an alternating
sum over all chains of violated subset-rank inequalities. -/
theorem matroidBasePolytope_indicator_eq_inclusionChains {α : Type*} [Fintype α]
    (M : Matroid α) (x : α → ℝ) (hzero : ∀ a ∉ M.E, x a = 0)
    (hsum : (∑ a ∈ M.E.toFinset, x a) = (M.eRank.toNat : ℝ)) :
    (if x ∈ matroidBasePolytope M then 1 else 0 : ℤ) =
      ∑ C ∈ finsetInclusionChains M.E.toFinset.powerset,
        if ∀ A ∈ C, (matroidFinsetRank M A : ℝ) < ∑ a ∈ A, x a
        then (-1 : ℤ) ^ C.card else 0 := by
  let slack (A : Finset α) := (matroidFinsetRank M A : ℝ) - ∑ a ∈ A, x a
  let P := M.E.toFinset.powerset.filter (fun A => slack A < 0)
  have hp (A : Finset α) : A ∈ P ↔ A ⊆ M.E.toFinset ∧ slack A < 0 := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
  have hs : (finsetInclusionChains M.E.toFinset.powerset).filter
      (fun C => ∀ A ∈ C, (matroidFinsetRank M A : ℝ) < ∑ a ∈ A, x a) =
      finsetInclusionChains P := by
    ext C
    constructor
    · intro h
      obtain ⟨hC, hviol⟩ := Finset.mem_filter.mp h
      obtain ⟨hC, hch⟩ := mem_finsetInclusionChains.mp hC
      exact mem_finsetInclusionChains.mpr ⟨fun A hA =>
        (hp A).mpr ⟨Finset.mem_powerset.mp (hC hA), sub_neg.mpr (hviol A hA)⟩, hch⟩
    · intro h
      obtain ⟨hC, hch⟩ := mem_finsetInclusionChains.mp h
      exact Finset.mem_filter.mpr ⟨mem_finsetInclusionChains.mpr ⟨fun A hA =>
        Finset.mem_powerset.mpr ((hp A).mp (hC hA)).1, hch⟩,
        fun A hA => sub_neg.mp ((hp A).mp (hC hA)).2⟩
  rw [← Finset.sum_filter, hs]
  have hx : x ∈ matroidBasePolytope M ↔ P = ∅ := by
    rw [mem_matroidBasePolytope_iff, and_iff_right hzero, and_iff_right hsum]
    constructor
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hA
      exact (not_lt_of_ge (h A ((hp A).mp hA).1)) (sub_neg.mp ((hp A).mp hA).2)
    · intro h A hA
      by_contra! hlt
      have hmem := (hp A).mpr ⟨hA, sub_neg.mpr hlt⟩
      simp only [h, Finset.notMem_empty] at hmem
  by_cases hP : P.Nonempty
  · obtain ⟨A, hA⟩ := hP
    obtain ⟨T, hT, hmin⟩ := M.E.toFinset.powerset.exists_min_image slack
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have hT' : T ∈ P := (hp T).mpr ⟨Finset.mem_powerset.mp hT,
      (hmin A (Finset.mem_powerset.mpr ((hp A).mp hA).1)).trans_lt ((hp A).mp hA).2⟩
    have hinter (B : Finset α) (hB : B ∈ P) : B ∩ T ∈ P := by
      obtain ⟨hBE, hneg⟩ := (hp B).mp hB
      have hTE := ((hp T).mp hT').1
      have hu := hmin (B ∪ T) (Finset.mem_powerset.mpr (Finset.union_subset hBE hTE))
      have hsub : slack (B ∩ T) + slack (B ∪ T) ≤ slack B + slack T :=
        matroidRankSlack_submodular M x B T
      exact (hp _).mpr ⟨Finset.inter_subset_left.trans hBE, by linarith⟩
    rw [ite_eq_right (fun h => Finset.notMem_empty A ((hx.mp h) ▸ hA)),
      sum_inclusionChains_eq_zero_of_inter_mem P T hT' hinter]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hP
    rw [ite_eq_left (hx.mpr he), he]
    have hC : finsetInclusionChains (∅ : Finset (Finset α)) = {∅} := by
      ext C
      rw [mem_finsetInclusionChains, Finset.mem_singleton, Finset.subset_empty]
      exact ⟨And.left, fun h => h.symm ▸ ⟨rfl, by simpa only [Finset.coe_empty] using
        (IsChain.empty : IsChain (· ⊆ ·) (∅ : Set (Finset α)))⟩⟩
    rw [hC, Finset.sum_singleton, Finset.card_empty, pow_zero]

private theorem exists_ordering_of_inclusionChain {α : Type*} {E : Finset α}
    {C : Finset (Finset α)} (hC : C ∈ finsetInclusionChains E.powerset) :
    ∃ l ∈ groundOrderings E, ∀ A ∈ C, matroidOrderingPrefix l A.card = A := by
  obtain ⟨hsub, hch⟩ := mem_finsetInclusionChains.mp hC
  let L := C.toList.mergeSort (fun A B => decide (B.card ≤ A.card))
  have hmem (A : Finset α) : A ∈ L ↔ A ∈ C := by
    exact (List.mergeSort_perm _ _).mem_iff.trans Finset.mem_toList
  have hcard : L.Pairwise (fun A B => B.card ≤ A.card) := by
    simpa only [decide_eq_true_eq] using
      List.pairwise_mergeSort
        (le := fun (A B : Finset α) => decide (B.card ≤ A.card))
        (fun _ _ _ hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
        (fun A B => by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact le_total B.card A.card) C.toList
  have hL : (E :: L).Pairwise (fun X Y => Y ⊆ X) := by
    rw [List.pairwise_cons]
    refine ⟨fun A ha => Finset.mem_powerset.mp (hsub ((hmem A).mp ha)), ?_⟩
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hc := List.pairwise_iff_getElem.mp hcard i j hi hj hij
    have hmi := (hmem L[i]).mp (List.getElem_mem hi)
    have hmj := (hmem L[j]).mp (List.getElem_mem hj)
    by_cases h : L[i] = L[j]
    · exact h ▸ Finset.Subset.rfl
    · rcases hch hmi hmj h with hle | hge
      · exact (Finset.eq_of_subset_of_card_le hle hc).ge
      · exact hge
  obtain ⟨l, hl, hpre⟩ := exists_groundOrdering_prefixChain E L hL
  exact ⟨l, hl, fun A hA => hpre A ((hmem A).mpr hA)⟩

private theorem sum_rankSequence_score_eq_zero {ι α : Type*}
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (l : List α)
    (h : ∀ p : List ℕ, (∑ i ∈ s, if matroidRankSequence (M i) l = p then w i else 0) = 0)
    (f : List ℕ → ℤ) :
    (∑ i ∈ s, w i * f (matroidRankSequence (M i) l)) = 0 := by
  let q (i : ι) := matroidRankSequence (M i) l
  have hq : ∀ i ∈ s, q i ∈ s.image q := fun i hi => Finset.mem_image_of_mem _ hi
  change (∑ i ∈ s, w i * f (q i)) = 0
  rw [← Finset.sum_fiberwise_of_maps_to hq]
  apply Finset.sum_eq_zero
  intro p _
  calc
    _ = (∑ i ∈ s.filter (fun i => q i = p), w i) * f p := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = 0 := by
      have hw : (∑ i ∈ s.filter (fun i => q i = p), w i) = 0 := by
        simpa only [Finset.sum_filter, q] using h p
      rw [hw, zero_mul]

/-- On a common ground and rank, the exact rank-sequence indicators for
all ground orderings detect every signed relation of base polytopes. -/
theorem matroidBasePolytopeRelation_of_rankSequences {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α)
    (E : Finset α) (r : ℕ) (hE : ∀ i, (M i).E.toFinset = E)
    (hr : ∀ i, (M i).eRank.toNat = r)
    (h : ∀ l ∈ groundOrderings E, ∀ p : List ℕ,
      (∑ i ∈ s, if matroidRankSequence (M i) l = p then w i else 0) = 0) :
    MatroidBasePolytopeRelation s w M := by
  intro x
  have he (i : ι) : (M i).E = (E : Set α) := by rw [← hE i, Set.coe_toFinset]
  by_cases hx : (∀ a ∉ (E : Set α), x a = 0) ∧ (∑ a ∈ E, x a) = (r : ℝ)
  · have hterm (i : ι) :
        (if x ∈ matroidBasePolytope (M i) then w i else 0) =
          w i * ∑ C ∈ finsetInclusionChains E.powerset,
            if ∀ A ∈ C, (matroidFinsetRank (M i) A : ℝ) < ∑ a ∈ A, x a
            then (-1 : ℤ) ^ C.card else 0 := by
      have hfactor := matroidBasePolytope_indicator_eq_inclusionChains (M i) x
        (by simpa only [he i] using hx.1) (by simpa only [hE i, hr i] using hx.2)
      rw [hE i] at hfactor
      rw [← hfactor]
      split_ifs <;> simp
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro C hc
    obtain ⟨l, hl, hp⟩ := exists_ordering_of_inclusionChain hc
    let f (p : List ℕ) : ℤ := if ∀ A ∈ C, (((p.take A.card).sum : ℕ) : ℝ) < ∑ a ∈ A, x a
      then (-1 : ℤ) ^ C.card else 0
    have hs (i : ι) : f (matroidRankSequence (M i) l) =
        if ∀ A ∈ C, (matroidFinsetRank (M i) A : ℝ) < ∑ a ∈ A, x a
        then (-1 : ℤ) ^ C.card else 0 := by
      have hh : (∀ A ∈ C, ((((matroidRankSequence (M i) l).take A.card).sum : ℕ) : ℝ)
          < ∑ a ∈ A, x a) ↔ ∀ A ∈ C, (matroidFinsetRank (M i) A : ℝ) < ∑ a ∈ A, x a := by
        constructor <;> intro ha A hA <;>
          simpa only [matroidRankSequence_take_sum, hp A hA] using ha A hA
      simp only [f, hh]
    simpa only [hs] using sum_rankSequence_score_eq_zero s w M l (h l hl) f
  · have hnone (i : ι) : x ∉ matroidBasePolytope (M i) := by
      intro hi
      apply hx
      exact ⟨by simpa only [he i] using
        (fun a ha => matroidBasePolytope_eq_zero_off_ground (M i) hi (a := a) ha),
        by simpa only [hE i, hr i] using matroidBasePolytope_sum_ground (M i) hi⟩
    simp only [hnone, ite_false, Finset.sum_const_zero]

end
end DaisyRips
