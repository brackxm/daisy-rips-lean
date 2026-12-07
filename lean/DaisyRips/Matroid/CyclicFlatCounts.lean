/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CyclicFlats
import DaisyRips.Matroid.DualRank

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Count cyclic subsets that span the whole matroid. -/
def matroidCyclicSpanningLayerCount {α : Type*} (M : Matroid α) (k : ℕ) : ℕ :=
  Nat.card {A : Set α // matroidIsCyclic M A ∧ M.closure A = M.E ∧ A.ncard = k}

private theorem independentLayerCount_eq_setCard {α : Type*} [Fintype α]
    (M : Matroid α) (k : ℕ) :
    Nat.card {I : Set α // M.Indep I ∧ I.ncard = k} = matroidIndependentLayerCount M k := by
  let e : {I : Set α // M.Indep I ∧ I.ncard = k} ≃ ↥(matroidIndependentLayerFinsets M k) :=
    { toFun := fun I => ⟨I.val.toFinite.toFinset, (mem_matroidIndependentLayerFinsets M k _).mpr
          ⟨by simpa only [Set.Finite.coe_toFinset] using I.prop.1,
            by rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite I.val), I.prop.2]⟩⟩
      invFun := fun I => ⟨(I.val : Set α), by
        obtain ⟨hi, hc⟩ := (mem_matroidIndependentLayerFinsets M k _).mp I.prop
        exact ⟨hi, by simpa only [Set.ncard_coe_finset] using hc⟩⟩
      left_inv := fun _ => Subtype.ext (Set.Finite.coe_toFinset _)
      right_inv := fun X => by
        apply Subtype.ext
        apply Finset.coe_injective
        exact Set.Finite.coe_toFinset _ }
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, matroidIndependentLayerCount] using Nat.card_congr e

private abbrev SubsetLayer {α : Type*} (M : Matroid α) (k : ℕ) :=
  {X : Set α // X ⊆ M.E ∧ X.ncard = k}

private theorem subsetLayer_card {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    Nat.card (SubsetLayer M k) = M.E.ncard.choose k := by
  let e : SubsetLayer M k ≃ ↥(M.E.toFinite.toFinset.powersetCard k) :=
    { toFun := fun X => ⟨X.val.toFinite.toFinset, Finset.mem_powersetCard.mpr
        ⟨by simpa only [← Finset.coe_subset, Set.Finite.coe_toFinset] using X.prop.1,
          by rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite X.val), X.prop.2]⟩⟩
      invFun := fun X => ⟨(X.val : Set α), by
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp X.prop
        exact ⟨by simpa only [Set.Finite.coe_toFinset] using Finset.coe_subset.mpr hsub,
          by simpa only [Set.ncard_coe_finset] using hcard⟩⟩
      left_inv := fun _ => Subtype.ext (Set.Finite.coe_toFinset _)
      right_inv := fun X => by
        apply Subtype.ext
        apply Finset.coe_injective
        exact Set.Finite.coe_toFinset _ }
  have hc := Nat.card_congr e
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    ← Set.ncard_eq_toFinset_card M.E (Set.toFinite M.E)] using hc

private def layerCyclicFlatTag {α : Type*} [Fintype α] (M : Matroid α) {k : ℕ}
    (X : SubsetLayer M k) : {F : Set α // matroidIsCyclicFlat M F} × Fin (k + 1) :=
  (⟨matroidCyclicFlatOfSubset M X.val, matroidIsCyclicFlat_cyclicFlatOfSubset M X.prop.1⟩,
    ⟨(matroidCyclicCore M X.val).ncard,
      Nat.lt_succ_of_le ((Set.ncard_le_ncard Set.sdiff_subset).trans_eq X.prop.2)⟩)

private theorem subsetLayer_size_add {α : Type*} [Fintype α] (M : Matroid α)
    {X F : Set α} (hX : X ⊆ M.E) (hF : matroidCyclicFlatOfSubset M X = F) :
    (matroidCyclicCore M X).ncard + (X \ F).ncard = X.ncard := by
  have he : X ∩ F = matroidCyclicCore M X := by
    rw [← hF]
    exact inter_closure_matroidCyclicCore M hX
  rw [← he, Set.ncard_inter_add_ncard_sdiff_eq_ncard]

private def cyclicFlatTagFiberEquiv {α : Type*} [Fintype α] (M : Matroid α) {k : ℕ}
    (F : {F : Set α // matroidIsCyclicFlat M F}) (a : Fin (k + 1)) :
    {X : SubsetLayer M k // layerCyclicFlatTag M X = (F, a)} ≃
      {A : Set α // matroidIsCyclic M A ∧ M.closure A = F.val ∧ A.ncard = a.val} ×
        {I : Set α // (M ／ F.val).Indep I ∧ I.ncard = k - a.val} := by
  let e := matroidCyclicFlatFiberEquiv M F.val
  have getFlat (X : SubsetLayer M k) (h : layerCyclicFlatTag M X = (F, a)) :
      matroidCyclicFlatOfSubset M X.val = F.val :=
    congrArg (fun p : {F : Set α // matroidIsCyclicFlat M F} × Fin (k + 1) => p.1.val) h
  have getSize (X : SubsetLayer M k) (h : layerCyclicFlatTag M X = (F, a)) :
      (matroidCyclicCore M X.val).ncard = a.val :=
    congrArg (fun p : {F : Set α // matroidIsCyclicFlat M F} × Fin (k + 1) => p.2.val) h
  refine
    { toFun := fun X => ?_
      invFun := fun p => ?_
      left_inv := ?_
      right_inv := ?_ }
  · let Y := e ⟨X.val.val, X.val.prop.1, getFlat X.val X.prop⟩
    refine ⟨⟨Y.1.val, Y.1.prop.1, Y.1.prop.2, getSize X.val X.prop⟩,
      ⟨Y.2.val, Y.2.prop, ?_⟩⟩
    change (X.val.val \ F.val).ncard = k - a.val
    have hc := subsetLayer_size_add M X.val.prop.1 (getFlat X.val X.prop)
    rw [getSize X.val X.prop, X.val.prop.2] at hc
    omega
  · let q : {A : Set α // matroidIsCyclic M A ∧ M.closure A = F.val} ×
        {I : Set α // (M ／ F.val).Indep I} :=
      (⟨p.1.val, p.1.prop.1, p.1.prop.2.1⟩, ⟨p.2.val, p.2.prop.1⟩)
    let X := e.symm q
    have he := e.apply_symm_apply q
    have hA : matroidCyclicCore M X.val = p.1.val := congrArg (fun q => q.1.val) he
    have hI : X.val \ F.val = p.2.val := congrArg (fun q => q.2.val) he
    have hc := subsetLayer_size_add M X.prop.1 X.prop.2
    rw [hA, hI, p.1.prop.2.2, p.2.prop.2] at hc
    have hk : X.val.ncard = k := by omega
    refine ⟨⟨X.val, X.prop.1, hk⟩, ?_⟩
    apply Prod.ext
    · exact Subtype.ext X.prop.2
    · apply Fin.ext
      change (matroidCyclicCore M X.val).ncard = a.val
      rw [hA, p.1.prop.2.2]
  · intro X
    apply Subtype.ext
    apply Subtype.ext
    let Y : {X : Set α // X ⊆ M.E ∧ matroidCyclicFlatOfSubset M X = F.val} :=
      ⟨X.val.val, X.val.prop.1, getFlat X.val X.prop⟩
    change (e.symm (e Y)).val = Y.val
    exact congrArg Subtype.val (e.symm_apply_apply Y)
  · intro p
    have he := e.apply_symm_apply
      (⟨p.1.val, p.1.prop.1, p.1.prop.2.1⟩, ⟨p.2.val, p.2.prop.1⟩)
    exact Prod.ext (Subtype.ext (congrArg (fun q => q.1.val) he))
      (Subtype.ext (congrArg (fun q => q.2.val) he))

private theorem cyclicSpanning_card_of_flat {α : Type*} (M : Matroid α)
    {F : Set α} (hF : M.IsFlat F) (a : ℕ) :
    Nat.card {A : Set α // matroidIsCyclic M A ∧ M.closure A = F ∧ A.ncard = a} =
      matroidCyclicSpanningLayerCount (M ↾ F) a := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro A
  constructor
  · rintro ⟨hc, hcl, ha⟩
    have hAF : A ⊆ F := (M.subset_closure _ (matroidIsCyclic_subset_ground hc)).trans_eq hcl
    refine ⟨(matroidIsCyclic_restrict_iff hF.subset_ground hAF).mpr hc, ?_, ha⟩
    rw [M.restrict_closure_eq hAF hF.subset_ground, hcl, inter_self, Matroid.restrict_ground_eq]
  · rintro ⟨hc, hcl, ha⟩
    have hAF : A ⊆ F := matroidIsCyclic_subset_ground hc
    refine ⟨(matroidIsCyclic_restrict_iff hF.subset_ground hAF).mp hc, ?_, ha⟩
    have hs : M.closure A ⊆ F := (M.closure_mono hAF).trans_eq hF.closure
    rwa [M.restrict_closure_eq hAF hF.subset_ground, Set.inter_eq_self_of_subset_left hs,
      Matroid.restrict_ground_eq] at hcl

/-- Partition the k-element subsets by cyclic flat and the size of their cyclic part. -/
theorem matroidCyclic_subsetLayers {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    M.E.ncard.choose k = ∑ F : {F : Set α // matroidIsCyclicFlat M F}, ∑ a : Fin (k + 1),
      matroidCyclicSpanningLayerCount (M ↾ F.val) a.val *
        matroidIndependentLayerCount (M ／ F.val) (k - a.val) := by
  rw [← subsetLayer_card M k, ← Nat.card_congr (Equiv.sigmaFiberEquiv (layerCyclicFlatTag M (k := k))),
    Nat.card_sigma, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro F _
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.card_congr (cyclicFlatTagFiberEquiv M F a), Nat.card_prod,
    cyclicSpanning_card_of_flat M F.prop.1, independentLayerCount_eq_setCard]

private theorem card_subtype_only {α : Type*} (p : α → Prop) (a : α)
    (h : ∀ x, p x → x = a) : Nat.card (Subtype p) = if p a then 1 else 0 := by
  by_cases ha : p a
  · rw [ite_eq_left ha, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun x y => Subtype.ext ((h _ x.prop).trans (h _ y.prop).symm)⟩, ⟨⟨a, ha⟩⟩⟩
  · rw [ite_eq_right ha]
    have : IsEmpty (Subtype p) := ⟨fun x => ha (h _ x.prop ▸ x.prop)⟩
    exact Nat.card_of_isEmpty

private theorem cyclicSpanningLayerCount_emptyGround {α : Type*} (M : Matroid α)
    (hE : M.E = ∅) (k : ℕ) :
    matroidCyclicSpanningLayerCount M k = if k = 0 then 1 else 0 := by
  have hc : M.closure ∅ = ∅ := by
    exact Set.eq_empty_of_subset_empty ((M.closure_subset_ground _).trans_eq hE)
  unfold matroidCyclicSpanningLayerCount
  rw [card_subtype_only _ ∅ (fun X h =>
    Set.eq_empty_of_subset_empty ((matroidIsCyclic_subset_ground h.1).trans_eq hE))]
  simp [matroidIsCyclic, hE, hc, eq_comm]

private theorem independentLayerCount_emptyGround {α : Type*} [Fintype α] (M : Matroid α)
    (hE : M.E = ∅) (k : ℕ) :
    matroidIndependentLayerCount M k = if k = 0 then 1 else 0 := by
  rw [← independentLayerCount_eq_setCard, card_subtype_only _ ∅ (fun X h =>
    Set.eq_empty_of_subset_empty (h.1.subset_ground.trans_eq hE))]
  simp [M.empty_indep, eq_comm]

private theorem cyclicSpanningLayerCount_eq_zero_of_not_cyclic {α : Type*}
    (M : Matroid α) (h : ¬ matroidIsCyclic M M.E) (k : ℕ) :
    matroidCyclicSpanningLayerCount M k = 0 := by
  unfold matroidCyclicSpanningLayerCount
  have : IsEmpty {A : Set α // matroidIsCyclic M A ∧ M.closure A = M.E ∧ A.ncard = k} :=
    ⟨fun A => h (A.prop.2.1 ▸ matroidIsCyclic_closure A.prop.1)⟩
  exact Nat.card_of_isEmpty

/-- The contribution of one cyclic flat to the subset count in a fixed layer. -/
def matroidCyclicFlatLayerTerm {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) (F : Set α) : ℕ :=
  ∑ a : Fin (k + 1), matroidCyclicSpanningLayerCount (M ↾ F) a.val *
    matroidIndependentLayerCount (M ／ F) (k - a.val)

private theorem matroidCyclicFlatLayerTerm_empty {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    matroidCyclicFlatLayerTerm M k ∅ = matroidIndependentLayerCount M k := by
  unfold matroidCyclicFlatLayerTerm
  simp only [cyclicSpanningLayerCount_emptyGround (M ↾ ∅) rfl, Matroid.contract_empty]
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp
  · intro j _ hj
    have hn : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [hn]
  · simp

private theorem matroidCyclicFlatLayerTerm_ground {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    matroidCyclicFlatLayerTerm M k M.E = matroidCyclicSpanningLayerCount M k := by
  let r : Fin (k + 1) := ⟨k, Nat.lt_succ_self _⟩
  have hE : (M ／ M.E).E = ∅ := by rw [Matroid.contract_ground, Set.sdiff_self]
  unfold matroidCyclicFlatLayerTerm
  simp only [Matroid.restrict_ground_eq_self, independentLayerCount_emptyGround _ hE]
  rw [Finset.sum_eq_single r]
  · simp [r]
  · intro j _ hj
    have hn : k - j.val ≠ 0 := fun h => hj (Fin.ext (by
      change j.val = k
      have := j.isLt
      omega))
    simp [hn]
  · simp

/-- The cyclic flats other than the empty set and the whole ground. -/
def matroidProperCyclicFlats {α : Type*} [Fintype α] (M : Matroid α) :
    Finset {F : Set α // matroidIsCyclicFlat M F} :=
  Finset.univ.filter fun F => F.val ≠ ∅ ∧ F.val ≠ M.E

/-- On a nonempty loopless ground the two endpoint terms are the independent
and cyclic spanning counts. Every remaining term uses two smaller minors. -/
theorem matroidCyclicLayerRecurrence {α : Type*} [Fintype α] (M : Matroid α)
    (hL : M.Loopless) (hE : M.E ≠ ∅) (k : ℕ) :
    M.E.ncard.choose k = matroidIndependentLayerCount M k + matroidCyclicSpanningLayerCount M k +
      ∑ F ∈ matroidProperCyclicFlats M, matroidCyclicFlatLayerTerm M k F.val := by
  let Bot : {F : Set α // matroidIsCyclicFlat M F} := ⟨∅, by
    simpa only [hL.loops_eq_empty] using matroidIsCyclicFlat_loops M⟩
  have h := matroidCyclic_subsetLayers M k
  change M.E.ncard.choose k = ∑ F : {F : Set α // matroidIsCyclicFlat M F},
    matroidCyclicFlatLayerTerm M k F.val at h
  have hd : Disjoint {Bot} (matroidProperCyclicFlats M) := by
    rw [Finset.disjoint_singleton_left]
    simp [matroidProperCyclicFlats, Bot]
  by_cases hcyc : matroidIsCyclic M M.E
  · let Top : {F : Set α // matroidIsCyclicFlat M F} := ⟨M.E, M.ground_isFlat, hcyc⟩
    have hsplit : (Finset.univ : Finset {F : Set α // matroidIsCyclicFlat M F}) =
        {Bot} ∪ ({Top} ∪ matroidProperCyclicFlats M) := by
      ext F
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, matroidProperCyclicFlats,
        Finset.mem_filter, true_and, true_iff]
      by_cases hB : F.val = ∅
      · exact Or.inl (Subtype.ext hB)
      · by_cases hT : F.val = M.E
        · exact Or.inr (Or.inl (Subtype.ext hT))
        · exact Or.inr (Or.inr ⟨hB, hT⟩)
    have hdt : Disjoint {Top} (matroidProperCyclicFlats M) := by
      rw [Finset.disjoint_singleton_left]
      simp [matroidProperCyclicFlats, Top]
    have hdbt : Disjoint {Bot} ({Top} ∪ matroidProperCyclicFlats M) := by
      rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_singleton.mpr (fun he => hE (congrArg Subtype.val he).symm), hd⟩
    rw [hsplit, Finset.sum_union hdbt, Finset.sum_union hdt, Finset.sum_singleton, Finset.sum_singleton] at h
    change M.E.ncard.choose k = matroidCyclicFlatLayerTerm M k ∅ + (matroidCyclicFlatLayerTerm M k M.E + _) at h
    simpa only [matroidCyclicFlatLayerTerm_empty, matroidCyclicFlatLayerTerm_ground, add_assoc] using h
  · have hsplit : (Finset.univ : Finset {F : Set α // matroidIsCyclicFlat M F}) =
        {Bot} ∪ matroidProperCyclicFlats M := by
      ext F
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, matroidProperCyclicFlats,
        Finset.mem_filter, true_and, true_iff]
      by_cases hB : F.val = ∅
      · exact Or.inl (Subtype.ext hB)
      · exact Or.inr ⟨hB, fun hT => hcyc (hT ▸ F.prop.2)⟩
    rw [hsplit, Finset.sum_union hd, Finset.sum_singleton] at h
    change M.E.ncard.choose k = matroidCyclicFlatLayerTerm M k ∅ + _ at h
    simpa only [matroidCyclicFlatLayerTerm_empty, cyclicSpanningLayerCount_eq_zero_of_not_cyclic M hcyc,
      add_zero] using h

private theorem cyclicSpanningLayerCount_eq_zero_of_le_rank {α : Type*} [Fintype α]
    (M : Matroid α) (hL : M.Loopless) (hn : M.E ≠ ∅) {k : ℕ} (hk : k ≤ M.eRank.toNat) :
    matroidCyclicSpanningLayerCount M k = 0 := by
  unfold matroidCyclicSpanningLayerCount
  have : IsEmpty {A : Set α // matroidIsCyclic M A ∧ M.closure A = M.E ∧ A.ncard = k} := by
    constructor
    intro A
    have hr : M.eRk A.val = M.eRank := by
      rw [← M.eRk_closure_eq A.val, A.prop.2.1, M.eRk_ground]
    have hn' : M.eRank.toNat ≤ A.val.ncard := by
      rw [← hr]
      exact ENat.toNat_le_toNat (M.eRk_le_encard _) (Set.toFinite A.val).encard_lt_top.ne
    have hcard : M.eRk A.val = A.val.encard := by
      rw [hr, ← matroidRank_natCast M, (Set.toFinite A.val).encard_eq_coe]
      change (↑M.eRank.toNat : ℕ∞) = ↑A.val.ncard
      rw [A.prop.2.2] at hn' ⊢
      exact congrArg (fun x : ℕ => (x : ℕ∞)) (Nat.le_antisymm hn' hk)
    have hI := (M.indep_iff_eRk_eq_encard_of_finite (Set.toFinite A.val)).mpr hcard
    have hA : A.val = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨C, hC, hCirc, _⟩ := A.prop.1 e he
      exact hCirc.not_indep (hI.subset hC)
    apply hn
    rw [← A.prop.2.1, hA, Matroid.closure_empty, hL.loops_eq_empty]
  exact Nat.card_of_isEmpty

private theorem independentLayerCount_eq_zero_of_rank_lt {α : Type*} [Fintype α]
    (M : Matroid α) {k : ℕ} (hk : M.eRank.toNat < k) : matroidIndependentLayerCount M k = 0 := by
  unfold matroidIndependentLayerCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro I hI
  obtain ⟨hi, hcard⟩ := (mem_matroidIndependentLayerFinsets M k I).mp hI
  exact hk.not_ge (hcard ▸ matroidIndep_card_le_rank M I hi)

private theorem cyclicFlatConfig_ncard_eq {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidCyclicFlatConfigIso M N) :
    M.E.ncard = N.E.ncard :=
  congrArg ENat.toNat e.ground_card_eq

private theorem cyclicFlatConfig_proper_iff {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (e : MatroidCyclicFlatConfigIso M N)
    (F : {F : Set α // matroidIsCyclicFlat M F}) :
    e.toOrderIso F ∈ matroidProperCyclicFlats N ↔ F ∈ matroidProperCyclicFlats M := by
  have hcard : F.val.ncard = (e.toOrderIso F).val.ncard := congrArg ENat.toNat (e.card_eq F)
  have he (P : Matroid α) (U : Set α) (hU : U ⊆ P.E) :
      U = P.E ↔ U.ncard = P.E.ncard :=
    ⟨fun h => congrArg Set.ncard h, fun h => Set.eq_of_subset_of_ncard_le hU h.ge⟩
  have hn (P : Matroid β) (U : Set β) (hU : U ⊆ P.E) :
      U = P.E ↔ U.ncard = P.E.ncard :=
    ⟨fun h => congrArg Set.ncard h, fun h => Set.eq_of_subset_of_ncard_le hU h.ge⟩
  simp only [matroidProperCyclicFlats, Finset.mem_filter, Finset.mem_univ, true_and]
  change (¬ (e.toOrderIso F).val = ∅) ∧ (¬ (e.toOrderIso F).val = N.E) ↔
    (¬ F.val = ∅) ∧ (¬ F.val = M.E)
  rw [← Set.ncard_eq_zero (Set.toFinite F.val), ← Set.ncard_eq_zero (Set.toFinite (e.toOrderIso F).val),
    he M F.val F.prop.1.subset_ground, hn N (e.toOrderIso F).val (e.toOrderIso F).prop.1.subset_ground,
    ← hcard, ← cyclicFlatConfig_ncard_eq e]

private theorem restrict_loopless_of_subset {α : Type*} {M : Matroid α} (hL : M.Loopless)
    {F : Set α} (hF : F ⊆ M.E) : (M ↾ F).Loopless :=
  ⟨by rw [Matroid.restrict_loops_eq hF, hL.loops_eq_empty, Set.empty_inter]⟩

private theorem contract_loopless_of_flat {α : Type*} {M : Matroid α}
    {F : Set α} (hF : M.IsFlat F) : (M ／ F).Loopless :=
  ⟨by rw [Matroid.contract_loops_eq, hF.closure, Set.sdiff_self]⟩

private theorem contract_ground_ncard_lt_of_nonempty {α : Type*} [Fintype α] (M : Matroid α)
    {F : Set α} (hF : F ⊆ M.E) (hne : F ≠ ∅) : (M ／ F).E.ncard < M.E.ncard := by
  rw [Matroid.contract_ground]
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  apply Set.ncard_lt_ncard _ (Set.toFinite M.E)
  refine ssubset_of_subset_of_ne Set.sdiff_subset ?_
  intro he
  have hxE := hF hx
  rw [← he] at hxE
  exact hxE.2 hx

private theorem cyclicLayerCounts_eq_of_size {α β : Type*} [Fintype α] [Fintype β] (n : ℕ) :
    ∀ (M : Matroid α) (N : Matroid β), M.E.ncard = n →
      MatroidCyclicFlatConfigIso M N → M.Loopless → N.Loopless → ∀ k,
      matroidIndependentLayerCount M k = matroidIndependentLayerCount N k ∧
        matroidCyclicSpanningLayerCount M k = matroidCyclicSpanningLayerCount N k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M N hn e hML hNL k
    have hcard := cyclicFlatConfig_ncard_eq e
    by_cases hME : M.E = ∅
    · have hNE : N.E = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by simpa only [hME, Set.ncard_empty] using hcard.symm)
      rw [independentLayerCount_emptyGround M hME, independentLayerCount_emptyGround N hNE,
        cyclicSpanningLayerCount_emptyGround M hME, cyclicSpanningLayerCount_emptyGround N hNE]
      exact ⟨rfl, rfl⟩
    have hNE : N.E ≠ ∅ := by
      intro hNE
      apply hME
      exact (Set.ncard_eq_zero (Set.toFinite _)).mp (by simpa only [hNE, Set.ncard_empty] using hcard)
    have hsum : (∑ F ∈ matroidProperCyclicFlats M, matroidCyclicFlatLayerTerm M k F.val) =
        ∑ G ∈ matroidProperCyclicFlats N, matroidCyclicFlatLayerTerm N k G.val := by
      apply Finset.sum_bij (fun F _ => e.toOrderIso F)
      · exact fun F hF => (cyclicFlatConfig_proper_iff e F).mpr hF
      · exact fun _ _ _ _ h => e.toOrderIso.injective h
      · intro G hG
        obtain ⟨F, rfl⟩ := e.toOrderIso.surjective G
        exact ⟨F, (cyclicFlatConfig_proper_iff e F).mp hG, rfl⟩
      · intro F hF
        let G := e.toOrderIso F
        obtain ⟨hne, hnE⟩ := (Finset.mem_filter.mp hF).2
        have hsub := F.prop.1.subset_ground
        have hR : (M ↾ F.val).E.ncard < n := by
          rw [Matroid.restrict_ground_eq, ← hn]
          exact Set.ncard_lt_ncard (ssubset_of_subset_of_ne hsub hnE)
        have hC : (M ／ F.val).E.ncard < n :=
          (contract_ground_ncard_lt_of_nonempty M hsub hne).trans_eq hn
        unfold matroidCyclicFlatLayerTerm
        apply Finset.sum_congr rfl
        intro a _
        have hr := ih _ hR (M ↾ F.val) (N ↾ G.val) rfl (e.restrict F)
          (restrict_loopless_of_subset hML hsub) (restrict_loopless_of_subset hNL G.prop.1.subset_ground) a.val
        have hc := ih _ hC (M ／ F.val) (N ／ G.val) rfl (e.contract F)
          (contract_loopless_of_flat F.prop.1) (contract_loopless_of_flat G.prop.1) (k - a.val)
        rw [hr.2, hc.1]
    have hm := matroidCyclicLayerRecurrence M hML hME k
    have hN := matroidCyclicLayerRecurrence N hNL hNE k
    rw [hcard, hsum, hN] at hm
    have hcounts := (Nat.add_right_cancel hm).symm
    have hr := congrArg ENat.toNat e.eRank_eq
    by_cases hk : k ≤ M.eRank.toNat
    · rw [cyclicSpanningLayerCount_eq_zero_of_le_rank M hML hME hk,
        cyclicSpanningLayerCount_eq_zero_of_le_rank N hNL hNE (hr ▸ hk)] at hcounts ⊢
      exact ⟨by simpa only [add_zero] using hcounts, rfl⟩
    · have hk' : M.eRank.toNat < k := Nat.lt_of_not_ge hk
      rw [independentLayerCount_eq_zero_of_rank_lt M hk',
        independentLayerCount_eq_zero_of_rank_lt N (hr ▸ hk')] at hcounts ⊢
      exact ⟨rfl, by simpa only [zero_add] using hcounts⟩

/-- Two loopless matroids with isomorphic cyclic-flat configurations have
equal independent-set counts and equal cyclic spanning counts in every size. -/
theorem MatroidCyclicFlatConfigIso.loopless_layerCounts_eq {α β : Type*}
    [Fintype α] [Fintype β] {M : Matroid α} {N : Matroid β}
    (e : MatroidCyclicFlatConfigIso M N) (hM : M.Loopless) (hN : N.Loopless) (k : ℕ) :
    matroidIndependentLayerCount M k = matroidIndependentLayerCount N k ∧
      matroidCyclicSpanningLayerCount M k = matroidCyclicSpanningLayerCount N k :=
  cyclicLayerCounts_eq_of_size M.E.ncard M N rfl e hM hN k

private theorem contract_loops_indep_iff {α : Type*} (M : Matroid α) (I : Set α) :
    (M ／ M.loops).Indep I ↔ M.Indep I := by
  have hb : M.IsBasis ∅ M.loops :=
    M.empty_indep.isBasis_of_subset_of_subset_closure (Set.empty_subset _) (by
      rw [Matroid.closure_empty])
  rw [hb.contract_indep_iff, Set.union_empty]
  exact ⟨And.left, fun h => ⟨h, h.disjoint_loops.symm⟩⟩

private theorem independentLayerCount_contract_loops {α : Type*} [Fintype α]
    (M : Matroid α) (k : ℕ) :
    matroidIndependentLayerCount (M ／ M.loops) k = matroidIndependentLayerCount M k := by
  unfold matroidIndependentLayerCount
  congr 1
  ext I
  simp only [mem_matroidIndependentLayerFinsets, contract_loops_indep_iff]

private theorem loops_subset_cyclicFlat {α : Type*} (M : Matroid α)
    (F : {F // matroidIsCyclicFlat M F}) : M.loops ⊆ F.val := by
  calc M.loops = M.closure ∅ := (M.closure_empty).symm
    _ ⊆ M.closure F.val := M.closure_mono (Set.empty_subset _)
    _ = F.val := F.prop.1.closure

private theorem cyclicFlatConfig_loops_eq {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidCyclicFlatConfigIso M N) :
    e.toOrderIso ⟨M.loops, matroidIsCyclicFlat_loops M⟩ = ⟨N.loops, matroidIsCyclicFlat_loops N⟩ := by
  apply le_antisymm
  · obtain ⟨F, hF⟩ := e.toOrderIso.surjective ⟨N.loops, matroidIsCyclicFlat_loops N⟩
    rw [← hF]
    exact e.toOrderIso.monotone (show ⟨M.loops, matroidIsCyclicFlat_loops M⟩ ≤ F from
      loops_subset_cyclicFlat M F)
  · exact loops_subset_cyclicFlat N _

/-- The cyclic-flat configuration determines independent-set counts in every size,
also for matroids with loops. -/
theorem MatroidCyclicFlatConfigIso.independentLayerCount_eq {α β : Type*}
    [Fintype α] [Fintype β] {M : Matroid α} {N : Matroid β}
    (e : MatroidCyclicFlatConfigIso M N) (k : ℕ) :
    matroidIndependentLayerCount M k = matroidIndependentLayerCount N k := by
  let B : {F // matroidIsCyclicFlat M F} := ⟨M.loops, matroidIsCyclicFlat_loops M⟩
  let C : {F // matroidIsCyclicFlat N F} := ⟨N.loops, matroidIsCyclicFlat_loops N⟩
  have hb : e.toOrderIso B = C := cyclicFlatConfig_loops_eq e
  have hc := e.contract B
  rw [hb] at hc
  have h := (hc.loopless_layerCounts_eq (contract_loopless_of_flat B.prop.1)
    (contract_loopless_of_flat C.prop.1) k).1
  exact (independentLayerCount_contract_loops M k).symm.trans
    (h.trans (independentLayerCount_contract_loops N k))

/-- For an independent set spanning a flat with cyclic core `F`, its portion
inside `F` is a basis, and the rest is an independent flat in the contraction. -/
def matroidIndependentClosureFiberEquiv {α : Type*} (M : Matroid α)
    {F : Set α} (hF : matroidIsCyclicFlat M F) :
    {I : Set α // M.Indep I ∧ matroidCyclicCore M (M.closure I) = F} ≃
      {B : Set α // M.IsBasis B F} × {J : Set α // (M ／ F).Indep J ∧ (M ／ F).IsFlat J} := by
  have split (I : Set α) (hi : M.Indep I) (hc : matroidCyclicCore M (M.closure I) = F) :
      M.IsBasis (I ∩ F) F ∧ I \ F = M.closure I \ F := by
    let X := M.closure I
    let L := (M ↾ X).coloops
    have hX := M.closure_subset_ground I
    have hIX := M.subset_closure I hi.subset_ground
    have hL : L ⊆ X := (M ↾ X).coloops_subset_ground
    have he : X \ L = F := hc
    have hl : X \ F = L := by
      rw [← he, Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right hL]
    have hb := hi.isBasis_closure.isBasis_restrict_of_subset (Set.Subset.rfl (s := X))
    have hLI : L ⊆ I := fun x hx => hb.inter_coloops_subset ⟨hL hx, hx⟩
    have hIF : I ∩ F = I \ L := by
      rw [← he]
      ext x
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hIX h.1, h.2⟩⟩
    have hr : (M ↾ X).closure I = X := by
      rw [M.restrict_closure_eq hIX hX, Set.inter_self]
    have hcl : (M ↾ X).closure (I \ L) = F := by
      rw [(M ↾ X).closure_sdiff_eq_of_subset_coloops I (Set.Subset.rfl (s := L)), hr, he]
    refine ⟨?_, ?_⟩
    · have hB := ((Matroid.restrict_indep_iff.mpr ⟨hi, hIX⟩).subset
          (Set.sdiff_subset : I \ L ⊆ I)).isBasis_closure
      rw [hcl, ← hIF] at hB
      exact ((Matroid.isBasis_restrict_iff hX).mp hB).1
    · rw [hl, ← he]
      ext x
      exact ⟨fun h => by
        by_contra hn
        exact h.2 ⟨hIX h.1, hn⟩, fun h => ⟨hLI h, fun hx => hx.2 h⟩⟩
  have forward (I : Set α) (hi : M.Indep I) (hc : matroidCyclicCore M (M.closure I) = F) :
      (M ／ F).Indep (I \ F) ∧ (M ／ F).IsFlat (I \ F) := by
    rw [(split I hi hc).2]
    exact (matroidFlatCoreFiberEquiv M hF ⟨M.closure I, M.isFlat_closure _, hc⟩).prop
  have backward (B J : Set α) (hb : M.IsBasis B F) (hj : (M ／ F).Indep J)
      (hf : (M ／ F).IsFlat J) :
      M.Indep (B ∪ J) ∧ matroidCyclicCore M (M.closure (B ∪ J)) = F := by
    let X := (matroidFlatCoreFiberEquiv M hF).symm ⟨J, hj, hf⟩
    have hcl : M.closure (F ∪ J) = F ∪ J := X.prop.1.closure
    refine ⟨by simpa only [Set.union_comm B J] using (hb.contract_indep_iff.mp hj).1, ?_⟩
    rw [M.closure_union_congr_left hb.closure_eq_closure, hcl]
    exact X.prop.2
  refine {
    toFun := fun I => ⟨⟨I.val ∩ F, (split I.val I.prop.1 I.prop.2).1⟩,
      ⟨I.val \ F, forward I.val I.prop.1 I.prop.2⟩⟩
    invFun := fun p => ⟨p.1.val ∪ p.2.val, backward _ _ p.1.prop p.2.prop.1 p.2.prop.2⟩
    left_inv := fun I => Subtype.ext (Set.inter_union_sdiff _ _)
    right_inv := ?_ }
  intro p
  have hB := p.1.prop.subset
  have hJ : p.2.val ⊆ M.E \ F := p.2.prop.1.subset_ground
  apply Prod.ext <;> apply Subtype.ext
  · change (p.1.val ∪ p.2.val) ∩ F = p.1.val
    ext x
    exact ⟨fun h => h.1.elim id fun hj => False.elim ((hJ hj).2 h.2),
      fun h => ⟨Or.inl h, hB h⟩⟩
  · change (p.1.val ∪ p.2.val) \ F = p.2.val
    ext x
    exact ⟨fun h => h.1.elim (fun hb => False.elim (h.2 (hB hb))) id,
      fun h => ⟨Or.inr h, (hJ h).2⟩⟩

/-- Count independent flats of cardinality `k`. -/
def matroidIndependentFlatLayerCount {α : Type*} (M : Matroid α) (k : ℕ) : ℕ :=
  Nat.card {J : Set α // M.Indep J ∧ M.IsFlat J ∧ J.ncard = k}

private theorem basis_ncard_eq_rank {α : Type*} {M : Matroid α} {B F : Set α}
    (hB : M.IsBasis B F) : B.ncard = (M ↾ F).eRank.toNat :=
  congrArg ENat.toNat hB.encard_eq_eRk

private theorem basis_card_eq_independentLayer {α : Type*} [Fintype α] (M : Matroid α)
    {F : Set α} (hF : F ⊆ M.E) :
    Nat.card {B : Set α // M.IsBasis B F} =
      matroidIndependentLayerCount (M ↾ F) (M ↾ F).eRank.toNat := by
  rw [← independentLayerCount_eq_setCard]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro B
  refine ⟨fun hb => ⟨Matroid.restrict_indep_iff.mpr ⟨hb.indep, hb.subset⟩,
    basis_ncard_eq_rank hb⟩, ?_⟩
  rintro ⟨hb, hc⟩
  have ⟨hi, hs⟩ := Matroid.restrict_indep_iff.mp hb
  refine (M.isBasis_iff_indep_encard_eq_of_finite (Set.toFinite B) hF).mpr ⟨hs, hi, ?_⟩
  have hr := matroidRank_natCast (M ↾ F)
  rw [(Set.toFinite B).encard_eq_coe]
  change ((B.ncard : ℕ) : ℕ∞) = M.eRk F
  rw [hc]
  exact hr

private def independentClosureTag {α : Type*} (M : Matroid α) {k : ℕ}
    (I : {I : Set α // M.Indep I ∧ I.ncard = k}) :
    {F : Set α // matroidIsCyclicFlat M F} :=
  ⟨matroidCyclicCore M (M.closure I.val),
    matroidIsCyclicFlat_cyclicCore_of_flat (M.isFlat_closure _)⟩

/-- The contribution of a cyclic flat to the independent sets in layer `k`. -/
def matroidIndependentClosureLayerTerm {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) (F : Set α) :
    ℕ :=
  if (M ↾ F).eRank.toNat ≤ k then
    matroidIndependentLayerCount (M ↾ F) (M ↾ F).eRank.toNat *
      matroidIndependentFlatLayerCount (M ／ F) (k - (M ↾ F).eRank.toNat)
  else 0

private theorem independentClosureFiber_card {α : Type*} [Fintype α]
    (M : Matroid α) (k : ℕ) (F : {F : Set α // matroidIsCyclicFlat M F}) :
    Nat.card {I : {I : Set α // M.Indep I ∧ I.ncard = k} // independentClosureTag M I = F} =
      matroidIndependentClosureLayerTerm M k F.val := by
  unfold matroidIndependentClosureLayerTerm
  let e := matroidIndependentClosureFiberEquiv M F.prop
  let r := (M ↾ F.val).eRank.toNat
  have hsize (I : {I : Set α // M.Indep I ∧ matroidCyclicCore M (M.closure I) = F.val}) :
      r + (e I).2.val.ncard = I.val.ncard := by
    change (M ↾ F.val).eRank.toNat + (I.val \ F.val).ncard = I.val.ncard
    rw [← basis_ncard_eq_rank (e I).1.prop]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)
  have he : {I : {I : Set α // M.Indep I ∧ I.ncard = k} // independentClosureTag M I = F} ≃
      {I : {I : Set α // M.Indep I ∧ matroidCyclicCore M (M.closure I) = F.val} //
        I.val.ncard = k} :=
    { toFun := fun I => ⟨⟨I.val.val, I.val.prop.1, congrArg Subtype.val I.prop⟩, I.val.prop.2⟩
      invFun := fun I => ⟨⟨I.val.val, I.val.prop.1, I.prop⟩, Subtype.ext I.val.prop.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr he]
  by_cases hr : r ≤ k
  · rw [ite_eq_left hr, ← basis_card_eq_independentLayer M F.prop.1.subset_ground]
    let eqv := e.subtypeEquiv (p := fun I => I.val.ncard = k)
      (q := fun p => p.2.val.ncard = k - r) (fun I => by
        have h := hsize I
        omega)
    rw [Nat.card_congr eqv]
    let prod : {p : {B : Set α // M.IsBasis B F.val} ×
          {J : Set α // (M ／ F.val).Indep J ∧ (M ／ F.val).IsFlat J} //
          p.2.val.ncard = k - r} ≃
        {B : Set α // M.IsBasis B F.val} ×
          {J : Set α // (M ／ F.val).Indep J ∧ (M ／ F.val).IsFlat J ∧ J.ncard = k - r} :=
      { toFun := fun p => ⟨p.val.1, ⟨p.val.2.val, p.val.2.prop.1, p.val.2.prop.2, p.prop⟩⟩
        invFun := fun p => ⟨⟨p.1, ⟨p.2.val, p.2.prop.1, p.2.prop.2.1⟩⟩, p.2.prop.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr prod, Nat.card_prod, matroidIndependentFlatLayerCount]
  · rw [ite_eq_right hr]
    have : IsEmpty {I : {I : Set α // M.Indep I ∧ matroidCyclicCore M (M.closure I) = F.val} //
        I.val.ncard = k} := ⟨fun I => by have h := hsize I.val; omega⟩
    exact Nat.card_of_isEmpty

/-- Count independent sets by the cyclic core of their closure. Each term
uses bases of a restriction and independent flats of the contraction. -/
theorem matroidIndependentLayer_eq_sum_independentFlatLayers {α : Type*} [Fintype α]
    (M : Matroid α) (k : ℕ) :
    matroidIndependentLayerCount M k =
      ∑ F : {F : Set α // matroidIsCyclicFlat M F}, matroidIndependentClosureLayerTerm M k F.val := by
  rw [← independentLayerCount_eq_setCard, ← Nat.card_congr (Equiv.sigmaFiberEquiv
    (independentClosureTag M (k := k))), Nat.card_sigma]
  exact Finset.sum_congr rfl fun F _ => independentClosureFiber_card M k F

private theorem independentFlatLayerCount_of_loops_ne_empty {α : Type*}
    (M : Matroid α) (h : M.loops ≠ ∅) (k : ℕ) :
    matroidIndependentFlatLayerCount M k = 0 := by
  unfold matroidIndependentFlatLayerCount
  have : IsEmpty {J : Set α // M.Indep J ∧ M.IsFlat J ∧ J.ncard = k} := ⟨fun J => by
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
    exact Set.disjoint_left.mp J.prop.1.disjoint_loops (J.prop.2.1.loops_subset hx) hx⟩
  exact Nat.card_of_isEmpty

private theorem independentClosureTerm_empty {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    matroidIndependentClosureLayerTerm M k ∅ = matroidIndependentFlatLayerCount M k := by
  have hb := independentLayerCount_emptyGround (M ↾ ∅) rfl 0
  simp only [matroidIndependentClosureLayerTerm, Matroid.restrict_empty, Matroid.eRank_emptyOn, ENat.toNat_zero,
    Nat.zero_le, ite_true, Nat.sub_zero, Matroid.contract_empty]
  rw [← Matroid.restrict_empty M, hb]
  simp

private theorem independentFlatLayerCounts_eq_of_size {α β : Type*} [Fintype α] [Fintype β] (n : ℕ) :
    ∀ (M : Matroid α) (N : Matroid β), M.E.ncard = n →
      MatroidCyclicFlatConfigIso M N → ∀ k,
      matroidIndependentFlatLayerCount M k = matroidIndependentFlatLayerCount N k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M N hn e k
    let B : {F // matroidIsCyclicFlat M F} := ⟨M.loops, matroidIsCyclicFlat_loops M⟩
    let C : {F // matroidIsCyclicFlat N F} := ⟨N.loops, matroidIsCyclicFlat_loops N⟩
    have hBC : e.toOrderIso B = C := cyclicFlatConfig_loops_eq e
    have hloops : M.loops.ncard = N.loops.ncard := by
      have h := e.card_eq B
      rw [hBC] at h
      exact congrArg ENat.toNat h
    have hl : M.loops = ∅ ↔ N.loops = ∅ := by
      rw [← Set.ncard_eq_zero (Set.toFinite M.loops), ← Set.ncard_eq_zero (Set.toFinite N.loops), hloops]
    by_cases hM : M.loops = ∅
    · have hN := hl.mp hM
      have hm := matroidIndependentLayer_eq_sum_independentFlatLayers M k
      have hng := matroidIndependentLayer_eq_sum_independentFlatLayers N k
      rw [← Finset.sum_erase_add Finset.univ
        (fun F : {F // matroidIsCyclicFlat M F} => matroidIndependentClosureLayerTerm M k F.val)
        (Finset.mem_univ B)] at hm
      rw [← Finset.sum_erase_add Finset.univ
        (fun F : {F // matroidIsCyclicFlat N F} => matroidIndependentClosureLayerTerm N k F.val)
        (Finset.mem_univ C)] at hng
      have hB : matroidIndependentClosureLayerTerm M k B.val = matroidIndependentFlatLayerCount M k := by
        change matroidIndependentClosureLayerTerm M k M.loops = _
        rw [hM, independentClosureTerm_empty]
      have hC : matroidIndependentClosureLayerTerm N k C.val = matroidIndependentFlatLayerCount N k := by
        change matroidIndependentClosureLayerTerm N k N.loops = _
        rw [hN, independentClosureTerm_empty]
      have hmem (F : {F // matroidIsCyclicFlat M F}) :
          e.toOrderIso F ∈ Finset.univ.erase C ↔ F ∈ Finset.univ.erase B := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ← hBC]
        exact not_congr e.toOrderIso.injective.eq_iff
      have hsum : (∑ F ∈ Finset.univ.erase B, matroidIndependentClosureLayerTerm M k F.val) =
          ∑ G ∈ Finset.univ.erase C, matroidIndependentClosureLayerTerm N k G.val := by
        apply Finset.sum_bij (fun F _ => e.toOrderIso F)
        · exact fun F hF => (hmem F).mpr hF
        · exact fun _ _ _ _ h => e.toOrderIso.injective h
        · intro G hG
          obtain ⟨F, rfl⟩ := e.toOrderIso.surjective G
          exact ⟨F, (hmem F).mp hG, rfl⟩
        · intro F hF
          have hne : F.val ≠ ∅ := fun he => (Finset.mem_erase.mp hF).1 (Subtype.ext (he.trans hM.symm))
          have hlt : (M ／ F.val).E.ncard < n :=
            (contract_ground_ncard_lt_of_nonempty M F.prop.1.subset_ground hne).trans_eq hn
          let G := e.toOrderIso F
          let r := (M ↾ F.val).eRank.toNat
          have hr : r = (N ↾ G.val).eRank.toNat := congrArg ENat.toNat (e.restrict F).eRank_eq
          have hi := (e.restrict F).independentLayerCount_eq r
          have hf := ih _ hlt (M ／ F.val) (N ／ G.val) rfl (e.contract F) (k - r)
          unfold matroidIndependentClosureLayerTerm
          rw [← hr, hi, hf]
      rw [hsum, hB, e.independentLayerCount_eq k, hng, hC] at hm
      exact (Nat.add_left_cancel hm).symm
    · rw [independentFlatLayerCount_of_loops_ne_empty M hM,
        independentFlatLayerCount_of_loops_ne_empty N (fun h => hM (hl.mpr h))]

/-- The cyclic-flat configuration determines the number of independent flats of every size. -/
theorem MatroidCyclicFlatConfigIso.independentFlatLayerCount_eq {α β : Type*}
    [Fintype α] [Fintype β] {M : Matroid α} {N : Matroid β}
    (e : MatroidCyclicFlatConfigIso M N) (k : ℕ) :
    matroidIndependentFlatLayerCount M k = matroidIndependentFlatLayerCount N k :=
  independentFlatLayerCounts_eq_of_size M.E.ncard M N rfl e k

end

end DaisyRips
