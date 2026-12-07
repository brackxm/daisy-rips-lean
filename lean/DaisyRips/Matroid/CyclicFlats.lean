/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Order
import Mathlib.Combinatorics.Matroid.Rank.ENat

open Set
open scoped Classical Matroid

namespace DaisyRips

/-- A set is cyclic when each of its elements lies in a circuit contained in the set. -/
def matroidIsCyclic {α : Type*} (M : Matroid α) (X : Set α) : Prop :=
  ∀ e ∈ X, ∃ C ⊆ X, M.IsCircuit C ∧ e ∈ C

/-- A cyclic flat is a closed union of circuits. -/
def matroidIsCyclicFlat {α : Type*} (M : Matroid α) (F : Set α) : Prop :=
  M.IsFlat F ∧ matroidIsCyclic M F

/-- The cyclic part of a ground subset, obtained by removing the coloops of its restriction. -/
def matroidCyclicCore {α : Type*} (M : Matroid α) (X : Set α) : Set α :=
  X \ (M ↾ X).coloops

theorem matroidIsCyclic_subset_ground {α : Type*} {M : Matroid α} {X : Set α}
    (hX : matroidIsCyclic M X) : X ⊆ M.E := by
  intro e he
  obtain ⟨C, _, hC, heC⟩ := hX e he
  exact hC.subset_ground heC

theorem mem_matroidCyclicCore_iff {α : Type*} {M : Matroid α} {X : Set α}
    (hX : X ⊆ M.E) (e : α) :
    e ∈ matroidCyclicCore M X ↔ ∃ C ⊆ X, M.IsCircuit C ∧ e ∈ C := by
  constructor
  · rintro ⟨heX, heColoop⟩
    have heR : e ∈ (M ↾ X).E := heX
    by_contra! h
    apply heColoop
    exact (Matroid.isColoop_iff_forall_notMem_isCircuit heR).mpr fun C hC =>
      let hC' := (Matroid.restrict_isCircuit_iff hX).mp hC
      h C hC'.2 hC'.1
  · rintro ⟨C, hCX, hC, heC⟩
    exact ⟨hCX heC, fun h =>
      Matroid.IsColoop.notMem_isCircuit h (hC.isCircuit_restrict_of_subset hCX) heC⟩

theorem matroidIsCyclic_matroidCyclicCore {α : Type*} (M : Matroid α) {X : Set α}
    (hX : X ⊆ M.E) : matroidIsCyclic M (matroidCyclicCore M X) := by
  intro e he
  obtain ⟨C, hCX, hC, heC⟩ := (mem_matroidCyclicCore_iff hX e).mp he
  exact ⟨C, fun a ha => (mem_matroidCyclicCore_iff hX a).mpr ⟨C, hCX, hC, ha⟩, hC, heC⟩

theorem matroidIsCyclic_subset_cyclicCore {α : Type*} {M : Matroid α} {A X : Set α}
    (hA : matroidIsCyclic M A) (hAX : A ⊆ X) (hX : X ⊆ M.E) :
    A ⊆ matroidCyclicCore M X := by
  intro e he
  obtain ⟨C, hC, hCirc, heC⟩ := hA e he
  exact (mem_matroidCyclicCore_iff hX e).mpr ⟨C, hC.trans hAX, hCirc, heC⟩

theorem matroidCyclicCore_mono {α : Type*} (M : Matroid α) {X Y : Set α}
    (hXY : X ⊆ Y) (hY : Y ⊆ M.E) : matroidCyclicCore M X ⊆ matroidCyclicCore M Y :=
  matroidIsCyclic_subset_cyclicCore (matroidIsCyclic_matroidCyclicCore M (hXY.trans hY))
    (Set.sdiff_subset.trans hXY) hY

theorem matroidIsCyclic_iff_cyclicCore_eq {α : Type*} {M : Matroid α} {X : Set α}
    (hX : X ⊆ M.E) : matroidIsCyclic M X ↔ matroidCyclicCore M X = X := by
  refine ⟨fun h => Set.sdiff_subset.antisymm
    (matroidIsCyclic_subset_cyclicCore h Subset.rfl hX), ?_⟩
  intro h
  exact h ▸ matroidIsCyclic_matroidCyclicCore M hX

theorem matroidIsCyclic_union {α : Type*} {M : Matroid α} {X Y : Set α}
    (hX : matroidIsCyclic M X) (hY : matroidIsCyclic M Y) : matroidIsCyclic M (X ∪ Y) := by
  intro e he
  rcases he with he | he
  · obtain ⟨C, hC, hCirc, heC⟩ := hX e he
    exact ⟨C, hC.trans Set.subset_union_left, hCirc, heC⟩
  · obtain ⟨C, hC, hCirc, heC⟩ := hY e he
    exact ⟨C, hC.trans Set.subset_union_right, hCirc, heC⟩

theorem matroidIsCyclic_closure {α : Type*} {M : Matroid α} {X : Set α}
    (hX : matroidIsCyclic M X) : matroidIsCyclic M (M.closure X) := by
  intro e he
  by_cases heX : e ∈ X
  · obtain ⟨C, hCX, hC, heC⟩ := hX e heX
    exact ⟨C, hCX.trans (M.subset_closure _ (matroidIsCyclic_subset_ground hX)), hC, heC⟩
  · obtain ⟨C, hCX, hC, heC⟩ := (Matroid.mem_closure_iff_exists_isCircuit heX).mp he
    exact ⟨C, hCX.trans (Set.insert_subset he (M.subset_closure _ (matroidIsCyclic_subset_ground hX))),
      hC, heC⟩

/-- Closing the cyclic core adds no further elements of the original set. -/
theorem inter_closure_matroidCyclicCore {α : Type*} (M : Matroid α) {X : Set α}
    (hX : X ⊆ M.E) : X ∩ M.closure (matroidCyclicCore M X) = matroidCyclicCore M X := by
  apply Set.Subset.antisymm
  · rintro e ⟨heX, heCl⟩
    refine ⟨heX, fun heCol => ?_⟩
    have hsub : matroidCyclicCore M X ⊆ X \ {e} := by
      intro a ha
      refine ⟨ha.1, ?_⟩
      rintro rfl
      exact ha.2 heCol
    exact ((Matroid.restrict_isColoop_iff hX).mp heCol).1 (M.closure_mono hsub heCl)
  · intro e he
    exact ⟨he.1, M.subset_closure _ (Set.sdiff_subset.trans hX) he⟩

theorem matroidIsCyclicFlat_cyclicCore_of_flat {α : Type*} {M : Matroid α} {X : Set α}
    (hX : M.IsFlat X) : matroidIsCyclicFlat M (matroidCyclicCore M X) := by
  refine ⟨Matroid.isFlat_iff_closure_eq.mpr ?_, matroidIsCyclic_matroidCyclicCore M hX.subset_ground⟩
  have hs : M.closure (matroidCyclicCore M X) ⊆ X :=
    (M.closure_mono (show matroidCyclicCore M X ⊆ X from Set.sdiff_subset)).trans_eq hX.closure
  exact (Set.inter_eq_self_of_subset_right hs).symm.trans
    (inter_closure_matroidCyclicCore M hX.subset_ground)

/-- The cyclic-flat join is the closure of the union. -/
theorem matroidIsCyclicFlat_closure_union {α : Type*} {M : Matroid α} {F H : Set α}
    (hF : matroidIsCyclicFlat M F) (hH : matroidIsCyclicFlat M H) :
    matroidIsCyclicFlat M (M.closure (F ∪ H)) :=
  ⟨M.isFlat_closure _, matroidIsCyclic_closure (matroidIsCyclic_union hF.2 hH.2)⟩

/-- Cyclic flats of a minor lift monotonically to cyclic flats of the original
matroid. Intersecting the lift with the minor ground recovers the given flat. -/
theorem matroidCyclicFlats_lift_of_minor {α : Type*} {M N : Matroid α} (h : N ≤m M) :
    ∃ f : Set α → Set α,
      MonotoneOn f {F | matroidIsCyclicFlat N F} ∧
      ∀ F, matroidIsCyclicFlat N F → matroidIsCyclicFlat M (f F) ∧ f F ∩ N.E = F := by
  obtain ⟨C, D, hCE, _, _, rfl⟩ := h.exists_eq_contract_delete_disjoint
  let N := M ／ C ＼ D
  have ground (F : Set α) (hF : matroidIsCyclicFlat N F) : F ∪ C ⊆ M.E :=
    Set.union_subset (hF.1.subset_ground.trans (Set.sdiff_subset.trans Set.sdiff_subset)) hCE
  refine ⟨fun F => M.closure (matroidCyclicCore M (F ∪ C)), ?_, ?_⟩
  · intro F hF G hG hFG
    exact M.closure_mono (matroidCyclicCore_mono M (Set.union_subset_union_left _ hFG) (ground G hG))
  intro F hF
  have hcore := matroidIsCyclic_matroidCyclicCore M (ground F hF)
  refine ⟨⟨M.isFlat_closure _, matroidIsCyclic_closure hcore⟩, ?_⟩
  have hsub : F ⊆ matroidCyclicCore M (F ∪ C) := by
    intro x hx
    obtain ⟨K, hKF, hK, hxK⟩ := hF.2 x hx
    obtain ⟨L, hL, hKL, hLK⟩ := hK.of_delete.exists_subset_isCircuit_of_contract
    exact (mem_matroidCyclicCore_iff (ground F hF) x).mpr
      ⟨L, hLK.trans (Set.union_subset_union_left _ hKF), hL, hKL hxK⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxE⟩
    have hcl := M.closure_mono (show matroidCyclicCore M (F ∪ C) ⊆ F ∪ C from Set.sdiff_subset) hx
    have h' : x ∈ N.closure F := by
      change x ∈ (M ／ C ＼ D).closure F
      have hFsub : F ⊆ (M ／ C).E \ D := hF.1.subset_ground
      rw [Matroid.delete_eq_restrict, (M ／ C).restrict_closure_eq
        hFsub Set.sdiff_subset, Matroid.contract_closure_eq]
      exact ⟨⟨hcl, hxE.1.2⟩, hxE⟩
    exact hF.1.closure ▸ h'
  · intro x hx
    exact ⟨M.subset_closure _ (matroidIsCyclic_subset_ground hcore) (hsub hx),
      hF.1.subset_ground hx⟩

private theorem matroid_rank_remove_coloops {α : Type*} (N : Matroid α) :
    N.eRk (N.E \ N.coloops) + N.coloops.encard = N.eRank := by
  obtain ⟨B, hB⟩ := N.exists_isBase
  have hBasis : N.IsBasis (B \ N.coloops) (N.E \ N.coloops) := by
    apply (hB.indep.subset Set.sdiff_subset).isBasis_of_subset_of_subset_closure
      (Set.sdiff_subset_sdiff_left hB.subset_ground)
    rw [N.closure_sdiff_eq_of_subset_coloops _ Subset.rfl, hB.closure_eq]
  rw [← hBasis.encard_eq_eRk, ← hB.encard_eq_eRank,
    Set.encard_sdiff_add_encard_of_subset hB.coloops_subset]

/-- Removing the coloops of a restriction decreases its rank by their cardinality. -/
theorem matroidCyclicCore_rank_add_coloops {α : Type*} (M : Matroid α) (X : Set α) :
    M.eRk (matroidCyclicCore M X) + (M ↾ X).coloops.encard = M.eRk X := by
  have h := matroid_rank_remove_coloops (M ↾ X)
  rw [← (M ↾ X).eRk_ground, Matroid.restrict_ground_eq, M.restrict_eRk_eq Subset.rfl,
    M.restrict_eRk_eq Set.sdiff_subset] at h
  exact h

theorem matroid_eRk_le_cyclicFlat_expression {α : Type*} (M : Matroid α) (X F : Set α) :
    M.eRk X ≤ M.eRk F + (X \ F).encard := by
  calc
    M.eRk X ≤ M.eRk (X ∩ F) + M.eRk (X \ F) := M.eRk_le_eRk_inter_add_eRk_sdiff X F
    _ ≤ _ := add_le_add (M.eRk_mono Set.inter_subset_right) (M.eRk_le_encard _)

/-- The cyclic flat obtained from a subset is the closure of its cyclic core. -/
def matroidCyclicFlatOfSubset {α : Type*} (M : Matroid α) (X : Set α) : Set α :=
  M.closure (matroidCyclicCore M X)

theorem matroidIsCyclicFlat_cyclicFlatOfSubset {α : Type*} (M : Matroid α)
    {X : Set α} (hX : X ⊆ M.E) : matroidIsCyclicFlat M (matroidCyclicFlatOfSubset M X) :=
  ⟨M.isFlat_closure _, matroidIsCyclic_closure (matroidIsCyclic_matroidCyclicCore M hX)⟩

private theorem sdiff_cyclicFlatOfSubset_eq_coloops {α : Type*} (M : Matroid α)
    {X : Set α} (hX : X ⊆ M.E) : X \ matroidCyclicFlatOfSubset M X = (M ↾ X).coloops := by
  have hcol : (M ↾ X).coloops ⊆ X := (M ↾ X).coloops_subset_ground
  have hcore := inter_closure_matroidCyclicCore M hX
  change X ∩ matroidCyclicFlatOfSubset M X = X \ (M ↾ X).coloops at hcore
  calc
    X \ matroidCyclicFlatOfSubset M X = X \ (X ∩ matroidCyclicFlatOfSubset M X) := by
      ext e
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    _ = _ := by rw [hcore, Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right hcol]

/-- The cardinality splits between the cyclic part and the contracted part. -/
theorem matroidCyclicFlatOfSubset_encard_decomposition {α : Type*} (M : Matroid α)
    {X : Set α} (hX : X ⊆ M.E) :
    (X \ matroidCyclicFlatOfSubset M X).encard + (matroidCyclicCore M X).encard = X.encard := by
  rw [← inter_closure_matroidCyclicCore M hX]
  exact Set.encard_sdiff_add_encard_inter X (matroidCyclicFlatOfSubset M X)

/-- The rank bound is attained at the closure of the cyclic core. -/
theorem matroid_eRk_eq_cyclicFlatOfSubset_expression {α : Type*} (M : Matroid α)
    {X : Set α} (hX : X ⊆ M.E) :
    M.eRk X = M.eRk (matroidCyclicFlatOfSubset M X) +
      (X \ matroidCyclicFlatOfSubset M X).encard := by
  rw [sdiff_cyclicFlatOfSubset_eq_coloops M hX, matroidCyclicFlatOfSubset, M.eRk_closure_eq,
    matroidCyclicCore_rank_add_coloops M X]

/-- The cyclic-flat rank formula, with the witness supplied by the cyclic core. -/
theorem matroid_eRk_eq_iInf_cyclicFlats {α : Type*} (M : Matroid α)
    {X : Set α} (hX : X ⊆ M.E) :
    M.eRk X = ⨅ F : {F : Set α // matroidIsCyclicFlat M F}, M.eRk F.val + (X \ F.val).encard := by
  refine le_antisymm (le_iInf fun F => matroid_eRk_le_cyclicFlat_expression M X F.val) ?_
  rw [matroid_eRk_eq_cyclicFlatOfSubset_expression M hX]
  exact iInf_le (fun F : {F : Set α // matroidIsCyclicFlat M F} =>
    M.eRk F.val + (X \ F.val).encard)
    ⟨matroidCyclicFlatOfSubset M X, matroidIsCyclicFlat_cyclicFlatOfSubset M hX⟩

/-- A finite matroid is determined by its labeled cyclic flats and their ranks. -/
theorem matroid_eq_of_labeled_cyclicFlats {α : Type*} {M N : Matroid α} [M.Finite]
    (hE : M.E = N.E) (hF : ∀ F, matroidIsCyclicFlat M F ↔ matroidIsCyclicFlat N F)
    (hr : ∀ F, matroidIsCyclicFlat M F → M.eRk F = N.eRk F) : M = N := by
  apply Matroid.ext_indep hE
  intro X hXM
  have hXN : X ⊆ N.E := hE ▸ hXM
  have hMX := matroidIsCyclicFlat_cyclicFlatOfSubset M hXM
  have hNX := matroidIsCyclicFlat_cyclicFlatOfSubset N hXN
  have hRank : M.eRk X = N.eRk X := by
    apply le_antisymm
    · rw [matroid_eRk_eq_cyclicFlatOfSubset_expression N hXN, ← hr _ ((hF _).mpr hNX)]
      exact matroid_eRk_le_cyclicFlat_expression M X _
    · rw [matroid_eRk_eq_cyclicFlatOfSubset_expression M hXM, hr _ hMX]
      exact matroid_eRk_le_cyclicFlat_expression N X _
  have hx : X.Finite := M.ground_finite.subset hXM
  rw [M.indep_iff_eRk_eq_encard_of_finite hx, N.indep_iff_eRk_eq_encard_of_finite hx, hRank]

/-- Cyclic sets have no coloops in their restriction. -/
theorem matroidIsCyclic_iff_forall_mem_closure_sdiff {α : Type*} {M : Matroid α}
    {X : Set α} (hX : X ⊆ M.E) :
    matroidIsCyclic M X ↔ ∀ e ∈ X, e ∈ M.closure (X \ {e}) := by
  rw [matroidIsCyclic_iff_cyclicCore_eq hX]
  constructor
  · intro h e he
    have hc : e ∈ matroidCyclicCore M X := h.symm ▸ he
    by_contra hcl
    exact hc.2 ((Matroid.restrict_isColoop_iff hX).mpr ⟨hcl, he⟩)
  · intro h
    refine Set.sdiff_subset.antisymm ?_
    intro e he
    exact ⟨he, fun hc => ((Matroid.restrict_isColoop_iff hX).mp hc).1 (h e he)⟩

theorem matroidIsCyclicFlat_mono_top {α : Type*} {M : Matroid α} {F : Set α}
    (hF : matroidIsCyclicFlat M F) : F ⊆ matroidCyclicCore M M.E :=
  matroidIsCyclic_subset_cyclicCore hF.2 hF.1.subset_ground Subset.rfl

theorem matroidIsCyclicFlat_loops {α : Type*} (M : Matroid α) :
    matroidIsCyclicFlat M M.loops := by
  rw [← M.closure_empty]
  exact ⟨M.isFlat_closure _, matroidIsCyclic_closure (by simp [matroidIsCyclic])⟩

theorem matroidIsCyclicFlat_cyclicCore_ground {α : Type*} (M : Matroid α) :
    matroidIsCyclicFlat M (matroidCyclicCore M M.E) :=
  matroidIsCyclicFlat_cyclicCore_of_flat M.ground_isFlat

/-- The cyclic-flat meet is the cyclic core of the intersection. -/
theorem matroidIsCyclicFlat_cyclicCore_inter {α : Type*} {M : Matroid α} {F H : Set α}
    (hF : matroidIsCyclicFlat M F) (hH : matroidIsCyclicFlat M H) :
    matroidIsCyclicFlat M (matroidCyclicCore M (F ∩ H)) := by
  apply matroidIsCyclicFlat_cyclicCore_of_flat
  apply Matroid.isFlat_iff_closure_eq.mpr
  refine Set.Subset.antisymm (Set.subset_inter ?_ ?_) (M.subset_closure _ ?_)
  · exact (M.closure_mono Set.inter_subset_left).trans_eq hF.1.closure
  · exact (M.closure_mono Set.inter_subset_right).trans_eq hH.1.closure
  · exact Set.inter_subset_left.trans hF.1.subset_ground

/-- The portion outside the cyclic flat is independent after that flat is contracted. -/
theorem matroidCyclicFlatOfSubset_sdiff_indep {α : Type*} (M : Matroid α)
    {X : Set α} (hX : X ⊆ M.E) :
    (M ／ matroidCyclicFlatOfSubset M X).Indep (X \ matroidCyclicFlatOfSubset M X) := by
  let A := matroidCyclicCore M X
  let F := matroidCyclicFlatOfSubset M X
  have hA : A ⊆ X := Set.sdiff_subset
  have hs : X \ F = (M ↾ X).coloops := sdiff_cyclicFlatOfSubset_eq_coloops M hX
  obtain ⟨B, hB⟩ := M.exists_isBasis A (hA.trans hX)
  have hBF : M.IsBasis B F := by
    change M.IsBasis B (M.closure A)
    rw [← hB.closure_eq_closure]
    exact hB.indep.isBasis_closure
  have hBX : (M ↾ X).Indep B := ⟨hB.indep, hB.subset.trans hA⟩
  have hi := (M ↾ X).union_coloops_indep_iff.mpr hBX
  rw [hBF.contract_indep_iff]
  refine ⟨?_, Set.disjoint_sdiff_right⟩
  rw [hs, Set.union_comm]
  exact (Matroid.restrict_indep_iff.mp hi).1

/-- A cyclic spanning part and an independent set in its contraction recover
precisely that part as the cyclic core of their union. -/
theorem matroidCyclicCore_union_of_contract_indep {α : Type*}
    (M : Matroid α) {A I : Set α} (hA : matroidIsCyclic M A)
    (hI : (M ／ M.closure A).Indep I) :
    matroidCyclicCore M (A ∪ I) = A := by
  have hAE := matroidIsCyclic_subset_ground hA
  have hIE : I ⊆ M.E \ M.closure A := hI.subset_ground
  have hE := Set.union_subset hAE (hIE.trans Set.sdiff_subset)
  refine Set.Subset.antisymm ?_ (matroidIsCyclic_subset_cyclicCore hA Set.subset_union_left hE)
  rintro e ⟨heA | heI, heCol⟩
  · exact heA
  · exfalso
    apply heCol
    apply (Matroid.restrict_isColoop_iff hE).mpr
    refine ⟨?_, Or.inr heI⟩
    intro he
    have heA : e ∉ A := fun heA => (hIE heI).2 (M.subset_closure A hAE heA)
    have hnot := hI.notMem_closure_sdiff_of_mem heI
    rw [M.contract_closure_eq] at hnot
    apply hnot
    refine ⟨?_, (hIE heI).2⟩
    rw [M.closure_union_closure_right_eq, Set.union_comm (I \ {e}) A]
    rwa [Set.union_sdiff_distrib, Set.sdiff_singleton_eq_self heA] at he

/-- Flats with cyclic core `F` correspond to independent flats of the contraction by `F`. -/
def matroidFlatCoreFiberEquiv {α : Type*} (M : Matroid α) {F : Set α}
    (hF : matroidIsCyclicFlat M F) :
    {X : Set α // M.IsFlat X ∧ matroidCyclicCore M X = F} ≃
      {J : Set α // (M ／ F).Indep J ∧ (M ／ F).IsFlat J} where
  toFun X := by
    have hFX : F ⊆ X.val := (congrArg (fun S : Set α => S ⊆ X.val) X.prop.2).mp Set.sdiff_subset
    have hC : matroidCyclicFlatOfSubset M X.val = F := by
      rw [matroidCyclicFlatOfSubset, X.prop.2, hF.1.closure]
    have hi := matroidCyclicFlatOfSubset_sdiff_indep M X.prop.1.subset_ground
    rw [hC] at hi
    refine ⟨X.val \ F, hi, Matroid.isFlat_iff_closure_eq.mpr ?_⟩
    rw [M.contract_closure_eq, Set.sdiff_union_of_subset hFX, X.prop.1.closure]
  invFun J := by
    have hJ : J.val ⊆ M.E \ F := J.prop.1.subset_ground
    have hsub : F ⊆ M.closure (J.val ∪ F) := Set.subset_union_right.trans
      (M.subset_closure _ (Set.union_subset (hJ.trans Set.sdiff_subset) hF.1.subset_ground))
    have hcl := Set.sdiff_union_of_subset hsub
    rw [← M.contract_closure_eq, J.prop.2.closure] at hcl
    refine ⟨F ∪ J.val, Matroid.isFlat_iff_closure_eq.mpr ?_, ?_⟩
    · simpa only [Set.union_comm F J.val] using hcl.symm
    · apply matroidCyclicCore_union_of_contract_indep M hF.2
      rw [hF.1.closure]
      exact J.prop.1
  left_inv X := by
    apply Subtype.ext
    have hFX : F ⊆ X.val := (congrArg (fun S : Set α => S ⊆ X.val) X.prop.2).mp Set.sdiff_subset
    change F ∪ (X.val \ F) = X.val
    rw [Set.union_comm, Set.sdiff_union_of_subset hFX]
  right_inv J := by
    apply Subtype.ext
    have hJ : J.val ⊆ M.E \ F := J.prop.1.subset_ground
    change (F ∪ J.val) \ F = J.val
    rw [Set.union_sdiff_distrib, Set.sdiff_self, Set.empty_union]
    exact sdiff_eq_self_iff_disjoint.mpr (Set.disjoint_sdiff_right.mono_right hJ)

/-- For a fixed cyclic flat, its fiber consists of a cyclic spanning subset
together with an independent subset of the contraction. -/
def matroidCyclicFlatFiberEquiv {α : Type*} (M : Matroid α)
    (F : Set α) :
    {X : Set α // X ⊆ M.E ∧ matroidCyclicFlatOfSubset M X = F} ≃
      {A : Set α // matroidIsCyclic M A ∧ M.closure A = F} ×
        {I : Set α // (M ／ F).Indep I} where
  toFun X := ⟨⟨matroidCyclicCore M X.val, matroidIsCyclic_matroidCyclicCore M X.prop.1, X.prop.2⟩,
    ⟨X.val \ F, by
      exact (congrArg (fun T => (M ／ T).Indep (X.val \ T)) X.prop.2).mp
        (matroidCyclicFlatOfSubset_sdiff_indep M X.prop.1)⟩⟩
  invFun x := ⟨x.1.val ∪ x.2.val, by
    refine ⟨Set.union_subset (matroidIsCyclic_subset_ground x.1.prop.1)
      (x.2.prop.subset_ground.trans (Matroid.contract_ground M F ▸ Set.sdiff_subset)), ?_⟩
    have hi : (M ／ M.closure x.1.val).Indep x.2.val := x.1.prop.2.symm ▸ x.2.prop
    rw [matroidCyclicFlatOfSubset, matroidCyclicCore_union_of_contract_indep M x.1.prop.1 hi, x.1.prop.2]⟩
  left_inv X := by
    apply Subtype.ext
    have h : X.val ∩ F = matroidCyclicCore M X.val :=
      (congrArg (X.val ∩ ·) X.prop.2.symm).trans
        (inter_closure_matroidCyclicCore M X.prop.1)
    change matroidCyclicCore M X.val ∪ (X.val \ F) = X.val
    rw [← h, Set.inter_union_sdiff]
  right_inv x := by
    have hi : (M ／ M.closure x.1.val).Indep x.2.val := x.1.prop.2.symm ▸ x.2.prop
    refine Prod.ext (Subtype.ext (matroidCyclicCore_union_of_contract_indep M x.1.prop.1 hi))
      (Subtype.ext ?_)
    change (x.1.val ∪ x.2.val) \ F = x.2.val
    have hAF : x.1.val ⊆ F :=
      (M.subset_closure _ (matroidIsCyclic_subset_ground x.1.prop.1)).trans_eq x.1.prop.2
    have hIF : x.2.val ⊆ M.E \ F := x.2.prop.subset_ground
    rw [Set.union_sdiff_distrib, Set.sdiff_eq_empty.mpr hAF, Set.empty_union]
    exact sdiff_eq_self_iff_disjoint.mpr (Set.disjoint_sdiff_right.mono_right hIF)

/-- The number of subsets assigned to a cyclic flat factors into the two
counts in its decomposition. -/
theorem matroidCyclicFlatFiber_card {α : Type*} (M : Matroid α) (F : Set α) :
    Nat.card {X : Set α // X ⊆ M.E ∧ matroidCyclicFlatOfSubset M X = F} =
      Nat.card {A : Set α // matroidIsCyclic M A ∧ M.closure A = F} *
        Nat.card {I : Set α // (M ／ F).Indep I} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (matroidCyclicFlatFiberEquiv M F)

/-- Cyclic subsets within a restriction and within the original matroid agree. -/
theorem matroidIsCyclic_restrict_iff {α : Type*} {M : Matroid α} {A R : Set α}
    (hR : R ⊆ M.E) (hAR : A ⊆ R) :
    matroidIsCyclic (M ↾ R) A ↔ matroidIsCyclic M A := by
  constructor
  · intro h e he
    obtain ⟨C, hC, hCirc, heC⟩ := h e he
    exact ⟨C, hC, (Matroid.restrict_isCircuit_iff hR).mp hCirc |>.1, heC⟩
  · intro h e he
    obtain ⟨C, hC, hCirc, heC⟩ := h e he
    exact ⟨C, hC, hCirc.isCircuit_restrict_of_subset (hC.trans hAR), heC⟩

theorem matroidIsCyclicFlat_restrict_iff {α : Type*} {M : Matroid α} {A R : Set α}
    (hR : M.IsFlat R) (hAR : A ⊆ R) :
    matroidIsCyclicFlat (M ↾ R) A ↔ matroidIsCyclicFlat M A := by
  have hs : M.closure A ⊆ R := (M.closure_mono hAR).trans_eq hR.closure
  rw [matroidIsCyclicFlat, matroidIsCyclicFlat, matroidIsCyclic_restrict_iff hR.subset_ground hAR,
    Matroid.isFlat_iff_closure_eq, Matroid.isFlat_iff_closure_eq,
    M.restrict_closure_eq hAR hR.subset_ground, Set.inter_eq_self_of_subset_left hs]

/-- Contracting a cyclic set preserves cyclicity for supersets after removing
the contracted elements. -/
theorem matroidIsCyclic_contract_iff {α : Type*} {M : Matroid α} {C F : Set α}
    (hF : matroidIsCyclic M F) (hC : C ⊆ M.E \ F) :
    matroidIsCyclic (M ／ F) C ↔ matroidIsCyclic M (C ∪ F) := by
  have hFE := matroidIsCyclic_subset_ground hF
  have hCF := Set.union_subset (hC.trans Set.sdiff_subset) hFE
  have hcyc := (matroidIsCyclic_iff_forall_mem_closure_sdiff hFE).mp hF
  rw [matroidIsCyclic_iff_forall_mem_closure_sdiff
      (show C ⊆ (M ／ F).E from hC), matroidIsCyclic_iff_forall_mem_closure_sdiff hCF]
  constructor
  · intro h e he
    rcases he with heC | heF
    · have hnot := (hC heC).2
      have hh := h e heC
      rw [M.contract_closure_eq] at hh
      rw [Set.union_sdiff_distrib, Set.sdiff_singleton_eq_self hnot]
      exact hh.1
    · exact M.closure_mono (Set.sdiff_subset_sdiff_left Set.subset_union_right) (hcyc e heF)
  · intro h e he
    have hh := h e (Or.inl he)
    have hnot := (hC he).2
    rw [Set.union_sdiff_distrib, Set.sdiff_singleton_eq_self hnot] at hh
    rw [M.contract_closure_eq]
    exact ⟨hh, hnot⟩

/-- The cyclic flats of the contraction by a cyclic flat are the cyclic flats
above it, with the contracted elements removed. -/
theorem matroidIsCyclicFlat_contract_iff {α : Type*} {M : Matroid α} {C F : Set α}
    (hF : matroidIsCyclicFlat M F) (hC : C ⊆ M.E \ F) :
    matroidIsCyclicFlat (M ／ F) C ↔ matroidIsCyclicFlat M (C ∪ F) := by
  rw [matroidIsCyclicFlat, matroidIsCyclicFlat, matroidIsCyclic_contract_iff hF.2 hC,
    Matroid.isFlat_iff_closure_eq, Matroid.isFlat_iff_closure_eq, M.contract_closure_eq]
  apply and_congr_left'
  have hFC : F ⊆ M.closure (C ∪ F) :=
    M.subset_closure_of_subset Set.subset_union_right
      (Set.union_subset (hC.trans Set.sdiff_subset) hF.1.subset_ground)
  constructor
  · intro h
    calc
      M.closure (C ∪ F) = M.closure (C ∪ F) \ F ∪ F := by
        ext e
        simp only [Set.mem_union, Set.mem_sdiff]
        exact ⟨fun he => (em (e ∈ F)).elim Or.inr (fun hf => Or.inl ⟨he,hf⟩),
          fun he => he.elim And.left (fun hf => hFC hf)⟩
      _ = C ∪ F := by rw [h]
  · intro h
    rw [h]
    ext e
    simp only [Set.mem_sdiff, Set.mem_union]
    exact ⟨fun he => he.1.resolve_right he.2, fun he => ⟨Or.inl he, (hC he).2⟩⟩

theorem matroidIsCyclicFlat_contract_sdiff_iff {α : Type*} {M : Matroid α} {F H : Set α}
    (hF : matroidIsCyclicFlat M F) (hFH : F ⊆ H) (hH : H ⊆ M.E) :
    matroidIsCyclicFlat (M ／ F) (H \ F) ↔ matroidIsCyclicFlat M H := by
  rw [matroidIsCyclicFlat_contract_iff hF (Set.sdiff_subset_sdiff_left hH), Set.sdiff_union_self,
    Set.union_eq_self_of_subset_right hFH]

/-- Rank labels in the cyclic-flat interval for a contraction lose the rank
of the contracted flat. -/
theorem matroid_eRk_contract_sdiff_add {α : Type*} (M : Matroid α) {F H : Set α}
    (hFH : F ⊆ H) (hH : H ⊆ M.E) :
    (M ／ F).eRk (H \ F) + M.eRk F = M.eRk H := by
  obtain ⟨B, hB⟩ := M.exists_isBasis F (hFH.trans hH)
  obtain ⟨D, hD, hDB⟩ := hB.exists_isBasis_inter_eq_of_superset hFH hH
  have hBD : B ⊆ D := hDB ▸ Set.inter_subset_left
  have hDI : M.Indep (D \ F ∪ B) := hD.indep.subset (Set.union_subset Set.sdiff_subset hBD)
  have hc := hD.contract_isBasis hB hDI
  have he : D \ F = D \ B := by rw [← hDB, Set.sdiff_self_inter]
  rw [← hc.encard_eq_eRk, ← hB.encard_eq_eRk, ← hD.encard_eq_eRk, he,
    Set.encard_sdiff_add_encard_of_subset hBD]

/-- Cyclic flats in a flat restriction correspond to the bottom interval. -/
def matroidCyclicFlatRestrictOrderIso {α : Type*} (M : Matroid α)
    (R : Set α) (hR : M.IsFlat R) :
    {A : Set α // matroidIsCyclicFlat (M ↾ R) A} ≃o
      {A : Set α // matroidIsCyclicFlat M A ∧ A ⊆ R} where
  toFun A :=
    let hAR : A.val ⊆ R := A.prop.1.subset_ground
    ⟨A.val, (matroidIsCyclicFlat_restrict_iff hR hAR).mp A.prop, hAR⟩
  invFun A := ⟨A.val, (matroidIsCyclicFlat_restrict_iff hR A.prop.2).mpr A.prop.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Cyclic flats in the contraction by a cyclic flat correspond to the top
interval. The inverse removes the contracted elements. -/
def matroidCyclicFlatContractOrderIso {α : Type*} (M : Matroid α)
    (F : Set α) (hF : matroidIsCyclicFlat M F) :
    {A : Set α // matroidIsCyclicFlat (M ／ F) A} ≃o
      {A : Set α // matroidIsCyclicFlat M A ∧ F ⊆ A} where
  toFun A := ⟨A.val ∪ F, (matroidIsCyclicFlat_contract_iff hF A.prop.1.subset_ground).mp A.prop,
    Set.subset_union_right⟩
  invFun A := ⟨A.val \ F, (matroidIsCyclicFlat_contract_sdiff_iff hF A.prop.2
    A.prop.1.1.subset_ground).mpr A.prop.1⟩
  left_inv A := by
    apply Subtype.ext
    change (A.val ∪ F) \ F = A.val
    rw [Set.union_sdiff_distrib, Set.sdiff_self, Set.union_empty]
    exact sdiff_eq_self_iff_disjoint.mpr (Set.disjoint_sdiff_right.mono_right A.prop.1.subset_ground)
  right_inv A := by
    apply Subtype.ext
    change (A.val \ F) ∪ F = A.val
    rw [Set.sdiff_union_self, Set.union_eq_self_of_subset_right A.prop.2]
  map_rel_iff' := by
    intro A B
    change A.val ∪ F ⊆ B.val ∪ F ↔ A.val ⊆ B.val
    constructor
    · intro h e he
      have hA : A.val ⊆ M.E \ F := A.prop.1.subset_ground
      exact (h (Or.inl he)).resolve_right (hA he).2
    · intro h
      exact Set.union_subset_union_left F h

/-- An isomorphism of cyclic-flat configurations records inclusion, the rank
and size of every cyclic flat, and the size of the whole ground. -/
structure MatroidCyclicFlatConfigIso {α β : Type*} (M : Matroid α) (N : Matroid β) where
  toOrderIso :
    {F : Set α // matroidIsCyclicFlat M F} ≃o {F : Set β // matroidIsCyclicFlat N F}
  rank_eq (F : {F : Set α // matroidIsCyclicFlat M F}) :
    M.eRk F.val = N.eRk (toOrderIso F).val
  card_eq (F : {F : Set α // matroidIsCyclicFlat M F}) :
    F.val.encard = (toOrderIso F).val.encard
  ground_card_eq : M.E.encard = N.E.encard

/-- Reverse an isomorphism of cyclic-flat configurations. -/
def MatroidCyclicFlatConfigIso.symm {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidCyclicFlatConfigIso M N) : MatroidCyclicFlatConfigIso N M where
  toOrderIso := e.toOrderIso.symm
  rank_eq F := by simpa only [OrderIso.apply_symm_apply] using (e.rank_eq (e.toOrderIso.symm F)).symm
  card_eq F := by simpa only [OrderIso.apply_symm_apply] using (e.card_eq (e.toOrderIso.symm F)).symm
  ground_card_eq := e.ground_card_eq.symm

/-- Compose two isomorphisms of cyclic-flat configurations. -/
def MatroidCyclicFlatConfigIso.trans {α β γ : Type*} {M : Matroid α} {N : Matroid β} {P : Matroid γ}
    (e : MatroidCyclicFlatConfigIso M N) (f : MatroidCyclicFlatConfigIso N P) :
    MatroidCyclicFlatConfigIso M P where
  toOrderIso := e.toOrderIso.trans f.toOrderIso
  rank_eq F := (e.rank_eq F).trans (f.rank_eq (e.toOrderIso F))
  card_eq F := (e.card_eq F).trans (f.card_eq (e.toOrderIso F))
  ground_card_eq := e.ground_card_eq.trans f.ground_card_eq

/-- Ambient embeddings carry closures to closures of the images. -/
theorem matroidMapEmbedding_closure_image {α β : Type*} (M : Matroid α) (f : α ↪ β) (X : Set α) :
    (M.mapEmbedding f).closure (f '' X) = f '' M.closure X := by
  rw [Matroid.mapEmbedding, Matroid.map_closure_eq, Set.preimage_image_eq _ f.injective]

private theorem mapEmbedding_cyclicFlat_image_iff {α β : Type*}
    (M : Matroid α) (f : α ↪ β) {X : Set α} (hX : X ⊆ M.E) :
    matroidIsCyclicFlat (M.mapEmbedding f) (f '' X) ↔ matroidIsCyclicFlat M X := by
  have hc : matroidIsCyclic (M.mapEmbedding f) (f '' X) ↔ matroidIsCyclic M X := by
    have him : f '' X ⊆ (M.mapEmbedding f).E := Set.image_mono hX
    rw [matroidIsCyclic_iff_forall_mem_closure_sdiff him, matroidIsCyclic_iff_forall_mem_closure_sdiff hX]
    have hm (x : α) : f x ∈ (M.mapEmbedding f).closure (f '' X \ {f x}) ↔
        x ∈ M.closure (X \ {x}) := by
      rw [← Set.image_singleton, ← Set.image_sdiff f.injective, matroidMapEmbedding_closure_image]
      exact f.injective.mem_set_image
    refine ⟨fun h x hx => (hm x).mp (h (f x) ⟨x, hx, rfl⟩), ?_⟩
    intro h y hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy]
    exact (hm x).mpr (h x hx)
  rw [matroidIsCyclicFlat, matroidIsCyclicFlat, Matroid.isFlat_iff_closure_eq,
    Matroid.isFlat_iff_closure_eq, matroidMapEmbedding_closure_image, f.injective.image_injective.eq_iff, hc]

/-- An injective embedding of the ambient type preserves the cyclic-flat configuration. -/
def matroidCyclicFlatConfigIso_mapEmbedding {α β : Type*} (M : Matroid α) (f : α ↪ β) :
    MatroidCyclicFlatConfigIso M (M.mapEmbedding f) := by
  let N := M.mapEmbedding f
  have hpre (Y : Set β) (hY : N.IsFlat Y) : f ⁻¹' Y ⊆ M.E := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hY.subset_ground hx
    exact f.injective he ▸ hy
  have him (Y : Set β) (hY : N.IsFlat Y) : f '' (f ⁻¹' Y) = Y :=
    Set.image_preimage_eq_of_subset (hY.subset_ground.trans (Set.image_subset_range _ _))
  let i : {X : Set α // matroidIsCyclicFlat M X} ≃o {Y : Set β // matroidIsCyclicFlat N Y} :=
    { toFun := fun X => ⟨f '' X.val, (mapEmbedding_cyclicFlat_image_iff M f X.prop.1.subset_ground).mpr X.prop⟩
      invFun := fun Y => ⟨f ⁻¹' Y.val, (mapEmbedding_cyclicFlat_image_iff M f (hpre Y.val Y.prop.1)).mp
        ((him Y.val Y.prop.1).symm ▸ Y.prop)⟩
      left_inv := fun X => Subtype.ext (Set.preimage_image_eq _ f.injective)
      right_inv := fun Y => Subtype.ext (him Y.val Y.prop.1)
      map_rel_iff' := Set.image_subset_image_iff f.injective }
  exact ⟨i, fun X => (M.eRk_map f.injective.injOn X.prop.1.subset_ground).symm,
    fun X => (f.injective.encard_image X.val).symm, (f.injective.encard_image M.E).symm⟩

/-- Identifying the ambient type with the ground preserves the configuration. -/
def matroidCyclicFlatConfigIso_restrictSubtype {α : Type*} (M : Matroid α) :
    MatroidCyclicFlatConfigIso (M.restrictSubtype M.E) M := by
  let f : M.E ↪ α := Function.Embedding.subtype _
  have h : (M.restrictSubtype M.E).mapEmbedding f = M := M.map_val_restrictSubtype_ground_eq
  exact (congrArg (MatroidCyclicFlatConfigIso (M.restrictSubtype M.E)) h).mp
    (matroidCyclicFlatConfigIso_mapEmbedding (M.restrictSubtype M.E) f)

theorem MatroidCyclicFlatConfigIso.top_eq {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidCyclicFlatConfigIso M N) :
    e.toOrderIso ⟨matroidCyclicCore M M.E, matroidIsCyclicFlat_cyclicCore_ground M⟩ =
      ⟨matroidCyclicCore N N.E, matroidIsCyclicFlat_cyclicCore_ground N⟩ := by
  apply le_antisymm
  · exact matroidIsCyclicFlat_mono_top (e.toOrderIso _).prop
  · obtain ⟨F, hF⟩ := e.toOrderIso.surjective
      ⟨matroidCyclicCore N N.E, matroidIsCyclicFlat_cyclicCore_ground N⟩
    rw [← hF]
    exact e.toOrderIso.monotone (matroidIsCyclicFlat_mono_top F.prop)

private theorem encard_core_ground_add_coloops {α : Type*} (M : Matroid α) :
    (matroidCyclicCore M M.E).encard + M.coloops.encard = M.E.encard := by
  rw [matroidCyclicCore, Matroid.restrict_ground_eq_self]
  exact Set.encard_sdiff_add_encard_of_subset M.coloops_subset_ground

/-- On finite ground, the configuration determines the number of coloops. -/
theorem MatroidCyclicFlatConfigIso.coloops_encard_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (e : MatroidCyclicFlatConfigIso M N) :
    M.coloops.encard = N.coloops.encard := by
  have hc := e.card_eq ⟨matroidCyclicCore M M.E, matroidIsCyclicFlat_cyclicCore_ground M⟩
  rw [e.top_eq] at hc
  change (matroidCyclicCore M M.E).encard = (matroidCyclicCore N N.E).encard at hc
  have hm := encard_core_ground_add_coloops M
  have hn := encard_core_ground_add_coloops N
  rw [hc, e.ground_card_eq, ← hn] at hm
  have hfin : (matroidCyclicCore N N.E).encard ≠ ⊤ :=
    (N.ground_finite.subset Set.sdiff_subset).encard_lt_top.ne
  exact ENat.add_right_injective_of_ne_top hfin hm

theorem MatroidCyclicFlatConfigIso.eRank_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (e : MatroidCyclicFlatConfigIso M N) :
    M.eRank = N.eRank := by
  have hr := e.rank_eq ⟨matroidCyclicCore M M.E, matroidIsCyclicFlat_cyclicCore_ground M⟩
  rw [e.top_eq] at hr
  change M.eRk (matroidCyclicCore M M.E) = N.eRk (matroidCyclicCore N N.E) at hr
  have hm := matroidCyclicCore_rank_add_coloops M M.E
  have hn := matroidCyclicCore_rank_add_coloops N N.E
  rw [Matroid.restrict_ground_eq_self, M.eRk_ground] at hm
  rw [Matroid.restrict_ground_eq_self, N.eRk_ground] at hn
  rw [hr, e.coloops_encard_eq, hn] at hm
  exact hm.symm

private def cyclicFlatIntervalTransport {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidCyclicFlatConfigIso M N) (P : Set α → Prop) (Q : Set β → Prop)
    (h : ∀ F : {F : Set α // matroidIsCyclicFlat M F}, P F.val ↔ Q (e.toOrderIso F).val) :
    {F : Set α // matroidIsCyclicFlat M F ∧ P F} ≃o
      {F : Set β // matroidIsCyclicFlat N F ∧ Q F} where
  toFun F :=
    let G := e.toOrderIso ⟨F.val, F.prop.1⟩
    ⟨G.val, G.prop, (h ⟨F.val, F.prop.1⟩).mp F.prop.2⟩
  invFun F :=
    let G := e.toOrderIso.symm ⟨F.val, F.prop.1⟩
    ⟨G.val, G.prop, (h G).mpr (by
      dsimp only [G]
      rw [OrderIso.apply_symm_apply]
      exact F.prop.2)⟩
  left_inv F := by
    apply Subtype.ext
    let F' : {F : Set α // matroidIsCyclicFlat M F} := ⟨F.val, F.prop.1⟩
    change (e.toOrderIso.symm (e.toOrderIso F')).val = F.val
    rw [OrderIso.symm_apply_apply]
  right_inv F := by
    apply Subtype.ext
    let F' : {F : Set β // matroidIsCyclicFlat N F} := ⟨F.val, F.prop.1⟩
    change (e.toOrderIso (e.toOrderIso.symm F')).val = F.val
    rw [OrderIso.apply_symm_apply]
  map_rel_iff' := e.toOrderIso.le_iff_le

/-- The configuration of a flat restriction is determined by the interval
below its cyclic core and the cardinality of the flat. -/
def MatroidCyclicFlatConfigIso.restrictFlat {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidCyclicFlatConfigIso M N) {X : Set α} {Y : Set β}
    (hX : M.IsFlat X) (hY : N.IsFlat Y)
    (hcore : e.toOrderIso ⟨matroidCyclicCore M X, matroidIsCyclicFlat_cyclicCore_of_flat hX⟩ =
      ⟨matroidCyclicCore N Y, matroidIsCyclicFlat_cyclicCore_of_flat hY⟩)
    (hcard : X.encard = Y.encard) : MatroidCyclicFlatConfigIso (M ↾ X) (N ↾ Y) := by
  let a := matroidCyclicFlatRestrictOrderIso M X hX
  let b := matroidCyclicFlatRestrictOrderIso N Y hY
  let i := cyclicFlatIntervalTransport e (· ⊆ X) (· ⊆ Y) (by
    intro H
    let C : {F // matroidIsCyclicFlat M F} :=
      ⟨matroidCyclicCore M X, matroidIsCyclicFlat_cyclicCore_of_flat hX⟩
    let D : {F // matroidIsCyclicFlat N F} :=
      ⟨matroidCyclicCore N Y, matroidIsCyclicFlat_cyclicCore_of_flat hY⟩
    have hc : e.toOrderIso C = D := hcore
    calc
      H.val ⊆ X ↔ H ≤ C :=
        ⟨fun h => matroidIsCyclic_subset_cyclicCore H.prop.2 h hX.subset_ground,
          fun h => (show H.val ⊆ matroidCyclicCore M X from h).trans Set.sdiff_subset⟩
      _ ↔ e.toOrderIso H ≤ D := by rw [← hc, e.toOrderIso.le_iff_le]
      _ ↔ (e.toOrderIso H).val ⊆ Y :=
        ⟨fun h => (show (e.toOrderIso H).val ⊆ matroidCyclicCore N Y from h).trans Set.sdiff_subset,
          fun h => matroidIsCyclic_subset_cyclicCore (e.toOrderIso H).prop.2 h hY.subset_ground⟩)
  refine ⟨a.trans (i.trans b.symm), ?_, ?_, ?_⟩
  · intro H
    let H' : {H : Set α // matroidIsCyclicFlat M H} := ⟨H.val, (a H).prop.1⟩
    change (M ↾ X).eRk H.val = (N ↾ Y).eRk (e.toOrderIso H').val
    have hMF : H.val ⊆ X := (a H).prop.2
    have hNG : (e.toOrderIso H').val ⊆ Y := (i (a H)).prop.2
    rw [M.restrict_eRk_eq hMF, N.restrict_eRk_eq hNG]
    exact e.rank_eq H'
  · intro H
    exact e.card_eq ⟨H.val, (a H).prop.1⟩
  · simpa only [Matroid.restrict_ground_eq] using hcard

/-- Corresponding cyclic-flat restrictions have isomorphic configurations. -/
def MatroidCyclicFlatConfigIso.restrict {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidCyclicFlatConfigIso M N) (F : {F : Set α // matroidIsCyclicFlat M F}) :
    MatroidCyclicFlatConfigIso (M ↾ F.val) (N ↾ (e.toOrderIso F).val) := by
  let G := e.toOrderIso F
  refine e.restrictFlat F.prop.1 G.prop.1 ?_ (e.card_eq F)
  have hF : (⟨matroidCyclicCore M F.val, matroidIsCyclicFlat_cyclicCore_of_flat F.prop.1⟩ :
      {F // matroidIsCyclicFlat M F}) = F :=
    Subtype.ext ((matroidIsCyclic_iff_cyclicCore_eq F.prop.1.subset_ground).mp F.prop.2)
  have hG : (⟨matroidCyclicCore N G.val, matroidIsCyclicFlat_cyclicCore_of_flat G.prop.1⟩ :
      {F // matroidIsCyclicFlat N F}) = G :=
    Subtype.ext ((matroidIsCyclic_iff_cyclicCore_eq G.prop.1.subset_ground).mp G.prop.2)
  rw [hF, hG]

/-- Corresponding cyclic-flat contractions have isomorphic configurations,
including the shifted rank and cardinality labels. -/
def MatroidCyclicFlatConfigIso.contract {α β : Type*} {M : Matroid α} {N : Matroid β}
    [M.Finite] [N.Finite] (e : MatroidCyclicFlatConfigIso M N)
    (F : {F : Set α // matroidIsCyclicFlat M F}) :
    MatroidCyclicFlatConfigIso (M ／ F.val) (N ／ (e.toOrderIso F).val) := by
  let G := e.toOrderIso F
  let a := matroidCyclicFlatContractOrderIso M F.val F.prop
  let b := matroidCyclicFlatContractOrderIso N G.val G.prop
  let i := cyclicFlatIntervalTransport e (F.val ⊆ ·) (G.val ⊆ ·) (by
    intro H
    exact e.toOrderIso.le_iff_le.symm)
  have hc : F.val.encard ≠ ⊤ := (M.ground_finite.subset F.prop.1.subset_ground).encard_lt_top.ne
  have hr : M.eRk F.val ≠ ⊤ := ne_top_of_le_ne_top
    ((M.eRank_ne_top_iff).mpr inferInstance) (M.eRk_le_eRank _)
  refine ⟨a.trans (i.trans b.symm), ?_, ?_, ?_⟩
  · intro H
    let H' : {H : Set α // matroidIsCyclicFlat M H} := ⟨(a H).val, (a H).prop.1⟩
    let K := e.toOrderIso H'
    change (M ／ F.val).eRk H.val = (N ／ G.val).eRk (K.val \ G.val)
    have hH : F.val ⊆ H'.val := (a H).prop.2
    have hK : G.val ⊆ K.val := (i (a H)).prop.2
    have hM := matroid_eRk_contract_sdiff_add M hH H'.prop.1.subset_ground
    have hN := matroid_eRk_contract_sdiff_add N hK K.prop.1.subset_ground
    have he : H'.val \ F.val = H.val := congrArg Subtype.val (a.left_inv H)
    rw [he, e.rank_eq H', e.rank_eq F] at hM
    apply ENat.add_left_injective_of_ne_top hr
    rw [e.rank_eq F]
    exact hM.trans hN.symm
  · intro H
    let H' : {H : Set α // matroidIsCyclicFlat M H} := ⟨(a H).val, (a H).prop.1⟩
    let K := e.toOrderIso H'
    change H.val.encard = (K.val \ G.val).encard
    have hM := Set.encard_sdiff_add_encard_of_subset (show F.val ⊆ H'.val from (a H).prop.2)
    have hN := Set.encard_sdiff_add_encard_of_subset (show G.val ⊆ K.val from (i (a H)).prop.2)
    have he : H'.val \ F.val = H.val := congrArg Subtype.val (a.left_inv H)
    rw [he, e.card_eq H', e.card_eq F] at hM
    apply ENat.add_left_injective_of_ne_top hc
    rw [e.card_eq F]
    exact hM.trans hN.symm
  · simp only [Matroid.contract_ground]
    have hM := Set.encard_sdiff_add_encard_of_subset F.prop.1.subset_ground
    have hN := Set.encard_sdiff_add_encard_of_subset G.prop.1.subset_ground
    rw [e.ground_card_eq, e.card_eq F] at hM
    apply ENat.add_left_injective_of_ne_top hc
    rw [e.card_eq F]
    exact hM.trans hN.symm

end DaisyRips
