/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.ParallelPairTutteProduct
import DaisyRips.Matroid.TutteDuality

open Set
open scoped Classical Matroid

namespace DaisyRips

/-- A minor isomorphic to a loop plus the three-element circuit. -/
def HasLoopTriangleMinor {α : Type*} (M : Matroid α) : Prop :=
  ∃ (N : Matroid α) (l : α) (C : Set α), N ≤m M ∧
    N.E = insert l C ∧ N.IsLoop l ∧ N.IsCircuit C ∧ C.encard = 3

/-- A minor isomorphic to a coloop plus a three-element parallel class. -/
def HasColoopParallelTripleMinor {α : Type*} (M : Matroid α) : Prop :=
  ∃ (N : Matroid α) (c : α) (C : Set α), N ≤m M ∧
    N.E = insert c C ∧ N.IsColoop c ∧ N.IsCocircuit C ∧ C.encard = 3

/-- Excluding a loop plus a triangle in the matroid and in its dual. The
dual excluded minor is a coloop plus a three-element parallel class. -/
def AvoidsLoopTriangleAndDual {α : Type*} (M : Matroid α) : Prop :=
  ¬ HasLoopTriangleMinor M ∧ ¬ HasLoopTriangleMinor M✶

private theorem contract_isMinor_here {α : Type*} (M : Matroid α) (C : Set α) :
    M ／ C ≤m M := by
  simpa using M.contract_delete_isMinor C ∅

private theorem restrict_isMinor_here {α : Type*} (M : Matroid α) {R : Set α} (hR : R ⊆ M.E) :
    M ↾ R ≤m M := by
  have he : M.E \ (M.E \ R) = R := Set.Subset.antisymm
    (fun x hx => by by_contra hn; exact hx.2 ⟨hx.1, hn⟩)
    (fun x hx => ⟨hR hx, fun h => h.2 hx⟩)
  simpa only [Matroid.contract_empty, Matroid.delete_eq_restrict, he] using
    M.contract_delete_isMinor ∅ (M.E \ R)

private theorem dual_isMinor_here {α : Type*} {M N : Matroid α} (h : N ≤m M) :
    N✶ ≤m M✶ := by
  obtain ⟨C, D, rfl⟩ := h
  rw [Matroid.dual_delete, Matroid.dual_contract]
  have hd : M✶ ＼ C ≤m M✶ := by simpa using M✶.contract_delete_isMinor ∅ C
  exact (contract_isMinor_here _ D).trans hd

/-- The excluded minor in the dual is exactly the coloop plus a
three-element parallel class in the original matroid. -/
theorem hasLoopTriangleMinor_dual_iff {α : Type*} (M : Matroid α) :
    HasLoopTriangleMinor M✶ ↔ HasColoopParallelTripleMinor M := by
  constructor
  · rintro ⟨N, l, C, hN, hE, hl, hC, hc⟩
    exact ⟨N✶, l, C, by simpa only [Matroid.dual_dual] using dual_isMinor_here hN,
      hE, hl.dual_isColoop, hC.isCocircuit, hc⟩
  · rintro ⟨N, l, C, hN, hE, hl, hC, hc⟩
    exact ⟨N✶, l, C, dual_isMinor_here hN, hE, hl.dual_isLoop, hC, hc⟩

/-- The two exclusion conditions as stated by the two four-element minors. -/
theorem avoidsLoopTriangleAndDual_iff {α : Type*} (M : Matroid α) :
    AvoidsLoopTriangleAndDual M ↔
      ¬ HasLoopTriangleMinor M ∧ ¬ HasColoopParallelTripleMinor M := by
  rw [AvoidsLoopTriangleAndDual, hasLoopTriangleMinor_dual_iff]

theorem avoidsLoopTriangleAndDual_of_minor {α : Type*} {M N : Matroid α}
    (h : N ≤m M) (hM : AvoidsLoopTriangleAndDual M) : AvoidsLoopTriangleAndDual N := by
  constructor
  · rintro ⟨L, l, C, hL, hE, hl, hC, hc⟩
    exact hM.1 ⟨L, l, C, hL.trans h, hE, hl, hC, hc⟩
  · rintro ⟨L, l, C, hL, hE, hl, hC, hc⟩
    exact hM.2 ⟨L, l, C, hL.trans (dual_isMinor_here h), hE, hl, hC, hc⟩

/-- A sparse paving matroid, with both it and its dual paving, avoids the
loop-triangle minor and its dual. -/
theorem avoidsLoopTriangleAndDual_of_sparsePaving {α : Type*} [Fintype α] {M : Matroid α}
    (hM : PavingCircuits M) (hDual : PavingCircuits M✶) : AvoidsLoopTriangleAndDual M := by
  have noMinor {P : Matroid α} (hp : PavingCircuits P) : ¬ HasLoopTriangleMinor P := by
    rintro ⟨N, l, C, hN, _, hl, hC, hc⟩
    have hle : N.eRank ≤ 1 := by simpa using hp.of_minor hN {l} hl.isCircuit
    have he : N.eRk C + 1 ≤ 1 + 1 :=
      add_le_add ((N.eRk_le_eRank C).trans hle) le_rfl
    rw [hC.eRk_add_one_eq, hc] at he
    norm_num at he
  exact ⟨noMinor hM, noMinor hDual⟩

private theorem circuit_encard_le_two_of_loop {α : Type*} {M : Matroid α}
    (hM : ¬ HasLoopTriangleMinor M) {l : α} (hl : M.IsLoop l)
    {C : Set α} (hC : M.IsCircuit C) : C.encard ≤ 2 := by
  by_contra! h
  have h3 : (3 : ℕ∞) ≤ C.encard := by
    exact (ENat.add_one_le_iff (by decide : (2 : ℕ∞) ≠ ⊤)).mpr h
  obtain ⟨T, hTC, hT⟩ := Set.exists_subset_encard_eq h3
  have hlC : l ∉ C := by
    intro hlC
    have hc := hC.eq_of_superset_isCircuit (Matroid.singleton_isCircuit.mpr hl)
      (Set.singleton_subset_iff.mpr hlC)
    simp [hc] at h
  let L := M ／ (C \ T)
  have hlL : L.IsLoop l := Matroid.contract_isLoop_iff_mem_closure.mpr
    ⟨M.closure_mono (Set.empty_subset _) hl, fun hlD => hlC hlD.1⟩
  have hTne : T.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    simp [he] at hT
  have hTL : L.IsCircuit T := hC.contract_sdiff_isCircuit hTne hTC
  let R := insert l T
  have hRL : R ⊆ L.E := Set.insert_subset hlL.mem_ground hTL.subset_ground
  exact hM ⟨L ↾ R, l, T, (restrict_isMinor_here L hRL).trans (contract_isMinor_here M _), rfl,
    Matroid.restrict_isLoop_iff.mpr ⟨Set.mem_insert _ _, Or.inl hlL⟩,
    hTL.isCircuit_restrict_of_subset (Set.subset_insert _ _), hT⟩

private theorem circuits_contract_le_two_of_cyclic {α : Type*} {M : Matroid α}
    (hM : ¬ HasLoopTriangleMinor M) {F : Set α} (hF : matroidIsCyclic M F) (hne : F.Nonempty)
    {C : Set α} (hC : (M ／ F).IsCircuit C) : C.encard ≤ 2 := by
  obtain ⟨I, hI⟩ := M.exists_isBasis F (matroidIsCyclic_subset_ground hF)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨D, hDF, hD, _⟩ := hF x hx
  obtain ⟨l, hlF, hlI⟩ := Set.not_subset.mp
    (show ¬ F ⊆ I from fun h => hD.dep.not_indep (hI.indep.subset (hDF.trans h)))
  have hloop : (M ／ I).IsLoop l := hI.sdiff_subset_loops_contract ⟨hlF, hlI⟩
  rw [hI.contract_eq_contract_delete, Matroid.delete_isCircuit_iff] at hC
  exact circuit_encard_le_two_of_loop
    (fun ⟨N, l, T, hN, hr, hl, ht, hc⟩ =>
      hM ⟨N, l, T, hN.trans (contract_isMinor_here M I), hr, hl, ht, hc⟩) hloop hC.1

private theorem cocircuits_restrict_le_two_of_proper_cyclicFlat {α : Type*} [Fintype α] {M : Matroid α}
    (hM : AvoidsLoopTriangleAndDual M) {F : Set α} (hF : matroidIsCyclicFlat M F) (hne : F ≠ M.E)
    {C : Set α} (hC : (M ↾ F).IsCocircuit C) : C.encard ≤ 2 := by
  have hcomp := matroidIsCyclicFlat_dual_ground_sdiff M hF
  have hn : (M.E \ F).Nonempty := by
    obtain ⟨x, hxE, hxF⟩ := Set.not_subset.mp
      (show ¬ M.E ⊆ F from fun h => hne (Set.Subset.antisymm hF.1.subset_ground h))
    exact ⟨x, hxE, hxF⟩
  have he : M✶ ／ (M.E \ F) = (M ↾ F)✶ := by
    rw [← Matroid.dual_delete, Matroid.delete_eq_restrict]
    congr 2
    exact Set.Subset.antisymm
      (fun x hx => by by_contra hn; exact hx.2 ⟨hx.1, hn⟩)
      (fun x hx => ⟨hF.1.subset_ground hx, fun h => h.2 hx⟩)
  exact circuits_contract_le_two_of_cyclic hM.2 hcomp.2 hn (he.symm ▸ hC)

private theorem disjoint_of_ne_circuits_of_small_cocircuits {α : Type*} [Fintype α] {M : Matroid α}
    (h : ∀ K, M.IsCocircuit K → K.encard ≤ 2)
    {C D : Set α} (hC : M.IsCircuit C) (hD : M.IsCircuit D) (hne : C ≠ D) : Disjoint C D := by
  apply Set.disjoint_left.mpr
  intro e heC heD
  obtain ⟨B, hB, hCB⟩ := (hC.sdiff_singleton_indep heC).exists_isBase_superset
  have heB : e ∉ B := fun heB => hC.dep.not_indep (hB.indep.subset fun x hx =>
    (em (x = e)).elim (fun h => h.symm ▸ heB) (fun h => hCB ⟨hx, h⟩))
  have hCe : C = M.fundCircuit e B :=
    hC.eq_fundCircuit_of_subset hB.indep fun x hx =>
      (em (x = e)).elim (fun he => he ▸ Set.mem_insert _ _) (fun he => Or.inr (hCB ⟨hx, he⟩))
  apply hne
  apply hC.eq_of_subset_isCircuit hD
  intro b hb
  by_cases hbe : b = e
  · exact hbe.symm ▸ heD
  have hbB := hCB ⟨hb, hbe⟩
  have hk := Matroid.fundCocircuit_isCocircuit hbB hB
  have hek := (hB.mem_fundCocircuit_iff_mem_fundCircuit).mpr (hCe ▸ hb)
  have hbk := M.mem_fundCocircuit b B
  have heq : M.fundCocircuit b B = {e, b} := by
    have hs : {e, b} ⊆ M.fundCocircuit b B := Set.insert_subset hek (Set.singleton_subset_iff.mpr hbk)
    exact ((Set.toFinite _).eq_of_subset_of_encard_le hs
      (by simpa [Set.encard_pair (Ne.symm (show b ≠ e from hbe))] using h _ hk)).symm
  by_contra hnb
  apply hD.inter_isCocircuit_ne_singleton hk (e := e)
  rw [heq]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, he⟩ => he.resolve_right (fun he => hnb (he ▸ hx)),
    fun h => ⟨h.symm ▸ heD, Or.inl h⟩⟩


private theorem has_no_singleton_circuits {α : Type*} {M : Matroid α}
    (hM : ∀ ⦃x⦄, x ∈ M.E → M.IsNonloop x) {C : Set α} (hC : M.IsCircuit C) : 1 < C.encard := by
  by_contra! h
  rcases Set.encard_le_one_iff_eq.mp h with he | ⟨x, he⟩
  · exact hC.nonempty.ne_empty he
  · have hc : M.IsCircuit {x} := he ▸ hC
    exact (hM (hc.subset_ground (Set.mem_singleton x))).not_isLoop (Matroid.singleton_isCircuit.mp hc)

private theorem subset_closure_singleton_of_pair_circuit {α : Type*} {M : Matroid α}
    {x y : α} (hxy : x ≠ y) (hC : M.IsCircuit {x, y}) :
    ({x, y} : Set α) ⊆ M.closure {x} := by
  simpa only [Set.pair_sdiff_right hxy] using hC.subset_closure_sdiff_singleton y

private theorem isCircuit_of_closure_eq_of_proper {α : Type*} [Fintype α] {M : Matroid α}
    (hM : AvoidsLoopTriangleAndDual M) (hloop : ∀ ⦃x⦄, x ∈ M.E → M.IsNonloop x)
    {C : Set α} (hC : M.IsCircuit C) (hF : M.closure C ≠ M.E) : M.closure C = C := by
  apply Set.Subset.antisymm _ (M.subset_closure C hC.subset_ground)
  intro x hx
  by_contra hnx
  let F := M.closure C
  have hCF : C ⊆ F := M.subset_closure C hC.subset_ground
  have hf : matroidIsCyclicFlat M F := ⟨M.isFlat_closure C,
    matroidIsCyclic_closure (fun _ hm => ⟨C, Set.Subset.rfl, hC, hm⟩)⟩
  obtain ⟨D, hDsub, hD, hxD⟩ := Matroid.exists_isCircuit_of_mem_closure hx hnx
  have hDF : D ⊆ F := hDsub.trans (Set.insert_subset hx hCF)
  have hc := disjoint_of_ne_circuits_of_small_cocircuits
    (fun K hK => cocircuits_restrict_le_two_of_proper_cyclicFlat hM hf hF hK)
    (hC.isCircuit_restrict_of_subset hCF) (hD.isCircuit_restrict_of_subset hDF)
    (fun he => hnx (he.symm ▸ hxD))
  have he : D = {x} := Set.Subset.antisymm
    (fun y hy => (hDsub hy).resolve_right (fun hyC => Set.disjoint_left.mp hc hyC hy))
    (Set.singleton_subset_iff.mpr hxD)
  exact (hloop (hD.subset_ground hxD)).not_isLoop (Matroid.singleton_isCircuit.mp (he ▸ hD))

/-- If a loopless matroid with cyclic ground avoids the two minors, its
failure to be paving forces every circuit to be a pair. -/
private theorem circuits_pair_of_nonpaving_of_avoids {α : Type*} [Fintype α] {M : Matroid α}
    (hM : AvoidsLoopTriangleAndDual M) (hloop : ∀ ⦃x⦄, x ∈ M.E → M.IsNonloop x)
    (hcyc : matroidIsCyclic M M.E) {C : Set α} (hC : M.IsCircuit C) (hc : C.encard < M.eRank) :
    (∀ D, M.IsCircuit D → D.encard = 2) ∧
      (∀ D E, M.IsCircuit D → M.IsCircuit E → D ≠ E → Disjoint D E) := by
  have hCp : M.closure C ≠ M.E := by
    intro he
    have hr := M.eRk_closure_eq C
    rw [he, M.eRk_ground] at hr
    exact (not_le_of_gt hc) (hr.trans_le (M.eRk_le_encard C))
  have hcl := isCircuit_of_closure_eq_of_proper hM hloop hC hCp
  have hF : matroidIsCyclicFlat M C :=
    ⟨Matroid.isFlat_iff_closure_eq.mpr hcl, fun _ hx => ⟨C, Set.Subset.rfl, hC, hx⟩⟩
  let Q := M ／ C
  have hQE : Q.E ∪ C = M.E := by
    change M.E \ C ∪ C = M.E
    rw [Set.sdiff_union_of_subset hC.subset_ground]
  have hQcyc : matroidIsCyclic Q Q.E :=
    (matroidIsCyclic_contract_iff hF.2 Set.Subset.rfl).mpr (hQE.symm ▸ hcyc)
  have hQnonloop {x : α} (hx : x ∈ Q.E) : Q.IsNonloop x :=
    Matroid.contract_isNonloop_iff.mpr (by simpa only [Q, Matroid.contract_ground, hcl] using hx)
  have hQrank : 1 < Q.eRank := by
    have hr := matroid_eRk_contract_sdiff_add M hC.subset_ground Set.Subset.rfl
    change Q.eRk Q.E + M.eRk C = M.eRk M.E at hr
    rw [Q.eRk_ground, M.eRk_ground] at hr
    by_contra! h
    exact (not_le_of_gt hc)
      (calc
        M.eRank = Q.eRank + M.eRk C := hr.symm
        _ ≤ 1 + M.eRk C := add_le_add h le_rfl
        _ = C.encard := (add_comm _ _).trans hC.eRk_add_one_eq)
  have hpairs (D : Set α) (hD : Q.IsCircuit D) : D.encard = 2 := by
    have hu := circuits_contract_le_two_of_cyclic hM.1 hF.2 hC.nonempty hD
    have hl := has_no_singleton_circuits (fun _ hx => hQnonloop hx) hD
    exact le_antisymm hu ((ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr hl)
  have hBlock (x : α) : matroidIsCyclicFlat M (Q.closure {x} ∪ C) ∧
      Q.closure {x} ∪ C ≠ M.E := by
    let A := Q.closure {x}
    have hAcyc : matroidIsCyclic Q A := by
      intro z hz
      obtain ⟨K, _, hK, hzK⟩ := hQcyc z (Q.closure_subset_ground _ hz)
      obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.mp (hpairs _ hK)
      have hka : ({a, b} : Set α) ⊆ Q.closure {z} := by
        rcases (show z = a ∨ z = b from hzK) with he | he
        · rw [he]
          exact subset_closure_singleton_of_pair_circuit hab hK
        · rw [he]
          have hk' : Q.IsCircuit {b, a} := by simpa only [Set.pair_comm] using hK
          simpa only [Set.pair_comm b a] using subset_closure_singleton_of_pair_circuit hab.symm hk'
      exact ⟨_, hka.trans (Q.closure_subset_closure_of_subset_closure
        (Set.singleton_subset_iff.mpr hz)), hK, hzK⟩
    have hAG : A ≠ Q.E := by
      intro he
      have hr := Q.eRk_closure_eq {x}
      change Q.eRk A = Q.eRk {x} at hr
      rw [he, Q.eRk_ground] at hr
      exact (not_le_of_gt hQrank) (hr.trans_le (Q.eRk_singleton_le x))
    have hg := (matroidIsCyclicFlat_contract_iff hF (Q.closure_subset_ground {x})).mp
      (show matroidIsCyclicFlat Q A from ⟨Q.isFlat_closure _, hAcyc⟩)
    refine ⟨hg, ?_⟩
    intro he
    apply hAG
    change A = M.E \ C
    exact Set.Subset.antisymm (Q.closure_subset_ground {x})
      (fun z hz => (he.symm ▸ hz.1 : z ∈ A ∪ C).resolve_right hz.2)
  have hQlift (D : Set α) (hD : Q.IsCircuit D) : M.IsCircuit D := by
    obtain ⟨x, y, hxy, rfl⟩ := Set.encard_eq_two.mp (hpairs _ hD)
    obtain ⟨hg, hGne⟩ := hBlock x
    let A := Q.closure {x}
    obtain ⟨L, hL, hDL, hLD⟩ := hD.exists_subset_isCircuit_of_contract
    have hLsub : L ⊆ A ∪ C :=
      hLD.trans (Set.union_subset_union_left _ (subset_closure_singleton_of_pair_circuit hxy hD))
    have hLne : C ≠ L := fun he => (hD.subset_ground (Set.mem_insert _ _)).2
      (he.symm ▸ hDL (Set.mem_insert _ _))
    have hdis := disjoint_of_ne_circuits_of_small_cocircuits
      (fun K hK => cocircuits_restrict_le_two_of_proper_cyclicFlat hM hg hGne hK)
      (hC.isCircuit_restrict_of_subset Set.subset_union_right)
      (hL.isCircuit_restrict_of_subset hLsub) hLne
    have he : L = {x, y} := Set.Subset.antisymm
      (fun z hz => (hLD hz).resolve_right (fun h => Set.disjoint_left.mp hdis h hz)) hDL
    exact he ▸ hL
  have hclass (D : Set α) (hD : M.IsCircuit D) : D = C ∨ Q.IsCircuit D := by
    by_cases hdc : D = C
    · exact Or.inl hdc
    right
    by_contra hn
    have him : Q.Indep (D \ C) := (Q.indep_iff_forall_subset_not_isCircuit
      (Set.sdiff_subset_sdiff_left hD.subset_ground)).mpr fun K hK hKC => by
      have he := hD.eq_of_superset_isCircuit (hQlift _ hKC) (hK.trans Set.sdiff_subset)
      exact hn (he.symm ▸ hKC)
    have hii : M.Indep (D ∩ C) := hD.ssubset_indep
      (Set.inter_subset_left.ssubset_of_ne (fun he => hdc
        (hD.eq_of_subset_isCircuit hC (he ▸ Set.inter_subset_right))))
    obtain ⟨J, hJC, hJ⟩ := hii.subset_isBasis_of_subset (Set.inter_subset_right : D ∩ C ⊆ C) hC.subset_ground
    have hp := (hJC.contract_indep_iff.mp him).1
    exact hD.not_indep (hp.subset fun x hx =>
      (em (x ∈ C)).elim (fun h => Or.inr (hJ ⟨hx, h⟩)) (fun h => Or.inl ⟨hx, h⟩))
  have hCtwo : C.encard = 2 := by
    have hn : Q.E.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he => by
      have h := hQrank
      rw [← Q.eRk_ground, he, Q.eRk_empty] at h
      simp at h)
    obtain ⟨x, hx⟩ := hn
    obtain ⟨D, _, hD, hxD⟩ := hQcyc x hx
    obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.mp (hpairs _ hD)
    have ha := hD.subset_ground (Set.mem_insert a {b})
    have hb := hD.subset_ground (show b ∈ ({a,b} : Set α) from Or.inr rfl)
    have hMpair := hQlift _ hD
    have hloopb : (M ／ ({a} : Set α)).IsLoop b := by
      have h := hMpair.contract_sdiff_isCircuit (K := {b}) (Set.singleton_nonempty _)
        (Set.singleton_subset_iff.mpr (Or.inr rfl))
      rwa [Set.pair_sdiff_right hab, Matroid.singleton_isCircuit] at h
    have hCcon : (M ／ ({a} : Set α)).IsCircuit C := by
      apply Matroid.isCircuit_iff_forall_ssubset.mpr
      refine ⟨hC.contract_dep (Set.disjoint_right.mpr (fun z hz he => ha.2 (he ▸ hz))), ?_⟩
      intro T hT
      apply ((hloop ha.1).indep.contract_indep_iff).mpr
      refine ⟨Set.disjoint_left.mpr (fun z hz he => ha.2 (he ▸ hT.subset hz)), ?_⟩
      apply (M.indep_iff_forall_subset_not_isCircuit (Set.union_subset
        (hT.subset.trans hC.subset_ground) (Set.singleton_subset_iff.mpr ha.1))).mpr
      intro K hK hk
      rcases hclass K hk with rfl | hq
      · exact hT.not_ge (fun z hz => (hK hz).resolve_right (fun he => ha.2 (he ▸ hz)))
      · have hkcard := hpairs K hq
        have hks : K ⊆ {a} := fun z hz =>
          (hK hz).resolve_left (fun ht => (hq.subset_ground hz).2 (hT.subset ht))
        have hh := Set.encard_mono hks
        simp [hkcard] at hh
    have hu := circuit_encard_le_two_of_loop
      ((avoidsLoopTriangleAndDual_of_minor (contract_isMinor_here M {a}) hM).1) hloopb hCcon
    exact le_antisymm hu ((ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr
      (has_no_singleton_circuits hloop hC))
  constructor
  · intro D hD
    rcases hclass D hD with rfl | hq
    · exact hCtwo
    · exact hpairs D hq
  · intro D E hD hE hne
    rcases hclass D hD with rfl | hd
    · rcases hclass E hE with rfl | he
      · exact (hne rfl).elim
      · exact Set.disjoint_left.mpr fun x hx hxE => (he.subset_ground hxE).2 hx
    · rcases hclass E hE with rfl | he
      · exact Set.disjoint_left.mpr fun x hx hxC => (hd.subset_ground hx).2 hxC
      · apply Set.disjoint_left.mpr
        intro x hxD hxE
        obtain ⟨hg, hGne⟩ := hBlock x
        have hSub (K : Set α) (hK : Q.IsCircuit K) (hx : x ∈ K) : K ⊆ Q.closure {x} := by
          obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.mp (hpairs _ hK)
          rcases (show x = a ∨ x = b from hx) with ha | hb
          · rw [ha]
            exact subset_closure_singleton_of_pair_circuit hab hK
          · rw [hb]
            have h' : Q.IsCircuit {b, a} := by simpa only [Set.pair_comm] using hK
            simpa only [Set.pair_comm b a] using subset_closure_singleton_of_pair_circuit hab.symm h'
        exact Set.disjoint_left.mp (disjoint_of_ne_circuits_of_small_cocircuits
          (fun K hK => cocircuits_restrict_le_two_of_proper_cyclicFlat hM hg hGne hK)
          (hD.isCircuit_restrict_of_subset ((hSub _ hd hxD).trans Set.subset_union_left))
          (hE.isCircuit_restrict_of_subset ((hSub _ he hxE).trans Set.subset_union_left)) hne) hxD hxE


private theorem parallelPairPartition_of_disjoint_pair_circuits {α : Type*} [Fintype α]
    {M : Matroid α} (hcyc : matroidIsCyclic M M.E)
    (hsize : ∀ C, M.IsCircuit C → C.encard = 2)
    (hdis : ∀ C D, M.IsCircuit C → M.IsCircuit D → C ≠ D → Disjoint C D) :
    Nonempty (ParallelPairPartition M) := by
  let K := {S : Set α // M.IsCircuit S}
  have hw (x : M.E) : ∃ S : K, x.val ∈ S.val := by
    obtain ⟨S, _, hS, hxS⟩ := hcyc x.val x.prop
    exact ⟨⟨S, hS⟩, hxS⟩
  let f (x : M.E) : K := (hw x).choose
  have hf (x : M.E) : x.val ∈ (f x).val := (hw x).choose_spec
  have hiff (x : M.E) (S : K) : f x = S ↔ x.val ∈ S.val := by
    constructor
    · intro he
      exact he ▸ hf x
    · intro hx
      apply Subtype.ext
      by_contra hn
      exact Set.disjoint_left.mp (hdis _ _ (f x).prop S.prop hn) (hf x) hx
  let fiberEquiv (S : K) : {x : M.E // f x = S} ≃ S.val :=
    { toFun := fun x => ⟨x.val.val, (hiff _ _).mp x.prop⟩
      invFun := fun x => ⟨⟨x.val, S.prop.subset_ground x.prop⟩, (hiff _ _).mpr x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype K := Fintype.ofFinite _
  let localLabel (S : K) : {x : M.E // f x = S} ≃ Bool := by
    let : Fintype (S.val : Type _) := Fintype.ofFinite _
    refine (fiberEquiv S).trans (Fintype.equivOfCardEq ?_)
    rw [Fintype.card_bool, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_def, hsize _ S.prop]
    rfl
  let e := Fintype.equivFin K
  let label := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaEquivProdOfEquiv localLabel).trans (Equiv.prodCongr e (Equiv.refl Bool)))
  refine ⟨⟨Fintype.card K, label, ?_⟩⟩
  intro I
  change (M.restrictSubtype M.E).Indep I ↔ Set.InjOn (fun x => e (f x)) I
  rw [Matroid.restrictSubtype_indep_iff]
  constructor
  · intro h x hx y hy he
    by_contra hne
    have hxy : x.val ≠ y.val := fun h => hne (Subtype.ext h)
    have hS : ({x.val, y.val} : Set α) ⊆ (f x).val :=
      Set.insert_subset (hf x) (Set.singleton_subset_iff.mpr ((e.injective he).symm ▸ hf y))
    have hEq := (Set.toFinite _).eq_of_subset_of_encard_le hS
      (by rw [hsize _ (f x).prop, Set.encard_pair hxy])
    exact (f x).prop.not_indep (h.subset
      (hEq ▸ Set.insert_subset ⟨x, hx, rfl⟩ (Set.singleton_subset_iff.mpr ⟨y, hy, rfl⟩)))
  · intro hinj
    apply (M.indep_iff_forall_subset_not_isCircuit (Set.image_subset_iff.mpr fun x _ => x.prop)).mpr
    intro C hC hc
    obtain ⟨x, y, hxy, rfl⟩ := Set.encard_eq_two.mp (hsize _ hc)
    obtain ⟨a, ha, rfl⟩ := hC (Set.mem_insert x {y})
    obtain ⟨b, hb, rfl⟩ := hC (show y ∈ ({a.val, y} : Set α) from Or.inr rfl)
    let S : K := ⟨{a.val, b.val}, hc⟩
    have hea : f a = S := (hiff _ _).mpr (Set.mem_insert _ _)
    have heb : f b = S := (hiff _ _).mpr (Or.inr rfl)
    exact hxy (congrArg Subtype.val (hinj ha hb (congrArg e (hea.trans heb.symm))))

private theorem avoids_disjoint_pair_circuits {α : Type*} [Fintype α] {M : Matroid α}
    (hM : AvoidsLoopTriangleAndDual M) (hr : 2 ≤ M.eRank.toNat)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hC : M.IsCircuit {x, y}) (hD : M.IsCircuit {x, z}) : False := by
  let T : Set α := {x, y, z}
  have hxE := hC.subset_ground (Set.mem_insert _ _)
  have hyE := hC.subset_ground (Or.inr (Set.mem_singleton y))
  have hzE := hD.subset_ground (Or.inr (Set.mem_singleton z))
  have hTE : T ⊆ M.E := Set.insert_subset hxE
    (Set.insert_subset hyE (Set.singleton_subset_iff.mpr hzE))
  have hTC : T ⊆ M.closure {x} := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact M.mem_closure_of_mem' (Set.mem_singleton _) hxE
    · exact subset_closure_singleton_of_pair_circuit hxy hC (Or.inr (Set.mem_singleton _))
    · exact subset_closure_singleton_of_pair_circuit hxz hD (Or.inr (Set.mem_singleton _))
  have hCT (w : α) (hw : w ∈ T) : M.closure {w} = M.closure {x} := by
    apply le_antisymm
    · exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr (hTC hw))
    · apply M.closure_subset_closure_of_subset_closure
      apply Set.singleton_subset_iff.mpr
      rcases hw with rfl | rfl | rfl
      · exact M.mem_closure_of_mem' (Set.mem_singleton _) hxE
      · exact subset_closure_singleton_of_pair_circuit hxy.symm (by simpa [Set.pair_comm] using hC)
          (Or.inr (Set.mem_singleton x))
      · exact subset_closure_singleton_of_pair_circuit hxz.symm (by simpa [Set.pair_comm] using hD)
          (Or.inr (Set.mem_singleton x))
  have hPairNonloop {u v w : α} (huv : u ≠ v) (h : M.IsCircuit {u, v})
      (hw : w ∈ ({u, v} : Set α)) : M.IsNonloop w := by
    apply Matroid.indep_singleton.mp
    apply h.ssubset_indep
    refine (Set.singleton_subset_iff.mpr hw).ssubset_of_ne fun he => ?_
    have hne : (1 : ℕ∞) = 2 := by
      simpa [Set.encard_pair huv] using congrArg Set.encard he
    exact (by decide : (1 : ℕ∞) ≠ 2) hne
  have hNonloop (w : α) (hw : w ∈ T) : M.IsNonloop w := by
    rcases hw with rfl | rfl | rfl
    · exact hPairNonloop hxy hC (Or.inl rfl)
    · exact hPairNonloop hxy hC (Or.inr rfl)
    · exact hPairNonloop hxz hD (Or.inr rfl)
  have hNot : ¬ M.E ⊆ M.closure {x} := by
    intro h
    have hc : M.closure {x} = M.E := Set.Subset.antisymm (M.closure_subset_ground _) h
    have hrx := (hNonloop x (Set.mem_insert _ _)).eRk_eq
    rw [← M.eRk_closure_eq, hc, M.eRk_ground] at hrx
    rw [hrx, ENat.toNat_one] at hr
    omega
  obtain ⟨e, heE, heC⟩ := Set.not_subset.mp hNot
  have heT : e ∉ T := fun h => heC (hTC h)
  let R := insert e T
  have hRE : R ⊆ M.E := Set.insert_subset heE hTE
  let N := M ↾ R
  have heCol : N.IsColoop e := by
    refine (Matroid.restrict_isColoop_iff hRE).mpr ⟨?_, Set.mem_insert _ _⟩
    rw [show R \ {e} = T by
      ext a
      constructor
      · intro h
        exact h.1.resolve_left (fun he => h.2 he)
      · intro h
        exact ⟨Or.inr h, fun he => heT (he ▸ h)⟩]
    exact fun he => heC (M.closure_subset_closure_of_subset_closure hTC he)
  have hWB (w : α) (hw : w ∈ T) : N.IsBase {e, w} := by
    have hPair : ({e, w} : Set α) ⊆ R := Set.insert_subset (Set.mem_insert _ _)
      (Set.singleton_subset_iff.mpr (Or.inr hw))
    have hi : N.Indep {e, w} := Matroid.restrict_indep_iff.mpr
      ⟨((hNonloop w hw).indep.insert_indep_iff_of_notMem (by simp [show e ≠ w from
        fun he => heT (he.symm ▸ hw)])).mpr ⟨heE, fun h => heC (hCT w hw ▸ h)⟩, hPair⟩
    apply hi.isBase_of_spanning
    rw [Matroid.spanning_iff_ground_subset_closure]
    change R ⊆ (M ↾ R).closure {e, w}
    rw [M.restrict_closure_eq hPair hRE]
    intro a ha
    refine ⟨?_, ha⟩
    rcases ha with rfl | ha
    · exact M.mem_closure_of_mem' (Set.mem_insert _ _) heE
    · exact M.closure_mono (Set.singleton_subset_iff.mpr (Or.inr (Set.mem_singleton w)))
        ((hCT w hw).symm ▸ hTC ha)
  have hCo : N.IsCocircuit T := by
    rw [Matroid.isCocircuit_iff_minimal]
    refine ⟨?_, ?_⟩
    · intro B hB
      by_contra ht
      have hBsub : B ⊆ {e} := by
        intro a ha
        rcases hB.subset_ground ha with rfl | ha'
        · exact Set.mem_singleton _
        · exact (ht ⟨a, ha', ha⟩).elim
      have heq := hB.eq_of_subset_indep (hWB x (Set.mem_insert _ _)).indep
        (hBsub.trans (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      have hxPair : x ∈ ({e, x} : Set α) := Or.inr (Set.mem_singleton x)
      have hxB : x ∈ B := heq.symm ▸ hxPair
      have hxe : x = e := Set.mem_singleton_iff.mp (hBsub hxB)
      exact heT (hxe ▸ (Set.mem_insert x ({y, z} : Set α)))
    · intro B hB hBT x hx
      by_contra hxB
      obtain ⟨a, ha, he⟩ := hB {e, x} (hWB x hx)
      exact he.elim (fun h => heT (h ▸ hBT ha)) (fun h => hxB (h ▸ ha))
  have hSize : T.encard = 3 := by
    rw [show T = insert x ({y, z} : Set α) from rfl, Set.encard_insert_of_notMem (by simp [hxy, hxz]),
      Set.encard_pair hyz]
    decide
  exact ((avoidsLoopTriangleAndDual_iff M).mp hM).2
    ⟨N, e, T, restrict_isMinor_here M hRE, rfl, heCol, hCo, hSize⟩

private theorem pair_core_of_loop {α : Type*} [Fintype α] (M : Matroid α)
    (hM : AvoidsLoopTriangleAndDual M) (hr : 2 ≤ M.eRank.toNat) (hl : M.loops.Nonempty) :
    Nonempty (ParallelPairPartition (matroidReducedCore M)) := by
  let P := matroidReducedCore M
  have hCirc {C : Set α} (hC : P.IsCircuit C) : M.IsCircuit C := by
    change (matroidReducedCore M).IsCircuit C at hC
    rw [matroidReducedCore_eq_ground_restrict, Matroid.restrict_isCircuit_iff
      (Set.sdiff_subset.trans Set.sdiff_subset)] at hC
    exact hC.1
  obtain ⟨l, hl⟩ := hl
  have hSize (C : Set α) (hC : P.IsCircuit C) : C.encard = 2 := by
    have hu := circuit_encard_le_two_of_loop hM.1 hl (hCirc hC)
    have hd := has_no_singleton_circuits (fun _ hx => matroidReducedCore_isNonloop M hx) hC
    exact le_antisymm hu ((ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr hd)
  apply parallelPairPartition_of_disjoint_pair_circuits (matroidReducedCore_cyclic_ground M) hSize
  intro C D hC hD hne
  apply Set.disjoint_left.mpr
  intro x hxC hxD
  have hPair (S : Set α) (hs : P.IsCircuit S) (hx : x ∈ S) :
      ∃ y, x ≠ y ∧ S = {x, y} := by
    obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.mp (hSize S hs)
    rcases hx with rfl | rfl
    · exact ⟨b, hab, rfl⟩
    · exact ⟨a, hab.symm, Set.pair_comm _ _⟩
  obtain ⟨y, hxy, hCeq⟩ := hPair C hC hxC
  obtain ⟨z, hxz, hDeq⟩ := hPair D hD hxD
  have hyz : y ≠ z := fun h => hne (by rw [hCeq, hDeq, h])
  exact avoids_disjoint_pair_circuits hM hr hxy hxz hyz (hCeq ▸ hCirc hC) (hDeq ▸ hCirc hD)

/-- A matroid avoiding the two excluded minors has a paving core or a
partition of its core into rank-one pairs. -/
theorem hasPavingOrPairCore_of_avoidsLoopTriangleAndDual {α : Type*} [Fintype α] (M : Matroid α)
    (hM : AvoidsLoopTriangleAndDual M) : HasPavingOrPairCore M := by
  let P := matroidReducedCore M
  by_cases hp : ∀ D, P.IsCircuit D → P.eRank ≤ D.encard
  · exact Or.inl hp
  · push Not at hp
    obtain ⟨C, hC, hc⟩ := hp
    have hm : P ≤m M := by
      change matroidReducedCore M ≤m M
      rw [matroidReducedCore_eq_ground_restrict]
      exact restrict_isMinor_here M (Set.sdiff_subset.trans Set.sdiff_subset)
    have ⟨hsize, hdis⟩ := circuits_pair_of_nonpaving_of_avoids
      (avoidsLoopTriangleAndDual_of_minor hm hM) (fun _ hx => matroidReducedCore_isNonloop M hx)
      (matroidReducedCore_cyclic_ground M) hC hc
    exact Or.inr (parallelPairPartition_of_disjoint_pair_circuits
      (matroidReducedCore_cyclic_ground M) hsize hdis)

private theorem core_uniform_of_rank_le_one {α : Type*} [Fintype α] (M : Matroid α)
    (hr : (matroidReducedCore M).eRank.toNat ≤ 1) : HasUniformCore M := by
  apply (hasUniformCore_iff_reducedCore_uniform M).mpr
  let P := matroidReducedCore M
  intro I
  change P.Indep I ↔ I ⊆ P.E ∧ I.ncard ≤ P.eRank.toNat
  constructor
  · intro h
    exact ⟨h.subset_ground, ENat.toNat_le_toNat h.encard_le_eRank ((P.eRank_ne_top_iff).mpr inferInstance)⟩
  · rintro ⟨hI, hn⟩
    have le : I.encard ≤ 1 := by
      rw [← Set.Finite.cast_ncard_eq (Set.toFinite I)]
      exact_mod_cast hn.trans hr
    rcases Set.encard_le_one_iff_eq.mp le with rfl | ⟨x, rfl⟩
    · exact P.empty_indep
    · exact (matroidReducedCore_isNonloop M (hI (Set.mem_singleton x))).indep

private theorem hasUniformCore_dual {α : Type*} [Fintype α] (M : Matroid α)
    (h : HasUniformCore M✶) : HasUniformCore M := by
  let P := matroidReducedCore M
  have h' := (hasUniformCore_iff_reducedCore_uniform M✶).mp h
  rw [matroidReducedCore_dual] at h'
  change ∀ I, P✶.Indep I ↔ I ⊆ P✶.E ∧ I.ncard ≤ P✶.eRank.toNat at h'
  let r := P✶.eRank.toNat
  have hr : r ≤ P.E.ncard := ENat.toNat_le_toNat P✶.eRank_le_encard_ground
    (Set.toFinite P.E).encard_lt_top.ne
  have he : P✶ = finiteUniformMatroid r P.E := by
    refine Matroid.ext_indep rfl fun I hI => ?_
    exact (h' I).trans (finiteUniformMatroid_indep_iff r P.E I).symm
  have hU : P = finiteUniformMatroid (P.E.ncard - r) P.E := by
    have hh := congrArg Matroid.dual he
    rw [Matroid.dual_dual, finiteUniformMatroid_dual _ _ hr] at hh
    exact hh
  apply (hasUniformCore_iff_reducedCore_uniform M).mpr
  have hRank : P.eRank.toNat = P.E.ncard - r := by
    have he := congrArg (fun Q : Matroid α => Q.eRank.toNat) hU
    change P.eRank.toNat = (finiteUniformMatroid (P.E.ncard - r) P.E).eRank.toNat at he
    rw [finiteUniformMatroid_eRank _ _ (Nat.sub_le _ _)] at he
    exact he
  intro I
  change P.Indep I ↔ I ⊆ P.E ∧ I.ncard ≤ P.eRank.toNat
  rw [hRank]
  conv_lhs => rw [hU, finiteUniformMatroid_indep_iff]

private theorem rank_nat_add_dual {α : Type*} [Fintype α] (M : Matroid α) :
    M.eRank.toNat + M✶.eRank.toNat = M.E.toFinset.card := by
  have h := congrArg ENat.toNat M.eRank_add_eRank_dual
  rw [ENat.toNat_add ((M.eRank_ne_top_iff).mpr inferInstance)
    ((M✶.eRank_ne_top_iff).mpr inferInstance)] at h
  simpa only [← Set.ncard_def, Set.ncard_eq_toFinset_card'] using h

private theorem uniformCore_of_small_rank_or_dual {α : Type*} [Fintype α] (M : Matroid α)
    (h : M.eRank.toNat ≤ 1 ∨ M✶.eRank.toNat ≤ 1) : HasUniformCore M := by
  rcases h with hr | hr
  · apply core_uniform_of_rank_le_one
    rw [matroidReducedCore_rank]
    omega
  · apply hasUniformCore_dual
    apply core_uniform_of_rank_le_one
    rw [matroidReducedCore_rank]
    omega

private theorem paving_profile_of_avoids {α : Type*} [Fintype α] (M : Matroid α)
    (hM : AvoidsLoopTriangleAndDual M) (hloop : ∀ ⦃x⦄, x ∈ M.E → M.IsNonloop x)
    (hP : PavingCircuits M) : ProperCyclicFlats_defects_one M := by
  intro F hF h0 hE
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h0
  obtain ⟨C, hCF, hC, _⟩ := hF.2 x hx
  have hclF : M.closure C ⊆ F := (M.closure_mono hCF).trans_eq hF.1.closure
  have hCne : M.closure C ≠ M.E := fun he => hE (hF.1.subset_ground.antisymm (he ▸ hclF))
  have hcl := isCircuit_of_closure_eq_of_proper hM hloop hC hCne
  have hFinC := (M.isRkFinite_of_finite (Set.toFinite C)).eRk_lt_top.ne
  have hFinF := (M.isRkFinite_of_finite (Set.toFinite F)).eRk_lt_top.ne
  have hRank : M.eRank ≠ ⊤ := (M.eRank_ne_top_iff).mpr inferInstance
  have hlt : M.eRk F < M.eRank := by
    refine lt_of_le_of_ne (M.eRk_le_eRank F) fun h => hE ?_
    simpa only [hF.1.closure, M.closure_ground] using
      (M.isRkFinite_of_finite (Set.toFinite F)).closure_eq_closure_of_subset_of_eRk_ge_eRk
        hF.1.subset_ground (by rw [M.eRk_ground, h])
  have hlt' : (M.eRk F).toNat < M.eRank.toNat := by
    rw [← ENat.natCast_toNat hFinF, ← ENat.natCast_toNat hRank] at hlt
    exact_mod_cast hlt
  have hp := ENat.toNat_le_toNat (hP C hC) (Set.toFinite C).encard_lt_top.ne
  change M.eRank.toNat ≤ C.ncard at hp
  have hn := ENat.toNat_le_toNat (M.eRk_mono hCF) hFinF
  have hSize : (M.eRk C).toNat + 1 = C.ncard := by
    have he := congrArg ENat.toNat hC.eRk_add_one_eq
    rwa [ENat.toNat_add hFinC (by simp), ENat.toNat_one] at he
  have hEq : M.eRk F = M.eRk C := by
    rw [← ENat.natCast_toNat hFinC, ← ENat.natCast_toNat hFinF]
    exact_mod_cast (show (M.eRk F).toNat = (M.eRk C).toNat by omega)
  have hFC : F = C := by
    have he := (M.isRkFinite_of_finite (Set.toFinite C)).closure_eq_closure_of_subset_of_eRk_ge_eRk
      hCF hEq.le
    exact hF.1.closure.symm.trans (he.symm.trans hcl)
  unfold splitFlatParameter
  rw [hFC]
  exact Prod.ext (by omega) (by omega)

private theorem rank_eq_pair_blocks_add_coloops {α : Type*} [Fintype α] (M : Matroid α)
    (P : ParallelPairPartition (matroidReducedCore M)) : M.eRank.toNat = P.blocks + M.coloops.ncard := by
  have hc := ENat.toNat_le_toNat M.coloops_indep.encard_le_eRank ((M.eRank_ne_top_iff).mpr inferInstance)
  change M.coloops.ncard ≤ M.eRank.toNat at hc
  rw [← P.rank_eq_blocks, matroidReducedCore_rank, Nat.sub_add_cancel hc]

private theorem dual_rank_eq_pair_blocks_add_loops {α : Type*} [Fintype α] (M : Matroid α)
    (P : ParallelPairPartition (matroidReducedCore M)) : M✶.eRank.toNat = P.blocks + M.loops.ncard := by
  let Q : ParallelPairPartition (matroidReducedCore M✶) := by
    rw [matroidReducedCore_dual]
    exact P.dual
  have h := rank_eq_pair_blocks_add_coloops M✶ Q
  rw [Matroid.dual_coloops] at h
  have hSize := Q.card_eq_twice_blocks
  have hSize' := P.card_eq_twice_blocks
  have hGround : (matroidReducedCore M✶).E = (matroidReducedCore M).E := by
    rw [matroidReducedCore_dual, Matroid.dual_ground]
  have hCard := Set.toFinset_congr hGround
  have heCard : (matroidReducedCore M✶).E.toFinset.card = (matroidReducedCore M).E.toFinset.card :=
    congrArg Finset.card hCard
  have he : Q.blocks = P.blocks := by omega
  simpa only [he] using h

private theorem core_eq_self_of_no_loops_or_coloops {α : Type*} (M : Matroid α)
    (hl : M.loops = ∅) (hc : M.coloops = ∅) : matroidReducedCore M = M := by
  rw [matroidReducedCore_eq_ground_restrict, hl, hc, Set.sdiff_empty, Set.sdiff_empty,
    M.restrict_ground_eq_self]

/-- At ranks and coranks at least two the avoidance condition gives either
a circuit-hyperplane profile or a core of rank-one pairs. The four-element
case with two pairs belongs to the circuit-hyperplane case. -/
theorem avoidsLoopTriangleAndDual_profile_or_pairs {α : Type*} [Fintype α] (M : Matroid α)
    (hM : AvoidsLoopTriangleAndDual M) (hr : 2 ≤ M.eRank.toNat) (hc : 2 ≤ M✶.eRank.toNat) :
    (ProperCyclicFlatsAntichain M ∧ ProperCyclicFlats_defects_one M) ∨
      ∃ P : ParallelPairPartition (matroidReducedCore M),
        ¬ (M.eRank.toNat = 2 ∧ M✶.eRank.toNat = 2 ∧ P.blocks = 2) := by
  have sparse (hl : M.loops = ∅) (hp : PavingCircuits M) :
      ProperCyclicFlatsAntichain M ∧ ProperCyclicFlats_defects_one M := by
    refine ⟨properCyclicFlatsAntichain_of_paving M hp, paving_profile_of_avoids M hM ?_ hp⟩
    intro x hx
    apply (Matroid.not_isLoop_iff hx).mp
    intro hx'
    have h : x ∈ M.loops := hx'
    rw [hl] at h
    exact h
  have pair (P : ParallelPairPartition (matroidReducedCore M)) :
      (ProperCyclicFlatsAntichain M ∧ ProperCyclicFlats_defects_one M) ∨
        ∃ Q : ParallelPairPartition (matroidReducedCore M),
          ¬ (M.eRank.toNat = 2 ∧ M✶.eRank.toNat = 2 ∧ Q.blocks = 2) := by
    by_cases h : M.eRank.toNat = 2 ∧ M✶.eRank.toNat = 2 ∧ P.blocks = 2
    · have hL := dual_rank_eq_pair_blocks_add_loops M P
      have hl : M.loops = ∅ := (Set.ncard_eq_zero (s := M.loops)).mp (by omega)
      refine Or.inl (sparse hl fun C hC => ?_)
      have ht := has_no_singleton_circuits (fun {x} hx =>
        (Matroid.not_isLoop_iff hx).mp (fun he => by
          have hj : x ∈ M.loops := he
          rwa [hl] at hj)) hC
      rw [← ENat.natCast_toNat ((M.eRank_ne_top_iff).mpr inferInstance), h.1]
      exact (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr ht
    · exact Or.inr ⟨P, h⟩
  by_cases hl : M.loops.Nonempty
  · obtain ⟨P⟩ := pair_core_of_loop M hM hr hl
    exact pair P
  by_cases hc' : M.coloops.Nonempty
  · have hDual : AvoidsLoopTriangleAndDual M✶ := ⟨hM.2, by simpa using hM.1⟩
    obtain ⟨P⟩ := pair_core_of_loop M✶ hDual hc (by simpa only [Matroid.dual_loops] using hc')
    apply pair
    have Q := P.dual
    rw [matroidReducedCore_dual, Matroid.dual_dual] at Q
    exact Q
  have hl' := Set.not_nonempty_iff_eq_empty.mp hl
  have he := core_eq_self_of_no_loops_or_coloops M hl' (Set.not_nonempty_iff_eq_empty.mp hc')
  rcases hasPavingOrPairCore_of_avoidsLoopTriangleAndDual M hM with h | ⟨P⟩
  · exact Or.inl (sparse hl' (he ▸ h))
  · obtain ⟨Q⟩ := P
    exact pair Q

private noncomputable def tutteShift : MvPolynomial Bool ℤ →+* MvPolynomial Bool ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun b => MvPolynomial.X b + 1)

private noncomputable def pairShiftedPolynomial (R : Type*) [CommSemiring R] (l c m : ℕ) :
    MvPolynomial Bool R :=
  (MvPolynomial.X true + 1)^l * (MvPolynomial.X false + 1)^c *
    (MvPolynomial.X true + MvPolynomial.X false + MvPolynomial.C 2)^m

private theorem pair_shifted_eq {α : Type*} [Fintype α] (M : Matroid α)
    (P : ParallelPairPartition (matroidReducedCore M)) :
    tutteShift (matroidTuttePolynomial M) =
      pairShiftedPolynomial ℤ M.loops.ncard M.coloops.ncard P.blocks := by
  rw [matroidTuttePolynomial_core_factor M, P.tutte]
  simp only [tutteShift, pairShiftedPolynomial, map_mul, map_pow, map_add, MvPolynomial.eval₂Hom_X',
    ← Set.ncard_eq_toFinset_card']
  norm_num
  ring

private theorem nat_mul_support {P Q : MvPolynomial Bool ℕ} {a b : Bool →₀ ℕ}
    (ha : a ∈ P.support) (hb : b ∈ Q.support) : a + b ∈ (P * Q).support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
  have h := Finset.single_le_sum (f := fun x : (Bool →₀ ℕ) × (Bool →₀ ℕ) =>
    P.coeff x.1 * Q.coeff x.2) (fun _ _ => Nat.zero_le _)
    (Finset.mem_antidiagonal.mpr (rfl : (a, b).1 + (a, b).2 = a + b))
  exact Nat.ne_of_gt ((Nat.mul_pos (Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp ha))
    (Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hb))).trans_le h)

private theorem nat_pow_support {P : MvPolynomial Bool ℕ} {e : Bool →₀ ℕ}
    (he : e ∈ P.support) (n : ℕ) : n • e ∈ (P ^ n).support := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact nat_mul_support ih he

private theorem pair_shifted_coeff_ne_zero (l c a b : ℕ) :
    (pairShiftedPolynomial ℤ l c (a + b)).coeff
      (tutteExponent (l + a, c + b)) ≠ 0 := by
  let X : MvPolynomial Bool ℕ := MvPolynomial.X false
  let Y : MvPolynomial Bool ℕ := MvPolynomial.X true
  let Z := Y + X + MvPolynomial.C 2
  have hx : Finsupp.single false 1 ∈ (X + 1).support := by
    simp [MvPolynomial.mem_support_iff, X]
  have hy : Finsupp.single true 1 ∈ (Y + 1).support := by
    simp [MvPolynomial.mem_support_iff, Y]
  have hxZ : Finsupp.single false 1 ∈ Z.support := by
    simp [Z, X, Y, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_X]
  have hyZ : Finsupp.single true 1 ∈ Z.support := by
    simp [Z, X, Y, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_X]
  have hs := nat_mul_support (nat_mul_support (nat_pow_support hy l) (nat_pow_support hx c))
    (nat_mul_support (nat_pow_support hyZ a) (nat_pow_support hxZ b))
  rw [← pow_add] at hs
  have he : l • Finsupp.single true 1 + c • Finsupp.single false 1 +
      (a • Finsupp.single true 1 + b • Finsupp.single false 1) = tutteExponent (l + a, c + b) := by
    ext x
    cases x <;> simp [tutteExponent]
  rw [he] at hs
  have hm : MvPolynomial.map (Nat.castRingHom ℤ) (pairShiftedPolynomial ℕ l c (a + b)) =
      pairShiftedPolynomial ℤ l c (a + b) := by simp [pairShiftedPolynomial]
  rw [← hm, MvPolynomial.coeff_map]
  exact Nat.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hs)

private theorem pair_shifted_totalDegree_le (l c m : ℕ) :
    (pairShiftedPolynomial ℤ l c m).totalDegree ≤ l + c + m := by
  let X : MvPolynomial Bool ℤ := MvPolynomial.X false
  let Y : MvPolynomial Bool ℤ := MvPolynomial.X true
  let Z := Y + X + MvPolynomial.C 2
  have hX : (X + 1).totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans (by
    simp [X, MvPolynomial.totalDegree_one])
  have hY : (Y + 1).totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans (by
    simp [Y, MvPolynomial.totalDegree_one])
  have hZ : Z.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (by simp [X, Y]))
      (by rw [MvPolynomial.totalDegree_C]; decide))
  have dl := (MvPolynomial.totalDegree_pow (Y + 1) l).trans (Nat.mul_le_mul_left l hY)
  have dc := (MvPolynomial.totalDegree_pow (X + 1) c).trans (Nat.mul_le_mul_left c hX)
  have dm := (MvPolynomial.totalDegree_pow Z m).trans (Nat.mul_le_mul_left m hZ)
  exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add
    ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add dl dc)) dm) |>.trans (by simp)

private theorem degree_of_tutteExponent (a : ℕ × ℕ) :
    (tutteExponent a).sum (fun _ t => t) = a.1 + a.2 := by
  unfold tutteExponent
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

private theorem pair_marker (r c m : ℕ) (hr : 2 ≤ r) (hc : 2 ≤ c) (hmr : m ≤ r) (hmc : m ≤ c)
    (hne : ¬ (r = 2 ∧ c = 2 ∧ m = 2)) :
    ∃ a b : ℕ, a + b = m ∧ 0 < c - m + a ∧ 0 < r - m + b ∧
      (r - m + b, c - m + a) ≠ (1, 1) := by
  by_cases hl : m < c
  · exact ⟨0, m, by omega, by omega, by omega, fun h => by have := congrArg Prod.fst h; omega⟩
  by_cases hk : m < r
  · exact ⟨m, 0, by omega, by omega, by omega, fun h => by have := congrArg Prod.snd h; omega⟩
  exact ⟨1, m - 1, by omega, by omega, by omega, fun h => by have := congrArg Prod.fst h; omega⟩

set_option maxHeartbeats 600000 in
private theorem avoidance_GInvariant_relation_high {α ι : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (r c : ℕ)
    (hr : 2 ≤ r) (hc : 2 ≤ c) (hSize : r + c = Fintype.card α)
    (hM : ∀ i ∈ s, AvoidsLoopTriangleAndDual (M i))
    (hE : ∀ i ∈ s, (M i).E = Set.univ) (hR : ∀ i ∈ s, (M i).eRank.toNat = r)
    (hT : ∑ i ∈ s, w i • matroidTuttePolynomial (M i) = 0)
    (p : List ℕ) : ∑ i ∈ s, w i * (matroidGInvariant (M i) p : ℤ) = 0 := by
  let good (i : ι) := ProperCyclicFlatsAntichain (M i) ∧ ProperCyclicFlats_defects_one (M i)
  let A := s.filter good
  let B := s.filter fun i => ¬ good i
  have hC (i : ι) (hi : i ∈ s) : (M i)✶.eRank.toNat = c := by
    have h := rank_nat_add_dual (M i)
    rw [hR i hi, ← Set.ncard_eq_toFinset_card', hE i hi, Set.ncard_univ, Nat.card_eq_fintype_card, ← hSize] at h
    omega
  have hPick (i : ι) (hi : i ∈ B) :
      ∃ P : ParallelPairPartition (matroidReducedCore (M i)),
        ¬ ((M i).eRank.toNat = 2 ∧ (M i)✶.eRank.toNat = 2 ∧ P.blocks = 2) := by
    obtain ⟨his, hib⟩ := Finset.mem_filter.mp hi
    exact (avoidsLoopTriangleAndDual_profile_or_pairs (M i) (hM i his)
      (by rw [hR i his]; exact hr) (by rw [hC i his]; exact hc)).resolve_left hib
  let P (i : ι) (hi : i ∈ B) := Classical.choose (hPick i hi)
  let tag (i : ι) := if h : i ∈ B then (P i h).blocks else 0
  let tags := B.image tag
  let fiber (m : ℕ) := B.filter fun i => tag i = m
  let weight (m : ℕ) : ℤ := ∑ i ∈ fiber m, w i
  have hTag (i : ι) (hi : i ∈ B) : tag i = (P i hi).blocks := by simp [tag, hi]
  have hCounts (i : ι) (hi : i ∈ B) :
      r = tag i + (M i).coloops.ncard ∧ c = tag i + (M i).loops.ncard := by
    have his := (Finset.mem_filter.mp hi).1
    rw [hTag i hi, ← hR i his, ← hC i his]
    exact ⟨rank_eq_pair_blocks_add_coloops (M i) (P i hi), dual_rank_eq_pair_blocks_add_loops (M i) (P i hi)⟩
  have hShift (i : ι) (hi : i ∈ B) :
      tutteShift (matroidTuttePolynomial (M i)) =
        pairShiftedPolynomial ℤ (c - tag i) (r - tag i) (tag i) := by
    have hh := hCounts i hi
    rw [pair_shifted_eq (M i) (P i hi), ← hTag i hi]
    rw [show (M i).loops.ncard = c - tag i by omega,
      show (M i).coloops.ncard = r - tag i by omega]
  have hGkey (i j : ι) (hi : i ∈ B) (hj : j ∈ B) (ht : tag i = tag j) :
      matroidGInvariant (M i) = matroidGInvariant (M j) := by
    have hli := (hCounts i hi).2
    have hlj := (hCounts j hj).2
    have hLoop : (M i).loops.encard = (M j).loops.encard := by
      rw [← Set.Finite.cast_ncard_eq (Set.toFinite (M i).loops),
        ← Set.Finite.cast_ncard_eq (Set.toFinite (M j).loops)]
      exact_mod_cast (show (M i).loops.ncard = (M j).loops.ncard by omega)
    have hGround : (M i).E.encard = (M j).E.encard := by
      rw [hE i (Finset.mem_filter.mp hi).1, hE j (Finset.mem_filter.mp hj).1]
    let e := (P i hi).groundIso (P j hj) (by rwa [← hTag i hi, ← hTag j hj])
    have he := (liftReducedCoreConfiguration _ _ hLoop hGround e.cyclicFlatConfigIso).finiteMatroidGInvariant_eq
    simpa only [finiteMatroidGInvariant_eq_ambient] using he
  have hTkey (i j : ι) (hi : i ∈ B) (hj : j ∈ B) (ht : tag i = tag j) :
      matroidTuttePolynomial (M i) = matroidTuttePolynomial (M j) := by
    rw [← matroidChainTutte_one_rename, ← matroidChainTutte_one_rename,
      matroidChainTutte_eq_of_GInvariant_eq _ _ (hGkey i j hi hj ht) 1]
  have hFiber {D : Type} [AddCommGroup D] (m : ℕ) (g : ι → D) (j : ι)
      (hj : j ∈ B) (hjm : tag j = m)
      (hg : ∀ i ∈ B, tag i = tag j → g i = g j) :
      ∑ i ∈ fiber m, w i • g i = weight m • g j := by
    change _ = (∑ i ∈ fiber m, w i) • g j
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi, him⟩ := Finset.mem_filter.mp hi
    rw [hg i hi (him.trans hjm.symm)]
  have hGroup {D : Type} [AddCommGroup D] (g : ι → D) :
      ∑ i ∈ B, w i • g i = ∑ m ∈ tags, ∑ i ∈ fiber m, w i • g i :=
    (Finset.sum_fiberwise_of_maps_to (t := tags)
      (fun i hi => Finset.mem_image_of_mem tag hi) (fun i => w i • g i)).symm
  have hZero : ∀ m ∈ tags, weight m = 0 := by
    intro m hm
    by_contra hn
    let nz := tags.filter fun t => weight t ≠ 0
    obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image nz id
      ⟨m, Finset.mem_filter.mpr ⟨hm, hn⟩⟩
    obtain ⟨hdT, hdW⟩ := Finset.mem_filter.mp hd
    obtain ⟨j, hj, hjd⟩ := Finset.mem_image.mp hdT
    have hCounts' := hCounts j hj
    have hjS := (Finset.mem_filter.mp hj).1
    have hN : ¬ (r = 2 ∧ c = 2 ∧ d = 2) := fun h =>
      Classical.choose_spec (hPick j hj) ⟨(hR j hjS).trans h.1, (hC j hjS).trans h.2.1,
        (hTag j hj).symm.trans (hjd.trans h.2.2)⟩
    rw [hjd] at hCounts'
    obtain ⟨a, b, hab, ha, hb, hne⟩ := pair_marker r c d hr hc (by omega) (by omega) hN
    let u := r - d + b
    let v := c - d + a
    let g (i : ι) := matroidTutteShiftedCoeff (M i) u v
    have hCoeff : ∑ i ∈ s, w i • g i = 0 := by
      have hh := congrArg (fun T => MvPolynomial.lcoeff (R := ℤ) (tutteExponent (v, u)) (tutteShift T)) hT
      simp only [map_sum, map_zsmul, map_zero] at hh
      have hExp : tutteExponent (v, u) = Finsupp.single false u + Finsupp.single true v := by
        rw [tutteExponent, add_comm]
      rw [hExp] at hh
      exact hh
    have hA : ∑ i ∈ A, w i • g i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hg := (Finset.mem_filter.mp hi).2
      have hz := matroidTutteShiftedCoeff_eq_zero_of_properCyclicFlats_defects_one (M i)
        hg.1 hg.2 hb ha hne
      change w i • matroidTutteShiftedCoeff (M i) u v = 0
      rw [hz, smul_zero]
    have hSplit : (∑ i ∈ A, w i • g i) + (∑ i ∈ B, w i • g i) =
        ∑ i ∈ s, w i • g i := Finset.sum_filter_add_sum_filter_not s good _
    rw [hA, zero_add, hCoeff] at hSplit
    rw [hGroup, Finset.sum_eq_single_of_mem d hdT] at hSplit
    · have hje : g j ≠ 0 := by
        change (tutteShift (matroidTuttePolynomial (M j))).coeff
          (Finsupp.single false u + Finsupp.single true v) ≠ 0
        have hMarker := pair_shifted_coeff_ne_zero (c - d) (r - d) a b
        rw [hab] at hMarker
        rw [hShift j hj, hjd, add_comm]
        exact hMarker
      rw [hFiber d g j hj hjd (fun i hi heq => by
        change matroidTutteShiftedCoeff (M i) u v = matroidTutteShiftedCoeff (M j) u v
        rw [matroidTutteShiftedCoeff, matroidTutteShiftedCoeff, hTkey i j hi hj heq])] at hSplit
      have hmul : weight d * g j = 0 := by simpa [zsmul_eq_mul] using hSplit
      exact hdW ((mul_eq_zero.mp hmul).resolve_right hje)
    · intro k hk hkne
      obtain ⟨i, hi, hik⟩ := Finset.mem_image.mp hk
      rw [hFiber k g i hi hik (fun j hj heq => by
        change matroidTutteShiftedCoeff (M j) u v = matroidTutteShiftedCoeff (M i) u v
        rw [matroidTutteShiftedCoeff, matroidTutteShiftedCoeff, hTkey j i hj hi heq])]
      by_cases hw : weight k = 0
      · rw [hw, zero_smul]
      · have hk' : d ≤ k := hmin k (Finset.mem_filter.mpr ⟨hk, hw⟩)
        have hci := hCounts i hi
        rw [hik] at hci
        have hg : g i = 0 := by
          by_contra hnz
          have he : tutteExponent (v, u) ∈ (tutteShift (matroidTuttePolynomial (M i))).support := by
            rw [MvPolynomial.mem_support_iff, tutteExponent, add_comm]
            exact hnz
          have hdegree := MvPolynomial.le_totalDegree he
          rw [degree_of_tutteExponent, hShift i hi, hik] at hdegree
          have hUpper := pair_shifted_totalDegree_le (c - k) (r - k) k
          dsimp [u, v] at hdegree
          omega
        rw [hg, smul_zero]
  have hBad {D : Type} [AddCommGroup D] (g : ι → D)
      (hg : ∀ i j, i ∈ B → j ∈ B → tag i = tag j → g i = g j) :
      ∑ i ∈ B, w i • g i = 0 := by
    rw [hGroup]
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hk
    rw [hFiber k g j hj hjk (fun i hi => hg i j hi hj), hZero k hk, zero_smul]
  have hTB := hBad (fun i => matroidTuttePolynomial (M i)) hTkey
  have hTA : ∑ i ∈ A, w i • matroidTuttePolynomial (M i) = 0 := by
    have he := Finset.sum_filter_add_sum_filter_not s good (fun i => w i • matroidTuttePolynomial (M i))
    change (∑ i ∈ A, w i • matroidTuttePolynomial (M i)) +
      (∑ i ∈ B, w i • matroidTuttePolynomial (M i)) = _ at he
    rwa [hTB, add_zero, hT] at he
  have hGA := elementarySplit_GInvariant_sum_eq_zero_of_tutte_relation A w M r
    (fun i hi => (Finset.mem_filter.mp hi).2.1) (fun i hi => hE i (Finset.mem_filter.mp hi).1)
    (fun i hi => hR i (Finset.mem_filter.mp hi).1) hTA p
  have hGB := hBad (fun i => (matroidGInvariant (M i) p : ℤ))
    (fun i j hi hj he => by rw [hGkey i j hi hj he])
  rw [← Finset.sum_filter_add_sum_filter_not s good]
  change (∑ i ∈ A, w i * (matroidGInvariant (M i) p : ℤ)) +
    (∑ i ∈ B, w i * (matroidGInvariant (M i) p : ℤ)) = 0
  rw [hGA, zero_add]
  simpa only [zsmul_eq_mul, Int.cast_id] using hGB

/-- The ordinary Tutte polynomial is valuatively universal over the
rationals on the class avoiding a loop plus a triangle and its dual. -/
theorem matroidAvoidsLoopTriangleAndDual_tutte_universal {α : Type*} [Fintype α] (r : ℕ)
    (f : Matroid α → ℚ) (hval : IsMatroidValuationOnRank r f)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M) :
    ∃ L : MvPolynomial Bool ℚ →ₗ[ℚ] ℚ, ∀ M : Matroid α,
      AvoidsLoopTriangleAndDual M → M.E = Set.univ → M.eRank.toNat = r →
      L (matroidTuttePolynomialRat M) = f M := by
  classical
  by_cases hSize : r ≤ Fintype.card α
  · let c := Fintype.card α - r
    have hSize' : r + c = Fintype.card α := by omega
    by_cases hHigh : 2 ≤ r ∧ 2 ≤ c
    · refine matroidTutte_universal_on_of_integer_GInvariant_relations r
        AvoidsLoopTriangleAndDual ?_ f hval hinv
      intro ι s w M hC hE hr hT p
      exact avoidance_GInvariant_relation_high s w M r c hHigh.1 hHigh.2 hSize' hC hE hr hT p
    · obtain ⟨L, hL⟩ := matroidUniformCore_tutte_universal r f hval hinv
      refine ⟨L, fun M _ hE hR => hL M (uniformCore_of_small_rank_or_dual M ?_) hE hR⟩
      have h := rank_nat_add_dual M
      rw [← Set.ncard_eq_toFinset_card', hE, Set.ncard_univ, Nat.card_eq_fintype_card, ← hSize', hR] at h
      omega
  · refine ⟨0, fun M _ hE hR => ?_⟩
    have h := rank_nat_add_dual M
    rw [← Set.ncard_eq_toFinset_card', hE, Set.ncard_univ, Nat.card_eq_fintype_card, hR] at h
    omega

/-- Tutte sufficiency under the two excluded-minor conditions. -/
theorem matroidAvoidsLoopTriangleAndDual_invariants_eq_of_tutte_eq {α β : Type}
    [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (hM : AvoidsLoopTriangleAndDual M) (hN : AvoidsLoopTriangleAndDual N)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N :=
  matroidPavingOrPairCore_invariants_eq_of_tutte_eq M N
    (hasPavingOrPairCore_of_avoidsLoopTriangleAndDual M hM)
    (hasPavingOrPairCore_of_avoidsLoopTriangleAndDual N hN) hT

end DaisyRips
