/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CyclicFlatGInvariant
import DaisyRips.Matroid.CyclicFlatCounts
import DaisyRips.Matroid.GInvariantUniversality
import DaisyRips.Matroid.TutteClassCoefficients
import Mathlib.Combinatorics.Matroid.Minor.Order

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The nonendpoint cyclic flats of a loopless, coloopless elementary split
matroid form an antichain. -/
def ProperCyclicFlatsAntichain {α : Type*} (M : Matroid α) : Prop :=
  ∀ ⦃F H : Set α⦄, matroidIsCyclicFlat M F → matroidIsCyclicFlat M H →
    F ≠ ∅ → F ≠ M.E → H ≠ ∅ → H ≠ M.E → F ⊆ H → F = H

/-- A labeled minor of the form loop plus parallel pair plus coloop. The
circuit forces the two parallel elements to be nonloops and noncoloops. -/
def HasLoopParallelPairColoopMinor {α : Type*} (M : Matroid α) : Prop :=
  ∃ (N : Matroid α) (l p q c : α), N ≤m M ∧ p ≠ q ∧
    N.E = {l, p, q, c} ∧ N.IsLoop l ∧ N.IsCircuit {p, q} ∧ N.IsColoop c

/-- Excluding a loop plus a parallel pair plus a coloop as a minor implies
the proper-cyclic-flat antichain condition. -/
theorem properCyclicFlatsAntichain_of_no_loopParallelPairColoopMinor {α : Type*}
    (M : Matroid α) (hM : ¬ HasLoopParallelPairColoopMinor M) : ProperCyclicFlatsAntichain M := by
  intro F G hF hG hF0 _ _ hGE hFG
  by_contra hne
  apply hM
  obtain ⟨i, hi⟩ := M.exists_isBasis F hF.1.subset_ground
  have hiF : M.closure i = F := hi.closure_eq_closure.trans hF.1.closure
  have hFi : ¬ F ⊆ i := by
    intro hsub
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hF0
    obtain ⟨C, hCF, hC, _⟩ := hF.2 x hx
    exact hC.dep.not_indep (hi.indep.subset (hCF.trans hsub))
  obtain ⟨l, hlF, hli⟩ := Set.not_subset.mp hFi
  have hGF : ¬ G ⊆ F := fun h => hne (Set.Subset.antisymm hFG h)
  obtain ⟨g, hgG, hgF⟩ := Set.not_subset.mp hGF
  have hQ := (matroidIsCyclicFlat_contract_sdiff_iff hF hFG hG.1.subset_ground).mpr hG
  obtain ⟨C, hCG, hC, hgC⟩ := hQ.2 g ⟨hgG, hgF⟩
  have hg : (M ／ F).IsNonloop g :=
    Matroid.contract_isNonloop_iff.mpr ⟨hG.1.subset_ground hgG, by simpa [hF.1.closure]⟩
  have hCsub : ¬ C ⊆ {g} := by
    intro h
    exact hC.dep.not_indep (hg.indep.subset h)
  obtain ⟨q, hqC, hqg⟩ := Set.not_subset.mp hCsub
  have hgq : g ≠ q := fun h => hqg (Set.mem_singleton_iff.mpr h.symm)
  let P : Set α := {g, q}
  have hPC : P ⊆ C := Set.insert_subset hgC (Set.singleton_subset_iff.mpr hqC)
  let D := C \ P
  have hD : D ⊆ G := Set.sdiff_subset.trans (hCG.trans Set.sdiff_subset)
  have hloops : F \ i ⊆ (M ／ i).loops :=
    fun x hx => Matroid.contract_isLoop_iff_mem_closure.mpr ⟨hiF.symm ▸ hx.1, hx.2⟩
  have hEq : M ／ F = (M ／ i) ＼ (F \ i) := by
    rw [← Matroid.contract_eq_delete_of_subset_loops hloops, Matroid.contract_contract, Set.union_comm,
      Set.sdiff_union_self, Set.union_eq_self_of_subset_right hi.subset]
  rw [hEq, Matroid.delete_isCircuit_iff] at hC
  have hPair : (M ／ (i ∪ D)).IsCircuit P := by
    rw [← Matroid.contract_contract]
    exact hC.1.contract_sdiff_isCircuit ⟨g, Set.mem_insert _ _⟩ hPC
  obtain ⟨c, hcE, hcG⟩ := Set.not_subset.mp
    (show ¬ M.E ⊆ G from fun h => hGE (Set.Subset.antisymm hG.1.subset_ground h))
  have hiDG : i ∪ D ⊆ G := Set.union_subset (hi.subset.trans hFG) hD
  let L := M ／ (i ∪ D)
  let R : Set α := {l, g, q, c}
  have hLoop : L.IsLoop l := Matroid.contract_isLoop_iff_mem_closure.mpr
    ⟨M.closure_mono Set.subset_union_left (hiF.symm ▸ hlF),
      fun h => h.elim hli (fun hd => (hCG hd.1).2 hlF)⟩
  have hcL : c ∈ L.E := ⟨hcE, fun h => hcG (hiDG h)⟩
  have hRE : R ⊆ L.E := by
    have hR : R = insert l (P ∪ {c}) := by ext x; simp [R, P]; tauto
    rw [hR]
    exact Set.insert_subset hLoop.mem_ground
      (Set.union_subset hPair.subset_ground (Set.singleton_subset_iff.mpr hcL))
  have hcR : c ∈ R := by simp [R]
  have hColoop : (L ↾ R).IsColoop c := by
    apply (Matroid.restrict_isColoop_iff hRE).mpr
    refine ⟨fun h => hcG ?_, hcR⟩
    have hRG : R \ {c} ⊆ G := by
      intro x hx
      rcases (show x ∈ R from hx.1) with rfl | rfl | rfl | rfl
      · exact hFG hlF
      · exact hgG
      · exact (hCG hqC).1
      · exact False.elim (hx.2 rfl)
    rw [Matroid.contract_closure_eq] at h
    exact hG.1.closure ▸ M.closure_mono (Set.union_subset hRG hiDG) h.1
  refine ⟨L ↾ R, l, g, q, c, ?_, hgq, rfl, ?_, ?_, hColoop⟩
  · have he : L.E \ (L.E \ R) = R := Set.Subset.antisymm
      (fun x hx => by by_contra hn; exact hx.2 ⟨hx.1, hn⟩)
      (fun x hx => ⟨hRE hx, fun h => h.2 hx⟩)
    have h := M.contract_delete_isMinor (i ∪ D) (L.E \ R)
    change L ＼ (L.E \ R) ≤m M at h
    simpa only [Matroid.delete_eq_restrict, he] using h
  · exact Matroid.restrict_isLoop_iff.mpr ⟨Set.mem_insert _ _, Or.inl hLoop⟩
  · exact (Matroid.restrict_isCircuit_iff hRE).mpr
      ⟨hPair, Set.insert_subset (by simp [R]) (Set.singleton_subset_iff.mpr (by simp [R]))⟩

/-- The proper cyclic-flat antichain condition is preserved by minors. -/
theorem ProperCyclicFlatsAntichain.of_minor {α : Type*} {M N : Matroid α}
    (hM : ProperCyclicFlatsAntichain M) (hNM : N ≤m M) : ProperCyclicFlatsAntichain N := by
  obtain ⟨f, hmono, hf⟩ := matroidCyclicFlats_lift_of_minor hNM
  intro F G hF hG hF0 hFE hG0 hGE hFG
  have proper (X : Set α) (hX : matroidIsCyclicFlat N X) (h0 : X ≠ ∅) (hE : X ≠ N.E) :
      f X ≠ ∅ ∧ f X ≠ M.E := by
    constructor
    · intro he
      exact h0 (by simpa [he] using (hf X hX).2.symm)
    · intro he
      exact hE (by simpa [he, Set.inter_eq_right.mpr hNM.subset] using (hf X hX).2.symm)
  obtain ⟨hF0', hFE'⟩ := proper F hF hF0 hFE
  obtain ⟨hG0', hGE'⟩ := proper G hG hG0 hGE
  have he := hM (hf F hF).1 (hf G hG).1 hF0' hFE' hG0' hGE' (hmono hF hG hFG)
  rw [← (hf F hF).2, he, (hf G hG).2]

/-- The excluded-minor and proper cyclic-flat definitions of an elementary
split matroid agree. -/
theorem properCyclicFlatsAntichain_iff_no_loopParallelPairColoopMinor {α : Type*}
    (M : Matroid α) : ProperCyclicFlatsAntichain M ↔ ¬ HasLoopParallelPairColoopMinor M := by
  refine ⟨?_, properCyclicFlatsAntichain_of_no_loopParallelPairColoopMinor M⟩
  rintro hM ⟨N, l, p, q, c, hNM, hpq, hE, hl, hpair, hc⟩
  let F := N.E \ {c}
  have hpairF : ({p, q} : Set α) ⊆ F := fun x hx =>
    ⟨hpair.subset_ground hx, fun he => hc.notMem_isCircuit hpair (by
      simpa only [Set.mem_singleton_iff.mp he] using hx)⟩
  have hF : matroidIsCyclicFlat N F := by
    constructor
    · rw [Matroid.isFlat_iff_closure_eq]
      apply Set.Subset.antisymm
      · intro x hx
        refine ⟨N.closure_subset_ground _ hx, ?_⟩
        intro he
        have hx' := (Matroid.isColoop_iff_forall_mem_closure_iff_mem.mp hc F).mp (by
          simpa only [Set.mem_singleton_iff.mp he] using hx)
        exact hx'.2 (by simp)
      · exact N.subset_closure _ Set.sdiff_subset
    · intro x hx
      have hxp : x ∈ ({l, p, q, c} : Set α) := hE ▸ hx.1
      rcases hxp with he | he | he | he
      · exact ⟨{l}, Set.singleton_subset_iff.mpr (he ▸ hx), hl.isCircuit, by simp [he]⟩
      · exact ⟨{p, q}, hpairF, hpair, by simp [he]⟩
      · exact ⟨{p, q}, hpairF, hpair, by simp [he]⟩
      · exact False.elim (hx.2 he)
  have hpF : p ∈ F := hpairF (by simp)
  have hp : ¬ N.IsLoop p := by
    intro hp
    have he := hpair.eq_of_dep_subset hp.isCircuit.dep (by simp)
    have hq : q ∈ ({p} : Set α) := by rw [he]; simp
    exact hpq (Set.mem_singleton_iff.mp hq).symm
  have hsub : N.loops ⊆ F := by
    intro x hx
    change N.IsLoop x at hx
    refine ⟨hx.mem_ground, ?_⟩
    intro h
    rw [Set.mem_singleton_iff] at h
    subst x
    exact hx.not_isColoop hc
  have hproper : F ≠ N.E := fun he => (show c ∉ F by simp [F]) (he ▸ hc.mem_ground)
  have he := hM.of_minor hNM (matroidIsCyclicFlat_loops N) hF
    (Set.nonempty_iff_ne_empty.mp ⟨l, hl⟩)
    (fun he => (hproper (Set.Subset.antisymm Set.sdiff_subset (he ▸ hsub))))
    (Set.nonempty_iff_ne_empty.mp ⟨p, hpF⟩) hproper hsub
  apply hp
  change p ∈ N.loops
  rwa [he]

/-- The cyclic-flat rank formula is the uniform rank formula when no
intermediate cyclic flat occurs. -/
theorem matroid_eRk_eq_min_of_endpoint_cyclic_flats {α : Type*}
    (M : Matroid α) (h : ∀ F, matroidIsCyclicFlat M F → F = ∅ ∨ F = M.E)
    {X : Set α} (hX : X ⊆ M.E) : M.eRk X = min M.eRank X.encard := by
  have hR : M.eRk X ≤ M.eRank := (M.eRk_mono hX).trans_eq M.eRk_ground
  have hX' := M.eRk_le_encard X
  rcases h _ (matroidIsCyclicFlat_cyclicFlatOfSubset M hX) with hF | hF
  · have he := matroid_eRk_eq_cyclicFlatOfSubset_expression M hX
    rw [hF] at he
    simp only [Matroid.eRk_empty, sdiff_empty, zero_add] at he
    rw [he, min_eq_right (he ▸ hR)]
  · have he := matroid_eRk_eq_cyclicFlatOfSubset_expression M hX
    rw [hF, M.eRk_ground, Set.sdiff_eq_empty.mpr hX] at he
    simp only [Set.encard_empty, add_zero] at he
    rw [he, min_eq_left (he ▸ hX')]

/-- Proper cyclic flat restrictions of an elementary split core are uniform. -/
theorem elementarySplit_eRk_restrict_properCyclicFlat {α : Type*}
    (M : Matroid α) (hA : ProperCyclicFlatsAntichain M) {F X : Set α}
    (hF : matroidIsCyclicFlat M F) (hF0 : F ≠ ∅) (hFtop : F ≠ M.E) (hX : X ⊆ F) :
    (M ↾ F).eRk X = min (M ↾ F).eRank X.encard := by
  apply matroid_eRk_eq_min_of_endpoint_cyclic_flats
  · intro H hH
    have hHF : H ⊆ F := by simpa using hH.1.subset_ground
    have hc := (matroidIsCyclicFlat_restrict_iff hF.1 hHF).mp hH
    by_cases h0 : H = ∅
    · exact Or.inl h0
    · have htop : H ≠ M.E := fun he =>
        hFtop (Subset.antisymm hF.1.subset_ground (he ▸ hHF))
      exact Or.inr (by simpa using hA hc hF h0 htop hF0 hFtop hHF)
  · simpa using hX

/-- Proper cyclic flat contractions of an elementary split core are uniform. -/
theorem elementarySplit_eRk_contract_properCyclicFlat {α : Type*}
    (M : Matroid α) (hA : ProperCyclicFlatsAntichain M) {F X : Set α}
    (hF : matroidIsCyclicFlat M F) (hF0 : F ≠ ∅) (hFtop : F ≠ M.E)
    (hX : X ⊆ M.E \ F) :
    (M ／ F).eRk X = min (M ／ F).eRank X.encard := by
  apply matroid_eRk_eq_min_of_endpoint_cyclic_flats
  · intro H hH
    have hHF : H ⊆ M.E \ F := by simpa using hH.1.subset_ground
    have hc := (matroidIsCyclicFlat_contract_iff hF hHF).mp hH
    have hU0 : H ∪ F ≠ ∅ := fun he => hF0 (Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (Set.eq_empty_iff_forall_notMem.mp he) x (Or.inr hx))
    by_cases htop : H ∪ F = M.E
    · right
      rw [Matroid.contract_ground, ← htop, Set.union_sdiff_distrib, Set.sdiff_self, Set.union_empty]
      exact ((_root_.sdiff_eq_self_iff_disjoint (x := H) (y := F)).mpr (show Disjoint F H from
        ((Set.disjoint_sdiff_left : Disjoint (M.E \ F) F).mono_left hHF).symm)).symm
    · left
      have he := hA hF hc hF0 hFtop hU0 htop Set.subset_union_right
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      exact (hHF hx).2 (he.symm ▸ (Or.inl hx : x ∈ H ∪ F))
  · simpa using hX


private theorem natural_rank_eq_of_cyclicFlat {α : Type*} [Fintype α] (M : Matroid α)
    {X F : Set α} (hX : X ⊆ M.E) (hF : matroidCyclicFlatOfSubset M X = F) :
    (M.eRk X).toNat = (M.eRk F).toNat + (X \ F).ncard := by
  have h := matroid_eRk_eq_cyclicFlatOfSubset_expression M hX
  rw [hF] at h
  apply_fun ENat.toNat at h
  rw [ENat.toNat_add (M.isRkFinite_of_finite (Set.toFinite F)).eRk_lt_top.ne
    (Set.toFinite (X \ F)).encard_lt_top.ne] at h
  exact h

private theorem natural_rank_le_of_cyclicFlat {α : Type*} [Fintype α] (M : Matroid α)
    (X F : Set α) :
    (M.eRk X).toNat ≤ (M.eRk F).toNat + (X \ F).ncard := by
  have h := matroid_eRk_le_cyclicFlat_expression M X F
  have hFin := (M.isRkFinite_of_finite (Set.toFinite F)).eRk_lt_top.ne
  have hcard := (Set.toFinite (X \ F)).encard_lt_top.ne
  have hr := ENat.toNat_le_toNat h (ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hFin, lt_top_iff_ne_top.mpr hcard⟩).ne
  rw [ENat.toNat_add hFin hcard] at hr
  exact hr

private theorem elementarySplit_cyclicSpanning_of_large_subset {α : Type*} [Fintype α]
    (M : Matroid α) (hA : ProperCyclicFlatsAntichain M) {F X : Set α}
    (hF : matroidIsCyclicFlat M F) (hF0 : F ≠ ∅) (hFtop : F ≠ M.E)
    (hXF : X ⊆ F) (hsize : (M.eRk F).toNat < X.ncard) :
    matroidIsCyclic M X ∧ M.closure X = F := by
  have hlarge (Y : Set α) (hYF : Y ⊆ F) (hy : (M.eRk F).toNat ≤ Y.ncard) : M.closure Y = F := by
    have hR := elementarySplit_eRk_restrict_properCyclicFlat M hA hF hF0 hFtop hYF
    rw [M.restrict_eRk_eq hYF, ← (M ↾ F).eRk_ground, Matroid.restrict_ground_eq,
      M.restrict_eRk_eq Set.Subset.rfl] at hR
    have hle : M.eRk F ≤ Y.encard := by
      rw [← ENat.natCast_toNat (M.isRkFinite_of_finite (Set.toFinite F)).eRk_lt_top.ne,
        ← Set.Finite.cast_ncard_eq (Set.toFinite Y)]
      exact_mod_cast hy
    rw [min_eq_left hle] at hR
    exact ((M.isRkFinite_of_finite (Set.toFinite Y)).closure_eq_closure_of_subset_of_eRk_ge_eRk
      hYF hR.ge).trans hF.1.closure
  refine ⟨(matroidIsCyclic_iff_forall_mem_closure_sdiff (hXF.trans hF.1.subset_ground)).mpr ?_,
    hlarge X hXF hsize.le⟩
  intro x hx
  have hd : (X \ {x}).ncard = X.ncard - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx), Set.ncard_singleton]
  rw [hlarge _ (Set.sdiff_subset.trans hXF) (by omega)]
  exact hXF hx

/-- For an elementary split core, any proper cyclic flat producing positive
corank and nullity is the closure of the cyclic core of that subset. -/
theorem elementarySplit_cyclicFlatOfSubset_eq_of_mixedDefects {α : Type*} [Fintype α]
    (M : Matroid α) (hA : ProperCyclicFlatsAntichain M) {F X : Set α}
    (hF : matroidIsCyclicFlat M F) (hF0 : F ≠ ∅) (hFtop : F ≠ M.E)
    (hX : X ⊆ M.E) (hnull : (M.eRk F).toNat < (X ∩ F).ncard)
    (hcor : (M.eRk F).toNat + (X \ F).ncard < M.eRank.toNat) :
    matroidCyclicFlatOfSubset M X = F := by
  let G := matroidCyclicFlatOfSubset M X
  have hG := matroidIsCyclicFlat_cyclicFlatOfSubset M hX
  have hI := elementarySplit_cyclicSpanning_of_large_subset M hA hF hF0 hFtop
    (X := X ∩ F) Set.inter_subset_right hnull
  have hFG : F ⊆ G := by
    rw [← hI.2]
    exact M.closure_mono (matroidIsCyclic_subset_cyclicCore hI.1 Set.inter_subset_left hX)
  have hG0 : G ≠ ∅ := fun he => hF0 (Set.subset_empty_iff.mp (he ▸ hFG))
  have hGtop : G ≠ M.E := by
    intro he
    have hrank := natural_rank_eq_of_cyclicFlat M hX he
    rw [M.eRk_ground, Set.sdiff_eq_empty.mpr hX, Set.ncard_empty, add_zero] at hrank
    exact (not_le_of_gt hcor) (hrank ▸ natural_rank_le_of_cyclicFlat M X F)
  exact (hA hF hG hF0 hFtop hG0 hGtop hFG).symm


private def mixedDefectSubsets {α : Type*} [Fintype α] (M : Matroid α) (p q : ℕ) :
    Finset (Finset α) :=
  M.E.toFinset.powerset.filter fun S =>
    M.eRank.toNat - matroidFinsetRank M S = p ∧ S.card - matroidFinsetRank M S = q

private def properCyclicFlatSets {α : Type*} [Fintype α] (M : Matroid α) : Finset (Set α) :=
  univ.filter fun F => matroidIsCyclicFlat M F ∧ F ≠ ∅ ∧ F ≠ M.E

/-- Rank defect and nullity of a cyclic flat. -/
def splitFlatParameter {α : Type*} (M : Matroid α) (F : Set α) : ℕ × ℕ :=
  (M.eRank.toNat - (M.eRk F).toNat, F.ncard - (M.eRk F).toNat)

private theorem mixedDefect_cyclicFlat_proper {α : Type*} [Fintype α] (M : Matroid α)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {S : Finset α}
    (hS : S ∈ mixedDefectSubsets M p q) :
    matroidCyclicFlatOfSubset M (S : Set α) ∈ properCyclicFlatSets M := by
  obtain ⟨hsub, hcor, hnull⟩ := Finset.mem_filter.mp hS
  have hSE : (S : Set α) ⊆ M.E := by
    simpa using Finset.coe_subset.mpr (Finset.mem_powerset.mp hsub)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, matroidIsCyclicFlat_cyclicFlatOfSubset M hSE, ?_, ?_⟩
  · intro h0
    have he := natural_rank_eq_of_cyclicFlat M hSE h0
    rw [M.eRk_empty, sdiff_empty, Set.ncard_coe_finset] at he
    change M.eRank.toNat - (M.eRk (S : Set α)).toNat = p at hcor
    change S.card - (M.eRk (S : Set α)).toNat = q at hnull
    norm_num at he
    omega
  · intro hE
    have he := natural_rank_eq_of_cyclicFlat M hSE hE
    rw [M.eRk_ground, Set.sdiff_eq_empty.mpr hSE, Set.ncard_empty, add_zero] at he
    change M.eRank.toNat - (M.eRk (S : Set α)).toNat = p at hcor
    omega

private theorem subsetPair_card {α : Type*} [DecidableEq α] (F E : Finset α) (hFE : F ⊆ E)
    (a b : ℕ) :
    ((E.powerset.filter fun S => (S ∩ F).card = a ∧ (S \ F).card = b)).card =
      F.card.choose a * (E \ F).card.choose b := by
  rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  apply Finset.card_nbij' (fun S => (S ∩ F, S \ F)) (fun p => p.1 ∪ p.2)
  · intro S hS
    obtain ⟨hs, hA, hB⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨inter_subset_right, hA⟩, ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_left F (Finset.mem_powerset.mp hs), hB⟩
  · rintro ⟨A,B⟩ hp
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hp
    obtain ⟨hAF, hAc⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨hBF, hBc⟩ := Finset.mem_powersetCard.mp hB
    have eA : (A ∪ B) ∩ F = A := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      have hn : i ∈ B → i ∉ F := fun hi => (Finset.mem_sdiff.mp (hBF hi)).2
      exact ⟨fun ⟨hab,hf⟩ => hab.resolve_right (fun hb => hn hb hf), fun ha => ⟨Or.inl ha,hAF ha⟩⟩
    have eB : (A ∪ B) \ F = B := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hab,hn⟩ => hab.resolve_left (fun ha => hn (hAF ha)),
        fun hb => ⟨Or.inr hb, (Finset.mem_sdiff.mp (hBF hb)).2⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset
      (hAF.trans hFE) (hBF.trans Finset.sdiff_subset)), by rw [eA, eB, hAc, hBc]; simp⟩
  · intro S _
    change (S ∩ F) ∪ (S \ F) = S
    rw [Finset.union_comm, Finset.sdiff_union_inter]
  · rintro ⟨A,B⟩ hp
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hp
    have hAF := (Finset.mem_powersetCard.mp hA).1
    have hBF := (Finset.mem_powersetCard.mp hB).1
    apply Prod.ext
    · ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      have hn : i ∈ B → i ∉ F := fun hi => (Finset.mem_sdiff.mp (hBF hi)).2
      exact ⟨fun ⟨hab,hf⟩ => hab.resolve_right (fun hb => hn hb hf), fun ha => ⟨Or.inl ha,hAF ha⟩⟩
    · ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hab,hn⟩ => hab.resolve_left (fun ha => hn (hAF ha)),
        fun hb => ⟨Or.inr hb, (Finset.mem_sdiff.mp (hBF hb)).2⟩⟩


private theorem splitFlat_fiber_card {α : Type*} [Fintype α] (M : Matroid α)
    (hA : ProperCyclicFlatsAntichain M) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {F : Set α} (hFmem : F ∈ properCyclicFlatSets M) :
    (((mixedDefectSubsets M p q).filter fun (S : Finset α) => matroidCyclicFlatOfSubset M (S : Set α) = F).card : ℤ) =
      splitConstraintMixedCoefficient M.E.toFinset.card M.eRank.toNat (p,q) (splitFlatParameter M F) := by
  obtain ⟨_, hF, hF0, hFtop⟩ := Finset.mem_filter.mp hFmem
  let k := (M.eRk F).toNat
  let r := M.eRank.toNat
  let a := r - k
  let b := F.ncard - k
  have hk : k ≤ r := ENat.toNat_le_toNat (M.eRk_le_eRank F)
    (by simpa only [← M.eRk_ground] using (M.isRkFinite_of_finite (Set.toFinite M.E)).eRk_lt_top.ne)
  have hkF : k ≤ F.ncard := ENat.toNat_le_toNat (M.eRk_le_encard F)
    (Set.toFinite F).encard_lt_top.ne
  change _ = (if p ≤ a ∧ q ≤ b then
    ((r - a + b).choose (r - a + q) : ℤ) *
      (M.E.toFinset.card - (r - a + b)).choose (a - p) else 0)
  have membership (S : Finset α) :
      S ∈ (mixedDefectSubsets M p q).filter (fun (S : Finset α) => matroidCyclicFlatOfSubset M (S : Set α) = F) →
        S ⊆ M.E.toFinset ∧ p ≤ a ∧ q ≤ b ∧
          (S ∩ F.toFinset).card = k+q ∧ (S \ F.toFinset).card = a-p := by
    intro hs
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsub, hcor, hnull⟩ := Finset.mem_filter.mp hs
    have hSE : (S : Set α) ⊆ M.E := by
      simpa using Finset.coe_subset.mpr (Finset.mem_powerset.mp hsub)
    have hR := natural_rank_eq_of_cyclicFlat M hSE he
    have hOut : (S \ F.toFinset).card = ((S : Set α) \ F).ncard := by
      rw [← Set.ncard_coe_finset, Finset.coe_sdiff, Set.coe_toFinset]
    have hSum := Finset.card_sdiff_add_card_inter S F.toFinset
    have hIn := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := F.toFinset))
    rw [← Set.ncard_eq_toFinset_card'] at hIn
    change r - (M.eRk (S : Set α)).toNat = p at hcor
    change S.card - (M.eRk (S : Set α)).toNat = q at hnull
    change (M.eRk (S : Set α)).toNat = k + _ at hR
    dsimp [a,b]
    exact ⟨Finset.mem_powerset.mp hsub, by omega, by omega, by omega, by omega⟩
  by_cases hab : p ≤ a ∧ q ≤ b
  · rw [ite_eq_left hab]
    have heq : (mixedDefectSubsets M p q).filter (fun (S : Finset α) => matroidCyclicFlatOfSubset M (S : Set α) = F) =
        M.E.toFinset.powerset.filter (fun S => (S ∩ F.toFinset).card = k+q ∧ (S \ F.toFinset).card = a-p) := by
      ext S
      constructor
      · intro hs
        obtain ⟨hsub, _, _, hInt, hDiff⟩ := membership S hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hInt, hDiff⟩
      · intro hs
        obtain ⟨hsub,hInt,hDiff⟩ := Finset.mem_filter.mp hs
        have hSE : (S : Set α) ⊆ M.E := by
          simpa using Finset.coe_subset.mpr (Finset.mem_powerset.mp hsub)
        have hOut : (S \ F.toFinset).card = ((S : Set α) \ F).ncard := by
          rw [← Set.ncard_coe_finset, Finset.coe_sdiff, Set.coe_toFinset]
        have hIn : (S ∩ F.toFinset).card = ((S : Set α) ∩ F).ncard := by
          rw [← Set.ncard_coe_finset, Finset.coe_inter, Set.coe_toFinset]
        have he := elementarySplit_cyclicFlatOfSubset_eq_of_mixedDefects M hA hF hF0 hFtop hSE
          (by change k < _; omega) (by change k + _ < r; dsimp [a] at *; omega)
        have hR := natural_rank_eq_of_cyclicFlat M hSE he
        have hSum := Finset.card_sdiff_add_card_inter S F.toFinset
        change (M.eRk (S : Set α)).toNat = k + _ at hR
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub, ?_, ?_⟩, he⟩
        · change r - (M.eRk (S : Set α)).toNat = p
          dsimp [a] at *
          omega
        · change S.card - (M.eRk (S : Set α)).toNat = q
          omega
    rw [heq, subsetPair_card F.toFinset M.E.toFinset (Set.toFinset_subset_toFinset.mpr hF.1.subset_ground),
      Nat.cast_mul, Finset.card_sdiff_of_subset (Set.toFinset_subset_toFinset.mpr hF.1.subset_ground)]
    have hk' : r - a = k := by dsimp [a]; omega
    have hb' : k + b = F.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card']
      dsimp [b]
      omega
    rw [hk', hb']
  · rw [ite_eq_right hab]
    have he : (mixedDefectSubsets M p q).filter
        (fun (S : Finset α) => matroidCyclicFlatOfSubset M (S : Set α) = F) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S h
      exact hab ⟨(membership S h).2.1, (membership S h).2.2.1⟩
    simp [he]

private theorem elementarySplit_mixedCoefficient_eq_sum {α : Type*} [Fintype α] (M : Matroid α)
    (hA : ProperCyclicFlatsAntichain M) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    matroidTutteShiftedCoeff M p q = ∑ F ∈ properCyclicFlatSets M,
      splitConstraintMixedCoefficient M.E.toFinset.card M.eRank.toNat (p,q) (splitFlatParameter M F) := by
  rw [matroidTutteShiftedCoeff_eq_card]
  change ((mixedDefectSubsets M p q).card : ℤ) = _
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun S : Finset α => matroidCyclicFlatOfSubset M (S : Set α))
    (t := properCyclicFlatSets M) (fun S hS => mixedDefect_cyclicFlat_proper M hp hq hS), Nat.cast_sum]
  exact Finset.sum_congr rfl fun F hF => splitFlat_fiber_card M hA hp hq hF


/-- The proper cyclic flats all have corank and nullity one. -/
def ProperCyclicFlats_defects_one {α : Type*} (M : Matroid α) : Prop :=
  ∀ F, matroidIsCyclicFlat M F → F ≠ ∅ → F ≠ M.E → splitFlatParameter M F = (1, 1)

/-- The only possible mixed coefficient of the shifted Tutte polynomial
under the circuit-hyperplane condition is the coefficient of xy. -/
theorem matroidTutteShiftedCoeff_eq_zero_of_properCyclicFlats_defects_one
    {α : Type*} [Fintype α] (M : Matroid α) (hA : ProperCyclicFlatsAntichain M)
    (h : ProperCyclicFlats_defects_one M) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hne : (p, q) ≠ (1, 1)) : matroidTutteShiftedCoeff M p q = 0 := by
  rw [elementarySplit_mixedCoefficient_eq_sum M hA hp hq]
  refine Finset.sum_eq_zero fun F hF => ?_
  obtain ⟨_, hC, h0, hE⟩ := Finset.mem_filter.mp hF
  rw [h F hC h0 hE]
  have hnot : ¬ (p ≤ 1 ∧ q ≤ 1) := by
    intro hh
    exact hne (Prod.ext (by omega) (by omega))
  simp [splitConstraintMixedCoefficient, hnot]

private theorem splitFlatParameter_pos {α : Type*} [Fintype α] (M : Matroid α) {F : Set α}
    (hF : F ∈ properCyclicFlatSets M) :
    0 < (splitFlatParameter M F).1 ∧ 0 < (splitFlatParameter M F).2 := by
  obtain ⟨_, hC, hF0, hFE⟩ := Finset.mem_filter.mp hF
  have hrFin := M.isRkFinite_of_finite (Set.toFinite M.E)
  have hrF := M.isRkFinite_of_finite (Set.toFinite F)
  have hlt : M.eRk F < M.eRank := by
    refine lt_of_le_of_ne (M.eRk_le_eRank F) fun he => hFE ?_
    have h := hrF.closure_eq_closure_of_subset_of_eRk_ge_eRk hC.1.subset_ground
      (by rw [M.eRk_ground, he])
    rwa [hC.1.closure, M.closure_ground] at h
  have hdep : M.Dep F := by
    obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hF0
    obtain ⟨C, hCF, hC', _⟩ := hC.2 e he
    exact hC'.dep.superset hCF hC.1.subset_ground
  have hn := M.eRk_lt_encard_of_dep_of_finite (Set.toFinite F) hdep
  unfold splitFlatParameter
  have hrt : M.eRank ≠ ⊤ := by simpa only [← M.eRk_ground] using hrFin.eRk_lt_top.ne
  rw [← ENat.natCast_toNat hrF.eRk_lt_top.ne, ← ENat.natCast_toNat hrt] at hlt
  rw [← ENat.natCast_toNat hrF.eRk_lt_top.ne, ← Set.Finite.cast_ncard_eq (Set.toFinite F)] at hn
  exact ⟨Nat.sub_pos_of_lt (by exact_mod_cast hlt), Nat.sub_pos_of_lt (by exact_mod_cast hn)⟩

/-- Counts proper cyclic flats by rank defect and nullity. -/
def splitFlatMultiplicity {α : Type*} [Fintype α] (M : Matroid α) (a : ℕ × ℕ) : ℤ :=
  ((properCyclicFlatSets M).filter fun F => splitFlatParameter M F = a).card

universe u

private theorem splitFlatMultiplicity_expand {γ : Type u} [Fintype γ] (P : Matroid γ) (hP : ProperCyclicFlatsAntichain P)
    (S : Finset (ℕ × ℕ)) (hS : ∀ F ∈ properCyclicFlatSets P, splitFlatParameter P F ∈ S)
    (a : ℕ × ℕ) (ha : 0 < a.1 ∧ 0 < a.2) :
    matroidTutteShiftedCoeff P a.1 a.2 = ∑ b ∈ S, splitFlatMultiplicity P b *
      splitConstraintMixedCoefficient P.E.toFinset.card P.eRank.toNat a b := by
  rw [elementarySplit_mixedCoefficient_eq_sum P hP ha.1 ha.2,
    ← Finset.sum_fiberwise_of_maps_to hS
      (fun F => splitConstraintMixedCoefficient P.E.toFinset.card P.eRank.toNat a
        (splitFlatParameter P F))]
  apply Finset.sum_congr rfl
  intro b hb
  rw [splitFlatMultiplicity, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro F hF
  rw [(Finset.mem_filter.mp hF).2]

private theorem splitFlatMultiplicity_eq_of_tutte_eq {α β : Type u} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β)
    (hM : ProperCyclicFlatsAntichain M) (hN : ProperCyclicFlatsAntichain N)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    splitFlatMultiplicity M = splitFlatMultiplicity N := by
  have hr := matroidRank_eq_of_tutte_eq M N hT
  have hn := matroidGroundCard_eq_of_tutte_eq M N hT
  let A := (properCyclicFlatSets M).image (splitFlatParameter M)
  let B := (properCyclicFlatSets N).image (splitFlatParameter N)
  have hpos : ∀ a ∈ A ∪ B, 0 < a.1 ∧ 0 < a.2 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp ha
      exact splitFlatParameter_pos M hF
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp ha
      exact splitFlatParameter_pos N hF
  have equal := splitConstraintMultiplicities_eq_of_mixedCoefficients_eq
    M.E.toFinset.card M.eRank.toNat (A ∪ B)
      (splitFlatMultiplicity M) (splitFlatMultiplicity N) (by
        intro a ha
        rw [← splitFlatMultiplicity_expand M hM _ (fun F hF => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hF))
          a (hpos a ha), hn, hr]
        rw [← splitFlatMultiplicity_expand N hN _ (fun F hF => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hF))
          a (hpos a ha)]
        simp only [matroidTutteShiftedCoeff, hT])
  funext a
  by_cases ha : a ∈ A ∪ B
  · exact equal a ha
  · have empty {γ : Type u} [Fintype γ] (P : Matroid γ) (hP : ∀ F ∈ properCyclicFlatSets P, splitFlatParameter P F ∈ A ∪ B) :
        splitFlatMultiplicity P a = 0 := by
      have h : (properCyclicFlatSets P).filter (fun F => splitFlatParameter P F = a) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun F hF hf => ha (hf ▸ hP F hF))
      simp [splitFlatMultiplicity, h]
    rw [empty M (fun F hF => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hF))]
    symm
    exact empty N (fun F hF => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hF))


/-- On a fixed rank and ground-size slice with antichain proper cyclic
flats, every signed Tutte relation preserves their parameter multiplicities.
This is the linear form of the triangular coefficient recovery. -/
theorem splitFlatMultiplicity_sum_eq_zero_of_tutte_relation {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (n r : ℕ)
    (hM : ∀ i ∈ s, ProperCyclicFlatsAntichain (M i))
    (hn : ∀ i ∈ s, (M i).E.toFinset.card = n)
    (hr : ∀ i ∈ s, (M i).eRank.toNat = r)
    (hT : ∑ i ∈ s, w i • matroidTuttePolynomial (M i) = 0)
    (a : ℕ × ℕ) : ∑ i ∈ s, w i * splitFlatMultiplicity (M i) a = 0 := by
  let S := s.biUnion fun i => (properCyclicFlatSets (M i)).image (splitFlatParameter (M i))
  have hIn (i : ι) (hi : i ∈ s) (F : Set α) (hF : F ∈ properCyclicFlatSets (M i)) :
      splitFlatParameter (M i) F ∈ S :=
    Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ hF⟩
  have hPos {b : ℕ × ℕ} (hb : b ∈ S) : 0 < b.1 ∧ 0 < b.2 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hi
    exact splitFlatParameter_pos _ hF
  by_cases ha : a ∈ S
  · apply splitConstraintMultiplicities_eq_of_mixedCoefficients_eq n r S
      (fun b => ∑ i ∈ s, w i * splitFlatMultiplicity (M i) b) 0 _ a ha
    intro b hb
    have hc : ∑ i ∈ s, w i * matroidTutteShiftedCoeff (M i) b.1 b.2 = 0 := by
      let shift : MvPolynomial Bool ℤ →+* MvPolynomial Bool ℤ :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun x => MvPolynomial.X x + 1)
      let coeff := MvPolynomial.lcoeff (R := ℤ) (Finsupp.single false b.1 + Finsupp.single true b.2)
      have hs := congrArg (fun P => coeff (shift P)) hT
      simp only [map_sum, map_zsmul, map_zero] at hs
      change (∑ i ∈ s, w i • matroidTutteShiftedCoeff (M i) b.1 b.2) = 0 at hs
      simpa only [zsmul_eq_mul, Int.cast_id] using hs
    calc
      _ = ∑ c ∈ S, ∑ i ∈ s,
          w i * (splitFlatMultiplicity (M i) c * splitConstraintMixedCoefficient n r b c) := by
        simp_rw [Finset.sum_mul, mul_assoc]
      _ = ∑ i ∈ s, w i * matroidTutteShiftedCoeff (M i) b.1 b.2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.mul_sum, splitFlatMultiplicity_expand (M i) (hM i hi) S
          (hIn i hi) b (hPos hb), hn i hi, hr i hi]
      _ = _ := by simpa using hc
  · apply Finset.sum_eq_zero
    intro i hi
    have hEmpty : (properCyclicFlatSets (M i)).filter
        (fun F => splitFlatParameter (M i) F = a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun F hF he => ha (he ▸ hIn i hi F hF)
    simp [splitFlatMultiplicity, hEmpty]


private def prefixCapacityRank {α : Type*} (r k : ℕ) (F : Finset α)
    (X : Finset α) : ℕ :=
  min (min r X.card) (k + (X \ F).card)

private theorem prefixCapacityRank_eq_of_lt {α : Type*} [Fintype α] (M : Matroid α)
    (hA : ProperCyclicFlatsAntichain M) {F : Set α} (hF : F ∈ properCyclicFlatSets M)
    {X : Finset α} (hX : (X : Set α) ⊆ M.E)
    (h : prefixCapacityRank M.eRank.toNat (M.eRk F).toNat F.toFinset X <
      min M.eRank.toNat X.card) :
    matroidCyclicFlatOfSubset M (X : Set α) = F := by
  obtain ⟨_, hC, hF0, hFE⟩ := Finset.mem_filter.mp hF
  have hcard := Finset.card_sdiff_add_card_inter X F.toFinset
  have hOut : (X \ F.toFinset).card = ((X : Set α) \ F).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_sdiff, Set.coe_toFinset]
  have hIn : (X ∩ F.toFinset).card = ((X : Set α) ∩ F).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_inter, Set.coe_toFinset]
  unfold prefixCapacityRank at h
  apply elementarySplit_cyclicFlatOfSubset_eq_of_mixedDefects M hA hC hF0 hFE hX
  · omega
  · omega

/-- Along a nested family, at most one proper cyclic flat lowers any
prefix rank below the uniform rank. That flat accounts for every such
change along the entire family. -/
theorem elementarySplit_nested_ranks_eq_capacity_or_uniform {α ι : Type*}
    [Fintype α] [LinearOrder ι] (M : Matroid α) (hA : ProperCyclicFlatsAntichain M)
    (X : ι → Finset α) (hMono : Monotone X) (hX : ∀ i, (X i : Set α) ⊆ M.E) :
    let affected := fun F : Set α => ∃ i,
      min (min M.eRank.toNat (X i).card) ((M.eRk F).toNat + (X i \ F.toFinset).card) <
        min M.eRank.toNat (X i).card
    (∀ i, matroidFinsetRank M (X i) = min M.eRank.toNat (X i).card) ∨
      ∃ F, matroidIsCyclicFlat M F ∧ F ≠ ∅ ∧ F ≠ M.E ∧ affected F ∧
        (∀ i, matroidFinsetRank M (X i) =
          min (min M.eRank.toNat (X i).card) ((M.eRk F).toNat + (X i \ F.toFinset).card)) ∧
        ∀ H, matroidIsCyclicFlat M H → H ≠ ∅ → H ≠ M.E → affected H → H = F := by
  let r := M.eRank.toNat
  let diff (i : ι) := matroidFinsetRank M (X i) < min r (X i).card
  have hle (i : ι) : matroidFinsetRank M (X i) ≤ min r (X i).card :=
    le_min (matroidFinsetRank_le_rank M _) (matroidFinsetRank_le_card M _)
  have hProper (i : ι) (hi : diff i) : matroidCyclicFlatOfSubset M (X i : Set α) ∈
      properCyclicFlatSets M := by
    apply mixedDefect_cyclicFlat_proper M (p := r - matroidFinsetRank M (X i))
      (q := (X i).card - matroidFinsetRank M (X i))
    · exact Nat.sub_pos_of_lt (hi.trans_le (min_le_left _ _))
    · exact Nat.sub_pos_of_lt (hi.trans_le (min_le_right _ _))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simpa using hX i), rfl, rfl⟩
  have hEq {i j : ι}
      (hi : matroidCyclicFlatOfSubset M (X i : Set α) ∈ properCyclicFlatSets M)
      (hj : matroidCyclicFlatOfSubset M (X j : Set α) ∈ properCyclicFlatSets M) :
      matroidCyclicFlatOfSubset M (X i : Set α) = matroidCyclicFlatOfSubset M (X j : Set α) := by
    obtain ⟨_, hi, hi0, hiE⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, hj, hj0, hjE⟩ := Finset.mem_filter.mp hj
    rcases le_total i j with hij | hji
    · exact hA hi hj hi0 hiE hj0 hjE
        (M.closure_mono (matroidCyclicCore_mono M (Finset.coe_subset.mpr (hMono hij)) (hX j)))
    · exact (hA hj hi hj0 hjE hi0 hiE
        (M.closure_mono (matroidCyclicCore_mono M (Finset.coe_subset.mpr (hMono hji)) (hX i)))).symm
  have hRank (i : ι) (F : Set α) :
      matroidFinsetRank M (X i) ≤ prefixCapacityRank r (M.eRk F).toNat F.toFinset (X i) := by
    refine le_min (hle i) ?_
    have h := natural_rank_le_of_cyclicFlat M (X i : Set α) F
    rwa [← Set.ncard_coe_finset, Finset.coe_sdiff, Set.coe_toFinset]
  by_cases h : ∃ i, diff i
  · obtain ⟨i, hi⟩ := h
    let F := matroidCyclicFlatOfSubset M (X i : Set α)
    have hF : F ∈ properCyclicFlatSets M := hProper i hi
    obtain ⟨_, hC, hF0, hFE⟩ := Finset.mem_filter.mp hF
    have hExact (j : ι) (h : matroidCyclicFlatOfSubset M (X j : Set α) = F) :
        matroidFinsetRank M (X j) = prefixCapacityRank r (M.eRk F).toNat F.toFinset (X j) := by
      have hr := natural_rank_eq_of_cyclicFlat M (hX j) h
      have hOut : (X j \ F.toFinset).card = ((X j : Set α) \ F).ncard := by
        rw [← Set.ncard_coe_finset, Finset.coe_sdiff, Set.coe_toFinset]
      rw [← hOut] at hr
      exact le_antisymm (hRank j F) ((min_le_right _ _).trans_eq hr.symm)
    refine Or.inr ⟨F, hC, hF0, hFE, ⟨i, ?_⟩, ?_, ?_⟩
    · rw [show min (min r (X i).card) ((M.eRk F).toNat + (X i \ F.toFinset).card) =
          matroidFinsetRank M (X i) from (hExact i rfl).symm]
      exact hi
    · intro j
      by_cases hj : diff j
      · exact hExact j (hEq (hProper j hj) hF)
      · exact le_antisymm (hRank j F) ((min_le_left _ _).trans (not_lt.mp hj))
    · rintro H hH hH0 hHE ⟨j, hj⟩
      have hHP : H ∈ properCyclicFlatSets M := by simp [properCyclicFlatSets, hH, hH0, hHE]
      have he := prefixCapacityRank_eq_of_lt M hA hHP (hX j) hj
      exact he.symm.trans (hEq (he.symm ▸ hHP) hF)
  · exact Or.inl fun i => le_antisymm (hle i) (not_lt.mp fun hi => h ⟨i, hi⟩)


private def rankWord {α : Type*} (ρ : Finset α → ℕ) (l : List α) : List ℕ :=
  (List.range l.length).map fun j =>
    ρ (matroidOrderingPrefix l (j + 1)) - ρ (matroidOrderingPrefix l j)

private def rankWordIndicator (s t : List ℕ) : ℤ := if t = s then 1 else 0

private def capacityWordCorrection {α : Type*} (r k : ℕ) (F : Finset α)
    (s : List ℕ) (l : List α) : ℤ :=
  rankWordIndicator s (rankWord (prefixCapacityRank r k F) l) -
    rankWordIndicator s (rankWord (fun X => min r X.card) l)

private theorem elementarySplit_ordering_indicator {α : Type*} [Fintype α] (M : Matroid α)
    (hA : ProperCyclicFlatsAntichain M) (l : List α) (hl : l ∈ groundOrderings M.E.toFinset)
    (s : List ℕ) :
    rankWordIndicator s (matroidRankSequence M l) =
      rankWordIndicator s (rankWord (fun X => min M.eRank.toNat X.card) l) +
        ∑ F ∈ properCyclicFlatSets M,
          capacityWordCorrection M.eRank.toNat (M.eRk F).toNat F.toFinset s l := by
  let X := matroidOrderingPrefix l
  let r := M.eRank.toNat
  have hX (j : ℕ) : (X j : Set α) ⊆ M.E := by
    intro x hx
    have hm : x ∈ l.toFinset := List.mem_toFinset.mpr
      ((List.take_sublist j l).subset (List.mem_toFinset.mp hx))
    simpa [(mem_groundOrderings.mp hl).2] using hm
  have hWord {ρ τ : Finset α → ℕ} (h : ∀ j, ρ (X j) = τ (X j)) :
      rankWord ρ l = rankWord τ l := by simp only [rankWord, ← show X = matroidOrderingPrefix l by rfl, h]
  have hNo (F : Set α)
      (h : ∀ j, ¬ prefixCapacityRank r (M.eRk F).toNat F.toFinset (X j) < min r (X j).card) :
      capacityWordCorrection r (M.eRk F).toNat F.toFinset s l = 0 := by
    unfold capacityWordCorrection
    have he (j : ℕ) : prefixCapacityRank r (M.eRk F).toNat F.toFinset (X j) =
        min r (X j).card := le_antisymm (min_le_left _ _) (not_lt.mp (h j))
    rw [hWord (τ := fun X => min r X.card) he, sub_self]
  rcases elementarySplit_nested_ranks_eq_capacity_or_uniform M hA X
      (fun _ _ h => matroidOrderingPrefix_subset l h) hX with h | ⟨F, hC, hF0, hFE, _, hf, hUnique⟩
  · rw [show matroidRankSequence M l = rankWord (fun X => min r X.card) l from hWord h]
    suffices he : ∑ F ∈ properCyclicFlatSets M,
        capacityWordCorrection r (M.eRk F).toNat F.toFinset s l = 0 by rw [he, add_zero]
    apply Finset.sum_eq_zero
    intro F hF
    apply hNo F
    intro j hj
    have he := natural_rank_eq_of_cyclicFlat M (hX j)
      (prefixCapacityRank_eq_of_lt M hA hF (hX j) hj)
    have hOut : (X j \ F.toFinset).card = ((X j : Set α) \ F).ncard := by
      rw [← Set.ncard_coe_finset, Finset.coe_sdiff, Set.coe_toFinset]
    change matroidFinsetRank M (X j) = _ at he
    rw [h j, ← hOut] at he
    change min (min M.eRank.toNat (X j).card) ((M.eRk F).toNat + (X j \ F.toFinset).card) <
      min M.eRank.toNat (X j).card at hj
    rw [← he, min_self] at hj
    exact (lt_irrefl _ hj)
  · have hF : F ∈ properCyclicFlatSets M := by simp [properCyclicFlatSets, hC, hF0, hFE]
    rw [Finset.sum_eq_single_of_mem F hF,
      show matroidRankSequence M l = rankWord (prefixCapacityRank r (M.eRk F).toNat F.toFinset) l
        from hWord hf, capacityWordCorrection]
    · ring
    · intro H hH hn
      obtain ⟨_, hHC, hH0, hHE⟩ := Finset.mem_filter.mp hH
      exact hNo H fun j hj => hn (hUnique H hHC hH0 hHE ⟨j, hj⟩)

private def totalCapacityWordCorrection {α : Type*} [Fintype α] (r k : ℕ) (F : Finset α)
    (s : List ℕ) : ℤ :=
  ∑ l ∈ groundOrderings (Finset.univ : Finset α), capacityWordCorrection r k F s l

private theorem totalCapacityWordCorrection_eq_of_card_eq {α : Type*} [Fintype α]
    {F G : Finset α} (h : F.card = G.card) (r k : ℕ) (s : List ℕ) :
    totalCapacityWordCorrection r k F s = totalCapacityWordCorrection r k G s := by
  classical
  have hComplement : Fᶜ.card = Gᶜ.card := by simp [Finset.card_compl, h]
  let e := Finset.equivOfCardEq h
  let e' : {x // x ∉ F} ≃ {x // x ∉ G} :=
    (Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm).trans
      ((Finset.equivOfCardEq hComplement).trans
        (Equiv.subtypeEquivRight fun _ => Finset.mem_compl))
  let σ : Equiv.Perm α := (Equiv.sumCompl (· ∈ F)).symm.trans
    ((Equiv.sumCongr e e').trans (Equiv.sumCompl (· ∈ G)))
  have hσ (x : α) : σ x ∈ G ↔ x ∈ F := by
    by_cases hx : x ∈ F
    · simp [σ, Equiv.sumCompl_symm_apply_of_pos hx, hx]
    · have h := (e' ⟨x, hx⟩).prop
      simpa [σ, Equiv.sumCompl_symm_apply_of_neg hx, hx] using h
  have hPrefix (l : List α) (j : ℕ) :
      matroidOrderingPrefix (l.map σ) j = (matroidOrderingPrefix l j).map σ.toEmbedding := by
    ext x
    obtain ⟨x, rfl⟩ := σ.surjective x
    simp [matroidOrderingPrefix, ← List.map_take, List.mem_map]
  have hMap (l : List α) : l.map σ ∈ groundOrderings (Finset.univ : Finset α) ↔
      l ∈ groundOrderings (Finset.univ : Finset α) := by
    simp only [mem_groundOrderings, List.nodup_map_iff σ.injective]
    have hAll := hPrefix l l.length
    rw [matroidOrderingPrefix, matroidOrderingPrefix, List.take_of_length_le (by simp),
      List.take_of_length_le le_rfl] at hAll
    have hm : (Finset.univ : Finset α).map σ.toEmbedding = Finset.univ := by simp
    rw [hAll, ← hm, Finset.map_inj, hm]
  have hOutside (X : Finset α) : X.map σ.toEmbedding \ G = (X \ F).map σ.toEmbedding := by
    ext x
    obtain ⟨y, rfl⟩ := σ.surjective x
    simp [Finset.mem_sdiff, hσ y]
  unfold totalCapacityWordCorrection
  refine Finset.sum_bij (fun l _ => l.map σ) (fun l hl => (hMap l).mpr hl) ?_ ?_ ?_
  · intro l _ l' _ h
    have := congrArg (List.map σ.symm) h
    simpa [List.map_map, Function.comp_def] using this
  · intro l hl
    have he : (l.map σ.symm).map σ = l := by simp [List.map_map, Function.comp_def]
    exact ⟨l.map σ.symm, (hMap _).mp (he.symm ▸ hl), he⟩
  · intro l _
    simp only [capacityWordCorrection, rankWord, List.length_map, hPrefix, prefixCapacityRank,
      Finset.card_map, hOutside]

private def splitWordCorrection (α : Type*) [Fintype α] (r : ℕ) (b : ℕ × ℕ)
    (p : List ℕ) : ℤ :=
  if h : ∃ F : Finset α, F.card = r - b.1 + b.2 then
    totalCapacityWordCorrection r (r - b.1) (Classical.choose h) p
  else 0

private theorem splitWordCorrection_eq {α : Type*} [Fintype α] (M : Matroid α)
    (F : Set α) (p : List ℕ) :
    splitWordCorrection α M.eRank.toNat (splitFlatParameter M F) p =
      totalCapacityWordCorrection M.eRank.toNat (M.eRk F).toNat F.toFinset p := by
  let k := (M.eRk F).toNat
  let r := M.eRank.toNat
  have hk : k ≤ r := ENat.toNat_le_toNat (M.eRk_le_eRank F)
    (by simpa only [← M.eRk_ground] using (M.isRkFinite_of_finite (Set.toFinite M.E)).eRk_lt_top.ne)
  have hkF : k ≤ F.ncard := ENat.toNat_le_toNat (M.eRk_le_encard F)
    (Set.toFinite F).encard_lt_top.ne
  have he : r - (splitFlatParameter M F).1 = k := by
    change r - (r - k) = k
    omega
  have hcard : F.toFinset.card = r - (splitFlatParameter M F).1 + (splitFlatParameter M F).2 := by
    rw [he, ← Set.ncard_eq_toFinset_card']
    change F.ncard = k + (F.ncard - k)
    omega
  have hExists : ∃ G : Finset α, G.card = r - (splitFlatParameter M F).1 +
      (splitFlatParameter M F).2 := ⟨F.toFinset, hcard⟩
  rw [splitWordCorrection, dite_eq_left hExists]
  exact (congrArg (fun j => totalCapacityWordCorrection r j (Classical.choose hExists) p) he).trans
    (totalCapacityWordCorrection_eq_of_card_eq ((Classical.choose_spec hExists).trans hcard.symm) r k p)

private theorem elementarySplit_GInvariant_eq_sum {α : Type*} [Fintype α] (M : Matroid α)
    (hA : ProperCyclicFlatsAntichain M) (hE : M.E = Set.univ) (p : List ℕ)
    (S : Finset (ℕ × ℕ)) (hS : ∀ F ∈ properCyclicFlatSets M, splitFlatParameter M F ∈ S) :
    (matroidGInvariant M p : ℤ) =
      (∑ l ∈ groundOrderings (Finset.univ : Finset α),
        rankWordIndicator p (rankWord (fun X => min M.eRank.toNat X.card) l)) +
      ∑ b ∈ S, splitFlatMultiplicity M b * splitWordCorrection α M.eRank.toNat b p := by
  have hUniv : M.E.toFinset = Finset.univ := by simp [hE]
  have hc : (matroidGInvariant M p : ℤ) = ∑ l ∈ groundOrderings M.E.toFinset,
      rankWordIndicator p (matroidRankSequence M l) := by
    rw [matroidGInvariant_apply, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    simp only [rankWordIndicator, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hc]
  simp_rw [Finset.sum_congr rfl (fun l hl => elementarySplit_ordering_indicator M hA l hl p)]
  rw [Finset.sum_add_distrib, Finset.sum_comm, hUniv]
  congr 1
  change (∑ F ∈ properCyclicFlatSets M,
    totalCapacityWordCorrection M.eRank.toNat (M.eRk F).toNat F.toFinset p) = _
  rw [← Finset.sum_fiberwise_of_maps_to hS
    (fun F => totalCapacityWordCorrection M.eRank.toNat (M.eRk F).toNat F.toFinset p)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [splitFlatMultiplicity, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun F hF => ?_
  obtain ⟨hF, hTag⟩ := Finset.mem_filter.mp hF
  rw [← hTag, splitWordCorrection_eq M F p]

/-- At fixed rank on a fixed labeled ground, a signed Tutte relation
among matroids with antichain proper cyclic flats is a relation of G-vectors. -/
theorem elementarySplit_GInvariant_sum_eq_zero_of_tutte_relation {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (r : ℕ)
    (hM : ∀ i ∈ s, ProperCyclicFlatsAntichain (M i))
    (hE : ∀ i ∈ s, (M i).E = Set.univ) (hr : ∀ i ∈ s, (M i).eRank.toNat = r)
    (hT : ∑ i ∈ s, w i • matroidTuttePolynomial (M i) = 0)
    (p : List ℕ) : ∑ i ∈ s, w i * (matroidGInvariant (M i) p : ℤ) = 0 := by
  let n := Fintype.card α
  have hn (i : ι) (hi : i ∈ s) : (M i).E.toFinset.card = n := by simp [hE i hi, n]
  let eval := MvPolynomial.eval (fun _ : Bool => (2 : ℤ))
  have hTotal : ∑ i ∈ s, w i = 0 := by
    have h := congrArg eval hT
    simp only [map_sum, map_zsmul, map_zero] at h
    change (∑ i ∈ s, w i • MvPolynomial.eval (fun _ => (2 : ℤ))
      (matroidTuttePolynomial (M i))) = 0 at h
    simp only [matroidTuttePolynomial_eval_two_two, zsmul_eq_mul, Int.cast_id] at h
    rw [Finset.sum_congr rfl (fun i hi => by rw [hn i hi]), ← Finset.sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (by positivity)
  let S := s.biUnion fun i => (properCyclicFlatSets (M i)).image (splitFlatParameter (M i))
  have hExp (i : ι) (hi : i ∈ s) :=
    elementarySplit_GInvariant_eq_sum (M i) (hM i hi) (hE i hi) p S
      (fun F hF => Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ hF⟩)
  let base : ℤ := ∑ l ∈ groundOrderings (Finset.univ : Finset α),
    rankWordIndicator p (rankWord (fun X => min r X.card) l)
  have he : (∑ i ∈ s, w i * (matroidGInvariant (M i) p : ℤ)) =
      ∑ i ∈ s, w i * (base +
        ∑ b ∈ S, splitFlatMultiplicity (M i) b * splitWordCorrection α r b p) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hExp i hi, hr i hi]
  rw [he]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hTotal, zero_mul, zero_add]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  rw [← Finset.sum_mul,
    splitFlatMultiplicity_sum_eq_zero_of_tutte_relation s w M n r hM hn hr hT b, zero_mul]

private abbrev CyclicFlatType {α : Type*} (M : Matroid α) :=
  {F : Set α // matroidIsCyclicFlat M F}

private def flatConfigurationTag {α : Type*} (M : Matroid α) (F : CyclicFlatType M) :
    Option (Option (ℕ × ℕ)) :=
  if F.val = ∅ then none else if F.val = M.E then some none else some (some (splitFlatParameter M F.val))

private theorem flatConfigurationTag_bottom {α : Type*} (M : Matroid α) (F : CyclicFlatType M) :
    flatConfigurationTag M F = none ↔ F.val = ∅ := by
  by_cases h0 : F.val = ∅ <;> by_cases he : F.val = M.E <;> simp [flatConfigurationTag, h0, he]

private theorem flatConfigurationTag_top {α : Type*} (M : Matroid α) (F : CyclicFlatType M) :
    flatConfigurationTag M F = some none ↔ F.val ≠ ∅ ∧ F.val = M.E := by
  by_cases h0 : F.val = ∅ <;> by_cases he : F.val = M.E <;> simp [flatConfigurationTag, h0, he]

private theorem flatConfigurationTag_proper {α : Type*} (M : Matroid α) (F : CyclicFlatType M)
    (a : ℕ × ℕ) :
    flatConfigurationTag M F = some (some a) ↔
      F.val ≠ ∅ ∧ F.val ≠ M.E ∧ splitFlatParameter M F.val = a := by
  by_cases h0 : F.val = ∅ <;> by_cases he : F.val = M.E <;> simp [flatConfigurationTag, h0, he]

private theorem flatConfiguration_empty_iff {α : Type*} (M : Matroid α) :
    matroidIsCyclicFlat M ∅ ↔ M.loops = ∅ := by
  simp [matroidIsCyclicFlat, matroidIsCyclic, M.isFlat_iff_closure_eq, M.closure_empty]

private theorem flatConfiguration_ground_iff {α : Type*} (M : Matroid α) :
    matroidIsCyclicFlat M M.E ↔ M.coloops = ∅ := by
  have hflat : M.IsFlat M.E := M.isFlat_iff_closure_eq.mpr M.closure_ground
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hc : M.IsColoop e := he
    obtain ⟨C, _, hC, heC⟩ := h.2 e hc.mem_ground
    exact hc.notMem_isCircuit hC heC
  · intro h
    refine ⟨hflat, fun e he => ?_⟩
    have hn : ¬ M.IsColoop e := by simp [Matroid.isColoop_iff_mem_coloops, h]
    rw [M.isColoop_iff_forall_notMem_isCircuit he] at hn
    push Not at hn
    obtain ⟨C, hC, heC⟩ := hn
    exact ⟨C, hC.subset_ground, hC, heC⟩

private def properTagEquiv {α : Type*} [Fintype α] (M : Matroid α) (a : ℕ × ℕ) :
    {F : CyclicFlatType M // flatConfigurationTag M F = some (some a)} ≃
      ↥((properCyclicFlatSets M).filter fun F => splitFlatParameter M F = a) where
  toFun F := ⟨F.val.val, by
    obtain ⟨h0, he, h⟩ := (flatConfigurationTag_proper M F.val a).mp F.prop
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.val.prop, h0, he⟩, h⟩⟩
  invFun F := by
    obtain ⟨hF, h⟩ := Finset.mem_filter.mp F.prop
    obtain ⟨_, hc, h0, he⟩ := Finset.mem_filter.mp hF
    exact ⟨⟨F.val, hc⟩, (flatConfigurationTag_proper M _ a).mpr ⟨h0, he, h⟩⟩
  left_inv F := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv F := by apply Subtype.ext; rfl

private theorem cyclicFlat_le_iff {α : Type*} {M : Matroid α}
    (hM : ProperCyclicFlatsAntichain M) (F G : CyclicFlatType M) :
    F ≤ G ↔ flatConfigurationTag M F = none ∨ flatConfigurationTag M G = some none ∨ F = G := by
  rw [flatConfigurationTag_bottom, flatConfigurationTag_top]
  change F.val ⊆ G.val ↔ _
  constructor
  · intro h
    by_cases hF : F.val = ∅
    · exact Or.inl hF
    by_cases hG : G.val = M.E
    · exact Or.inr (Or.inl ⟨fun h0 => hF (Set.subset_empty_iff.mp (h0 ▸ h)), hG⟩)
    have hFt : F.val ≠ M.E := fun he => hG (G.prop.1.subset_ground.antisymm (he ▸ h))
    have hG0 : G.val ≠ ∅ := fun he => hF (Set.subset_empty_iff.mp (he ▸ h))
    exact Or.inr (Or.inr (Subtype.ext (hM F.prop G.prop hF hFt hG0 hG h)))
  · rintro (h0 | ⟨_, ht⟩ | he)
    · rw [h0]
      exact Set.empty_subset _
    · rw [ht]
      exact F.prop.1.subset_ground
    · exact (congrArg Subtype.val he).subset

/-- An antichain of proper cyclic flats is determined, as a labeled cyclic-flat
configuration, by the ordinary Tutte polynomial. -/
noncomputable def matroidCyclicFlatAntichain_configIso_of_tutte_eq {α β : Type u}
    [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (hM : ProperCyclicFlatsAntichain M) (hN : ProperCyclicFlatsAntichain N)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    MatroidCyclicFlatConfigIso M N := by
  have hr := matroidRank_eq_of_tutte_eq M N hT
  have hn := matroidGroundCard_eq_of_tutte_eq M N hT
  have hEn : M.E.ncard = N.E.ncard := by simpa only [Set.ncard_eq_toFinset_card'] using hn
  have hE : M.E.encard = N.E.encard := by
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite M.E), ← Set.Finite.cast_ncard_eq (Set.toFinite N.E), hEn]
  have ground_empty : M.E = ∅ ↔ N.E = ∅ := by
    rw [← Set.toFinset_eq_empty, ← Set.toFinset_eq_empty, ← Finset.card_eq_zero, ← Finset.card_eq_zero, hn]
  have ⟨hloops, hcoloops⟩ := matroid_loop_coloop_cards_eq_of_tutte_eq M N hT
  have bottom : matroidIsCyclicFlat M ∅ ↔ matroidIsCyclicFlat N ∅ := by
    rw [flatConfiguration_empty_iff, flatConfiguration_empty_iff, ← Set.toFinset_eq_empty,
      ← Set.toFinset_eq_empty, ← Finset.card_eq_zero, ← Finset.card_eq_zero, hloops]
  have top : matroidIsCyclicFlat M M.E ↔ matroidIsCyclicFlat N N.E := by
    rw [flatConfiguration_ground_iff, flatConfiguration_ground_iff, ← Set.toFinset_eq_empty,
      ← Set.toFinset_eq_empty, ← Finset.card_eq_zero, ← Finset.card_eq_zero, hcoloops]
  have hcount := splitFlatMultiplicity_eq_of_tutte_eq M N hM hN hT
  let E (a : Option (Option (ℕ × ℕ))) :
      {F : CyclicFlatType M // flatConfigurationTag M F = a} ≃
        {F : CyclicFlatType N // flatConfigurationTag N F = a} := by
    cases a with
    | none =>
      refine ⟨fun F => ?_, fun F => ?_, fun F => ?_, fun F => ?_⟩
      · have h := (flatConfigurationTag_bottom M F.val).mp F.prop
        exact ⟨⟨∅, bottom.mp (h ▸ F.val.prop)⟩, (flatConfigurationTag_bottom N _).mpr rfl⟩
      · have h := (flatConfigurationTag_bottom N F.val).mp F.prop
        exact ⟨⟨∅, bottom.mpr (h ▸ F.val.prop)⟩, (flatConfigurationTag_bottom M _).mpr rfl⟩
      · exact Subtype.ext (Subtype.ext ((flatConfigurationTag_bottom M F.val).mp F.prop).symm)
      · exact Subtype.ext (Subtype.ext ((flatConfigurationTag_bottom N F.val).mp F.prop).symm)
    | some a =>
      cases a with
      | none =>
        refine ⟨fun F => ?_, fun F => ?_, fun F => ?_, fun F => ?_⟩
        · obtain ⟨h0, he⟩ := (flatConfigurationTag_top M F.val).mp F.prop
          exact ⟨⟨N.E, top.mp (he ▸ F.val.prop)⟩,
            (flatConfigurationTag_top N _).mpr ⟨fun h => h0 (he.trans (ground_empty.mpr h)), rfl⟩⟩
        · obtain ⟨h0, he⟩ := (flatConfigurationTag_top N F.val).mp F.prop
          exact ⟨⟨M.E, top.mpr (he ▸ F.val.prop)⟩,
            (flatConfigurationTag_top M _).mpr ⟨fun h => h0 (he.trans (ground_empty.mp h)), rfl⟩⟩
        · exact Subtype.ext (Subtype.ext ((flatConfigurationTag_top M F.val).mp F.prop).2.symm)
        · exact Subtype.ext (Subtype.ext ((flatConfigurationTag_top N F.val).mp F.prop).2.symm)
      | some a =>
        refine (properTagEquiv M a).trans ((Fintype.equivOfCardEq ?_).trans (properTagEquiv N a).symm)
        rw [Fintype.card_coe, Fintype.card_coe]
        exact Int.natCast_inj.mp (congrFun hcount a)
  let e : CyclicFlatType M ≃ CyclicFlatType N := Equiv.ofFiberEquiv E
  have htag (F : CyclicFlatType M) : flatConfigurationTag N (e F) = flatConfigurationTag M F :=
    Equiv.ofFiberEquiv_map E F
  have order (F G : CyclicFlatType M) : e F ≤ e G ↔ F ≤ G := by
    rw [cyclicFlat_le_iff hN, cyclicFlat_le_iff hM, htag, htag, e.injective.eq_iff]
  have params (F : CyclicFlatType M) :
      M.eRk F.val = N.eRk (e F).val ∧ F.val.encard = (e F).val.encard := by
    cases hf : flatConfigurationTag M F with
    | none =>
      rw [(flatConfigurationTag_bottom M F).mp hf, (flatConfigurationTag_bottom N (e F)).mp ((htag F).trans hf)]
      simp
    | some a =>
      cases a with
      | none =>
        have hMt : M.eRank ≠ ⊤ := by simpa only [← M.eRk_ground] using
          (M.isRkFinite_of_finite (Set.toFinite M.E)).eRk_lt_top.ne
        have hNt : N.eRank ≠ ⊤ := by simpa only [← N.eRk_ground] using
          (N.isRkFinite_of_finite (Set.toFinite N.E)).eRk_lt_top.ne
        have hR : M.eRank = N.eRank := by
          rw [← ENat.natCast_toNat hMt, ← ENat.natCast_toNat hNt, hr]
        rw [((flatConfigurationTag_top M F).mp hf).2,
          ((flatConfigurationTag_top N (e F)).mp ((htag F).trans hf)).2, M.eRk_ground, N.eRk_ground]
        exact ⟨hR, hE⟩
      | some a =>
        have ha := ((flatConfigurationTag_proper M F a).mp hf).2.2
        have hb := ((flatConfigurationTag_proper N (e F) a).mp ((htag F).trans hf)).2.2
        have hMR := (M.isRkFinite_of_finite (Set.toFinite F.val)).eRk_lt_top.ne
        have hNR := (N.isRkFinite_of_finite (Set.toFinite (e F).val)).eRk_lt_top.ne
        have hagr := congrArg Prod.fst (ha.trans hb.symm)
        have hagc := congrArg Prod.snd (ha.trans hb.symm)
        have hMle := ENat.toNat_le_toNat (M.eRk_le_eRank F.val)
          (by simpa only [← M.eRk_ground] using (M.isRkFinite_of_finite (Set.toFinite M.E)).eRk_lt_top.ne)
        have hNle := ENat.toNat_le_toNat (N.eRk_le_eRank (e F).val)
          (by simpa only [← N.eRk_ground] using (N.isRkFinite_of_finite (Set.toFinite N.E)).eRk_lt_top.ne)
        have hMcard := ENat.toNat_le_toNat (M.eRk_le_encard F.val) (Set.toFinite F.val).encard_lt_top.ne
        have hNcard := ENat.toNat_le_toNat (N.eRk_le_encard (e F).val) (Set.toFinite (e F).val).encard_lt_top.ne
        change (M.eRk F.val).toNat ≤ F.val.ncard at hMcard
        change (N.eRk (e F).val).toNat ≤ (e F).val.ncard at hNcard
        change M.eRank.toNat - (M.eRk F.val).toNat = N.eRank.toNat - (N.eRk (e F).val).toNat at hagr
        change F.val.ncard - (M.eRk F.val).toNat =
          (e F).val.ncard - (N.eRk (e F).val).toNat at hagc
        have hrank : (M.eRk F.val).toNat = (N.eRk (e F).val).toNat := by omega
        have hcard : F.val.ncard = (e F).val.ncard := by omega
        rw [← ENat.natCast_toNat hMR, ← ENat.natCast_toNat hNR,
          ← Set.Finite.cast_ncard_eq (Set.toFinite F.val),
          ← Set.Finite.cast_ncard_eq (Set.toFinite (e F).val), hrank, hcard]
        exact ⟨rfl, rfl⟩
  exact ⟨⟨e, order _ _⟩, fun F => (params F).1, fun F => (params F).2, hE⟩

/-- Ordinary Tutte equality determines the nullity-one profile, circuit
polynomial, and sphere count for elementary split matroids, using the
proper cyclic-flat antichain characterization in Ferroni–Schröter,
arXiv:2403.17696, Theorem 2.1(iv). -/
theorem matroidCyclicFlatAntichain_invariants_eq_of_tutte_eq {α β : Type}
    [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (hM : ProperCyclicFlatsAntichain M) (hN : ProperCyclicFlatsAntichain N)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  have hG := (matroidCyclicFlatAntichain_configIso_of_tutte_eq M N hM hN hT).finiteMatroidGInvariant_eq
  exact finiteMatroidInvariants_eq_of_GInvariant_eq M N hG


/-- The circuit-size characterization of paving implies the cyclic-flat
antichain condition. It applies to sparse paving matroids in particular. -/
theorem properCyclicFlatsAntichain_of_paving {α : Type*} [Fintype α] (M : Matroid α)
    (hP : ∀ C, M.IsCircuit C → M.eRank ≤ C.encard) :
    ProperCyclicFlatsAntichain M := by
  have rank_top : M.eRank ≠ ⊤ := by
    simpa only [← M.eRk_ground] using (M.isRkFinite_of_finite (Set.toFinite M.E)).eRk_lt_top.ne
  have rank (F : Set α) (hF : matroidIsCyclicFlat M F) (h0 : F ≠ ∅) (hE : F ≠ M.E) :
      (M.eRk F).toNat + 1 = M.eRank.toNat := by
    obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr h0
    obtain ⟨C, hCF, hC, _⟩ := hF.2 e he
    have h₁ := (hP C hC).trans (hC.eRk_add_one_eq.symm.le.trans (add_le_add_left (M.eRk_mono hCF) 1))
    have finiteF := (M.isRkFinite_of_finite (Set.toFinite F)).eRk_lt_top.ne
    have h₂ : M.eRk F < M.eRank := by
      refine lt_of_le_of_ne (M.eRk_le_eRank F) fun h => hE ?_
      simpa only [hF.1.closure, M.closure_ground] using
        (M.isRkFinite_of_finite (Set.toFinite F)).closure_eq_closure_of_subset_of_eRk_ge_eRk
          hF.1.subset_ground (by rw [M.eRk_ground, h])
    rw [← ENat.natCast_toNat rank_top, ← ENat.natCast_toNat finiteF] at h₁ h₂
    have h₁' : M.eRank.toNat ≤ (M.eRk F).toNat + 1 := by exact_mod_cast h₁
    have h₂' : (M.eRk F).toNat < M.eRank.toNat := by exact_mod_cast h₂
    omega
  intro F G hF hG hF0 hFE hG0 hGE hFG
  have h := rank F hF hF0 hFE
  have h' := rank G hG hG0 hGE
  have he : (M.eRk F).toNat = (M.eRk G).toNat := by omega
  have hFfin := M.isRkFinite_of_finite (Set.toFinite F)
  have hGfin := M.isRkFinite_of_finite (Set.toFinite G)
  have hR : M.eRk F = M.eRk G := by
    rw [← ENat.natCast_toNat hFfin.eRk_lt_top.ne, ← ENat.natCast_toNat hGfin.eRk_lt_top.ne, he]
  simpa only [hF.1.closure, hG.1.closure] using hFfin.closure_eq_closure_of_subset_of_eRk_ge_eRk hFG hR.ge

/-- The ordinary Tutte polynomial determines the nullity-one profile, circuit
polynomial, and sphere count for paving matroids, including sparse paving matroids. -/
theorem matroidPaving_invariants_eq_of_tutte_eq {α β : Type}
    [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (hM : ∀ C, M.IsCircuit C → M.eRank ≤ C.encard)
    (hN : ∀ C, N.IsCircuit C → N.eRank ≤ C.encard)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N :=
  matroidCyclicFlatAntichain_invariants_eq_of_tutte_eq M N
    (properCyclicFlatsAntichain_of_paving M hM) (properCyclicFlatsAntichain_of_paving N hN) hT


private theorem eRk_insert_eq_of_mem_closure {α : Type*} (M : Matroid α) {X : Set α}
    (hX : X ⊆ M.E) {e : α} (he : e ∈ M.closure X) :
    M.eRk (insert e X) = M.eRk X := by
  have hI : insert e X ⊆ M.closure X := Set.insert_subset_iff.mpr ⟨he, M.subset_closure _ hX⟩
  exact ((M.eRk_mono hI).trans_eq (M.eRk_closure_eq _)).antisymm
    (M.eRk_mono (Set.subset_insert _ _))

/-- Taking the ground complement exchanges the closure condition on a
deleted element with the nonclosure condition in the dual. -/
private theorem mem_closure_dual_sdiff_iff {α : Type*} [Fintype α]
    (M : Matroid α) {X : Set α} (hX : X ⊆ M.E) {e : α} (he : e ∈ X) :
    e ∈ M✶.closure (X \ {e}) ↔ e ∉ M.closure (M.E \ X) := by
  let Y := M.E \ X
  let Z := X \ {e}
  have hY : Y ⊆ M.E := Set.sdiff_subset
  have hZ : Z ⊆ M.E := Set.sdiff_subset.trans hX
  have hI : insert e Y = M.E \ Z := by
    ext a
    by_cases h : a = e
    · subst a
      simp [Z, hX he]
    · simp [Y, Z, h]
  have hIX : insert e Z = X := by
    ext a
    by_cases h : a = e
    · subst a
      simp [he]
    · simp [Z, h]
  have hrX := M.eRk_dual_add_eRank X hX
  have hrZ := M.eRk_dual_add_eRank Z hZ
  change M✶.eRk X + M.eRank = M.eRk Y + X.encard at hrX
  rw [← hI] at hrZ
  have hn := Set.encard_sdiff_singleton_add_one he
  change Z.encard + 1 = X.encard at hn
  have finiteRank (P : Matroid α) (S : Set α) :
      P.eRk S ≠ ⊤ := (P.isRkFinite_of_finite (Set.toFinite S)).eRk_lt_top.ne
  have toNatSum (a b : ℕ∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :=
    ENat.toNat_add ha hb
  have hr := finiteRank M M.E
  rw [M.eRk_ground] at hr
  apply_fun ENat.toNat at hrX hrZ hn
  rw [toNatSum _ _ (finiteRank M✶ X) hr,
    toNatSum _ _ (finiteRank M Y) (Set.toFinite X).encard_lt_top.ne] at hrX
  rw [toNatSum _ _ (finiteRank M✶ Z) hr,
    toNatSum _ _ (finiteRank M (insert e Y)) (Set.toFinite Z).encard_lt_top.ne] at hrZ
  rw [toNatSum _ _ (Set.toFinite Z).encard_lt_top.ne (by decide : (1 : ℕ∞) ≠ ⊤)] at hn
  change Z.encard.toNat + 1 = X.encard.toNat at hn
  constructor
  · intro hd hp
    have hh := eRk_insert_eq_of_mem_closure M✶ (X := Z) hZ hd
    rw [hIX] at hh
    rw [hh] at hrX
    rw [eRk_insert_eq_of_mem_closure M hY hp] at hrZ
    omega
  · intro hp
    by_contra hd
    have hc := M.eRk_insert_eq_add_one (X := Y) (show e ∈ M.E \ M.closure Y from ⟨hX he, hp⟩)
    have hc' := M✶.eRk_insert_eq_add_one (X := Z) (show e ∈ M✶.E \ M✶.closure Z from ⟨hX he, hd⟩)
    rw [hIX] at hc'
    rw [hc', toNatSum _ _ (finiteRank M✶ Z) (by decide : (1 : ℕ∞) ≠ ⊤)] at hrX
    rw [hc, toNatSum _ _ (finiteRank M Y) (by decide : (1 : ℕ∞) ≠ ⊤)] at hrZ
    change (M✶.eRk Z).toNat + 1 + M.eRank.toNat = _ at hrX
    change _ = (M.eRk Y).toNat + 1 + Z.encard.toNat at hrZ
    omega

/-- Ground complements carry cyclic flats to cyclic flats of the dual. -/
theorem matroidIsCyclicFlat_dual_ground_sdiff {α : Type*} [Fintype α]
    (M : Matroid α) {F : Set α} (hF : matroidIsCyclicFlat M F) :
    matroidIsCyclicFlat M✶ (M.E \ F) := by
  let C := M.E \ F
  have hC : C ⊆ M✶.E := Set.sdiff_subset
  have hc : M.E \ C = F := by rw [Set.sdiff_sdiff_right_self, Set.inter_eq_right.mpr hF.1.subset_ground]
  have hFs : F ⊆ M✶.E := hF.1.subset_ground
  constructor
  · apply M✶.isFlat_iff_closure_eq.mpr
    refine Set.Subset.antisymm ?_ (M✶.subset_closure _ hC)
    intro e he
    have heE : e ∈ M.E := M✶.mem_ground_of_mem_closure he
    by_contra hne
    have heF : e ∈ F := not_not.mp (fun h => hne ⟨heE, h⟩)
    have hd := (matroidIsCyclic_iff_forall_mem_closure_sdiff hF.1.subset_ground).mp hF.2 e heF
    have ht := (mem_closure_dual_sdiff_iff M✶ hFs heF).mp (by
      simpa only [Matroid.dual_dual] using hd)
    exact ht he
  · apply (matroidIsCyclic_iff_forall_mem_closure_sdiff hC).mpr
    intro e he
    apply (mem_closure_dual_sdiff_iff M (show C ⊆ M.E from hC) he).mpr
    rw [hc, hF.1.closure]
    exact he.2

/-- The antichain condition is preserved by matroid duality. In particular
the ordinary-Tutte reconstruction also applies to the duals of paving
matroids. -/
theorem properCyclicFlatsAntichain_dual {α : Type*} [Fintype α] (M : Matroid α)
    (hM : ProperCyclicFlatsAntichain M) : ProperCyclicFlatsAntichain M✶ := by
  intro F G hF hG hF0 hFE hG0 hGE hFG
  have hF' := matroidIsCyclicFlat_dual_ground_sdiff M✶ hF
  have hG' := matroidIsCyclicFlat_dual_ground_sdiff M✶ hG
  rw [Matroid.dual_dual, Matroid.dual_ground] at hF' hG'
  have hFsub : F ⊆ M.E := hF.1.subset_ground
  have hGsub : G ⊆ M.E := hG.1.subset_ground
  have h0 {H : Set α} (hs : H ⊆ M.E) (ht : H ≠ M.E) : M.E \ H ≠ ∅ :=
    fun h => ht (hs.antisymm (Set.sdiff_eq_empty.mp h))
  have hE {H : Set α} (hs : H ⊆ M.E) (ht : H ≠ ∅) : M.E \ H ≠ M.E := by
    intro hh
    obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr ht
    exact (show e ∈ M.E \ H from hh.symm ▸ hs he).2 he
  have h := hM hG' hF' (h0 hGsub hGE) (hE hGsub hG0) (h0 hFsub hFE) (hE hFsub hF0)
    (Set.sdiff_subset_sdiff_right hFG)
  have he := congrArg (fun X => M.E \ X) h
  rw [Set.sdiff_sdiff_right_self, Set.sdiff_sdiff_right_self,
    Set.inter_eq_right.mpr hFsub, Set.inter_eq_right.mpr hGsub] at he
  exact he.symm


/-- Every matroid whose dual is paving satisfies the cyclic-flat antichain
criterion for ordinary-Tutte reconstruction. -/
theorem properCyclicFlatsAntichain_of_dual_paving {α : Type*} [Fintype α] (M : Matroid α)
    (h : ∀ C, M✶.IsCircuit C → M✶.eRank ≤ C.encard) : ProperCyclicFlatsAntichain M := by
  simpa only [Matroid.dual_dual] using
    properCyclicFlatsAntichain_dual M✶ (properCyclicFlatsAntichain_of_paving M✶ h)

/-- Ordinary Tutte sufficiency for elementary split matroids, stated with
their excluded minor. -/
theorem matroidElementarySplit_invariants_eq_of_tutte_eq {α β : Type}
    [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (hM : ¬ HasLoopParallelPairColoopMinor M) (hN : ¬ HasLoopParallelPairColoopMinor N)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N :=
  matroidCyclicFlatAntichain_invariants_eq_of_tutte_eq M N
    (properCyclicFlatsAntichain_of_no_loopParallelPairColoopMinor M hM)
    (properCyclicFlatsAntichain_of_no_loopParallelPairColoopMinor N hN) hT

/-- The ordinary Tutte polynomial is valuatively universal over the
rationals on the elementary split class at fixed rank and ground. -/
theorem matroidElementarySplit_tutte_universal {α : Type u} [Fintype α] (r : ℕ)
    (f : Matroid α → ℚ) (hval : IsMatroidValuationOnRank r f)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M) :
    ∃ L : MvPolynomial Bool ℚ →ₗ[ℚ] ℚ, ∀ M : Matroid α,
      ¬ HasLoopParallelPairColoopMinor M → M.E = Set.univ → M.eRank.toNat = r →
      L (matroidTuttePolynomialRat M) = f M := by
  refine matroidTutte_universal_on_of_integer_GInvariant_relations r
    (fun M => ¬ HasLoopParallelPairColoopMinor M) ?_ f hval hinv
  intro ι s w M hC hE hr hT p
  exact elementarySplit_GInvariant_sum_eq_zero_of_tutte_relation s w M r
    (fun i hi => properCyclicFlatsAntichain_of_no_loopParallelPairColoopMinor (M i) (hC i hi))
    hE hr hT p

end
end DaisyRips
