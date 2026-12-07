/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.ElementarySplitCyclicFlats
import DaisyRips.Matroid.TutteDeletionContraction

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private theorem matroidTuttePolynomial_contract_loops {α : Type*} [Fintype α]
    (M : Matroid α) (S : Finset α) (hS : (S : Set α) ⊆ M.loops) :
    matroidTuttePolynomial M = MvPolynomial.X true ^ S.card * matroidTuttePolynomial (M ／ (S : Set α)) := by
  induction S using Finset.induction_on generalizing M with
  | empty => simp
  | @insert a S ha ih =>
    have hl : M.IsLoop a := hS (Finset.mem_insert_self _ _)
    have h' : (S : Set α) ⊆ (M ／ ({a} : Set α)).loops := by
      rw [Matroid.contract_loops_eq, hl.closure]
      exact fun b hb => ⟨hS (Finset.mem_insert_of_mem hb), fun he => ha ((Set.mem_singleton_iff.mp he) ▸ hb)⟩
    rw [matroidTuttePolynomial_loop M a hl,
      ← M.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr hl),
      ih _ h', M.contract_contract, Finset.coe_insert, Set.insert_eq, Finset.card_insert_of_notMem ha,
      pow_succ', mul_assoc]

private theorem matroidTuttePolynomial_contract_coloops {α : Type*} [Fintype α]
    (M : Matroid α) (S : Finset α) (hS : (S : Set α) ⊆ M.coloops) :
    matroidTuttePolynomial M = MvPolynomial.X false ^ S.card * matroidTuttePolynomial (M ／ (S : Set α)) := by
  induction S using Finset.induction_on generalizing M with
  | empty => simp
  | @insert a S ha ih =>
    have hc : M.IsColoop a := hS (Finset.mem_insert_self _ _)
    have h' : (S : Set α) ⊆ (M ／ ({a} : Set α)).coloops := by
      rw [Matroid.contract_coloops_eq]
      exact fun b hb => ⟨hS (Finset.mem_insert_of_mem hb), fun he => ha ((Set.mem_singleton_iff.mp he) ▸ hb)⟩
    rw [matroidTuttePolynomial_coloop M a hc, ih _ h', M.contract_contract, Finset.coe_insert,
      Set.insert_eq, Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]

/-- The minor obtained by removing all loops and coloops. -/
def matroidReducedCore {α : Type*} (M : Matroid α) : Matroid α :=
  let P := M ／ M.loops
  P ／ P.coloops

private theorem contract_loops_coloops {α : Type*} (M : Matroid α) :
    (M ／ M.loops).coloops = M.coloops := by
  rw [Matroid.contract_coloops_eq]
  ext a
  exact ⟨fun h => h.1, fun h => ⟨h, fun hl => (show M.IsLoop a from hl).not_isColoop h⟩⟩

/-- Restore the loop and coloop factors of the reduced core. -/
theorem matroidTuttePolynomial_core_factor {α : Type*} [Fintype α] (M : Matroid α) :
    matroidTuttePolynomial M = MvPolynomial.X true ^ M.loops.toFinset.card *
      (MvPolynomial.X false ^ M.coloops.toFinset.card * matroidTuttePolynomial (matroidReducedCore M)) := by
  let P := M ／ M.loops
  have hL : matroidTuttePolynomial M = MvPolynomial.X true ^ M.loops.toFinset.card *
      matroidTuttePolynomial P := by
    have h := matroidTuttePolynomial_contract_loops M M.loops.toFinset (by rw [Set.coe_toFinset])
    rwa [Set.coe_toFinset] at h
  have hC : matroidTuttePolynomial P = MvPolynomial.X false ^ M.coloops.toFinset.card *
      matroidTuttePolynomial (matroidReducedCore M) := by
    have h := matroidTuttePolynomial_contract_coloops P P.coloops.toFinset (by rw [Set.coe_toFinset])
    rw [Set.coe_toFinset] at h
    change matroidTuttePolynomial P = MvPolynomial.X false ^ M.coloops.toFinset.card *
      matroidTuttePolynomial (P ／ P.coloops)
    rw [← contract_loops_coloops M]
    exact h
  rw [hL, hC]

/-- The ordinary Tutte polynomial of the reduced core is determined by the
original polynomial. -/
theorem matroidReducedCore_tutte_eq_of_tutte_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    matroidTuttePolynomial (matroidReducedCore M) = matroidTuttePolynomial (matroidReducedCore N) := by
  have ⟨hl, hc⟩ := matroid_loop_coloop_cards_eq_of_tutte_eq M N hT
  rw [matroidTuttePolynomial_core_factor M, matroidTuttePolynomial_core_factor N, hl, hc] at hT
  exact mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
    (mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) hT)


private abbrev CyclicFlats {α : Type*} (M : Matroid α) :=
  {F : Set α // matroidIsCyclicFlat M F}

private theorem cyclicFlat_contains_loops {α : Type*} {M : Matroid α} (F : CyclicFlats M) :
    M.loops ⊆ F.val := by
  rw [← M.closure_empty, ← F.prop.1.closure]
  exact M.closure_mono (Set.empty_subset _)

private def cyclicFlats_removeLoops {α : Type*} (M : Matroid α) :
    CyclicFlats M ≃o CyclicFlats (M ／ M.loops) :=
  let i : CyclicFlats M ≃o {F : Set α // matroidIsCyclicFlat M F ∧ M.loops ⊆ F} :=
    { toFun := fun F => ⟨F.val, F.prop, cyclicFlat_contains_loops F⟩
      invFun := fun F => ⟨F.val, F.prop.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  i.trans (matroidCyclicFlatContractOrderIso M M.loops (matroidIsCyclicFlat_loops M)).symm

private theorem cyclicCore_ground_eq {α : Type*} (M : Matroid α) :
    matroidCyclicCore M M.E = M.E \ M.coloops := by
  rw [matroidCyclicCore, M.restrict_ground_eq_self]

private def cyclicFlats_removeColoops {α : Type*} (M : Matroid α) :
    CyclicFlats M ≃o CyclicFlats (M ↾ matroidCyclicCore M M.E) :=
  let i : CyclicFlats M ≃o {F : Set α // matroidIsCyclicFlat M F ∧ F ⊆ matroidCyclicCore M M.E} :=
    { toFun := fun F => ⟨F.val, F.prop, matroidIsCyclicFlat_mono_top F.prop⟩
      invFun := fun F => ⟨F.val, F.prop.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  i.trans (matroidCyclicFlatRestrictOrderIso M (matroidCyclicCore M M.E)
    (matroidIsCyclicFlat_cyclicCore_ground M).1).symm

private theorem matroidReducedCore_eq_restrict {α : Type*} (M : Matroid α) :
    matroidReducedCore M = (M ／ M.loops) ↾ matroidCyclicCore (M ／ M.loops) (M ／ M.loops).E := by
  unfold matroidReducedCore
  rw [cyclicCore_ground_eq, Matroid.contract_eq_delete_of_subset_coloops Set.Subset.rfl,
    Matroid.delete_eq_restrict]

/-- The reduced core is the restriction to elements that are neither
loops nor coloops. -/
theorem matroidReducedCore_eq_ground_restrict {α : Type*} (M : Matroid α) :
    matroidReducedCore M = M ↾ ((M.E \ M.loops) \ M.coloops) := by
  rw [matroidReducedCore_eq_restrict, cyclicCore_ground_eq, contract_loops_coloops,
    Matroid.contract_ground, M.contract_eq_delete_of_subset_loops Set.Subset.rfl,
    M.delete_eq_restrict, M.restrict_restrict_eq Set.sdiff_subset]

/-- Removing loops and coloops commutes with duality. -/
theorem matroidReducedCore_dual {α : Type*} (M : Matroid α) :
    matroidReducedCore M✶ = (matroidReducedCore M)✶ := by
  have hc : ∀ (P : Matroid α), matroidReducedCore P = P ／ (P.loops ∪ P.coloops) := by
    intro P
    rw [matroidReducedCore, contract_loops_coloops, P.contract_contract]
  have hd : ∀ (P : Matroid α), matroidReducedCore P = P ＼ (P.loops ∪ P.coloops) := by
    intro P
    rw [matroidReducedCore, (P ／ P.loops).contract_eq_delete_of_subset_coloops Set.Subset.rfl,
      contract_loops_coloops, P.contract_eq_delete_of_subset_loops Set.Subset.rfl, P.delete_delete]
  rw [hd M✶, hc M, Matroid.dual_contract, Matroid.dual_loops, Matroid.dual_coloops, Set.union_comm]

/-- Removing loops and coloops removes one unit of rank per coloop. -/
theorem matroidReducedCore_rank {α : Type*} [Fintype α] (M : Matroid α) :
    (matroidReducedCore M).eRank.toNat = M.eRank.toNat - M.coloops.ncard := by
  let R := (M.E \ M.loops) \ M.coloops
  have hR : matroidReducedCore M = M ↾ R := matroidReducedCore_eq_ground_restrict M
  have hr := matroidCyclicCore_rank_add_coloops M M.E
  rw [matroidCyclicCore, M.restrict_ground_eq_self, M.eRk_ground] at hr
  have he : M.eRk R = M.eRk (M.E \ M.coloops) := by
    have hset : R = (M.E \ M.coloops) \ M.loops := by
      ext t
      simp only [R, Set.mem_sdiff]
      tauto
    rw [hset, ← M.eRk_closure_eq, M.closure_sdiff_loops_eq, M.eRk_closure_eq]
  have hfin : M.eRk (M.E \ M.coloops) ≠ ⊤ :=
    (M.isRkFinite_of_finite (Set.toFinite _)).eRk_lt_top.ne
  have hn := congrArg ENat.toNat hr
  rw [ENat.toNat_add hfin (Set.encard_ne_top_iff.mpr (Set.toFinite _))] at hn
  rw [hR, ← (M ↾ R).eRk_ground, Matroid.restrict_ground_eq, M.restrict_eRk_eq' R R, Set.inter_self, he]
  change (M.eRk (M.E \ M.coloops)).toNat + M.coloops.ncard = M.eRank.toNat at hn
  omega

/-- The reduced core consists of the elements left after removing two disjoint sets. -/
theorem matroidReducedCore_ground_card {α : Type*} [Fintype α] (M : Matroid α) :
    (matroidReducedCore M).E.ncard = M.E.ncard - M.loops.ncard - M.coloops.ncard := by
  have hCol : M.coloops ⊆ M.E \ M.loops := by
    intro x hx
    have hc : M.IsColoop x := hx
    exact ⟨hc.mem_ground, fun hl => (show M.IsLoop x from hl).not_isColoop hc⟩
  rw [matroidReducedCore_eq_ground_restrict, Matroid.restrict_ground_eq, Set.ncard_sdiff hCol,
    Set.ncard_sdiff M.loops_subset_ground]

theorem matroidReducedCore_isNonloop {α : Type*} (M : Matroid α) {x : α}
    (hx : x ∈ (matroidReducedCore M).E) : (matroidReducedCore M).IsNonloop x := by
  rw [matroidReducedCore_eq_ground_restrict] at hx ⊢
  exact (Matroid.not_isLoop_iff hx).mp fun hl => by
    rcases (Matroid.restrict_isLoop_iff.mp hl).2 with hl | h
    · exact hx.1.2 hl
    · exact h hx.1.1

theorem matroidReducedCore_cyclic_ground {α : Type*} (M : Matroid α) :
    matroidIsCyclic (matroidReducedCore M) (matroidReducedCore M).E := by
  rw [matroidReducedCore_eq_ground_restrict]
  intro x hx
  obtain ⟨C, hC, hxC⟩ := Matroid.exists_mem_isCircuit_of_not_isColoop hx.1.1 hx.2
  have hCR : C ⊆ (M.E \ M.loops) \ M.coloops := by
    intro y hy
    refine ⟨⟨hC.subset_ground hy, ?_⟩, fun h => Matroid.IsColoop.notMem_isCircuit h hC hy⟩
    intro hl
    have hc := hC.eq_of_superset_isCircuit (Matroid.singleton_isCircuit.mpr hl)
      (Set.singleton_subset_iff.mpr hy)
    have hxy : x = y := by simpa [hc] using hxC
    exact hx.1.2 (hxy.symm ▸ hl)
  exact ⟨C, hCR, hC.isCircuit_restrict_of_subset hCR, hxC⟩

private def cyclicFlats_congr {α : Type*} {P Q : Matroid α} (he : P = Q) :
    CyclicFlats P ≃o CyclicFlats Q := by
  subst Q
  exact OrderIso.refl _

private theorem cyclicFlats_congr_val {α : Type*} {P Q : Matroid α}
    (he : P = Q) (G : CyclicFlats P) : (cyclicFlats_congr he G).val = G.val := by
  subst Q
  rfl

private def cyclicFlats_reducedCore {α : Type*} (M : Matroid α) :
    CyclicFlats M ≃o CyclicFlats (matroidReducedCore M) :=
  (cyclicFlats_removeLoops M).trans ((cyclicFlats_removeColoops (M ／ M.loops)).trans
    (cyclicFlats_congr (matroidReducedCore_eq_restrict M).symm))

/-- Removing loops and coloops preserves the ordered set of cyclic flats. -/
def matroidReducedCore_cyclicFlatsOrderIso {α : Type*} (M : Matroid α) :
    {F : Set α // matroidIsCyclicFlat M F} ≃o
      {F : Set α // matroidIsCyclicFlat (matroidReducedCore M) F} :=
  cyclicFlats_reducedCore M

/-- The order on the cyclic flats of the reduced core comes from the
cyclic-flat order of the original matroid. -/
theorem matroidReducedCore_cyclicFlats_comparable {α : Type*} (M : Matroid α)
    (h : ∀ F G, matroidIsCyclicFlat M F → matroidIsCyclicFlat M G → F ⊆ G ∨ G ⊆ F)
    {F G : Set α} (hF : matroidIsCyclicFlat (matroidReducedCore M) F)
    (hG : matroidIsCyclicFlat (matroidReducedCore M) G) : F ⊆ G ∨ G ⊆ F := by
  let e := cyclicFlats_reducedCore M
  let A := e.symm ⟨F, hF⟩
  let B := e.symm ⟨G, hG⟩
  rcases h A.val B.val A.prop B.prop with hAB | hBA
  · have hh : e A ≤ e B := e.monotone hAB
    change (e A).val ⊆ (e B).val at hh
    exact Or.inl (by simpa only [A, B, OrderIso.apply_symm_apply] using hh)
  · have hh : e B ≤ e A := e.monotone hBA
    change (e B).val ⊆ (e A).val at hh
    exact Or.inr (by simpa only [A, B, OrderIso.apply_symm_apply] using hh)

private theorem cyclicFlats_reducedCore_val {α : Type*} (M : Matroid α) (F : CyclicFlats M) :
    (cyclicFlats_reducedCore M F).val = F.val \ M.loops := by
  simp only [cyclicFlats_reducedCore, OrderIso.trans_apply, cyclicFlats_congr_val]
  rfl

private theorem cyclicFlats_reducedCore_rank {α : Type*} (M : Matroid α) (F : CyclicFlats M) :
    (matroidReducedCore M).eRk (cyclicFlats_reducedCore M F).val = M.eRk F.val := by
  rw [cyclicFlats_reducedCore_val, matroidReducedCore_eq_restrict, Matroid.restrict_eRk_eq]
  · simpa only [M.eRk_loops, add_zero] using
      matroid_eRk_contract_sdiff_add M (cyclicFlat_contains_loops F) F.prop.1.subset_ground
  · have h := (cyclicFlats_reducedCore M F).prop.1.subset_ground
    rwa [cyclicFlats_reducedCore_val, matroidReducedCore_eq_restrict, Matroid.restrict_ground_eq] at h

private theorem cyclicFlats_reducedCore_card {α : Type*} (M : Matroid α) (F : CyclicFlats M) :
    (cyclicFlats_reducedCore M F).val.encard + M.loops.encard = F.val.encard := by
  rw [cyclicFlats_reducedCore_val, Set.encard_sdiff_add_encard_of_subset (cyclicFlat_contains_loops F)]

/-- Lift a reduced-core configuration through equal loop counts and ground sizes. -/
def liftReducedCoreConfiguration {α β : Type*} (M : Matroid α) (N : Matroid β)
    (hloops : M.loops.encard = N.loops.encard) (hground : M.E.encard = N.E.encard)
    (iso : MatroidCyclicFlatConfigIso (matroidReducedCore M) (matroidReducedCore N)) :
    MatroidCyclicFlatConfigIso M N where
  toOrderIso := (cyclicFlats_reducedCore M).trans (iso.toOrderIso.trans (cyclicFlats_reducedCore N).symm)
  rank_eq F := by
    simp only [OrderIso.trans_apply]
    rw [← cyclicFlats_reducedCore_rank M F, ← cyclicFlats_reducedCore_rank N,
      OrderIso.apply_symm_apply, iso.rank_eq]
  card_eq F := by
    simp only [OrderIso.trans_apply]
    rw [← cyclicFlats_reducedCore_card M F, ← cyclicFlats_reducedCore_card N,
      OrderIso.apply_symm_apply, iso.card_eq, hloops]
  ground_card_eq := hground

/-- A cyclic-flat configuration isomorphism of the reduced cores,
together with equality of ordinary Tutte polynomials, determines the nullity-one
profile, circuit polynomial, and sphere count of the original matroids. -/
theorem matroidReducedCore_invariants_eq_of_configIso {α β : Type}
    [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (e : MatroidCyclicFlatConfigIso (matroidReducedCore M) (matroidReducedCore N))
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  have hc := matroidGroundCard_eq_of_tutte_eq M N hT
  have hE : M.E.encard = N.E.encard := by
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite M.E), ← Set.Finite.cast_ncard_eq (Set.toFinite N.E)]
    simp only [Set.ncard_eq_toFinset_card', hc]
  have hL : M.loops.encard = N.loops.encard := by
    have hl := (matroid_loop_coloop_cards_eq_of_tutte_eq M N hT).1
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite M.loops), ← Set.Finite.cast_ncard_eq (Set.toFinite N.loops)]
    simp only [Set.ncard_eq_toFinset_card', hl]
  have hG := (liftReducedCoreConfiguration M N hL hE e).finiteMatroidGInvariant_eq
  exact finiteMatroidInvariants_eq_of_GInvariant_eq M N hG


/-- The ordinary Tutte polynomial determines the nullity-one profile, circuit polynomial,
and sphere count when each reduced core's proper cyclic flats form an antichain.
This includes the case where each reduced core has at most one proper cyclic flat. -/
theorem matroidReducedCoreAntichain_invariants_eq_of_tutte_eq {α β : Type}
    [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (hM : ProperCyclicFlatsAntichain (matroidReducedCore M))
    (hN : ProperCyclicFlatsAntichain (matroidReducedCore N))
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  exact matroidReducedCore_invariants_eq_of_configIso M N
    (matroidCyclicFlatAntichain_configIso_of_tutte_eq _ _ hM hN
      (matroidReducedCore_tutte_eq_of_tutte_eq M N hT)) hT

/-- The matroid has at most one cyclic flat strictly between the
empty set and the ground. Minimal matroids have this property. -/
def HasAtMostOneProperCyclicFlat {α : Type*} (M : Matroid α) : Prop :=
  Set.Subsingleton {F : Set α | matroidIsCyclicFlat M F ∧ F ≠ ∅ ∧ F ≠ M.E}

private theorem HasAtMostOneProperCyclicFlat.antichain {α : Type*} {M : Matroid α}
    (h : HasAtMostOneProperCyclicFlat M) : ProperCyclicFlatsAntichain M :=
  fun _ _ hF hG hF0 hFE hG0 hGE _ => h ⟨hF, hF0, hFE⟩ ⟨hG, hG0, hGE⟩

/-- Ordinary Tutte sufficiency for graphic Schubert presentations. The
reduced-core hypothesis is satisfied by the minimal matroids in
Ferroni–Schröter, arXiv:2403.17696, Proposition 4.11, using the cyclic flats
of cuspidal matroids in arXiv:2208.04893, Example 4.9. -/
theorem matroidOneProperCyclicFlatCore_invariants_eq_of_tutte_eq {α β : Type}
    [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (hM : HasAtMostOneProperCyclicFlat (matroidReducedCore M))
    (hN : HasAtMostOneProperCyclicFlat (matroidReducedCore N))
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N :=
  matroidReducedCoreAntichain_invariants_eq_of_tutte_eq M N hM.antichain hN.antichain hT

/-- A matroid given by one capacity constraint on its bases has the same
capacity constraint on independent sets. -/
theorem matroid_indep_iff_of_singleBaseConstraint {α : Type*} [Fintype α]
    (M : Matroid α) (F : Set α) (k : ℕ)
    (hBase : ∀ B : Set α, M.IsBase B ↔
      B ⊆ M.E ∧ B.encard = M.eRank ∧ (B ∩ F).encard ≤ (k : ℕ∞))
    (I : Set α) :
    M.Indep I ↔ I ⊆ M.E ∧ I.encard ≤ M.eRank ∧ (I ∩ F).encard ≤ (k : ℕ∞) := by
  constructor
  · intro hI
    obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
    exact ⟨hI.subset_ground, hI.encard_le_eRank,
      (Set.encard_mono (Set.inter_subset_inter_left _ hIB)).trans ((hBase B).mp hB).2.2⟩
  · rintro ⟨hIE, hr, hcap⟩
    let J := I ∪ (M.E \ F)
    have hIJ : I ⊆ J := Set.subset_union_left
    have hJE : J ⊆ M.E := Set.union_subset hIE Set.sdiff_subset
    by_cases hJ : M.eRank ≤ J.encard
    · obtain ⟨B, hIB, hBJ, hcard⟩ := Set.exists_superset_subset_encard_eq hIJ hr hJ
      have hBF : B ∩ F ⊆ I ∩ F := by
        intro x hx
        exact ⟨(hBJ hx.1).resolve_right (fun he => he.2 hx.2), hx.2⟩
      exact ((hBase B).mpr ⟨hBJ.trans hJE, hcard, (Set.encard_mono hBF).trans hcap⟩).indep.subset hIB
    · obtain ⟨B, hJB, hBE, hcard⟩ := Set.exists_superset_subset_encard_eq hJE
        (le_of_not_ge hJ) M.eRank_le_encard_ground
      obtain ⟨A, hA⟩ := M.exists_isBase
      have hbd := (hBase A).mp hA
      have hr' : M.eRank ≤ (M.E \ F).encard + (k : ℕ∞) := by
        rw [← hbd.2.1, ← Set.encard_sdiff_add_encard_inter A F]
        exact add_le_add (Set.encard_mono (Set.sdiff_subset_sdiff_left hbd.1)) hbd.2.2
      have hBdiff : B \ F = M.E \ F := Set.Subset.antisymm
        (Set.sdiff_subset_sdiff_left hBE) (fun _ hx => ⟨hJB (Or.inr hx), hx.2⟩)
      have hBcap : (B ∩ F).encard ≤ (k : ℕ∞) := by
        rw [← hcard, ← Set.encard_sdiff_add_encard_inter B F, hBdiff] at hr'
        exact (ENat.add_le_add_iff_left (Set.encard_ne_top_iff.mpr (Set.toFinite _))).mp hr'
      exact ((hBase B).mpr ⟨hBE, hcard, hBcap⟩).indep.subset (hIJ.trans hJB)

/-- A single capacity on the independent sets gives the corresponding
rank presentation for every subset of the ground. -/
theorem matroid_eRk_eq_of_singleIndependenceConstraint {α : Type*} [Fintype α]
    (M : Matroid α) (F : Set α) (k : ℕ)
    (hIndep : ∀ I : Set α, M.Indep I ↔
      I ⊆ M.E ∧ I.encard ≤ M.eRank ∧ (I ∩ F).encard ≤ (k : ℕ∞))
    (X : Set α) (hX : X ⊆ M.E) :
    M.eRk X = min (min M.eRank X.encard) ((k : ℕ∞) + (X \ F).encard) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X hX
  have hIcard := (hIndep I).mp hI.indep
  have hsplit := Set.encard_sdiff_add_encard_inter I F
  have hle : I.encard ≤ (k : ℕ∞) + (X \ F).encard := by
    rw [← hsplit, add_comm]
    exact add_le_add hIcard.2.2 (Set.encard_mono (Set.sdiff_subset_sdiff_left hI.subset))
  rw [← hI.encard_eq_eRk]
  apply le_antisymm (le_min (le_min hIcard.2.1 (Set.encard_mono hI.subset)) hle)
  by_contra! h
  have hr := h.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hcard := h.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hcap := h.trans_le (min_le_right _ _)
  have heAdd (e : α) (heX : e ∈ X) (heI : e ∉ I)
      (hcap' : (insert e I ∩ F).encard ≤ (k : ℕ∞)) : False := by
    refine hI.isBasis'.insert_not_indep ⟨heX, heI⟩ ((hIndep _).mpr ⟨?_, ?_, hcap'⟩)
    · exact Set.insert_subset (hX heX) hIcard.1
    · rw [Set.encard_insert_of_notMem heI]
      exact (ENat.add_one_le_iff (Set.encard_ne_top_iff.mpr (Set.toFinite I))).mpr hr
  have hout : X \ F ⊆ I := by
    intro e he
    by_contra heI
    have hset : insert e I ∩ F = I ∩ F := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff]
      exact ⟨fun ⟨hz, hzF⟩ => ⟨hz.resolve_left (fun h => he.2 (h ▸ hzF)), hzF⟩,
        fun ⟨hz, hzF⟩ => ⟨Or.inr hz, hzF⟩⟩
    exact heAdd e he.1 heI (hset.symm ▸ hIcard.2.2)
  have hdiff : I \ F = X \ F := Set.Subset.antisymm
    (Set.sdiff_subset_sdiff_left hI.subset) (fun _ hx => ⟨hout hx, hx.2⟩)
  have hbelow : (I ∩ F).encard < (k : ℕ∞) := by
    rw [← hsplit, hdiff, add_comm] at hcap
    exact lt_of_not_ge (fun hn => (not_le_of_gt hcap) (add_le_add_left hn _))
  obtain ⟨e, heX, heI⟩ := Set.not_subset.mp (fun hXI =>
    (not_le_of_gt hcard) (Set.encard_mono hXI))
  have heF : e ∈ F := by
    by_contra he
    exact heI (hout ⟨heX, he⟩)
  apply heAdd e heX heI
  have hset : insert e I ∩ F = insert e (I ∩ F) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    exact ⟨fun ⟨hz, hzF⟩ => hz.elim Or.inl (fun hzI => Or.inr ⟨hzI, hzF⟩),
      fun hz => hz.elim (fun h => ⟨Or.inl h, h.symm ▸ heF⟩)
        (fun ⟨hzI, hzF⟩ => ⟨Or.inr hzI, hzF⟩)⟩
  have hen : e ∉ I ∩ F := fun he => heI he.1
  rw [hset, Set.encard_insert_of_notMem hen]
  exact (ENat.add_one_le_iff (Set.encard_ne_top_iff.mpr (Set.toFinite _))).mpr hbelow

/-- A rank presentation by one split constraint gives at most one proper
cyclic flat. The constraint uses a ground subset and its rank threshold. -/
theorem hasAtMostOneProperCyclicFlat_of_singleRankConstraint {α : Type*} [Fintype α]
    (M : Matroid α) (F : Set α) (hF : F ⊆ M.E) (k : ℕ)
    (hRank : ∀ X ⊆ M.E,
      M.eRk X = min (min M.eRank X.encard) ((k : ℕ∞) + (X \ F).encard)) :
    HasAtMostOneProperCyclicFlat M := by
  have unique (G : Set α) (hG : matroidIsCyclicFlat M G) (hG0 : G ≠ ∅) (hGE : G ≠ M.E) :
      G = F := by
    have hgE := hG.1.subset_ground
    have hlt : M.eRk G < M.eRank := by
      refine lt_of_le_of_ne (M.eRk_le_eRank G) fun he => hGE ?_
      simpa only [hG.1.closure, M.closure_ground] using
        (M.isRkFinite_of_finite (Set.toFinite G)).closure_eq_closure_of_subset_of_eRk_ge_eRk
          hgE (by rw [M.eRk_ground, he])
    have hn : M.eRk G < G.encard := by
      obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hG0
      obtain ⟨C, hCG, hC, _⟩ := hG.2 e he
      exact M.eRk_lt_encard_of_dep_of_finite (Set.toFinite G) (hC.dep.superset hCG hgE)
    have hEq : M.eRk G = (k : ℕ∞) + (G \ F).encard := by
      rcases min_choice (min M.eRank G.encard) ((k : ℕ∞) + (G \ F).encard) with he | he
      · exact False.elim ((ne_of_lt (lt_min hlt hn)) ((hRank G hgE).trans he))
      · exact (hRank G hgE).trans he
    apply Set.Subset.antisymm
    · intro e he
      by_contra heF
      have hclosure := (matroidIsCyclic_iff_forall_mem_closure_sdiff hgE).mp hG.2 e he
      have heq : M.eRk (G \ {e}) = M.eRk G := by
        have hsubset : G ⊆ M.closure (G \ {e}) := by
          intro a ha
          by_cases h : a = e
          · exact h.symm ▸ hclosure
          · exact M.subset_closure _ (Set.sdiff_subset.trans hgE) ⟨ha, by simpa⟩
        exact ((M.eRk_mono hsubset).trans_eq (M.eRk_closure_eq _)).antisymm'
          (M.eRk_mono Set.sdiff_subset)
      have hd : ((G \ {e}) \ F).encard < (G \ F).encard := by
        apply Set.encard_strictMono
        refine lt_of_le_of_ne (Set.sdiff_subset_sdiff_left Set.sdiff_subset) fun heq => ?_
        have h : e ∈ ((G \ {e}) \ F) := heq ▸ (show e ∈ G \ F from ⟨he, heF⟩)
        exact h.1.2 rfl
      have hu := (hRank (G \ {e}) (Set.sdiff_subset.trans hgE)).trans_le (min_le_right _ _)
      rw [heq, hEq] at hu
      exact (not_le_of_gt ((ENat.add_lt_add_iff_left (by simp)).mpr hd)) hu
    · intro e he
      by_contra heG
      have hInsert : insert e G \ F = G \ F := by
        ext a
        simp only [Set.mem_sdiff, Set.mem_insert_iff]
        exact ⟨fun ⟨ha, haf⟩ => ⟨ha.resolve_left (fun h => haf (h.symm ▸ he)), haf⟩,
          fun ⟨ha, haf⟩ => ⟨Or.inr ha, haf⟩⟩
      have hI : insert e G ⊆ M.E := Set.insert_subset_iff.mpr ⟨hF he, hgE⟩
      have hu := (hRank (insert e G) hI).trans_le (min_le_right _ _)
      rw [hInsert, ← hEq] at hu
      have he' : e ∈ M.E \ M.closure G := ⟨hF he, by simpa only [hG.1.closure]⟩
      rw [M.eRk_insert_eq_add_one he'] at hu
      have hr := (M.isRkFinite_of_finite (Set.toFinite G)).eRk_lt_top.ne
      exact (not_le_of_gt ((ENat.add_lt_add_iff_left hr).mpr (by decide : (0 : ℕ∞) < 1))) (by simpa using hu)
  intro G ⟨hG, hG0, hGE⟩ H ⟨hH, hH0, hHE⟩
  exact (unique G hG hG0 hGE).trans (unique H hH hH0 hHE).symm


/-- The ordinary Tutte polynomial determines the nullity-one profile, circuit polynomial,
and sphere count when each reduced core has a one-constraint rank presentation.
This is the presentation of the minimal cores of graphic Schubert matroids in
Ferroni–Schröter, arXiv:2403.17696, Section 2 and Proposition 4.11. -/
theorem matroidSingleConstraintCore_invariants_eq_of_tutte_eq {α β : Type}
    [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (hM : ∃ (F : Set α) (k : ℕ), F ⊆ (matroidReducedCore M).E ∧
      ∀ X ⊆ (matroidReducedCore M).E,
        (matroidReducedCore M).eRk X =
          min (min (matroidReducedCore M).eRank X.encard) ((k : ℕ∞) + (X \ F).encard))
    (hN : ∃ (F : Set β) (k : ℕ), F ⊆ (matroidReducedCore N).E ∧
      ∀ X ⊆ (matroidReducedCore N).E,
        (matroidReducedCore N).eRk X =
          min (min (matroidReducedCore N).eRank X.encard) ((k : ℕ∞) + (X \ F).encard))
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  obtain ⟨F, k, hF, hrF⟩ := hM
  obtain ⟨G, l, hG, hrG⟩ := hN
  exact matroidOneProperCyclicFlatCore_invariants_eq_of_tutte_eq M N
    (hasAtMostOneProperCyclicFlat_of_singleRankConstraint _ F hF k hrF)
    (hasAtMostOneProperCyclicFlat_of_singleRankConstraint _ G hG l hrG) hT

/-- The single-capacity description of the bases of each reduced core
suffices for ordinary Tutte reconstruction. -/
theorem matroidSingleBaseConstraintCore_invariants_eq_of_tutte_eq {α β : Type}
    [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (hM : ∃ (F : Set α) (k : ℕ), F ⊆ (matroidReducedCore M).E ∧
      ∀ B : Set α, (matroidReducedCore M).IsBase B ↔ B ⊆ (matroidReducedCore M).E ∧
        B.encard = (matroidReducedCore M).eRank ∧ (B ∩ F).encard ≤ (k : ℕ∞))
    (hN : ∃ (F : Set β) (k : ℕ), F ⊆ (matroidReducedCore N).E ∧
      ∀ B : Set β, (matroidReducedCore N).IsBase B ↔ B ⊆ (matroidReducedCore N).E ∧
        B.encard = (matroidReducedCore N).eRank ∧ (B ∩ F).encard ≤ (k : ℕ∞))
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  obtain ⟨F, k, hF, hB⟩ := hM
  obtain ⟨G, l, hG, hC⟩ := hN
  exact matroidSingleConstraintCore_invariants_eq_of_tutte_eq M N
    ⟨F, k, hF, matroid_eRk_eq_of_singleIndependenceConstraint _ _ _
      (matroid_indep_iff_of_singleBaseConstraint _ _ _ hB)⟩
    ⟨G, l, hG, matroid_eRk_eq_of_singleIndependenceConstraint _ _ _
      (matroid_indep_iff_of_singleBaseConstraint _ _ _ hC)⟩ hT

end
end DaisyRips
