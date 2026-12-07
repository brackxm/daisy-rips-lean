/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.NullityOneProfile
import Mathlib.Algebra.Polynomial.Laurent

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- A circuit-weighted sum can be indexed by the nullity-one sets that
contain the circuit. The weight may take values in any additive monoid. -/
theorem matroidCircuitSum_eq_nullityOneSum {α β : Type*} [Fintype α] [AddCommMonoid β]
    (M : Matroid α) (w : Finset α → β) :
    (∑ C ∈ matroidCircuitFinsets M, matroidCircuitContractionCount M C • w C) =
      ∑ B ∈ matroidNullityOneFinsets M, w (matroidNullityOneCircuit M B) := by
  have hm : (↑(matroidNullityOneFinsets M) : Set (Finset α)).MapsTo
      (matroidNullityOneCircuit M) (matroidCircuitFinsets M) :=
    fun B hB => (mem_matroidCircuitFinsets M _).mpr (matroidNullityOneCircuit_spec M hB).2
  rw [← Finset.sum_fiberwise_of_maps_to' hm w]
  apply Finset.sum_congr rfl
  intro C hC
  rw [Finset.sum_const, ← matroidNullityOneCircuitFiber_card M C
    ((mem_matroidCircuitFinsets M C).mp hC)]

private theorem circuit_mem_nullityOne {α : Type*} [Fintype α] {M : Matroid α}
    {C : Finset α} (hC : M.IsCircuit (C : Set α)) : C ∈ matroidNullityOneFinsets M := by
  have hr := congrArg ENat.toNat hC.eRk_add_one_eq
  rw [ENat.toNat_add (M.isRkFinite_of_finite C.finite_toSet).eRk_lt_top.ne (by simp)] at hr
  have hc : matroidFinsetRank M C + 1 = C.card := by
    simpa [matroidFinsetRank] using hr
  exact (mem_matroidNullityOneFinsets M C).mpr ⟨by simpa using hC.subset_ground, by omega⟩

/-- The deletion contributes to the overlap exactly for contracted circuits
whose closure in the original matroid avoids the marked element. -/
theorem matroidNullityOne_mem_overlap_iff {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) {B : Finset α}
    (hB : B ∈ matroidNullityOneFinsets (M ／ {e})) :
    B ∈ matroidNullityOneFinsets (M ＼ {e}) ↔
      e ∉ M.closure (matroidNullityOneCircuit (M ／ {e}) B : Finset α) := by
  have hBE := (mem_matroidNullityOneFinsets _ _).mp hB |>.1
  rw [matroidContractElem_groundFinset] at hBE
  have hBD : B ⊆ (M ＼ {e}).E.toFinset := by rwa [matroidDeleteElem_groundFinset]
  have hi := (matroidNullityOne_mem_insert_nonloop_iff M he hBD).mpr hB
  have hC := (matroidNullityOneCircuit_spec M hi).2
  have hCrel := matroidNullityOneCircuit_contractElem M he hB
  constructor
  · intro hD hcl
    have hcB := (matroidNullityOneCircuit_spec _ hB).1
    have hecl := M.closure_subset_closure (Finset.coe_subset.mpr hcB) hcl
    have hr : matroidFinsetRank M (insert e B) = matroidFinsetRank M B := by
      unfold matroidFinsetRank
      rw [Finset.coe_insert, ← M.eRk_closure_eq (insert e (B : Set α)),
        Matroid.closure_insert_eq_of_mem_closure hecl, M.eRk_closure_eq]
    have hn := (mem_matroidNullityOneFinsets _ _).mp hi |>.2
    have hn' := (mem_matroidNullityOneFinsets _ _).mp
      ((matroidNullityOne_mem_deleteElem_iff M e hBD).mp hD) |>.2
    have heB : e ∉ B := fun h => (Finset.mem_sdiff.mp (hBE h)).2 (by simp)
    rw [Finset.card_insert_of_notMem heB, hr] at hn
    omega
  · intro hcl
    apply (matroidNullityOneCircuit_insert_avoids_iff M e hBD hi).mp
    intro heC
    apply hcl
    rw [hCrel, Finset.coe_erase, hC.closure_sdiff_singleton_eq e]
    exact M.subset_closure _ hC.subset_ground heC

private theorem contractCircuit_lift {α : Type*} [Fintype α] (M : Matroid α)
    {e : α} (he : M.IsNonloop e) {C : Finset α} (hC : (M ／ {e}).IsCircuit (C : Set α)) :
    if e ∈ M.closure (C : Set α) then M.IsCircuit (insert e C : Finset α)
      else M.IsCircuit (C : Set α) := by
  have hCn := circuit_mem_nullityOne hC
  have hCD : C ⊆ (M ＼ {e}).E.toFinset := by
    rw [matroidDeleteElem_groundFinset, ← matroidContractElem_groundFinset]
    exact (mem_matroidNullityOneFinsets _ _).mp hCn |>.1
  have hI := (matroidNullityOne_mem_insert_nonloop_iff M he hCD).mpr hCn
  have hK := (matroidNullityOneCircuit_spec M hI).2
  have hEq := matroidNullityOneCircuit_contractElem M he hCn
  rw [matroidNullityOneCircuit_eq _ hCn Finset.Subset.rfl hC] at hEq
  by_cases h : e ∈ M.closure (C : Set α)
  · have hm : e ∈ matroidNullityOneCircuit M (insert e C) := by
      by_contra hn
      have hD := (matroidNullityOneCircuit_insert_avoids_iff M e hCD hI).mp hn
      have hnot := (matroidNullityOne_mem_overlap_iff M he hCn).mp hD
      rw [matroidNullityOneCircuit_eq _ hCn Finset.Subset.rfl hC] at hnot
      exact hnot h
    rwa [ite_eq_left h, hEq, Finset.insert_erase hm]
  · have hnot : e ∉ matroidNullityOneCircuit M (insert e C) := by
      apply (matroidNullityOneCircuit_insert_avoids_iff M e hCD hI).mpr
      apply (matroidNullityOne_mem_overlap_iff M he hCn).mpr
      simpa only [matroidNullityOneCircuit_eq _ hCn Finset.Subset.rfl hC] using h
    rwa [ite_eq_right h, hEq, Finset.erase_eq_of_notMem hnot]

private theorem circuit_contract_of_avoidsClosure {α : Type*} {M : Matroid α}
    {e : α} (he : M.IsNonloop e) {C : Set α} (hC : M.IsCircuit C)
    (h : e ∉ M.closure C) : (M ／ {e}).IsCircuit C := by
  have heC : e ∉ C := fun hmem => h (M.subset_closure _ hC.subset_ground hmem)
  apply Matroid.isCircuit_iff_forall_ssubset.mpr
  refine ⟨hC.contract_dep (Set.disjoint_singleton_left.mpr heC), ?_⟩
  intro I hI
  have hi := hC.ssubset_indep hI
  have heI : e ∉ I := fun hm => heC (hI.le hm)
  exact he.contractElem_indep_iff.mpr ⟨heI, (hi.notMem_closure_iff_of_notMem heI he.mem_ground).mp
    (fun hcl => h (M.closure_subset_closure hI.le hcl))⟩

private theorem circuit_contract_of_mem {α : Type*} {M : Matroid α} {e : α}
    (he : M.IsNonloop e) {C : Finset α} (hC : M.IsCircuit (C : Set α)) (hm : e ∈ C) :
    (M ／ {e}).IsCircuit (C.erase e : Finset α) := by
  have hss : ({e} : Set α) ⊂ (C : Set α) :=
    ssubset_of_subset_of_ne (Set.singleton_subset_iff.mpr hm) (fun h =>
      he.not_isLoop (Matroid.singleton_isCircuit.mp (h.symm ▸ hC)))
  simpa only [Finset.coe_erase] using hC.contract_isCircuit hss

private theorem contractElem_contract_closure {α : Type*} (M : Matroid α)
    {e : α} (he : e ∈ M.E) (C : Set α) :
    (M ／ {e}) ／ (M ／ {e}).closure C = M ／ M.closure (insert e C) := by
  rw [Matroid.contract_contract, Matroid.contract_closure_eq, Set.union_singleton]
  congr 1
  have hmem : e ∈ M.closure (insert e C) :=
    M.mem_closure_of_mem' (Set.mem_insert _ _) he
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
  exact ⟨fun h => h.elim (fun hxe => hxe ▸ hmem) And.left,
    fun hx => by by_cases hxe : x = e <;> simp [hxe, hx]⟩

private theorem independentCount_contract_closure {α : Type*} [Fintype α]
    (M : Matroid α) (C : Set α) :
    matroidIndependentSetCount (M ／ M.closure C) = matroidIndependentSetCount (M ／ C) := by
  rw [Matroid.contract_closure_eq_contract_delete]
  have hfamily : matroidIndependenceFamily (M ／ C ＼ (M.closure C \ C)) =
      matroidIndependenceFamily (M ／ C) := by
    ext I
    simp only [mem_matroidIndependenceFamily, Matroid.delete_indep_iff]
    exact ⟨And.left, fun h => ⟨h, by simpa [Matroid.contract_loops_eq] using h.disjoint_loops⟩⟩
  simp only [matroidIndependentSetCount, hfamily]

/-- The circuit-contraction polynomial R over the natural numbers. -/
def matroidCircuitPolynomial {α : Type*} [Fintype α] (M : Matroid α) : Polynomial ℕ :=
  ∑ C ∈ matroidCircuitFinsets M, matroidCircuitContractionCount M C • X ^ (C.card - 1)

/-- The coloops of a nullity-one restriction are precisely the elements
outside its unique circuit. -/
theorem matroidNullityOne_restriction_coloops {α : Type*} [Fintype α] (M : Matroid α)
    {B : Finset α} (hB : B ∈ matroidNullityOneFinsets M) :
    (M ↾ (B : Set α)).coloops = (B : Set α) \ (matroidNullityOneCircuit M B : Set α) := by
  have hBE : (B : Set α) ⊆ M.E := by
    simpa using ((mem_matroidNullityOneFinsets M B).mp hB).1
  obtain ⟨hCB, hC⟩ := matroidNullityOneCircuit_spec M hB
  have hCR := hC.isCircuit_restrict_of_subset (Finset.coe_subset.mpr hCB)
  ext e
  constructor
  · intro he
    have hc : (M ↾ (B : Set α)).IsColoop e := he
    exact ⟨hc.mem_ground, hc.notMem_isCircuit hCR⟩
  · intro he
    apply (Matroid.isColoop_iff_forall_notMem_isCircuit (show e ∈ (M ↾ (B : Set α)).E from he.1)).mpr
    intro D hD
    obtain ⟨hd, hdB⟩ := (Matroid.restrict_isCircuit_iff hBE).mp hD
    have heq : matroidNullityOneCircuit M B = D.toFinset :=
      matroidNullityOneCircuit_eq M hB (by simpa only [← Finset.coe_subset, Set.coe_toFinset] using hdB)
        (by simpa only [Set.coe_toFinset] using hd)
    have hn := he.2
    rwa [heq, Set.coe_toFinset] at hn

/-- The circuit polynomial can be indexed by the restriction coloop count. -/
theorem matroidCircuitPolynomial_eq_nullityOneColoopSum {α : Type*} [Fintype α] (M : Matroid α) :
    matroidCircuitPolynomial M = ∑ B ∈ matroidNullityOneFinsets M,
      X ^ (B.card - (M ↾ (B : Set α)).coloops.toFinset.card - 1) := by
  rw [matroidCircuitPolynomial, matroidCircuitSum_eq_nullityOneSum]
  apply Finset.sum_congr rfl
  intro B hB
  have h := matroidNullityOne_restriction_coloops M hB
  rw [← Finset.coe_sdiff] at h
  have hf : (M ↾ (B : Set α)).coloops.toFinset = B \ matroidNullityOneCircuit M B := by
    apply Finset.coe_injective
    rw [Set.coe_toFinset, h]
  have hCB := (matroidNullityOneCircuit_spec M hB).1
  rw [hf, Finset.card_sdiff_of_subset hCB, Nat.sub_sub_self (Finset.card_le_card hCB)]

/-- The polynomial H obtained by weighting the common nullity-one sets by
the size of their unique circuit. -/
def matroidPointedOverlapPolynomial {α : Type*} [Fintype α] (M : Matroid α) (e : α) : Polynomial ℕ :=
  ∑ B ∈ matroidNullityOneFinsets (M ／ {e}),
    if B ∈ matroidNullityOneFinsets (M ＼ {e}) then
      X ^ ((matroidNullityOneCircuit (M ／ {e}) B).card - 1) else 0

/-- The polynomial of circuits through the distinguished element, with
exponent |C|-2 and the same contraction weight as in R. -/
def matroidPointedCircuitPolynomial {α : Type*} [Fintype α] (M : Matroid α) (e : α) : Polynomial ℕ :=
  ∑ C ∈ (matroidCircuitFinsets M).filter (e ∈ ·),
    matroidCircuitContractionCount M C • X ^ (C.card - 2)

private theorem pointedOverlap_eq_sum_contractCircuits {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    matroidPointedOverlapPolynomial M e =
      ∑ C ∈ (matroidCircuitFinsets (M ／ {e})).filter (fun C : Finset α =>
        e ∉ M.closure (C : Set α)),
        matroidCircuitContractionCount (M ／ {e}) C • X ^ (C.card - 1) := by
  unfold matroidPointedOverlapPolynomial
  calc
    _ = ∑ B ∈ matroidNullityOneFinsets (M ／ {e}),
        if e ∉ M.closure (matroidNullityOneCircuit (M ／ {e}) B : Finset α) then
          X ^ ((matroidNullityOneCircuit (M ／ {e}) B).card - 1) else 0 := by
      exact Finset.sum_congr rfl fun B hB => by simp only [matroidNullityOne_mem_overlap_iff M he hB]
    _ = ∑ C ∈ matroidCircuitFinsets (M ／ {e}), matroidCircuitContractionCount (M ／ {e}) C •
        (if e ∉ M.closure (C : Set α) then X ^ (C.card - 1) else 0) :=
      (matroidCircuitSum_eq_nullityOneSum (M ／ {e}) (fun C =>
        if e ∉ M.closure (C : Set α) then (X : Polynomial ℕ) ^ (C.card - 1) else 0)).symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro C _
      split_ifs <;> simp

/-- The overlap counts contractions by a circuit closure together with the
distinguished element, over the circuits whose closure avoids that element. -/
theorem matroidPointedOverlapPolynomial_eq_sum_circuits {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    matroidPointedOverlapPolynomial M e =
      ∑ C ∈ (matroidCircuitFinsets M).filter (fun C : Finset α => e ∉ M.closure (C : Set α)),
        matroidIndependentSetCount (M ／ (M.closure (C : Set α) ∪ {e})) • X ^ (C.card - 1) := by
  rw [pointedOverlap_eq_sum_contractCircuits M he]
  have hs : (matroidCircuitFinsets (M ／ {e})).filter (fun C : Finset α =>
      e ∉ M.closure (C : Set α)) =
      (matroidCircuitFinsets M).filter (fun C : Finset α => e ∉ M.closure (C : Set α)) := by
    ext C
    simp only [Finset.mem_filter, mem_matroidCircuitFinsets]
    exact ⟨fun ⟨h, hn⟩ => ⟨by simpa only [ite_eq_right hn] using contractCircuit_lift M he h, hn⟩,
      fun ⟨h, hn⟩ => ⟨circuit_contract_of_avoidsClosure he h hn, hn⟩⟩
  rw [hs]
  apply Finset.sum_congr rfl
  intro C _
  rw [matroidCircuitContractionCount, contractElem_contract_closure M he.mem_ground]
  rw [← Set.union_singleton, ← M.closure_union_closure_left_eq (C : Set α) {e},
    independentCount_contract_closure]

/-- The contracted circuit polynomial splits into the overlap and exactly
the contribution of the original circuits through the marked element. -/
theorem matroidCircuitPolynomial_contractElem_eq_overlap_add_pointed {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    matroidCircuitPolynomial (M ／ {e}) =
      matroidPointedOverlapPolynomial M e + matroidPointedCircuitPolynomial M e := by
  rw [pointedOverlap_eq_sum_contractCircuits M he, matroidCircuitPolynomial]
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := matroidCircuitFinsets (M ／ {e})) (p := fun C : Finset α => e ∉ M.closure (C : Set α))]
  congr 1
  simp only [not_not, matroidPointedCircuitPolynomial]
  let D := matroidCircuitFinsets (M ／ {e})
  apply Finset.sum_bij (fun C _ => insert e C)
  · intro C hC
    obtain ⟨hC, hcl⟩ := Finset.mem_filter.mp hC
    have hc := (mem_matroidCircuitFinsets _ _).mp hC
    have h := contractCircuit_lift M he hc
    refine Finset.mem_filter.mpr ⟨(mem_matroidCircuitFinsets _ _).mpr ?_, by simp⟩
    simpa only [ite_eq_left hcl] using h
  · intro C hC K hK heq
    have not_mem {B : Finset α} (hb : B ∈ D) : e ∉ B := fun hm => by
      have h := ((mem_matroidCircuitFinsets _ _).mp hb).subset_ground hm
      simp [Matroid.contract_ground] at h
    simpa [Finset.erase_insert (not_mem (Finset.mem_filter.mp hC).1),
      Finset.erase_insert (not_mem (Finset.mem_filter.mp hK).1)] using
      congrArg (fun S : Finset α => S.erase e) heq
  · intro C hC
    obtain ⟨hC, hm⟩ := Finset.mem_filter.mp hC
    have hc := (mem_matroidCircuitFinsets _ _).mp hC
    refine ⟨C.erase e, Finset.mem_filter.mpr
      ⟨(mem_matroidCircuitFinsets _ _).mpr (circuit_contract_of_mem he hc hm), ?_⟩,
      Finset.insert_erase hm⟩
    rw [Finset.coe_erase, hc.closure_sdiff_singleton_eq e]
    exact M.subset_closure _ hc.subset_ground hm
  · intro C hC
    have hc := (mem_matroidCircuitFinsets _ _).mp (Finset.mem_filter.mp hC).1
    have heC : e ∉ C := fun hm => by
      have h := hc.subset_ground hm
      simp [Matroid.contract_ground] at h
    rw [matroidCircuitContractionCount, contractElem_contract_closure M he.mem_ground,
      matroidCircuitContractionCount, Finset.coe_insert, Finset.card_insert_of_notMem heC]
    rw [show C.card + 1 - 2 = C.card - 1 by omega]

set_option maxHeartbeats 600000 in
/-- The additive form of R's deletion–contraction identity uses only
polynomials over the natural numbers. -/
theorem matroidCircuitPolynomial_delete_contraction {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    matroidCircuitPolynomial M =
      matroidCircuitPolynomial (M ＼ {e}) + matroidPointedOverlapPolynomial M e +
        X * matroidPointedCircuitPolynomial M e := by
  have hs : matroidCircuitPolynomial M =
      matroidCircuitPolynomial (M ＼ {e}) +
        ∑ B ∈ matroidNullityOneFinsets (M ／ {e}),
          X ^ ((matroidNullityOneCircuit M (insert e B)).card - 1) := by
    simp only [matroidCircuitPolynomial, matroidCircuitSum_eq_nullityOneSum,
      matroidNullityOneFinsets, Finset.sum_filter]
    rw [matroidSum_ground_delete_insert M he.mem_ground, matroidContractElem_groundFinset,
      ← matroidDeleteElem_groundFinset]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro B hB
      have heq := matroidNullityOne_mem_deleteElem_iff M e (Finset.mem_powerset.mp hB)
      simp only [mem_matroidNullityOneFinsets] at heq
      have hBD := Finset.mem_powerset.mp hB
      have hBM : B ⊆ M.E.toFinset := by
        rw [matroidDeleteElem_groundFinset] at hBD
        exact hBD.trans Finset.sdiff_subset
      simp only [hBD, hBM, true_and] at heq
      by_cases h : B.card - matroidFinsetRank (M ＼ {e}) B = 1
      · have hD : B ∈ matroidNullityOneFinsets (M ＼ {e}) :=
          (mem_matroidNullityOneFinsets _ _).mpr ⟨hBD, h⟩
        rw [ite_eq_left h, ite_eq_left (heq.mp h), matroidNullityOneCircuit_deleteElem M e hD]
      · simp [h, mt heq.mpr h]
    · apply Finset.sum_congr rfl
      intro B hB
      have hBD := Finset.mem_powerset.mp hB
      have hBN : B ⊆ (M ／ {e}).E.toFinset := by
        rwa [matroidDeleteElem_groundFinset, ← matroidContractElem_groundFinset] at hBD
      have hBI : insert e B ⊆ M.E.toFinset := by
        rw [matroidDeleteElem_groundFinset] at hBD
        exact Finset.insert_subset_iff.mpr
          ⟨Set.mem_toFinset.mpr he.mem_ground, hBD.trans Finset.sdiff_subset⟩
      have heq := matroidNullityOne_mem_insert_nonloop_iff M he hBD
      simp only [mem_matroidNullityOneFinsets, hBI, hBN, true_and] at heq
      simp [heq]
  rw [hs, matroidPointedOverlapPolynomial, add_assoc]
  have hp := matroidCircuitPolynomial_contractElem_eq_overlap_add_pointed M he
  rw [matroidCircuitPolynomial, matroidCircuitSum_eq_nullityOneSum,
    matroidPointedOverlapPolynomial, ← Finset.sum_filter] at hp
  have hp' : matroidPointedCircuitPolynomial M e =
      ∑ B ∈ (matroidNullityOneFinsets (M ／ {e})).filter
        (fun B => B ∉ matroidNullityOneFinsets (M ＼ {e})),
        X ^ ((matroidNullityOneCircuit (M ／ {e}) B).card - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := matroidNullityOneFinsets (M ／ {e}))
      (p := fun B => B ∈ matroidNullityOneFinsets (M ＼ {e}))] at hp
    ext k
    have hk := congrArg (fun q : Polynomial ℕ => q.coeff k) hp
    simp only [Polynomial.coeff_add] at hk
    exact (Nat.add_left_cancel hk).symm
  rw [hp', Finset.sum_filter, Finset.mul_sum]
  apply congrArg (matroidCircuitPolynomial (M ＼ {e}) + ·)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B hB
  have hBN := (mem_matroidNullityOneFinsets _ _).mp hB |>.1
  have hBD : B ⊆ (M ＼ {e}).E.toFinset := by
    rwa [matroidContractElem_groundFinset, ← matroidDeleteElem_groundFinset] at hBN
  have hBI := (matroidNullityOne_mem_insert_nonloop_iff M he hBD).mpr hB
  have hC := matroidNullityOneCircuit_contractElem M he hB
  by_cases hD : B ∈ matroidNullityOneFinsets (M ＼ {e})
  · rw [Finset.erase_eq_of_notMem
      ((matroidNullityOneCircuit_insert_avoids_iff M e hBD hBI).mpr hD)] at hC
    simp only [hC, ite_eq_left hD, ite_eq_right (not_not.mpr hD), mul_zero, add_zero]
  · have heC : e ∈ matroidNullityOneCircuit M (insert e B) := by
      by_contra h
      exact hD ((matroidNullityOneCircuit_insert_avoids_iff M e hBD hBI).mp h)
    have hcard : 0 < (matroidNullityOneCircuit (M ／ {e}) B).card :=
      Finset.card_pos.mpr (by simpa using (matroidNullityOneCircuit_spec _ hB).2.nonempty)
    have hce := congrArg Finset.card hC
    rw [Finset.card_erase_of_mem heC] at hce
    simp only [ite_eq_right hD, ite_eq_left hD, zero_add]
    rw [← pow_succ', show (matroidNullityOneCircuit M (insert e B)).card - 1 =
      (matroidNullityOneCircuit (M ／ {e}) B).card - 1 + 1 by omega]


/-- Substitute t for u and t⁻¹−1 for v, with integer Laurent coefficients. -/
def matroidNullityOneLaurentSpecialization :
    MvPolynomial Bool ℕ →+* LaurentPolynomial ℤ :=
  MvPolynomial.eval₂Hom (Nat.castRingHom _) fun b =>
    if b = true then LaurentPolynomial.T (-1) - 1 else LaurentPolynomial.T 1

private theorem specialize_profileSum {α : Type*} [Fintype α] (M : Matroid α)
    (s : Finset (Finset α)) :
    matroidNullityOneLaurentSpecialization (∑ B ∈ s, matroidNullityOneProfileTerm M B) =
      LaurentPolynomial.T 1 * Polynomial.toLaurent
        ((∑ B ∈ s.filter (· ∈ matroidNullityOneFinsets M),
          X ^ ((matroidNullityOneCircuit M B).card - 1) : Polynomial ℕ).map (Nat.castRingHom ℤ)) := by
  rw [map_sum, Polynomial.map_sum, map_sum, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro B _
  by_cases hB : B ∈ matroidNullityOneFinsets M
  · have hc := Finset.card_le_card (matroidNullityOneCircuit_spec M hB).1
    have hcpos : 0 < (matroidNullityOneCircuit M B).card :=
      Finset.card_pos.mpr (by simpa using (matroidNullityOneCircuit_spec M hB).2.nonempty)
    have hsub : (1 + (LaurentPolynomial.T (-1) - 1) : LaurentPolynomial ℤ) =
        LaurentPolynomial.T (-1) := by abel
    simp only [matroidNullityOneProfileTerm, ite_eq_left hB,
      matroidNullityOneLaurentSpecialization, map_mul, map_pow, map_add, map_one,
      MvPolynomial.eval₂Hom_X', Bool.false_eq_true, ite_false, ite_true, hsub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.toLaurent_X, LaurentPolynomial.T_pow,
      mul_one, mul_neg, ← LaurentPolynomial.T_add]
    apply congrArg (LaurentPolynomial.T (R := ℤ))
    omega
  · simp only [matroidNullityOneProfileTerm, ite_eq_right hB, map_zero]

/-- The profile specialization is t times R, so it has no negative powers. -/
theorem matroidNullityOneProfile_specialization {α : Type*} [Fintype α] (M : Matroid α) :
    matroidNullityOneLaurentSpecialization (matroidNullityOneProfile M) =
      LaurentPolynomial.T 1 *
        Polynomial.toLaurent ((matroidCircuitPolynomial M).map (Nat.castRingHom ℤ)) := by
  rw [matroidNullityOneProfile, specialize_profileSum, matroidCircuitPolynomial,
    matroidCircuitSum_eq_nullityOneSum]
  have hs : M.E.toFinset.powerset.filter (· ∈ matroidNullityOneFinsets M) =
      matroidNullityOneFinsets M := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, mem_matroidNullityOneFinsets]
    tauto
  rw [hs]

/-- At fixed rank, the circuit polynomial is an additive specialization of
the second chain Whitney polynomial. -/
def matroidCircuitPolynomialFromSecondChainWhitney (r : ℕ) :
    MvPolynomial (Bool × Bool) ℤ →+ Polynomial ℤ :=
  LaurentPolynomial.trunc.comp
    ((AddMonoidHom.mulLeft (LaurentPolynomial.T (-1))).comp
      ((MvPolynomial.eval₂Hom (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) (fun b =>
        if b = true then LaurentPolynomial.T (-1) - 1 else LaurentPolynomial.T 1)).toAddMonoidHom.comp
        (matroidNullityOneChainSpecialization r)))

theorem matroidCircuitPolynomialFromSecondChainWhitney_apply {α : Type*} [Fintype α]
    (M : Matroid α) :
    matroidCircuitPolynomialFromSecondChainWhitney M.eRank.toNat (matroidSecondChainWhitney M) =
      (matroidCircuitPolynomial M).map (Nat.castRingHom ℤ) := by
  have hc : (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ).comp
      (Nat.castRingHom ℤ) = Nat.castRingHom (LaurentPolynomial ℤ) :=
    Subsingleton.elim _ _
  have hs (P : MvPolynomial Bool ℕ) :
      MvPolynomial.eval₂Hom (Nat.castRingHom (LaurentPolynomial ℤ))
        (fun b => if b = true then LaurentPolynomial.T (-1) - 1 else LaurentPolynomial.T 1) P =
        matroidNullityOneLaurentSpecialization P := rfl
  simp only [matroidCircuitPolynomialFromSecondChainWhitney, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    ← matroidNullityOneProfile_eq_chainSpecialization, MvPolynomial.eval₂Hom_map_hom, hc, hs]
  rw [matroidNullityOneProfile_specialization, ← mul_assoc, ← LaurentPolynomial.T_add,
    neg_add_cancel, LaurentPolynomial.T_zero, one_mul, Polynomial.trunc_toLaurent]

/-- The common nullity-one profile specializes to t times the pointed
overlap polynomial. -/
theorem matroidNullityOneOverlap_specialization {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) :
    matroidNullityOneLaurentSpecialization (matroidNullityOneOverlap M e) =
      LaurentPolynomial.T 1 *
        Polynomial.toLaurent ((matroidPointedOverlapPolynomial M e).map (Nat.castRingHom ℤ)) := by
  rw [matroidNullityOneOverlap, ← Finset.sum_filter, specialize_profileSum,
    matroidPointedOverlapPolynomial, ← Finset.sum_filter]
  have hs :
      (((M ＼ {e}).E.toFinset.powerset.filter (· ∈ matroidNullityOneFinsets (M ＼ {e}))).filter
        (· ∈ matroidNullityOneFinsets (M ／ {e}))) =
        (matroidNullityOneFinsets (M ／ {e})).filter (· ∈ matroidNullityOneFinsets (M ＼ {e})) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, mem_matroidNullityOneFinsets]
    tauto
  rw [hs]

/-- The nonloop recurrence with subtraction, after mapping the coefficients
of the circuit and overlap polynomials to a commutative ring. -/
theorem matroidCircuitPolynomial_delete_contraction_sub {α R : Type*} [Fintype α] [CommRing R]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    let r (N : Matroid α) := (matroidCircuitPolynomial N).map (Nat.castRingHom R)
    let h := (matroidPointedOverlapPolynomial M e).map (Nat.castRingHom R)
    r M = r (M ＼ {e}) + X * r (M ／ {e}) + (1 - X) * h := by
  dsimp only
  rw [matroidCircuitPolynomial_delete_contraction M he,
    matroidCircuitPolynomial_contractElem_eq_overlap_add_pointed M he]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
  ring

private theorem polynomialNat_eq_of_T_mul_laurent_eq {p q : Polynomial ℕ}
    (h : LaurentPolynomial.T 1 * Polynomial.toLaurent (p.map (Nat.castRingHom ℤ)) =
      LaurentPolynomial.T 1 * Polynomial.toLaurent (q.map (Nat.castRingHom ℤ))) : p = q := by
  apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
  apply Polynomial.toLaurent_injective
  have hw := congrArg ((LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) * ·) h
  simpa only [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
    one_mul] using hw

/-- Equality of the bivariate profiles implies equality of the circuit polynomials. -/
theorem matroidCircuitPolynomial_eq_of_profile_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (h : matroidNullityOneProfile M = matroidNullityOneProfile N) :
    matroidCircuitPolynomial M = matroidCircuitPolynomial N := by
  apply polynomialNat_eq_of_T_mul_laurent_eq
  simpa only [matroidNullityOneProfile_specialization] using
    congrArg matroidNullityOneLaurentSpecialization h

private theorem specialize_independence_variable :
    matroidNullityOneLaurentSpecialization (MvPolynomial.X false * (1 + MvPolynomial.X true)) = 1 := by
  simp only [matroidNullityOneLaurentSpecialization, map_mul, map_add, map_one, MvPolynomial.eval₂Hom_X',
    Bool.false_eq_true, ite_false, ite_true]
  rw [show (1 + (LaurentPolynomial.T (-1) - 1) : LaurentPolynomial ℤ) = LaurentPolynomial.T (-1) by abel,
    ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

private theorem specialize_independentSum {α : Type*} [Fintype α] (M : Matroid α) :
    matroidNullityOneLaurentSpecialization
      (∑ A ∈ (matroidIndependenceFamily M).toFinset,
        (MvPolynomial.X false * (1 + MvPolynomial.X true)) ^ A.card) =
      LaurentPolynomial.C (matroidIndependentSetCount M : ℤ) := by
  simp only [map_sum, map_pow, specialize_independence_variable, one_pow, Finset.sum_const,
    nsmul_one, matroidIndependentSetCount, map_natCast]

/-- In the circuit polynomial of a direct sum, the independent subsets of
each summand multiply the contribution of the other summand. -/
theorem matroidCircuitPolynomial_sum {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) :
    matroidCircuitPolynomial (M.sum N) =
      Polynomial.C (matroidIndependentSetCount N) * matroidCircuitPolynomial M +
      Polynomial.C (matroidIndependentSetCount M) * matroidCircuitPolynomial N := by
  have h := congrArg matroidNullityOneLaurentSpecialization (matroidNullityOneProfile_sum M N)
  simp only [map_add, map_mul, matroidNullityOneProfile_specialization, specialize_independentSum] at h
  apply polynomialNat_eq_of_T_mul_laurent_eq
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Nat.coe_castRingHom,
    map_add, map_mul, Polynomial.toLaurent_C, mul_add, mul_assoc, mul_left_comm, mul_comm] using h

/-- A loop adds the constant `I_{M ∖ e}(1)` to the deletion's circuit polynomial. -/
theorem matroidCircuitPolynomial_delete_loop {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsLoop e) :
    matroidCircuitPolynomial M = matroidCircuitPolynomial (M ＼ {e}) +
      Polynomial.C (matroidIndependentSetCount (M ＼ {e})) := by
  have h := congrArg matroidNullityOneLaurentSpecialization (matroidNullityOneProfile_loop M he)
  rw [map_add, matroidNullityOneProfile_specialization, matroidNullityOneProfile_specialization,
    map_mul, specialize_independentSum] at h
  apply polynomialNat_eq_of_T_mul_laurent_eq
  simpa only [Polynomial.map_add, Polynomial.map_C, Nat.coe_castRingHom, map_add,
    Polynomial.toLaurent_C, mul_add, matroidNullityOneLaurentSpecialization,
    MvPolynomial.eval₂Hom_X', Bool.false_eq_true, ite_false] using h

/-- For a coloop the circuit polynomial is twice that of the contraction. -/
theorem matroidCircuitPolynomial_delete_coloop {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsColoop e) :
    matroidCircuitPolynomial M = 2 * matroidCircuitPolynomial (M ／ {e}) := by
  have h := congrArg matroidNullityOneLaurentSpecialization (matroidNullityOneProfile_coloop M he)
  rw [map_mul, map_add, map_one, specialize_independence_variable,
    matroidNullityOneProfile_specialization, matroidNullityOneProfile_specialization] at h
  apply polynomialNat_eq_of_T_mul_laurent_eq
  simpa only [two_mul, Polynomial.map_add, map_add, mul_add, add_mul, one_mul] using h

end

end DaisyRips
