/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.Tutte
import DaisyRips.Matroid.CircuitModels

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The actual subsets of the ground with nullity exactly one. -/
def matroidNullityOneFinsets {α : Type*} [Fintype α] (M : Matroid α) : Finset (Finset α) :=
  M.E.toFinset.powerset.filter fun B => B.card - matroidFinsetRank M B = 1

theorem mem_matroidNullityOneFinsets {α : Type*} [Fintype α] (M : Matroid α) (B : Finset α) :
    B ∈ matroidNullityOneFinsets M ↔ B ⊆ M.E.toFinset ∧ B.card - matroidFinsetRank M B = 1 := by
  simp [matroidNullityOneFinsets]

private theorem finsetRank_mono {α : Type*} (M : Matroid α) : Monotone (matroidFinsetRank M) := by
  intro S T h
  exact ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr h))
    (M.isRkFinite_of_finite T.finite_toSet).eRk_lt_top.ne

theorem matroidFinsetNullity_eq_one_iff {α : Type*} [Fintype α]
    (M : Matroid α) (B : Finset α) (hBE : B ⊆ M.E.toFinset) :
    B.card - matroidFinsetRank M B = 1 ↔
      ¬ M.Indep (B : Set α) ∧ ∃ e ∈ B, M.Indep (B.erase e : Set α) := by
  constructor
  · intro h
    have he : (B : Set α) ⊆ M.E := by simpa using hBE
    obtain ⟨I, hI⟩ := M.exists_isBasis (B : Set α) he
    let J := I.toFinset
    have hj : J ⊆ B := by simpa [J] using hI.subset
    have hjr : J.card = matroidFinsetRank M B := by
      simpa [J, matroidFinsetRank, Set.encard_eq_coe_toFinset_card] using
        congrArg ENat.toNat hI.encard_eq_eRk
    have hnot : ¬ M.Indep (B : Set α) := by
      intro hi
      have hz := (matroidFinsetNullity_eq_zero_iff M B).mpr hi
      omega
    have hsd : (B \ J).card = 1 := by rw [Finset.card_sdiff_of_subset hj, hjr, h]
    obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hsd
    have hem : e ∈ B \ J := by rw [heq]; simp
    obtain ⟨heb, hej⟩ := Finset.mem_sdiff.mp hem
    have hx : B.erase e = J := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hj, hej⟩)
      rw [Finset.card_erase_of_mem heb, hjr]
      omega
    exact ⟨hnot, e, heb, by simpa [hx, J] using hI.indep⟩
  · rintro ⟨hn, e, he, hi⟩
    have hl := finsetRank_mono M (Finset.erase_subset e B)
    rw [(matroidFinsetRank_eq_card_iff M _).mpr hi, Finset.card_erase_of_mem he] at hl
    have hne := mt (matroidFinsetNullity_eq_zero_iff M B).mp hn
    omega

private theorem circuit_of_erase_indep {α : Type*} [Fintype α] (M : Matroid α)
    (B : Finset α) (hBE : B ⊆ M.E.toFinset) {e : α} (he : e ∈ B)
    (hi : M.Indep (B.erase e : Set α)) (hd : ¬ M.Indep (B : Set α)) :
    ∃! C : Finset α, C ⊆ B ∧ M.IsCircuit (C : Set α) := by
  have heI : e ∉ (B.erase e : Set α) := by simp
  have hinsert : insert e (B.erase e : Set α) = (B : Set α) := by
    rw [← Finset.coe_insert, Finset.insert_erase he]
  have hcl : e ∈ M.closure (B.erase e : Set α) := by
    have hb : (B : Set α) ⊆ M.E := by simpa using hBE
    have hdep := (Matroid.not_indep_iff hb).mp hd
    rw [← hinsert, hi.insert_dep_iff] at hdep
    exact hdep.1
  let C := M.fundCircuit e (B.erase e : Set α)
  have hC := hi.fundCircuit_isCircuit hcl heI
  have hCB : C ⊆ (B : Set α) := hinsert ▸ M.fundCircuit_subset_insert e (B.erase e : Set α)
  refine ⟨C.toFinset, ⟨by simpa using hCB, by rw [Set.coe_toFinset]; exact hC⟩, ?_⟩
  rintro T ⟨hTB, hT⟩
  apply Finset.coe_injective
  rw [Set.coe_toFinset]
  exact hT.eq_fundCircuit_of_subset hi (by rw [hinsert]; exact Finset.coe_subset.mpr hTB)

/-- A nullity-one set contains a unique circuit. -/
theorem matroidNullityOne_existsUnique_circuit {α : Type*} [Fintype α]
    (M : Matroid α) {B : Finset α} (hB : B ∈ matroidNullityOneFinsets M) :
    ∃! C : Finset α, C ⊆ B ∧ M.IsCircuit (C : Set α) := by
  obtain ⟨hBE, hnull⟩ := (mem_matroidNullityOneFinsets M B).mp hB
  obtain ⟨hd, e, he, hi⟩ := (matroidFinsetNullity_eq_one_iff M B hBE).mp hnull
  exact circuit_of_erase_indep M B hBE he hi hd

/-- Inside a nullity-one set, dependence and nullity one both mean
containment of its unique circuit. -/
theorem matroidNullityOne_subset_iff {α : Type*} [Fintype α]
    (M : Matroid α) {A B C : Finset α} (hB : B ∈ matroidNullityOneFinsets M)
    (hAB : A ⊆ B) (hCB : C ⊆ B) (hC : M.IsCircuit (C : Set α)) :
    A ∈ matroidNullityOneFinsets M ↔ C ⊆ A := by
  obtain ⟨hBE, hnull⟩ := (mem_matroidNullityOneFinsets M B).mp hB
  have hAE := hAB.trans hBE
  constructor
  · intro hA
    obtain ⟨D, hD, _⟩ := matroidNullityOne_existsUnique_circuit M hA
    obtain ⟨T, _, hUniq⟩ := matroidNullityOne_existsUnique_circuit M hB
    rw [(hUniq C ⟨hCB, hC⟩).trans (hUniq D ⟨hD.1.trans hAB, hD.2⟩).symm]
    exact hD.1
  · intro hCA
    obtain ⟨_, e, he, hi⟩ := (matroidFinsetNullity_eq_one_iff M B hBE).mp hnull
    have heC : e ∈ C := by
      by_contra heC
      exact hC.not_indep (hi.subset (Finset.coe_subset.mpr (Finset.subset_erase.mpr ⟨hCB, heC⟩)))
    rw [mem_matroidNullityOneFinsets]
    exact ⟨hAE, (matroidFinsetNullity_eq_one_iff M A hAE).mpr
      ⟨fun hiA => hC.not_indep (hiA.subset (Finset.coe_subset.mpr hCA)),
        e, hCA heC, hi.subset (Finset.coe_subset.mpr (Finset.erase_subset_erase e hAB))⟩⟩

/-- The unique circuit of a nullity-one set. -/
def matroidNullityOneCircuit {α : Type*} [Fintype α] (M : Matroid α) (B : Finset α) : Finset α :=
  if h : B ∈ matroidNullityOneFinsets M then
    (matroidNullityOne_existsUnique_circuit M h).exists.choose else ∅

theorem matroidNullityOneCircuit_spec {α : Type*} [Fintype α]
    (M : Matroid α) {B : Finset α} (hB : B ∈ matroidNullityOneFinsets M) :
    matroidNullityOneCircuit M B ⊆ B ∧ M.IsCircuit (matroidNullityOneCircuit M B : Set α) := by
  simpa only [matroidNullityOneCircuit, dite_eq_left hB] using
    (matroidNullityOne_existsUnique_circuit M hB).exists.choose_spec

theorem matroidNullityOneCircuit_eq {α : Type*} [Fintype α]
    (M : Matroid α) {B C : Finset α} (hB : B ∈ matroidNullityOneFinsets M)
    (hCB : C ⊆ B) (hC : M.IsCircuit (C : Set α)) : matroidNullityOneCircuit M B = C := by
  obtain ⟨T, _, h⟩ := matroidNullityOne_existsUnique_circuit M hB
  exact (h _ (matroidNullityOneCircuit_spec M hB)).trans (h _ ⟨hCB,hC⟩).symm

set_option maxHeartbeats 500000 in
private def nullityOneCircuitFiberEquiv {α : Type*} [Fintype α]
    (M : Matroid α) (C : Finset α) (e : α) (hC : M.IsCircuit (C : Set α)) (he : e ∈ C) :
    ↥((matroidNullityOneFinsets M).filter (fun B => matroidNullityOneCircuit M B = C)) ≃
      {S : Finset α // M.Indep (S : Set α) ∧ e ∉ S ∧ M.fundCircuit e (S : Set α) = (C : Set α)} where
  toFun := by
    rintro ⟨B, hmem⟩
    obtain ⟨hB, hEq⟩ := Finset.mem_filter.mp hmem
    have hCB : C ⊆ B := by
      rw [← hEq]
      exact (matroidNullityOneCircuit_spec M hB).1
    have heb : e ∈ B := hCB he
    have hi : M.Indep (B.erase e : Set α) := by
      by_contra hn
      have hE := (Finset.erase_subset e B).trans ((mem_matroidNullityOneFinsets M B).mp hB).1
      have hE' : (B.erase e : Set α) ⊆ M.E := by simpa using hE
      obtain ⟨T, hT, hTc⟩ := ((Matroid.not_indep_iff hE').mp hn).exists_isCircuit_subset
      have hsub : T.toFinset ⊆ B.erase e := by simpa using hT
      have h := matroidNullityOneCircuit_eq M hB (hsub.trans (Finset.erase_subset _ _))
        (by simpa using hTc)
      have hc : C ⊆ B.erase e := by rw [hEq.symm.trans h]; exact hsub
      exact Finset.notMem_erase e _ (hc he)
    refine ⟨B.erase e, hi, by simp, ?_⟩
    symm
    apply hC.eq_fundCircuit_of_subset hi
    rw [← Finset.coe_insert, Finset.insert_erase heb]
    exact Finset.coe_subset.mpr hCB
  invFun := by
    rintro ⟨S, hS, heS, hTag⟩
    have hsub : (C : Set α) ⊆ (insert e S : Finset α) := by
      rw [← hTag, Finset.coe_insert]
      exact M.fundCircuit_subset_insert e (S : Set α)
    have hE : insert e S ⊆ M.E.toFinset := by
      rw [Finset.insert_subset_iff]
      exact ⟨Set.mem_toFinset.mpr (hC.subset_ground he), by simpa using hS.subset_ground⟩
    have hB : insert e S ∈ matroidNullityOneFinsets M := by
      rw [mem_matroidNullityOneFinsets]
      refine ⟨hE, (matroidFinsetNullity_eq_one_iff M _ hE).mpr ⟨?_, e, by simp, ?_⟩⟩
      · exact fun hi => hC.not_indep (hi.subset hsub)
      · rw [Finset.erase_insert heS]
        exact hS
    exact ⟨insert e S, Finset.mem_filter.mpr
      ⟨hB, matroidNullityOneCircuit_eq M hB (Finset.coe_subset.mp hsub) hC⟩⟩
  left_inv := by
    rintro ⟨B, hmem⟩
    apply Subtype.ext
    obtain ⟨hB, hEq⟩ := Finset.mem_filter.mp hmem
    have hCB : C ⊆ B := by
      rw [← hEq]
      exact (matroidNullityOneCircuit_spec M hB).1
    exact Finset.insert_erase (hCB he)
  right_inv S := Subtype.ext (Finset.erase_insert S.2.2.1)

/-- Replacing the fundamental-circuit mark by the containing nullity-one set
identifies the same contraction fiber. -/
theorem matroidNullityOneCircuitFiber_card {α : Type*} [Fintype α]
    (M : Matroid α) (C : Finset α) (hC : M.IsCircuit (C : Set α)) :
    ((matroidNullityOneFinsets M).filter (fun B => matroidNullityOneCircuit M B = C)).card =
      matroidCircuitContractionCount M C := by
  obtain ⟨e, he⟩ := hC.nonempty
  rw [matroidCircuitContractionCount, matroidIndependentSetCount_eq_natCard]
  have h := Nat.card_congr ((nullityOneCircuitFiberEquiv M C e hC he).trans
    (matroidCircuitFiberFinsetEquiv M C e hC he))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h

set_option maxHeartbeats 800000 in
/-- The circuit correction as a sum over nullity-one sets. -/
theorem matroidSphereCount_eq_nullityOneSum {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      faceSizeSphereCount (matroidIndependenceFamily M) +
      ∑ B ∈ matroidNullityOneFinsets M, ((matroidNullityOneCircuit M B).card - 1).choose 3 := by
  rw [matroidExplicitGlobalSphereCount_circuitFormula]
  congr 1
  have hm : (↑(matroidNullityOneFinsets M) : Set (Finset α)).MapsTo
      (matroidNullityOneCircuit M) (matroidCircuitFinsets M) :=
    fun B hB => (mem_matroidCircuitFinsets M _).mpr (matroidNullityOneCircuit_spec M hB).2
  rw [← Finset.sum_fiberwise_of_maps_to' hm (fun C : Finset α => (C.card-1).choose 3)]
  apply Finset.sum_congr rfl
  intro C hC
  rw [Finset.sum_const, nsmul_eq_mul]
  change _ = ((matroidNullityOneFinsets M).filter (fun B => matroidNullityOneCircuit M B = C)).card *
    (C.card-1).choose 3
  calc
    _ = matroidCircuitContractionCount M C * (C.card-1).choose 3 := mul_comm _ _
    _ = _ := congrArg (· * (C.card-1).choose 3)
      (matroidNullityOneCircuitFiber_card M C ((mem_matroidCircuitFinsets M C).mp hC)).symm
    _ = _ := by
      congr 2
      ext B
      simp

end

end DaisyRips
