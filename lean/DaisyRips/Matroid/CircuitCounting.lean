/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.SphereCountDefs
import DaisyRips.Matroid.RepairCounts
import DaisyRips.Matroid.CircuitFiber

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

/-- Tag an actual in-ground illegal insertion by its actual fundamental circuit
and the actual inserted element. The proof of membership is separate. -/
noncomputable def matroidCircuitTag {α : Type*} [Fintype α]
    (M : Matroid α) (p : Finset α × α) : Finset α × α :=
  ((M.fundCircuit p.2 (p.1 : Set α)).toFinset,p.2)

/-- Off-ground illegal insertions have actual weight zero and can be removed. -/
theorem matroidIllegalWeighted_eq_inGround {α : Type*} [LinearOrder α] [Fintype α]
    (M : Matroid α) :
    illegalInsertionWeightedCount (matroidIndependenceFamily M) =
      ∑ p ∈ matroidInGroundIllegalPairs M,
        (eligibleSwapCount (matroidIndependenceFamily M) p.1 p.2 - 1).choose 2 := by
  unfold illegalInsertionWeightedCount
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hn
  have hj : p.2 ∉ M.E := by
    intro hj
    exact hn (Finset.mem_filter.mpr ⟨hp,hj⟩)
  rw [matroidEligibleSwapCount_of_notMem_ground M p.1 p.2 hj]
  norm_num

theorem matroidCircuitTag_mem {α : Type*} [LinearOrder α] [Fintype α]
    (M : Matroid α) (p : Finset α × α) (hp : p ∈ matroidInGroundIllegalPairs M) :
    matroidCircuitTag M p ∈ matroidMarkedCircuitPairs M := by
  obtain ⟨hS,hj,hdep,hg⟩ := (mem_matroidInGroundIllegalPairs M p.1 p.2).mp hp
  have hcl := matroidIllegalInsertion_mem_closure M p.1 p.2 hS hj hg hdep
  have hc := hS.fundCircuit_isCircuit hcl hj
  simpa only [matroidCircuitTag, mem_matroidMarkedCircuitPairs, Set.coe_toFinset,
    Set.mem_toFinset] using ⟨hc,M.mem_fundCircuit p.2 (p.1 : Set α)⟩

theorem matroidEligibleSwapCount_eq_tag {α : Type*} [LinearOrder α] [Fintype α]
    (M : Matroid α) (p : Finset α × α) (hp : p ∈ matroidInGroundIllegalPairs M) :
    eligibleSwapCount (matroidIndependenceFamily M) p.1 p.2 =
      (((matroidCircuitTag M p).1).filter (fun i => p.2 < i)).card := by
  obtain ⟨hS,hj,hdep,hg⟩ := (mem_matroidInGroundIllegalPairs M p.1 p.2).mp hp
  exact matroidEligibleSwapCount_eq_fundCircuit M p.1 p.2 hS hj
    (matroidIllegalInsertion_mem_closure M p.1 p.2 hS hj hg hdep)

/-- The actual finite fiber of the circuit/marked-element tag. -/
noncomputable def matroidCircuitTagFiber {α : Type*} [LinearOrder α] [Fintype α]
    (M : Matroid α) (C : Finset α) (j : α) : Finset (Finset α × α) :=
  (matroidInGroundIllegalPairs M).filter (fun p => matroidCircuitTag M p = (C,j))

/-- The finite tagged-pair fiber is genuinely the independent-set fiber,
not an assumed equality of cardinalities. -/
noncomputable def matroidCircuitTagFiberEquiv {α : Type*} [LinearOrder α] [Fintype α]
    (M : Matroid α) (C : Finset α) (j : α) (hC : M.IsCircuit (C : Set α)) (hj : j∈C) :
    ↥(matroidCircuitTagFiber M C j) ≃
      {S : Finset α // M.Indep (S : Set α) ∧ j∉S ∧
        M.fundCircuit j (S : Set α) = (C : Set α)} where
  toFun p := by
    have hp := Finset.mem_filter.mp p.2
    have hs := (mem_matroidInGroundIllegalPairs M p.1.1 p.1.2).mp hp.1
    have hj' : p.1.2 = j := congrArg Prod.snd hp.2
    have hfc : M.fundCircuit p.1.2 (p.1.1 : Set α) = (C : Set α) := by
      have h := congrArg (fun T : Finset α => (T : Set α)) (congrArg Prod.fst hp.2)
      simpa only [matroidCircuitTag, Set.coe_toFinset] using h
    refine ⟨p.1.1,hs.1,?_,?_⟩
    · simpa only [hj'] using hs.2.1
    · simpa only [hj'] using hfc
  invFun S := by
    have hsub : (C : Set α) ⊆ insert j (S.1 : Set α) := by
      intro x hx
      have hmem := congrArg (fun T : Set α => x∈T) S.2.2.2
      exact M.fundCircuit_subset_insert j (S.1 : Set α) (Eq.mpr hmem hx)
    have hdep : ¬ M.Indep (insert j (S.1 : Set α)) :=
      fun h => hC.not_indep (h.subset hsub)
    have hg : j∈M.E := hC.subset_ground hj
    refine ⟨(S.1,j),Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact (mem_matroidInGroundIllegalPairs M S.1 j).mpr ⟨S.2.1,S.2.2.1,hdep,hg⟩
    · apply Prod.ext
      · apply Finset.coe_injective
        simpa only [matroidCircuitTag, Set.coe_toFinset] using S.2.2.2
      · rfl
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (congrArg Prod.snd (Finset.mem_filter.mp p.2).2).symm
  right_inv _ := Subtype.ext rfl

/-- The cardinality is computed by the PROVED actual contraction equivalence. -/
theorem matroidCircuitTagFiber_card {α : Type*} [LinearOrder α] [Fintype α]
    (M : Matroid α) (C : Finset α) (j : α) (hC : M.IsCircuit (C : Set α)) (hj : j∈C) :
    (matroidCircuitTagFiber M C j).card = matroidCircuitContractionCount M C := by
  rw [matroidCircuitContractionCount, matroidIndependentSetCount_eq_natCard]
  have h := Nat.card_congr ((matroidCircuitTagFiberEquiv M C j hC hj).trans
    (matroidCircuitFiberFinsetEquiv M C j hC hj))
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

/-- Actual marked-circuit pairs can be summed circuit by circuit. -/
theorem sum_matroidMarkedCircuitPairs {α : Type*} [Fintype α]
    (M : Matroid α) (f : Finset α → α → ℕ) :
    (∑ p ∈ matroidMarkedCircuitPairs M,f p.1 p.2) =
      ∑ C ∈ matroidCircuitFinsets M,∑ j∈C,f C j := by
  simp only [matroidMarkedCircuitPairs,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro C _
  rw [←Finset.sum_filter]
  have h : Finset.univ.filter (fun j => j∈C) = C := by ext j; simp
  rw [h]

/-- Genuine finite reindexing of all actual illegal pairs, with the fiber
count supplied by the actual circuit/contraction equivalence. -/
theorem matroidIllegalWeighted_eq_markedCircuitSum {α : Type*}
    [LinearOrder α] [Fintype α] (M : Matroid α) :
    illegalInsertionWeightedCount (matroidIndependenceFamily M) =
      ∑ q ∈ matroidMarkedCircuitPairs M,
        ((q.1.filter (fun i => q.2 < i)).card-1).choose 2 *
          matroidCircuitContractionCount M q.1 := by
  rw [matroidIllegalWeighted_eq_inGround]
  have hw : (∑ p∈matroidInGroundIllegalPairs M,
      (eligibleSwapCount (matroidIndependenceFamily M) p.1 p.2-1).choose 2) =
      ∑ p∈matroidInGroundIllegalPairs M,
        ((((matroidCircuitTag M p).1).filter (fun i => (matroidCircuitTag M p).2 < i)).card-1).choose 2 := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [matroidEligibleSwapCount_eq_tag M p hp]
    rfl
  rw [hw]
  have hf := Finset.sum_fiberwise_of_maps_to' (matroidCircuitTag_mem M)
    (fun q : Finset α × α => ((q.1.filter (fun i => q.2 < i)).card-1).choose 2)
  rw [←hf]
  apply Finset.sum_congr rfl
  intro q hq
  have h := (mem_matroidMarkedCircuitPairs M q.1 q.2).mp hq
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [show ((matroidInGroundIllegalPairs M).filter
      (fun p => matroidCircuitTag M p = q)).card = matroidCircuitContractionCount M q.1 from
    matroidCircuitTagFiber_card M q.1 q.2 h.1 h.2]
  exact Nat.mul_comm _ _

/-- The actual ordered weights collapse by the already proved finite
hockey-stick identity; the contraction coefficient does not depend on j. -/
theorem matroidIllegalWeighted_eq_circuitContractions {α : Type*}
    [LinearOrder α] [Fintype α] (M : Matroid α) :
    illegalInsertionWeightedCount (matroidIndependenceFamily M) =
      ∑ C ∈ matroidCircuitFinsets M,(C.card-1).choose 3 * matroidCircuitContractionCount M C := by
  rw [matroidIllegalWeighted_eq_markedCircuitSum]
  rw [sum_matroidMarkedCircuitPairs M (fun C j =>
    ((C.filter (fun i => j < i)).card-1).choose 2 * matroidCircuitContractionCount M C)]
  apply Finset.sum_congr rfl
  intro C _
  rw [←Finset.sum_mul,sum_choose_higher_count_sub_one C]

/-- The actual matroid circuit/contraction identity for the independently
defined Rips sphere count, with arbitrary actual ground and loop conventions. -/
theorem matroidExplicitGlobalSphereCount_circuitFormula {α : Type*}
    [LinearOrder α] [Fintype α] (M : Matroid α) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      faceSizeSphereCount (matroidIndependenceFamily M) +
        ∑ C ∈ matroidCircuitFinsets M,(C.card-1).choose 3 * matroidCircuitContractionCount M C := by
  rw [explicitGlobalSphereCount_eq_faceSize_add_illegal (matroidIndependenceFamily_downClosed M),
    matroidIllegalWeighted_eq_circuitContractions]

end DaisyRips
