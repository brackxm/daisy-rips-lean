/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.FixedGirthMinimum

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

/-- At uniform rank zero, one, or two, the minimum is the face-layer sum
of the candidate. The circuit correction vanishes at these ranks of the
uniform summand, including when it is free. -/
theorem matroidFixedGirthCandidate_sphereCount_of_small_uniformRank (c p d : ℕ) (hp : p ≤ 2) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidFixedGirthCandidate c p d)) : ℚ) =
      ∑ k ∈ Finset.range (c+p+d+1), ((matroidGirthLayerPolynomial c p d).coeff k : ℚ) *
        ((k.choose 3 : ℚ) + ((k-1).choose 3 : ℚ)) := by
  rw [matroidSphereCount_eq_girthWeightedLayers _ (p+1), matroidFixedGirthCandidate_ground_card]
  have hg : matroidCircuitInsertionCharge (p+1) = 0 :=
    matroidCircuitInsertionCharge_eq_zero (by omega)
  have hc : (∑ C ∈ matroidCircuitFinsets (matroidFixedGirthCandidate c p d),
      (matroidCircuitInsertionCharge C.card - matroidCircuitInsertionCharge (p+1)) *
        ((C.card : ℚ) * matroidCircuitContractionCount (matroidFixedGirthCandidate c p d) C)) = 0 := by
    apply Finset.sum_eq_zero
    intro C hC
    rw [matroidFixedGirthCandidate_circuit_card c p d C hC, sub_self, zero_mul]
  rw [hc, add_zero]
  simp [matroidGirthLayerWeight, hg, matroidFixedGirthCandidate_layerCount]

/-- Sharp bounds for unrestricted, loopless, and simple matroids follow
by taking the uniform rank parameter to be zero, one, and two. The
hypothesis allows every larger girth as well as the boundary case. -/
theorem matroidSphereCount_smallGirth_lower {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (p : ℕ) (hp : p ≤ 2) (hr : p ≤ M.eRank.toNat)
    (hsmall : matroidSmallSetsIndependent M p) :
    let c := M✶.eRank.toNat
    let d := M.eRank.toNat-p
    (∑ k ∈ Finset.range (c+p+d+1), ((matroidGirthLayerPolynomial c p d).coeff k : ℚ) *
      ((k.choose 3 : ℚ) + ((k-1).choose 3 : ℚ))) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) := by
  let c := M✶.eRank.toNat
  let d := M.eRank.toNat-p
  let K := matroidFixedGirthCandidate c p d
  have hn : M.E.toFinset.card = c+p+d := by
    have h := matroidRank_add_dual_rank M
    dsimp [c, d]
    omega
  have hpr : M.eRank.toNat = p+d := by dsimp [d]; omega
  have hK : K.E.toFinset.card = M.E.toFinset.card := by
    rw [hn, matroidFixedGirthCandidate_ground_card]
  have hC (C : Finset α) (hC : C ∈ matroidCircuitFinsets M) : p+1 ≤ C.card := by
    have h := (mem_matroidCircuitFinsets M C).mp hC
    by_contra! hlt
    exact h.not_indep (hsmall C (by simpa using h.subset_ground) (by omega))
  have hL k : matroidIndependentLayerCount K k ≤ matroidIndependentLayerCount M k := by
    rw [matroidFixedGirthCandidate_layerCount]
    exact matroidGirthLayerPolynomial_coeff_le M c p d hn hpr hsmall k
  have h := matroidSphereCount_le_of_independentLayerCounts_of_girth M K hK hC
    (matroidFixedGirthCandidate_circuit_card c p d) hL
  rw [matroidFixedGirthCandidate_sphereCount_of_small_uniformRank c p d hp] at h
  exact h.1

/-- In the circuit-free case, the ground size and rank agree and the
matroid is free on its ground. -/
theorem matroid_eq_freeOn_of_girth_eq_top {α : Type*} [Fintype α]
    (M : Matroid α) (h : matroidGirth M = ⊤) : M = Matroid.freeOn M.E := by
  apply Matroid.ground_indep_iff_eq_freeOn.mp
  apply (Matroid.indep_iff_forall_subset_not_isCircuit (Set.Subset.refl M.E)).mpr
  intro C _
  exact (matroidGirth_eq_top_iff_no_circuit M).mp h C

end

end DaisyRips
