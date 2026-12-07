/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.PointedOverlap
import DaisyRips.Matroid.FiniteUniform

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private theorem finiteUniformMatroid_finset_indep_iff {α : Type*} [Fintype α]
    (r : ℕ) (E : Set α) (S : Finset α) :
    (finiteUniformMatroid r E).Indep (S : Set α) ↔ S ⊆ E.toFinset ∧ S.card ≤ r := by
  rw [finiteUniformMatroid_indep_iff, Set.ncard_coe_finset, ← Finset.coe_subset, Set.coe_toFinset]

theorem finiteUniformMatroid_finsetRank_of_subset {α : Type*} [Fintype α]
    (r : ℕ) (E : Set α) (S : Finset α) (hS : S ⊆ E.toFinset) :
    matroidFinsetRank (finiteUniformMatroid r E) S = min r S.card := by
  let M := finiteUniformMatroid r E
  have hSE : (S : Set α) ⊆ M.E := by
    change (S : Set α) ⊆ E
    simpa only [Set.coe_toFinset] using Finset.coe_subset.mpr hS
  obtain ⟨B, hB⟩ := M.exists_isBasis (S : Set α) hSE
  have he := congrArg ENat.toNat hB.eRk_eq_encard
  have hr : matroidFinsetRank M S = B.toFinset.card := by
    simpa only [matroidFinsetRank, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast] using he
  have hBr : B.toFinset.card ≤ r := by
    have hi : M.Indep (B.toFinset : Set α) := by simpa only [Set.coe_toFinset] using hB.indep
    exact ((finiteUniformMatroid_finset_indep_iff r E _).mp hi).2
  apply le_antisymm (le_min (hr ▸ hBr : matroidFinsetRank M S ≤ r) (matroidFinsetRank_le_card M S))
  obtain ⟨I, hI, hIc⟩ := Finset.exists_subset_card_eq (min_le_right r S.card)
  have hi := (finiteUniformMatroid_finset_indep_iff r E I).mpr ⟨hI.trans hS, hIc ▸ min_le_left r S.card⟩
  have hm := ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr hI))
    (M.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne
  change matroidFinsetRank M I ≤ matroidFinsetRank M S at hm
  rwa [(matroidFinsetRank_eq_card_iff M I).mpr hi, hIc] at hm

/-- Uniform nullity-one subsets are exactly the ground subsets of cardinality r+1. -/
theorem finiteUniformMatroid_nullityOneFinsets {α : Type*} [Fintype α]
    (r : ℕ) (E : Set α) :
    matroidNullityOneFinsets (finiteUniformMatroid r E) = E.toFinset.powersetCard (r+1) := by
  ext B
  rw [mem_matroidNullityOneFinsets, Finset.mem_powersetCard, finiteUniformMatroid_ground]
  constructor <;> rintro ⟨hB, h⟩ <;> refine ⟨hB, ?_⟩
  · rw [finiteUniformMatroid_finsetRank_of_subset r E B hB] at h
    omega
  · rw [finiteUniformMatroid_finsetRank_of_subset r E B hB]
    omega

private theorem uniform_nullityOneCircuit_eq {α : Type*} [Fintype α]
    (r : ℕ) (E : Set α) {B : Finset α} (hB : B ∈ matroidNullityOneFinsets (finiteUniformMatroid r E)) :
    matroidNullityOneCircuit (finiteUniformMatroid r E) B = B := by
  let M := finiteUniformMatroid r E
  let C := matroidNullityOneCircuit M B
  obtain ⟨hCB, hC⟩ := matroidNullityOneCircuit_spec M hB
  have hB' := hB
  rw [finiteUniformMatroid_nullityOneFinsets, Finset.mem_powersetCard] at hB'
  have hl : r < C.card := by
    by_contra! h
    exact hC.not_indep ((finiteUniformMatroid_finset_indep_iff r E C).mpr ⟨hCB.trans hB'.1, h⟩)
  change C = B
  have hBc := hB'.2
  exact Finset.eq_of_subset_of_card_le hCB (by omega)

theorem finiteUniformMatroid_nullityOneProfile {α : Type*} [Fintype α]
    (r : ℕ) (E : Set α) :
    matroidNullityOneProfile (finiteUniformMatroid r E) =
      E.toFinset.card.choose (r+1) • (MvPolynomial.X false : MvPolynomial Bool ℕ)^(r+1) := by
  let M := finiteUniformMatroid r E
  have hf : (M.E.toFinset.powerset.filter (· ∈ matroidNullityOneFinsets M)) =
      matroidNullityOneFinsets M := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, mem_matroidNullityOneFinsets]
    tauto
  change matroidNullityOneProfile M = _
  rw [matroidNullityOneProfile]
  simp only [matroidNullityOneProfileTerm, ← Finset.sum_filter, hf]
  have hconst (B : Finset α) (hB : B ∈ matroidNullityOneFinsets M) :
      (MvPolynomial.X false : MvPolynomial Bool ℕ)^B.card *
          (1 + MvPolynomial.X true)^(B.card - (matroidNullityOneCircuit M B).card) =
        MvPolynomial.X false^(r+1) := by
    have hb := (Finset.mem_powersetCard.mp ((finiteUniformMatroid_nullityOneFinsets r E) ▸ hB)).2
    rw [uniform_nullityOneCircuit_eq r E hB]
    simp [hb]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, finiteUniformMatroid_nullityOneFinsets,
    Finset.card_powersetCard]

theorem finiteUniformMatroid_circuitPolynomial {α : Type*} [Fintype α]
    (r : ℕ) (E : Set α) :
    matroidCircuitPolynomial (finiteUniformMatroid r E) =
      E.toFinset.card.choose (r+1) • (Polynomial.X : Polynomial ℕ)^r := by
  let M := finiteUniformMatroid r E
  change matroidCircuitPolynomial M = _
  rw [matroidCircuitPolynomial, matroidCircuitSum_eq_nullityOneSum]
  have h (B : Finset α) (hB : B ∈ matroidNullityOneFinsets M) :
      (Polynomial.X : Polynomial ℕ)^((matroidNullityOneCircuit M B).card - 1) = Polynomial.X^r := by
    have hb := (Finset.mem_powersetCard.mp ((finiteUniformMatroid_nullityOneFinsets r E) ▸ hB)).2
    rw [uniform_nullityOneCircuit_eq r E hB, hb, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl h, Finset.sum_const, finiteUniformMatroid_nullityOneFinsets,
    Finset.card_powersetCard]

/-- The uniform matroid sphere count, including the free and rank-zero cases. -/
theorem finiteUniformMatroid_sphereCount {α : Type*} [Fintype α] [LinearOrder α]
    (r : ℕ) (E : Set α) :
    explicitGlobalSphereCount (matroidIndependenceFamily (finiteUniformMatroid r E)) =
      (∑ k ∈ Finset.range (r+1), E.toFinset.card.choose k * (k.choose 3 + (k-1).choose 3)) +
        E.toFinset.card.choose (r+1) * r.choose 3 := by
  let M := finiteUniformMatroid r E
  let F := (matroidIndependenceFamily M).toFinset
  let w (k : ℕ) := k.choose 3 + (k-1).choose 3
  have hind (S : Finset α) : S ∈ F ↔ S ⊆ E.toFinset ∧ S.card ≤ r := by
    simp only [F, Set.mem_toFinset, mem_matroidIndependenceFamily]
    exact finiteUniformMatroid_finset_indep_iff r E S
  have hm : ∀ S ∈ F, S.card ∈ Finset.range (r+1) :=
    fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le ((hind S).mp hS).2)
  have hface : faceSizeSphereCount (matroidIndependenceFamily M) =
      ∑ k ∈ Finset.range (r+1), E.toFinset.card.choose k * w k := by
    change (∑ S ∈ F, w S.card) = _
    rw [← Finset.sum_fiberwise_of_maps_to' hm w]
    apply Finset.sum_congr rfl
    intro k hk
    have he : F.filter (fun S => S.card = k) = E.toFinset.powersetCard k := by
      ext S
      simp only [Finset.mem_filter, hind, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩, h.2⟩⟩
    rw [he, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
    rfl
  rw [matroidSphereCount_eq_nullityOneSum, hface]
  congr 1
  have h (B : Finset α) (hB : B ∈ matroidNullityOneFinsets M) :
      ((matroidNullityOneCircuit M B).card - 1).choose 3 = r.choose 3 := by
    have hb := (Finset.mem_powersetCard.mp ((finiteUniformMatroid_nullityOneFinsets r E) ▸ hB)).2
    rw [uniform_nullityOneCircuit_eq r E hB, hb, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, finiteUniformMatroid_nullityOneFinsets,
    Finset.card_powersetCard]
  rfl

theorem finiteUniformMatroid_rank_three_sphereCount {α : Type*} [Fintype α] [LinearOrder α] (E : Set α) :
    explicitGlobalSphereCount (matroidIndependenceFamily (finiteUniformMatroid 3 E)) =
      (E.toFinset.card+1).choose 4 := by
  rw [finiteUniformMatroid_sphereCount, show (E.toFinset.card+1).choose 4 =
    E.toFinset.card.choose 3 + E.toFinset.card.choose 4 from Nat.choose_succ_succ E.toFinset.card 3]
  norm_num [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt]

end
end DaisyRips
