/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GroundFixedRankBounds
import DaisyRips.Matroid.FixedGirthClosedForm

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The number of independent k-sets, enumerated on the actual finite ground. -/
def finiteMatroidIndependentLayerCount {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ) : ℕ :=
  letI : Fintype M.E := M.ground_finite.fintype
  matroidIndependentLayerCount (M.restrictSubtype M.E) k

theorem finiteMatroidIndependentLayerCount_eq_ambient {α : Type*} [Fintype α]
    (M : Matroid α) (k : ℕ) :
    finiteMatroidIndependentLayerCount M k = matroidIndependentLayerCount M k := by
  let : Fintype M.E := M.ground_finite.fintype
  exact (matroidGroundRestrictionIso M).symm.independentLayerCount_eq k

theorem MatroidGroundIso.finiteMatroidIndependentLayerCount_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (e : MatroidGroundIso M N) (k : ℕ) :
    finiteMatroidIndependentLayerCount M k = finiteMatroidIndependentLayerCount N k := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact ((matroidGroundRestrictionIso M).symm.trans
    (e.trans (matroidGroundRestrictionIso N))).independentLayerCount_eq k

private theorem groundRestriction_ground_card {α : Type*} (M : Matroid α)
    [Fintype M.E] :
    (M.restrictSubtype M.E).E.toFinset.card = Nat.card M.E := by
  rw [← Set.ncard_eq_toFinset_card', Matroid.restrictSubtype_ground, Set.ncard_univ]

/-- Every independent-set layer is at least the binomial layer of the candidate. -/
theorem finiteMatroidGirthBinomialLayer_le {α : Type*} (M : Matroid α) [M.Finite]
    (c p d k : ℕ) (hn : Nat.card M.E = c + p + d) (hr : M.eRank.toNat = p + d)
    (hG : finiteMatroidGirth M = ((p + 1 : ℕ) : ℕ∞)) :
    matroidGirthBinomialLayer c p d k ≤ finiteMatroidIndependentLayerCount M k := by
  let : Fintype M.E := M.ground_finite.fintype
  refine matroidGirthBinomialLayer_le (M.restrictSubtype M.E) c p d k ?_ ?_ hG
  · rwa [groundRestriction_ground_card]
  · rwa [matroidGroundRestriction_eRank]

/-- Equality in every layer through the rank characterizes the candidate on the ground. -/
theorem finiteMatroidGirthBinomialLayer_forall_eq_iff {α : Type*} (M : Matroid α) [M.Finite]
    (c p d : ℕ) (hn : Nat.card M.E = c + p + d) (hr : M.eRank.toNat = p + d)
    (hG : finiteMatroidGirth M = ((p + 1 : ℕ) : ℕ∞)) :
    (∀ k ≤ p + d, finiteMatroidIndependentLayerCount M k = matroidGirthBinomialLayer c p d k) ↔
      Nonempty (MatroidGroundIso M (matroidFixedGirthCandidate c p d)) := by
  let : Fintype M.E := M.ground_finite.fintype
  let i := matroidGroundRestrictionIso M
  refine (matroidGirthBinomialLayer_forall_eq_iff (M.restrictSubtype M.E) c p d
    (by rwa [groundRestriction_ground_card]) (by rwa [matroidGroundRestriction_eRank]) hG).trans ?_
  exact ⟨fun h => ⟨i.trans h.some⟩, fun h => ⟨i.symm.trans h.some⟩⟩

private abbrev groundGirthOrder {α : Type*} (M : Matroid α) [Fintype M.E] : LinearOrder M.E :=
  LinearOrder.lift' (Fintype.equivFin M.E) (Fintype.equivFin M.E).injective

/-- The independent-set layer lower bound and the contribution of a single
shortest circuit, on an arbitrary ambient type with finite ground. -/
theorem finiteMatroidSphereCount_ge_girthBinomialLayerSum {α : Type}
    (M : Matroid α) [M.Finite] (c p d : ℕ) (hn : Nat.card M.E = c + p + d)
    (hr : M.eRank.toNat = p + d) (hG : finiteMatroidGirth M = ((p + 1 : ℕ) : ℕ∞)) :
    (∑ k ∈ Finset.range (p + d + 1),
      matroidGirthBinomialLayer c p d k * (k.choose 3 + (k - 1).choose 3)) +
      2^d * p.choose 3 ≤ finiteMatroidSphereCount M := by
  let : Fintype M.E := M.ground_finite.fintype
  let : LinearOrder M.E := groundGirthOrder M
  rw [(matroidGroundRestrictionIso M).finiteMatroidSphereCount_eq, finiteMatroidSphereCount_eq_explicit]
  exact matroidSphereCount_ge_girthBinomialLayerSum (M.restrictSubtype M.E) c p d
    (by rwa [groundRestriction_ground_card]) (by rwa [matroidGroundRestriction_eRank]) hG

/-- The binomial face sum plus the contribution of all the candidate's circuits. -/
def matroidFixedGirthMinimumCount (c p d : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (p + d + 1),
    matroidGirthBinomialLayer c p d k * (k.choose 3 + (k - 1).choose 3)) +
    (c + p).choose (p + 1) * p.choose 3 * 2^d

theorem finiteMatroidSphereCount_fixedGirthCandidate_eq_binomial (c p d : ℕ) :
    finiteMatroidSphereCount (matroidFixedGirthCandidate c p d) =
      matroidFixedGirthMinimumCount c p d := by
  let : LinearOrder (Fin (c + p) ⊕ Fin d) := finiteSumEnumerationOrder _ _
  rw [finiteMatroidSphereCount_eq_explicit]
  exact matroidFixedGirthCandidate_sphereCount_eq_binomialLayerSum c p d

/-- The exact binomial minimum and all equality cases for finite-ground matroids. -/
theorem finiteMatroidSphereCount_fixedGirth_minimum_binomial {α : Type}
    (M : Matroid α) [M.Finite] (g : ℕ) (hg : 0 < g) (hG : finiteMatroidGirth M = (g : ℕ∞)) :
    let c := M✶.eRank.toNat
    let p := g - 1
    let d := M.eRank.toNat - p
    matroidFixedGirthMinimumCount c p d ≤ finiteMatroidSphereCount M ∧
      (finiteMatroidSphereCount M = matroidFixedGirthMinimumCount c p d ↔
        M.eRank.toNat < 3 ∨ Nonempty (MatroidGroundIso M (matroidFixedGirthCandidate c p d))) := by
  simpa only [finiteMatroidSphereCount_fixedGirthCandidate_eq_binomial] using
    finiteMatroidSphereCount_fixedGirth_minimum M g hg hG

theorem finiteMatroidScaleTwoRipsIntegralH3_finrank_fixedGirth_minimum_binomial {α : Type}
    [DecidableEq α] (M : Matroid α) [M.Finite]
    (g : ℕ) (hg : 0 < g) (hG : finiteMatroidGirth M = (g : ℕ∞)) :
    let c := M✶.eRank.toNat
    let p := g - 1
    let d := M.eRank.toNat - p
    let b := Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M))))
    matroidFixedGirthMinimumCount c p d ≤ b ∧
      (b = matroidFixedGirthMinimumCount c p d ↔
        M.eRank.toNat < 3 ∨ Nonempty (MatroidGroundIso M (matroidFixedGirthCandidate c p d))) := by
  dsimp only
  rw [finiteMatroidScaleTwoRipsIntegralH3_finrank]
  exact finiteMatroidSphereCount_fixedGirth_minimum_binomial M g hg hG

theorem matroidFixedGirthCandidateOnFin_girth (c p d : ℕ) (hc : 0 < c) :
    finiteMatroidGirth (matroidFixedGirthCandidateOnFin c p d) = ((p + 1 : ℕ) : ℕ∞) := by
  rw [matroidFixedGirthCandidateOnFin, ← (matroidGroundIso_mapEquiv _ _).finiteMatroidGirth_eq,
    finiteMatroidGirth_eq_matroidGirth]
  exact matroidFixedGirthCandidate_girth c p d hc

/-- The minimum is attained on the prescribed labeled ground at every
positive corank, for all ranks and every feasible finite girth. -/
theorem matroidFixedGirthMinimumCount_isLeast (c p d : ℕ) (hc : 0 < c) :
    IsLeast (matroidFixedRankSphereValues (c + p + d) (p + d)
      (fun M => finiteMatroidGirth M = ((p + 1 : ℕ) : ℕ∞)))
      (matroidFixedGirthMinimumCount c p d : ℚ) := by
  constructor
  · refine ⟨matroidFixedGirthCandidateOnFin c p d, matroidFixedGirthCandidateOnFin_ground c p d,
      matroidFixedGirthCandidateOnFin_rank c p d, matroidFixedGirthCandidateOnFin_girth c p d hc, ?_⟩
    rw [matroidFixedGirthCandidateOnFin, ← (matroidGroundIso_mapEquiv _ _).finiteMatroidSphereCount_eq,
      finiteMatroidSphereCount_fixedGirthCandidate_eq_binomial]
  · rintro q ⟨M, hE, hr, hG, rfl⟩
    have h := matroidRank_add_dual_rank M
    simp only [hE, Set.toFinset_univ, Finset.card_univ, Fintype.card_fin, hr] at h
    have hc' : M✶.eRank.toNat = c := by omega
    have hb := (finiteMatroidSphereCount_fixedGirth_minimum_binomial M (p + 1) (by omega) hG).1
    rw [hc', hr, Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hb
    exact_mod_cast hb

theorem matroidFixedGirthMinimumCount_isLeast_of_parameters {n r g : ℕ}
    (hn : r < n) (hg : 0 < g) (hgr : g ≤ r + 1) :
    IsLeast (matroidFixedRankSphereValues n r (fun M => finiteMatroidGirth M = (g : ℕ∞)))
      (matroidFixedGirthMinimumCount (n - r) (g - 1) (r - (g - 1)) : ℚ) := by
  let c := n - r
  let p := g - 1
  let d := r - p
  have hn' : c + p + d = n := by omega
  have hr' : p + d = r := by omega
  have hg' : p + 1 = g := by omega
  have h := matroidFixedGirthMinimumCount_isLeast c p d (by omega)
  rwa [hn', hr', hg'] at h

/-- A finite girth is always attained by an actual ambient circuit. -/
theorem finiteMatroidExists_isCircuit_ncard_eq_girth {α : Type*} (M : Matroid α) [M.Finite]
    (g : ℕ) (hG : finiteMatroidGirth M = (g : ℕ∞)) :
    ∃ C : Set α, M.IsCircuit C ∧ C.ncard = g := by
  let : Fintype M.E := M.ground_finite.fintype
  let R := M.restrictSubtype M.E
  obtain ⟨C, hC, hcard⟩ := matroidExists_circuit_card_of_girth R g hG
  refine ⟨Subtype.val '' (C : Set M.E),
    (matroidGroundRestriction_isCircuit_iff M _).mp ((mem_matroidCircuitFinsets _ _).mp hC), ?_⟩
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hcard]

/-- Every finite girth is positive, at most rank plus one, and has positive corank. -/
theorem finiteMatroidFiniteGirth_parameters {α : Type*} (M : Matroid α) [M.Finite]
    (g : ℕ) (hG : finiteMatroidGirth M = (g : ℕ∞)) :
    0 < M✶.eRank.toNat ∧ 0 < g ∧ g ≤ M.eRank.toNat + 1 := by
  let : Fintype M.E := M.ground_finite.fintype
  let R := M.restrictSubtype M.E
  obtain ⟨C, hC, hcard⟩ := matroidExists_circuit_card_of_girth R g hG
  have hc := (matroidCircuitFinsets_nonempty_iff_dual_rank_pos R).mp ⟨C, hC⟩
  rw [matroidGroundRestriction_dual_eRank] at hc
  have hp := matroidGirth_pos R
  change 0 < finiteMatroidGirth M at hp
  rw [hG] at hp
  have hCircuit := (mem_matroidCircuitFinsets R C).mp hC
  have hr : R.eRk (C : Set M.E) + 1 ≤ R.eRank + 1 :=
    add_le_add_left (R.eRk_le_eRank (C : Set M.E)) 1
  rw [hCircuit.eRk_add_one_eq, Set.encard_coe_eq_coe_finsetCard, hcard,
    ← matroidRank_natCast R, matroidGroundRestriction_eRank] at hr
  exact ⟨hc, by exact_mod_cast hp, by exact_mod_cast hr⟩

/-- The labeled parameter class is nonempty exactly in the feasible range. -/
theorem matroidFixedGirth_parameters_iff (n r g : ℕ) :
    (∃ M : Matroid (Fin n), M.E = Set.univ ∧ M.eRank.toNat = r ∧
      finiteMatroidGirth M = (g : ℕ∞)) ↔ r < n ∧ 0 < g ∧ g ≤ r + 1 := by
  constructor
  · rintro ⟨M, hE, hr, hG⟩
    obtain ⟨hc, hg, hgr⟩ := finiteMatroidFiniteGirth_parameters M g hG
    have hs := matroidRank_add_dual_rank M
    simp only [hE, Set.toFinset_univ, Finset.card_univ, Fintype.card_fin, hr] at hs
    exact ⟨by omega, hg, by omega⟩
  · rintro ⟨hn, hg, hgr⟩
    obtain ⟨M, hE, hr, hG, _⟩ := (matroidFixedGirthMinimumCount_isLeast_of_parameters hn hg hgr).1
    exact ⟨M, hE, hr, hG⟩

private theorem image_ground_preimage_eq {α : Type*} {M : Matroid α}
    {S : Set α} (hS : S ⊆ M.E) :
    Subtype.val '' (Subtype.val ⁻¹' S : Set M.E) = S :=
  Set.image_preimage_eq_of_subset (fun a ha => ⟨⟨a, hS ha⟩, rfl⟩)

/-- When n equals rank plus one there is exactly one circuit, of size g. -/
theorem finiteMatroid_unique_circuit_of_ground_card_eq_rank_succ {α : Type*}
    (M : Matroid α) [M.Finite] (hn : Nat.card M.E = M.eRank.toNat + 1)
    (g : ℕ) (hG : finiteMatroidGirth M = (g : ℕ∞)) :
    ∃ C : Set α, M.IsCircuit C ∧ C.ncard = g ∧ ∀ D, M.IsCircuit D → D = C := by
  let : Fintype M.E := M.ground_finite.fintype
  let R := M.restrictSubtype M.E
  have hr := finiteMatroidRank_add_dual_rank M
  have hc : R✶.eRank.toNat = 1 := by
    change (M.restrictSubtype M.E)✶.eRank.toNat = 1
    rw [matroidGroundRestriction_dual_eRank]
    omega
  obtain ⟨B, hB⟩ := matroidCircuitFinsets_singleton_of_dual_rank_one R hc
  obtain ⟨C, hC, hcard⟩ := finiteMatroidExists_isCircuit_ncard_eq_girth M g hG
  have lift_eq (S : Set α) (hS : M.IsCircuit S) : (Subtype.val ⁻¹' S : Set M.E).toFinset = B := by
    have h := (matroidGroundRestriction_isCircuit_iff M (Subtype.val ⁻¹' S)).mpr
      (by rwa [image_ground_preimage_eq hS.subset_ground])
    apply Finset.mem_singleton.mp
    rw [← hB, mem_matroidCircuitFinsets, Set.coe_toFinset]
    exact h
  refine ⟨C, hC, hcard, fun D hD => ?_⟩
  have hEq := (lift_eq D hD).trans (lift_eq C hC).symm
  have hPre := congrArg (fun T : Finset M.E => Subtype.val '' (T : Set M.E)) hEq
  simpa only [Set.coe_toFinset, image_ground_preimage_eq hD.subset_ground,
    image_ground_preimage_eq hC.subset_ground] using hPre

/-- At corank one, the finite girth determines the ground isomorphism type. -/
theorem finiteMatroidFixedGirthCandidate_groundIso_of_ground_card_eq_rank_succ {α : Type*}
    (M : Matroid α) [M.Finite] (hn : Nat.card M.E = M.eRank.toNat + 1)
    (p : ℕ) (hG : finiteMatroidGirth M = ((p + 1 : ℕ) : ℕ∞)) :
    Nonempty (MatroidGroundIso M (matroidFixedGirthCandidate 1 p (M.eRank.toNat - p))) := by
  let : Fintype M.E := M.ground_finite.fintype
  have hr := finiteMatroidRank_add_dual_rank M
  have hc : (M.restrictSubtype M.E)✶.eRank.toNat = 1 := by
    rw [matroidGroundRestriction_dual_eRank]
    omega
  obtain ⟨i⟩ := matroidFixedGirthCandidate_groundIso_of_dual_rank_one
    (M.restrictSubtype M.E) hc p hG
  rw [matroidGroundRestriction_eRank] at i
  exact ⟨(matroidGroundRestrictionIso M).trans i⟩

/-- At girth equal to rank plus one, independence is exactly uniform
independence on the actual finite ground. -/
theorem finiteMatroid_indep_iff_of_girth_eq_rank_succ {α : Type*}
    (M : Matroid α) [M.Finite] (hG : finiteMatroidGirth M = ((M.eRank.toNat + 1 : ℕ) : ℕ∞))
    (S : Set α) : M.Indep S ↔ S ⊆ M.E ∧ S.ncard ≤ M.eRank.toNat := by
  let : Fintype M.E := M.ground_finite.fintype
  let R := M.restrictSubtype M.E
  have hGR : matroidGirth R = ((R.eRank.toNat + 1 : ℕ) : ℕ∞) := by
    change finiteMatroidGirth M = (((M.restrictSubtype M.E).eRank.toNat + 1 : ℕ) : ℕ∞)
    rwa [matroidGroundRestriction_eRank]
  have hR : R = finiteUniformMatroid M.eRank.toNat Set.univ := by
    have h := matroid_eq_finiteUniformMatroid_of_girth_eq_rank_succ R hGR
    dsimp only [R] at h
    rwa [matroidGroundRestriction_eRank, Matroid.restrictSubtype_ground] at h
  by_cases hS : S ⊆ M.E
  · let T : Set M.E := Subtype.val ⁻¹' S
    have hI : R.Indep T ↔ M.Indep S := by
      rw [Matroid.restrictSubtype_indep_iff, image_ground_preimage_eq hS]
    have hcard : S.ncard = T.ncard := by
      rw [← Set.ncard_image_of_injective T Subtype.val_injective, image_ground_preimage_eq hS]
    rw [← hI, hR, finiteUniformMatroid_indep_iff, and_iff_right hS, hcard]
    simp
  · exact ⟨fun h => (hS h.subset_ground).elim, fun h => (hS h.1).elim⟩

end

end DaisyRips
