/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankTwo.ProfileRealization
import DaisyRips.Matroid.CorankTwo.CanonicalMonotonicity
import DaisyRips.Matroid.GroundFixedRankBounds

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Sphere counts of matroids with the prescribed size, corank, and girth,
with an optional restriction such as fixing the largest dual class. -/
def matroidCorankTwoSphereValues (n g : ℕ) (P : Matroid (Fin n) → Prop) : Set ℚ :=
  {v | ∃ M : Matroid (Fin n), M.E = univ ∧ M✶.eRank = 2 ∧
    matroidGirth M = (g : ℕ∞) ∧ P M ∧ (finiteMatroidSphereCount M : ℚ) = v}

private theorem mapEquiv_dual_loop_card {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e)✶.loops.toFinset.card = M✶.loops.toFinset.card := by
  rw [matroidMapEquiv_dual, Matroid.mapEquiv_eq_map, Matroid.map_loops,
    ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
  exact Set.ncard_image_of_injective _ e.injective

private theorem fixedCap_lower (n g : ℕ) (hg : 4 ≤ g) {M : Matroid (Fin n)}
    (hE : M.E = univ) (hr : M✶.eRank = 2) (hG : matroidGirth M = (g : ℕ∞)) :
    let A := matroidMaxParallelClassSize M✶
    A ∈ Set.Icc 1 (n - g) ∧
      matroidFixedLoopCanonicalValue n (n - g - A) A g ≤
        (finiteMatroidSphereCount M : ℚ) := by
  dsimp only
  let A := matroidMaxParallelClassSize M✶
  have hn := matroidCorankTwo_ground_eq_loops_add_cap_add_girth M hr g hG
  have hcard : M.E.toFinset.card = n := by simp [hE]
  rw [hcard] at hn
  have hpos : 0 < A := matroidMaxParallelClassSize_rank_two_pos M✶ hr
  have hloop : M✶.loops.toFinset.card = n - g - A := by omega
  have h := (matroidSphereCount_corank_two_fixed_loop_minimum M hr g hg hG).1
  rw [hcard, hloop, ← finiteMatroidSphereCount_eq_explicit] at h
  exact ⟨⟨by omega, by omega⟩, h⟩

/-- Each admissible cap has an attained minimum on the same labeled
n-element ground. The cap fixes the dual loop count to `n - g - A`. -/
theorem matroidCorankTwo_fixedCap_isLeast (n g A : ℕ) (hg : 4 ≤ g)
    (hA : A ∈ Set.Icc 1 (n - g)) :
    IsLeast (matroidCorankTwoSphereValues n g (fun M => matroidMaxParallelClassSize M✶ = A))
      (matroidFixedLoopCanonicalValue n (n - g - A) A g) := by
  let ell := n - g - A
  have ha : 0 < A := hA.1
  have hsum : ell + g + A = n := by have := hA.2; dsimp [ell]; omega
  let p := cappedCanonicalPartition (g + A) A ha
  let M := matroidCorankTwoPartitionPrimal ell p
  have h := matroidCorankTwoCanonicalPrimal_attains ell g A hg ha
  change M.E.toFinset.card = ell + g + A ∧ M✶.eRank = 2 ∧
    matroidMaxParallelClassSize M✶ = A ∧ matroidGirth M = (g : ℕ∞) ∧
    (finiteMatroidSphereCount M : ℚ) = _ at h
  obtain ⟨hcard, hr, hcap, hG, hv⟩ := h
  have hE : M.E = univ := by simp [M, matroidCorankTwoPartitionPrimal]
  have hn : Fintype.card (CorankTwoPartitionGround ell p) = n := by
    simpa [hE, hsum] using hcard
  let e := Fintype.equivFinOfCardEq hn
  let N := M.mapEquiv e
  have i : MatroidGroundIso M N := matroidGroundIso_mapEquiv M e
  have hNE : N.E = univ := by simp [N, hE, Matroid.mapEquiv_ground_eq]
  have hNr : N✶.eRank = 2 := by
    change (M.mapEquiv e)✶.eRank = 2
    rw [matroidMapEquiv_dual, Matroid.mapEquiv_eq_map, Matroid.eRank_map, hr]
  have hNG : matroidGirth N = (g : ℕ∞) := by
    rw [← finiteMatroidGirth_eq_matroidGirth, ← i.finiteMatroidGirth_eq,
      finiteMatroidGirth_eq_matroidGirth, hG]
  have hNcap : matroidMaxParallelClassSize N✶ = A := by
    have hm := matroidCorankTwo_ground_eq_loops_add_cap_add_girth M hr g hG
    have hn' := matroidCorankTwo_ground_eq_loops_add_cap_add_girth N hNr g hNG
    rw [hcard, hsum, hcap] at hm
    rw [show N.E.toFinset.card = n by simp [hNE], show N✶.loops.toFinset.card =
      M✶.loops.toFinset.card from mapEquiv_dual_loop_card M e] at hn'
    omega
  have hNv : (finiteMatroidSphereCount N : ℚ) = matroidFixedLoopCanonicalValue n ell A g := by
    rw [← i.finiteMatroidSphereCount_eq, hv, hsum]
  refine ⟨⟨N, hNE, hNr, hNG, hNcap, hNv⟩, ?_⟩
  rintro v ⟨Q, hQE, hQr, hQG, hQA, rfl⟩
  have hQ := (fixedCap_lower n g hg hQE hQr hQG).2
  rwa [hQA] at hQ

/-- The one-parameter reduction. A value minimizes the sphere
count among all matroids of the given corank and girth exactly when it
minimizes the list of canonical values indexed by admissible caps. -/
theorem matroidCorankTwo_oneParameterReduction (n g : ℕ) (hg : 4 ≤ g) (v : ℚ) :
    IsLeast (matroidCorankTwoSphereValues n g (fun _ => True)) v ↔
      IsLeast ((fun A => matroidFixedLoopCanonicalValue n (n - g - A) A g) ''
        Set.Icc 1 (n - g)) v := by
  let B (A : ℕ) := matroidFixedLoopCanonicalValue n (n - g - A) A g
  have hattain (A : ℕ) (hA : A ∈ Set.Icc 1 (n - g)) :
      B A ∈ matroidCorankTwoSphereValues n g (fun _ => True) := by
    obtain ⟨M, hE, hr, hG, _, hv⟩ := (matroidCorankTwo_fixedCap_isLeast n g A hg hA).1
    exact ⟨M, hE, hr, hG, trivial, hv⟩
  constructor
  · intro h
    obtain ⟨M, hE, hr, hG, _, hv⟩ := h.1
    let A := matroidMaxParallelClassSize M✶
    have hl := fixedCap_lower n g hg hE hr hG
    have hle : B A ≤ v := by rw [← hv]; exact hl.2
    have he : B A = v := le_antisymm hle (h.2 (hattain A hl.1))
    exact ⟨⟨A, hl.1, he⟩, by rintro _ ⟨A', hA', rfl⟩; exact h.2 (hattain A' hA')⟩
  · intro h
    obtain ⟨A, hA, rfl⟩ := h.1
    refine ⟨hattain A hA, ?_⟩
    rintro _ ⟨M, hE, hr, hG, _, rfl⟩
    have hl := fixedCap_lower n g hg hE hr hG
    exact (h.2 ⟨_, hl.1, rfl⟩).trans hl.2

/-- The unique cap attaining the global fixed-girth sphere minimum is one. -/
theorem matroidCorankTwo_canonical_isLeast_iff (n g A : ℕ) (hg : 4 ≤ g)
    (hA : A ∈ Set.Icc 1 (n - g)) :
    IsLeast (matroidCorankTwoSphereValues n g (fun _ => True))
      (matroidFixedLoopCanonicalValue n (n - g - A) A g) ↔ A = 1 := by
  rw [matroidCorankTwo_oneParameterReduction n g hg]
  have h1 : 1 ∈ Set.Icc 1 (n - g) := ⟨le_rfl, hA.1.trans hA.2⟩
  have hmono := matroidFixedLoopCanonicalValue_strictMonoOn n g hg
  constructor
  · intro h
    by_contra hn
    have hlt : 1 < A := lt_of_le_of_ne hA.1 (Ne.symm hn)
    exact (not_le_of_gt (hmono h1 hA hlt)) (h.2 ⟨1, h1, rfl⟩)
  · rintro rfl
    exact ⟨⟨1, h1, rfl⟩, by
      rintro _ ⟨c, hc, rfl⟩
      exact hmono.monotoneOn h1 hc hc.1⟩

end
end DaisyRips
