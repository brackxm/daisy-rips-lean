/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankEleven.Incidence

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- The rank-eleven closure-fiber recurrence, including the actual loop term. -/
theorem matroidFlatWeight_rank_eleven {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α))
    (hr : matroidFinsetRank N F = 11) :
    matroidFlatWeight N F = matroidLoopFiberPolynomial N +
      (∑ P ∈ matroidFlatsBelow N 1 F, matroidClosureFiberPolynomial N P) +
      (∑ L ∈ matroidFlatsBelow N 2 F, matroidClosureFiberPolynomial N L) +
      (∑ G ∈ matroidFlatsBelow N 3 F, matroidClosureFiberPolynomial N G) +
      (∑ H ∈ matroidFlatsBelow N 4 F, matroidClosureFiberPolynomial N H) +
      (∑ H ∈ matroidFlatsBelow N 5 F, matroidClosureFiberPolynomial N H) +
      (∑ H ∈ matroidFlatsBelow N 6 F, matroidClosureFiberPolynomial N H) +
      (∑ H ∈ matroidFlatsBelow N 7 F, matroidClosureFiberPolynomial N H) +
      (∑ H ∈ matroidFlatsBelow N 8 F, matroidClosureFiberPolynomial N H) +
      (∑ H ∈ matroidFlatsBelow N 9 F, matroidClosureFiberPolynomial N H) +
      (∑ H ∈ matroidFlatsBelow N 10 F, matroidClosureFiberPolynomial N H) +
      matroidClosureFiberPolynomial N F := by
  have h := matroidFlatWeight_eq_rankStrata N F hF
  rw [hr] at h
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    matroidRankFlatFinsets_below_zero N F hF, matroidRankFlatFinsets_below_self N F hF 11 hr,
    Finset.sum_singleton, matroidLoopFiberPolynomial, matroidFlatsBelow] using h

/-- The actual rank-eleven closure-fiber incidence value. -/
def matroidRankElevenValue {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ → ℚ) (H : Finset α) : ℚ :=
  v (matroidNonloopMass N H) - (∑ P ∈ matroidFlatsBelow N 1 H, matroidRankOneValue N v P) -
    (∑ L ∈ matroidFlatsBelow N 2 H, matroidRankTwoValue N v L) -
    (∑ F ∈ matroidFlatsBelow N 3 H, matroidRankThreeValue N v F) -
    (∑ G ∈ matroidFlatsBelow N 4 H, matroidRankFourValue N v G) -
    (∑ G ∈ matroidFlatsBelow N 5 H, matroidRankFiveValue N v G) -
    (∑ G ∈ matroidFlatsBelow N 6 H, matroidRankSixValue N v G) -
    (∑ G ∈ matroidFlatsBelow N 7 H, matroidRankSevenValue N v G) -
    (∑ G ∈ matroidFlatsBelow N 8 H, matroidRankEightValue N v G) -
    (∑ G ∈ matroidFlatsBelow N 9 H, matroidRankNineValue N v G) -
    ∑ G ∈ matroidFlatsBelow N 10 H, matroidRankTenValue N v G

def matroidThroughRankElevenValue {α : Type*} [Fintype α] (N : Matroid α) (v : ℕ → ℚ) : ℚ :=
  matroidThroughRankTenValue N v +
    ∑ H ∈ matroidRankFlatFinsets N 11, matroidRankElevenValue N v H

theorem matroidRankElevenValue_eq_fiber {α : Type*} [Fintype α] (N : Matroid α)
    (φ : Polynomial ℚ →+ ℚ) (v : ℕ → ℚ)
    (hv : ∀ F : Finset α, N.IsFlat (F : Set α) →
      φ (matroidFlatWeight N F) = φ (matroidLoopFiberPolynomial N) +
        v (matroidNonloopMass N F))
    (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 11) :
    matroidRankElevenValue N v F = φ (matroidClosureFiberPolynomial N F) := by
  obtain ⟨hf, hr⟩ := (mem_matroidRankFlatFinsets N 11 F).mp hF
  have h := congrArg φ (matroidFlatWeight_rank_eleven N F hf hr)
  simp only [map_add, map_sum, hv F hf] at h
  unfold matroidRankElevenValue matroidFlatsBelow at *
  rw [sum_congr rfl (fun P hP => matroidRankOneValue_eq_fiber N φ v hv P
    (Finset.mem_filter.mp hP).1),
    sum_congr rfl (fun L hL => matroidRankTwoValue_eq_fiber N φ v hv L
      (Finset.mem_filter.mp hL).1),
    sum_congr rfl (fun G hG => matroidRankThreeValue_eq_fiber N φ v hv G
      (Finset.mem_filter.mp hG).1),
    sum_congr rfl (fun G hG => matroidRankFourValue_eq_fiber N φ v hv G
      (Finset.mem_filter.mp hG).1),
    sum_congr rfl (fun G hG => matroidRankFiveValue_eq_fiber N φ v hv G
      (Finset.mem_filter.mp hG).1),
    sum_congr rfl (fun G hG => matroidRankSixValue_eq_fiber N φ v hv G
      (Finset.mem_filter.mp hG).1),
    sum_congr rfl (fun G hG => matroidRankSevenValue_eq_fiber N φ v hv G
      (Finset.mem_filter.mp hG).1),
    sum_congr rfl (fun G hG => matroidRankEightValue_eq_fiber N φ v hv G
      (Finset.mem_filter.mp hG).1),
    sum_congr rfl (fun G hG => matroidRankNineValue_eq_fiber N φ v hv G
      (Finset.mem_filter.mp hG).1),
    sum_congr rfl (fun G hG => matroidRankTenValue_eq_fiber N φ v hv G
      (Finset.mem_filter.mp hG).1)]
  linarith

def matroidRankElevenSigma {α : Type*} [Fintype α] (N : Matroid α) (F : Finset α) : ℚ :=
  matroidRankElevenValue N matroidNonemptyChoice F

theorem matroidRankElevenSigma_scaled_eq_fiberCount {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 11) :
    (2:ℚ)^N.loops.toFinset.card * matroidRankElevenSigma N F =
      ((matroidClosureFiberFinsets N F).card : ℚ) := by
  let c : ℚ := (2:ℚ)^N.loops.toFinset.card
  have hc : 0 < c := by dsimp [c]; positivity
  let φ : Polynomial ℚ →+ ℚ :=
    { toFun := fun p => p.eval 1 / c
      map_zero' := by simp
      map_add' := by intro a b; simp [add_div] }
  have hv (G : Finset α) (hG : N.IsFlat (G : Set α)) :
      φ (matroidFlatWeight N G) = φ (matroidLoopFiberPolynomial N) +
        matroidNonemptyChoice (matroidNonloopMass N G) := by
    change (matroidFlatWeight N G).eval 1 / c =
      (matroidLoopFiberPolynomial N).eval 1 / c + _
    rw [matroidFlatWeight_eval_one, matroidLoopFiberPolynomial_eval_one,
      matroidFlat_card_eq_loopMass N G hG, pow_add]
    unfold matroidNonemptyChoice
    change c * (2:ℚ)^matroidNonloopMass N G / c = c/c + _
    rw [mul_div_cancel_left₀ _ hc.ne', div_self hc.ne']
    ring
  have h := matroidRankElevenValue_eq_fiber N φ matroidNonemptyChoice hv F hF
  change matroidRankElevenSigma N F = (matroidClosureFiberPolynomial N F).eval 1 / c at h
  rw [h, matroidClosureFiberPolynomial_eval_one]
  exact mul_div_cancel₀ _ hc.ne'

theorem matroidRankElevenSigma_nonneg {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 11) :
    0 ≤ matroidRankElevenSigma N F := by
  have h := matroidRankElevenSigma_scaled_eq_fiberCount N F hF
  exact nonneg_of_mul_nonneg_right (h.ge.trans' (by positivity)) (by positivity)

theorem matroidHyperplaneFinsets_rank_twelve {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 12) :
    matroidHyperplaneFinsets N = matroidRankFlatFinsets N 11 := by
  exact matroidHyperplaneFinsets_eq_rankFlats N 11 (by simp [hr])

theorem matroidIndependencePolynomial_dual_rank_twelve {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 12) :
    faceEnumerator (matroidIndependenceFamily M) =
      (1 + Polynomial.X : Polynomial ℚ) ^ M.E.toFinset.card -
        matroidDualComplementRankLayer M 0 - matroidDualComplementRankLayer M 1 -
        matroidDualComplementRankLayer M 2 - matroidDualComplementRankLayer M 3 -
        matroidDualComplementRankLayer M 4 - matroidDualComplementRankLayer M 5 -
        matroidDualComplementRankLayer M 6 - matroidDualComplementRankLayer M 7 -
        matroidDualComplementRankLayer M 8 -
        matroidDualComplementRankLayer M 9 -
        matroidDualComplementRankLayer M 10 - matroidDualComplementRankLayer M 11 := by
  have hs := matroidDualComplementRankLayer_sum M
  simp only [hr, ENat.toNat_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  have hi := matroidIndependencePolynomial_eq_dual_top_layer M
  simp only [hr, ENat.toNat_ofNat] at hi
  rw [hi]
  linear_combination hs

theorem matroidIndependencePhi_dual_rank_twelve {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 12) :
    faceSpherePolynomialValue (faceEnumerator (matroidIndependenceFamily M)) =
      let n := M.E.toFinset.card
      let l := M✶.loops.toFinset.card
      let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
      matroidBooleanBeta n - matroidFlatContribution n l -
        matroidThroughRankElevenValue M✶ v := by
  dsimp only
  let N := M✶
  let n := M.E.toFinset.card
  let l := N.loops.toFinset.card
  let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
  let φ := faceSphereLinearValue.toAddMonoidHom
  have hg : N.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hv (F : Finset α) (hF : N.IsFlat (F : Set α)) :
      φ (matroidFlatWeight N F) = φ (matroidLoopFiberPolynomial N) +
        v (matroidNonloopMass N F) := by
    change faceSphereLinearValue (matroidFlatWeight N F) =
      faceSphereLinearValue (matroidLoopFiberPolynomial N) + _
    rw [faceSphereLinearValue_flatWeight N F hF, faceSphereLinearValue_loopFiber,
      hg, matroidFlat_card_eq_loopMass N F hF]
    dsimp [v, l, n]
    ring
  rw [faceSpherePolynomialValue_eq_one_add_linear,
    matroidIndependencePolynomial_dual_rank_twelve M hr]
  simp only [matroidDualComplementRankLayer_eq_stratum]
  rw [matroidRankStratumPolynomial_zero]
  simp only [matroidRankStratumPolynomial_eq_sum_closureFibers, map_sub, map_sum,
    faceSphereLinearValue_boolean, faceSphereLinearValue_loopFiber]
  unfold matroidThroughRankElevenValue matroidThroughRankTenValue matroidThroughRankNineValue
    matroidThroughRankEightValue matroidThroughRankSevenValue matroidThroughRankSixValue matroidThroughRankFiveValue matroidThroughRankFourValue matroidThroughRankThreeValue matroidThroughRankTwoValue
  change _ = _ - ( (∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N v P) +
    (∑ L ∈ matroidRankFlatFinsets N 2, matroidRankTwoValue N v L) +
    (∑ F ∈ matroidRankFlatFinsets N 3, matroidRankThreeValue N v F) +
    (∑ H ∈ matroidRankFlatFinsets N 4, matroidRankFourValue N v H) +
    (∑ G ∈ matroidRankFlatFinsets N 5, matroidRankFiveValue N v G) +
    (∑ G ∈ matroidRankFlatFinsets N 6, matroidRankSixValue N v G) +
    (∑ G ∈ matroidRankFlatFinsets N 7, matroidRankSevenValue N v G) +
    (∑ G ∈ matroidRankFlatFinsets N 8, matroidRankEightValue N v G) +
    (∑ G ∈ matroidRankFlatFinsets N 9, matroidRankNineValue N v G) +
    (∑ G ∈ matroidRankFlatFinsets N 10, matroidRankTenValue N v G) +
    (∑ G ∈ matroidRankFlatFinsets N 11, matroidRankElevenValue N v G))
  rw [sum_congr rfl (fun P hP => matroidRankOneValue_eq_fiber N φ v hv P hP),
    sum_congr rfl (fun L hL => matroidRankTwoValue_eq_fiber N φ v hv L hL),
    sum_congr rfl (fun F hF => matroidRankThreeValue_eq_fiber N φ v hv F hF),
    sum_congr rfl (fun H hH => matroidRankFourValue_eq_fiber N φ v hv H hH),
    sum_congr rfl (fun G hG => matroidRankFiveValue_eq_fiber N φ v hv G hG),
    sum_congr rfl (fun G hG => matroidRankSixValue_eq_fiber N φ v hv G hG),
    sum_congr rfl (fun G hG => matroidRankSevenValue_eq_fiber N φ v hv G hG),
    sum_congr rfl (fun G hG => matroidRankEightValue_eq_fiber N φ v hv G hG),
    sum_congr rfl (fun G hG => matroidRankNineValue_eq_fiber N φ v hv G hG),
    sum_congr rfl (fun G hG => matroidRankTenValue_eq_fiber N φ v hv G hG),
    sum_congr rfl (fun G hG => matroidRankElevenValue_eq_fiber N φ v hv G hG)]
  change 1+(_ - _ - ∑ P ∈ matroidRankFlatFinsets N 1, φ (matroidClosureFiberPolynomial N P)
    - ∑ L ∈ matroidRankFlatFinsets N 2, φ (matroidClosureFiberPolynomial N L)
    - ∑ F ∈ matroidRankFlatFinsets N 3, φ (matroidClosureFiberPolynomial N F)
    - ∑ H ∈ matroidRankFlatFinsets N 4, φ (matroidClosureFiberPolynomial N H)
    - ∑ G ∈ matroidRankFlatFinsets N 5, φ (matroidClosureFiberPolynomial N G)
    - ∑ G ∈ matroidRankFlatFinsets N 6, φ (matroidClosureFiberPolynomial N G)
    - ∑ G ∈ matroidRankFlatFinsets N 7, φ (matroidClosureFiberPolynomial N G)
    - ∑ G ∈ matroidRankFlatFinsets N 8, φ (matroidClosureFiberPolynomial N G)
    - ∑ G ∈ matroidRankFlatFinsets N 9, φ (matroidClosureFiberPolynomial N G)
    - ∑ G ∈ matroidRankFlatFinsets N 10, φ (matroidClosureFiberPolynomial N G)
    - ∑ G ∈ matroidRankFlatFinsets N 11, φ (matroidClosureFiberPolynomial N G)) = _
  change N.E.toFinset = M.E.toFinset at hg
  rw [show #M✶.E.toFinset = #M.E.toFinset from congrArg Finset.card hg]
  ring

theorem matroidCircuitCorrection_dual_rank_twelve {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 12) :
    (matroidCircuitCorrection M : ℚ) =
      (2:ℚ)^M✶.loops.toFinset.card * ∑ F ∈ matroidRankFlatFinsets M✶ 11,
        (((M.E.toFinset.card - F.card - 1).choose 3 : ℕ) : ℚ) *
          matroidRankElevenSigma M✶ F := by
  rw [matroidCircuitCorrection, sum_matroidCircuits_eq_dual_hyperplanes,
    matroidHyperplaneFinsets_rank_twelve M✶ hr, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F hF
  have hFf := ((mem_matroidRankFlatFinsets M✶ 11 F).mp hF).1
  have hsubset := matroidFlatFinset_subset_ground M✶ F hFf
  rw [Set.toFinset_congr M.dual_ground] at hsubset
  rw [Nat.cast_mul, Finset.card_sdiff_of_subset hsubset, matroidCircuitContractionCount,
    Finset.coe_sdiff, matroidContractionCount_complement_flat M F hFf,
    ← matroidRankElevenSigma_scaled_eq_fiberCount M✶ F hF]
  ring

private theorem corankTwelve_faceEnumerator_decEq {α : Type*} [Fintype α]
    (D : Set (Finset α)) (d : DecidableEq α) :
    @faceEnumerator α d _ D = @faceEnumerator α (Classical.decEq α) _ D := by
  have h : d = Classical.decEq α := Subsingleton.elim _ _
  subst d
  rfl

/-- Exact corank-twelve sphere count with hyperplane spanning counts and lower
incidence terms, on the actual ground. -/
theorem matroidSphereCount_dual_rank_twelve_incidence {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 12) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      let n := M.E.toFinset.card
      let l := M✶.loops.toFinset.card
      let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
      matroidBooleanBeta n - matroidFlatContribution n l -
        matroidThroughRankElevenValue M✶ v +
        (2:ℚ)^l * ∑ F ∈ matroidRankFlatFinsets M✶ 11,
          (((n - F.card - 1).choose 3 : ℕ) : ℚ) * matroidRankElevenSigma M✶ F := by
  rw [matroidExplicitGlobalSphereCount_circuitFormula, Nat.cast_add,
    faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed
      (matroidIndependenceFamily_downClosed M) (matroidIndependenceFamily_nonempty M),
    corankTwelve_faceEnumerator_decEq, matroidIndependencePhi_dual_rank_twelve M hr]
  have h := matroidCircuitCorrection_dual_rank_twelve M hr
  unfold matroidCircuitCorrection at h
  rw [h]

/-- Exact adjoining integral finrank version. -/
theorem matroidScaleTwoRipsIntegralH3_finrank_dual_rank_twelve_incidence {α : Type}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 12) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
      let n := M.E.toFinset.card
      let l := M✶.loops.toFinset.card
      let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
      matroidBooleanBeta n - matroidFlatContribution n l -
        matroidThroughRankElevenValue M✶ v +
        (2:ℚ)^l * ∑ F ∈ matroidRankFlatFinsets M✶ 11,
          (((n - F.card - 1).choose 3 : ℕ) : ℚ) * matroidRankElevenSigma M✶ F := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_dual_rank_twelve_incidence M hr

theorem matroidRankElevenFlats_max_card_eq_loops_add_max_mass {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 12) :
    (matroidRankFlatFinsets N 11).sup Finset.card = N.loops.toFinset.card +
      (matroidRankFlatFinsets N 11).sup (matroidNonloopMass N) := by
  simpa only [matroidHyperplaneCap, matroidHyperplaneFinsets_rank_twelve N hr] using
    matroidHyperplaneFinsets_sup_card_eq_loopCard_add_cap N (by simp [hr])

theorem matroidGirth_dual_rank_twelve {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 12) :
    matroidGirth M = ((M.E.toFinset.card - M✶.loops.toFinset.card -
      (matroidRankFlatFinsets M✶ 11).sup (matroidNonloopMass M✶) : ℕ) : ℕ∞) := by
  simpa only [matroidHyperplaneCap, matroidHyperplaneFinsets_rank_twelve M✶ hr] using
    matroidGirth_eq_nonloopMass_sub_cap M (by simp [hr])

/-- Rank extension bounds the nonloop mass of each flat by the hyperplane
cap minus its rank gap. -/
theorem matroidRankTwelve_flat_mass_add_rank_gap_le_cap {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 12) (r : ℕ) (hr11 : r ≤ 11)
    (G : Finset α) (hG : G ∈ matroidRankFlatFinsets N r) :
    matroidNonloopMass N G + (11-r) ≤ (matroidRankFlatFinsets N 11).sup (matroidNonloopMass N) := by
  simpa only [matroidHyperplaneCap, matroidHyperplaneFinsets_rank_twelve N hr] using
    matroidFlat_mass_add_rank_gap_le_cap N 11 r (by simp [hr]) hr11 G hG

/-- Rank twelve and hyperplane mass at most eleven force literal uniform
independence on the actual nonloops. -/
theorem matroidRankTwelve_cap_eleven_indep_iff {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 12)
    (hc : (matroidRankFlatFinsets N 11).sup (matroidNonloopMass N) ≤ 11) (I : Set α) :
    N.Indep I ↔ I ⊆ N.E \ N.loops ∧ I.ncard ≤ 12 := by
  have hcap : matroidHyperplaneCap N ≤ 11 := by
    simpa only [matroidHyperplaneCap, matroidHyperplaneFinsets_rank_twelve N hr] using hc
  exact matroidIndep_iff_nonloop_of_cap_le N 11 (by simp [hr]) hcap I

def matroidCorankTwelveCap {α : Type*} [Fintype α] (M : Matroid α) : ℕ :=
  (matroidRankFlatFinsets M✶ 11).sup (matroidNonloopMass M✶)

theorem matroidCorankTwelve_actual_cap_data {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank=12) (g : ℕ) (hgir : matroidGirth M=(g:ℕ∞)) :
    let A := (matroidRankFlatFinsets M✶ 11).sup (matroidNonloopMass M✶)
    11≤A ∧ M.E.toFinset.card=M✶.loops.toFinset.card+g+A := by
  simpa only [matroidHyperplaneCap, matroidHyperplaneFinsets_rank_twelve M✶ hr] using
    matroidDualCap_data M 11 g (by simp [hr]) hgir

end
end DaisyRips
