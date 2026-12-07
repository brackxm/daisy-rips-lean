/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.HyperplaneGeometry
import DaisyRips.Matroid.RankRemainder

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- Evaluate a flat's nonloop spanning-support transform against a mass
potential, at any rank. -/
def matroidFlatIncidenceValue {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ → ℚ) (F : Finset α) : ℚ :=
  matroidRemainderLinear v (matroidSupportTransform N F)

/-- Sum the incidence values of flats with rank strictly below `d`. -/
def matroidRankIncidenceSum {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ → ℚ) (d : ℕ) : ℚ :=
  ∑ j ∈ Finset.range d, ∑ F ∈ matroidRankFlatFinsets N j,
    matroidFlatIncidenceValue N v F

theorem matroidFlatIncidenceValue_eq_fiber {α : Type*} [Fintype α]
    (N : Matroid α) (φ : Polynomial ℚ →+ ℚ) (v : ℕ → ℚ) (hv₀ : v 0 = 0)
    (hv : ∀ F : Finset α, N.IsFlat (F : Set α) →
      φ (matroidFlatWeight N F) = φ (matroidLoopFiberPolynomial N) +
        v (matroidNonloopMass N F))
    (r : ℕ) (hr : 0 < r) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N r) :
    matroidFlatIncidenceValue N v F = φ (matroidClosureFiberPolynomial N F) := by
  induction r using Nat.strong_induction_on generalizing F with
  | ind r ih =>
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨hf, hFr⟩ := (mem_matroidRankFlatFinsets N (r+1) F).mp hF
      have hs := congrArg (matroidRemainderLinear v) (matroidSupportTransform_sum N F hf)
      have hp := congrArg φ (matroidFlatWeight_eq_rankStrata N F hf)
      rw [hFr, Finset.sum_range_succ, Finset.sum_range_succ'] at hs hp
      simp only [map_add, map_sum, matroidRemainderLinear_X_pow, matroidFlatsBelow,
        matroidRankFlatFinsets_below_zero N F hf, matroidSupportTransform_loops,
        matroidRankFlatFinsets_below_self N F hf (r+1) hFr, Finset.sum_singleton] at hs hp
      have hz : matroidRemainderLinear v 1 = 0 := by
        simpa only [pow_zero, hv₀] using matroidRemainderLinear_X_pow v 0
      rw [hv F hf] at hp
      rw [hz, add_zero] at hs
      have he : (∑ j ∈ Finset.range r, ∑ G ∈ matroidFlatsBelow N (j+1) F,
          matroidFlatIncidenceValue N v G) =
          ∑ j ∈ Finset.range r, ∑ G ∈ matroidFlatsBelow N (j+1) F,
            φ (matroidClosureFiberPolynomial N G) := by
        refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun G hG => ?_))
        exact ih (j+1) (by have := Finset.mem_range.mp hj; omega)
          (Nat.succ_pos _) G (Finset.mem_filter.mp hG).1
      change v (matroidNonloopMass N F) =
        (∑ j ∈ Finset.range r, ∑ G ∈ matroidFlatsBelow N (j+1) F,
          matroidFlatIncidenceValue N v G) + matroidFlatIncidenceValue N v F at hs
      rw [he] at hs
      change φ (matroidLoopFiberPolynomial N) + v (matroidNonloopMass N F) =
        ((∑ j ∈ Finset.range r, ∑ G ∈ matroidFlatsBelow N (j+1) F,
          φ (matroidClosureFiberPolynomial N G)) + φ (matroidLoopFiberPolynomial N)) +
          φ (matroidClosureFiberPolynomial N F) at hp
      linarith only [hs, hp]

/-- Independence is dual spanning, so the nonspanning rank layers
are the loss from the full Boolean face enumerator. -/
theorem matroidIndependencePolynomial_sub_rankLayers {α : Type*} [Fintype α]
    (M : Matroid α) :
    faceEnumerator (matroidIndependenceFamily M) =
      (1 + Polynomial.X : Polynomial ℚ)^M.E.toFinset.card -
        ∑ j ∈ Finset.range M✶.eRank.toNat, matroidDualComplementRankLayer M j := by
  have h := matroidDualComplementRankLayer_sum M
  rw [Finset.sum_range_succ, ← matroidIndependencePolynomial_eq_dual_top_layer M] at h
  apply eq_sub_of_add_eq
  rwa [add_comm]

theorem matroidIndependencePhi_rankIncidence {α : Type*} [Fintype α]
    (M : Matroid α) (hr : 0 < M✶.eRank.toNat) :
    faceSpherePolynomialValue (faceEnumerator (matroidIndependenceFamily M)) =
      let n := M.E.toFinset.card
      let l := M✶.loops.toFinset.card
      let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
      matroidBooleanBeta n - matroidFlatContribution n l -
        matroidRankIncidenceSum M✶ v M✶.eRank.toNat := by
  dsimp only
  let N := M✶
  let n := M.E.toFinset.card
  let l := N.loops.toFinset.card
  let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
  let φ := faceSphereLinearValue.toAddMonoidHom
  have hg : N.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hv₀ : v 0 = 0 := by simp [v]
  have hv (F : Finset α) (hF : N.IsFlat (F : Set α)) :
      φ (matroidFlatWeight N F) = φ (matroidLoopFiberPolynomial N) +
        v (matroidNonloopMass N F) := by
    change faceSphereLinearValue (matroidFlatWeight N F) =
      faceSphereLinearValue (matroidLoopFiberPolynomial N) + _
    rw [faceSphereLinearValue_flatWeight N F hF, faceSphereLinearValue_loopFiber,
      hg, matroidFlat_card_eq_loopMass N F hF]
    dsimp [v, l, n]
    ring
  have hsum : (∑ j ∈ Finset.range N.eRank.toNat,
      φ (matroidRankStratumPolynomial N j)) =
      φ (matroidLoopFiberPolynomial N) + matroidRankIncidenceSum N v N.eRank.toNat := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    rw [hd, matroidRankIncidenceSum, Finset.sum_range_succ', Finset.sum_range_succ']
    have hzero : (∑ F ∈ matroidRankFlatFinsets N 0,
        matroidFlatIncidenceValue N v F) = 0 := by
      rw [matroidRankFlatFinsets_zero, Finset.sum_singleton, matroidFlatIncidenceValue,
        matroidSupportTransform_loops]
      simpa only [pow_zero, hv₀] using matroidRemainderLinear_X_pow v 0
    rw [hzero, add_zero, matroidRankStratumPolynomial_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [matroidRankStratumPolynomial_eq_sum_closureFibers, map_sum]
    exact Finset.sum_congr rfl (fun F hF =>
      (matroidFlatIncidenceValue_eq_fiber N φ v hv₀ hv (j+1) (Nat.succ_pos j) F hF).symm)
  rw [faceSpherePolynomialValue_eq_one_add_linear, matroidIndependencePolynomial_sub_rankLayers]
  simp only [matroidDualComplementRankLayer_eq_stratum, map_sub, map_sum,
    faceSphereLinearValue_boolean]
  change 1 + (_ - ∑ j ∈ Finset.range N.eRank.toNat, φ (matroidRankStratumPolynomial N j)) =
    matroidBooleanBeta n - matroidFlatContribution n l - matroidRankIncidenceSum N v N.eRank.toNat
  rw [hsum]
  change 1 + (_ - (faceSphereLinearValue (matroidLoopFiberPolynomial N) +
    matroidRankIncidenceSum N v N.eRank.toNat)) = _
  rw [faceSphereLinearValue_loopFiber, hg]
  ring

theorem matroidFlatIncidenceValue_exp_scaled_eq_fiberCount {α : Type*} [Fintype α]
    (N : Matroid α) (r : ℕ) (hr : 0 < r) (F : Finset α)
    (hF : F ∈ matroidRankFlatFinsets N r) :
    (2:ℚ)^N.loops.toFinset.card * matroidFlatIncidenceValue N matroidNonemptyChoice F =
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
  have h := matroidFlatIncidenceValue_eq_fiber N φ matroidNonemptyChoice
    (by simp [matroidNonemptyChoice]) hv r hr F hF
  change matroidFlatIncidenceValue N matroidNonemptyChoice F =
    (matroidClosureFiberPolynomial N F).eval 1 / c at h
  rw [h, matroidClosureFiberPolynomial_eval_one]
  exact mul_div_cancel₀ _ hc.ne'

theorem matroidFlatIncidenceValue_exp_nonneg {α : Type*} [Fintype α]
    (N : Matroid α) (r : ℕ) (hr : 0 < r) (F : Finset α)
    (hF : F ∈ matroidRankFlatFinsets N r) :
    0 ≤ matroidFlatIncidenceValue N matroidNonemptyChoice F := by
  have h := matroidFlatIncidenceValue_exp_scaled_eq_fiberCount N r hr F hF
  exact nonneg_of_mul_nonneg_right (h.ge.trans' (by positivity)) (by positivity)

theorem matroidCircuitCorrection_rankIncidence {α : Type*} [Fintype α]
    (M : Matroid α) (r : ℕ) (hr : M✶.eRank.toNat = r+1) (hpos : 0 < r) :
    (matroidCircuitCorrection M : ℚ) =
      (2:ℚ)^M✶.loops.toFinset.card * ∑ F ∈ matroidRankFlatFinsets M✶ r,
        (((M.E.toFinset.card - F.card - 1).choose 3 : ℕ) : ℚ) *
          matroidFlatIncidenceValue M✶ matroidNonemptyChoice F := by
  rw [matroidCircuitCorrection, sum_matroidCircuits_eq_dual_hyperplanes,
    matroidHyperplaneFinsets_eq_rankFlats M✶ r hr, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F hF
  have hf := ((mem_matroidRankFlatFinsets M✶ r F).mp hF).1
  have hsubset := matroidFlatFinset_subset_ground M✶ F hf
  rw [Set.toFinset_congr M.dual_ground] at hsubset
  rw [Nat.cast_mul, Finset.card_sdiff_of_subset hsubset, matroidCircuitContractionCount,
    Finset.coe_sdiff, matroidContractionCount_complement_flat M F hf,
    ← matroidFlatIncidenceValue_exp_scaled_eq_fiberCount M✶ r hpos F hF]
  ring

private theorem incidence_faceEnumerator_decEq {α : Type*} [Fintype α]
    (D : Set (Finset α)) (d : DecidableEq α) :
    @faceEnumerator α d _ D = @faceEnumerator α (Classical.decEq α) _ D := by
  have h : d = Classical.decEq α := Subsingleton.elim _ _
  subst d
  rfl

/-- The sphere count as a Boolean baseline minus the nonspanning incidence
loss plus the hyperplane circuit correction. This applies for dual rank
at least two, including rank thirteen. -/
theorem matroidSphereCount_rankIncidence {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (r : ℕ) (hr : M✶.eRank.toNat = r+1) (hpos : 0 < r) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      let n := M.E.toFinset.card
      let l := M✶.loops.toFinset.card
      let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
      matroidBooleanBeta n - matroidFlatContribution n l -
        matroidRankIncidenceSum M✶ v (r+1) +
        (2:ℚ)^l * ∑ F ∈ matroidRankFlatFinsets M✶ r,
          (((n - F.card - 1).choose 3 : ℕ) : ℚ) *
            matroidFlatIncidenceValue M✶ matroidNonemptyChoice F := by
  have hn : 0 < M✶.eRank.toNat := by omega
  rw [matroidExplicitGlobalSphereCount_circuitFormula, Nat.cast_add,
    faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed
      (matroidIndependenceFamily_downClosed M) (matroidIndependenceFamily_nonempty M),
    incidence_faceEnumerator_decEq, matroidIndependencePhi_rankIncidence M hn, hr]
  have h := matroidCircuitCorrection_rankIncidence M r hr hpos
  unfold matroidCircuitCorrection at h
  rw [h]

theorem matroidScaleTwoRipsIntegralH3_finrank_rankIncidence {α : Type}
    [Fintype α] [LinearOrder α] (M : Matroid α) (r : ℕ)
    (hr : M✶.eRank.toNat = r+1) (hpos : 0 < r) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
      let n := M.E.toFinset.card
      let l := M✶.loops.toFinset.card
      let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
      matroidBooleanBeta n - matroidFlatContribution n l -
        matroidRankIncidenceSum M✶ v (r+1) +
        (2:ℚ)^l * ∑ F ∈ matroidRankFlatFinsets M✶ r,
          (((n - F.card - 1).choose 3 : ℕ) : ℚ) *
            matroidFlatIncidenceValue M✶ matroidNonemptyChoice F := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_rankIncidence M r hr hpos

end
end DaisyRips
