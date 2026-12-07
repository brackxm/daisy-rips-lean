/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.AdditiveFlatFormula
import DaisyRips.Matroid.HyperplaneGeometry

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

def matroidFlatsBelow {α : Type*} [Fintype α] (N : Matroid α) (r : ℕ)
    (F : Finset α) : Finset (Finset α) :=
  (matroidRankFlatFinsets N r).filter fun G => G ⊆ F

theorem matroidNonloopMass_eq_sum_points {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α)) :
    matroidNonloopMass N F =
      ∑ P ∈ matroidFlatsBelow N 1 F, matroidNonloopMass N P := by
  have h := matroidFlat_card_eq_loops_add_parallelClasses N F hF
  rw [matroidFlat_card_eq_loopMass N F hF] at h
  exact Nat.add_left_cancel h

/-- The rank-three closure-fiber recurrence, including the actual loop term. -/
theorem matroidFlatWeight_rank_three {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α))
    (hr : matroidFinsetRank N F = 3) :
    matroidFlatWeight N F = matroidLoopFiberPolynomial N +
      (∑ P ∈ matroidFlatsBelow N 1 F, matroidClosureFiberPolynomial N P) +
      (∑ L ∈ matroidFlatsBelow N 2 F, matroidClosureFiberPolynomial N L) +
      matroidClosureFiberPolynomial N F := by
  have h := matroidFlatWeight_eq_rankStrata N F hF
  rw [hr] at h
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    matroidRankFlatFinsets_below_zero N F hF, matroidRankFlatFinsets_below_self N F hF 3 hr,
    Finset.sum_singleton, matroidLoopFiberPolynomial, matroidFlatsBelow] using h

/-- The rank-one, rank-two and rank-three support values are the incidence
recurrences obtained by taking successive differences of flat masses. -/
def matroidRankOneValue {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ → ℚ) (P : Finset α) : ℚ := v (matroidNonloopMass N P)
def matroidRankTwoValue {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ → ℚ) (L : Finset α) : ℚ :=
  v (matroidNonloopMass N L) - ∑ P ∈ matroidFlatsBelow N 1 L, matroidRankOneValue N v P
def matroidRankThreeValue {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ → ℚ) (F : Finset α) : ℚ :=
  v (matroidNonloopMass N F) - (∑ P ∈ matroidFlatsBelow N 1 F, matroidRankOneValue N v P) -
    ∑ L ∈ matroidFlatsBelow N 2 F, matroidRankTwoValue N v L

def matroidThroughRankTwoValue {α : Type*} [Fintype α] (N : Matroid α) (v : ℕ → ℚ) : ℚ :=
  (∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N v P) +
    ∑ L ∈ matroidRankFlatFinsets N 2, matroidRankTwoValue N v L
def matroidThroughRankThreeValue {α : Type*} [Fintype α] (N : Matroid α) (v : ℕ → ℚ) : ℚ :=
  matroidThroughRankTwoValue N v +
    ∑ F ∈ matroidRankFlatFinsets N 3, matroidRankThreeValue N v F

theorem matroidRankOneValue_eq_fiber {α : Type*} [Fintype α] (N : Matroid α)
    (φ : Polynomial ℚ →+ ℚ) (v : ℕ → ℚ)
    (hv : ∀ F : Finset α, N.IsFlat (F : Set α) →
      φ (matroidFlatWeight N F) = φ (matroidLoopFiberPolynomial N) +
        v (matroidNonloopMass N F))
    (P : Finset α) (hP : P ∈ matroidRankFlatFinsets N 1) :
    matroidRankOneValue N v P = φ (matroidClosureFiberPolynomial N P) := by
  obtain ⟨hf, hr⟩ := (mem_matroidRankFlatFinsets N 1 P).mp hP
  have h := congrArg φ (matroidFlatWeight_rank_one N P hf hr)
  rw [map_add, hv P hf] at h
  unfold matroidRankOneValue
  linarith

theorem matroidRankTwoValue_eq_fiber {α : Type*} [Fintype α] (N : Matroid α)
    (φ : Polynomial ℚ →+ ℚ) (v : ℕ → ℚ)
    (hv : ∀ F : Finset α, N.IsFlat (F : Set α) →
      φ (matroidFlatWeight N F) = φ (matroidLoopFiberPolynomial N) +
        v (matroidNonloopMass N F))
    (L : Finset α) (hL : L ∈ matroidRankFlatFinsets N 2) :
    matroidRankTwoValue N v L = φ (matroidClosureFiberPolynomial N L) := by
  obtain ⟨hf, hr⟩ := (mem_matroidRankFlatFinsets N 2 L).mp hL
  have h := congrArg φ (matroidFlatWeight_rank_two N L hf hr)
  simp only [map_add, map_sum, hv L hf] at h
  unfold matroidRankTwoValue matroidFlatsBelow
  rw [sum_congr rfl (fun P hP => matroidRankOneValue_eq_fiber N φ v hv P
    (Finset.mem_filter.mp hP).1)]
  linarith

theorem matroidRankThreeValue_eq_fiber {α : Type*} [Fintype α] (N : Matroid α)
    (φ : Polynomial ℚ →+ ℚ) (v : ℕ → ℚ)
    (hv : ∀ F : Finset α, N.IsFlat (F : Set α) →
      φ (matroidFlatWeight N F) = φ (matroidLoopFiberPolynomial N) +
        v (matroidNonloopMass N F))
    (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 3) :
    matroidRankThreeValue N v F = φ (matroidClosureFiberPolynomial N F) := by
  obtain ⟨hf, hr⟩ := (mem_matroidRankFlatFinsets N 3 F).mp hF
  have h := congrArg φ (matroidFlatWeight_rank_three N F hf hr)
  simp only [map_add, map_sum, hv F hf] at h
  unfold matroidRankThreeValue matroidFlatsBelow at *
  rw [sum_congr rfl (fun P hP => matroidRankOneValue_eq_fiber N φ v hv P
    (Finset.mem_filter.mp hP).1),
    sum_congr rfl (fun L hL => matroidRankTwoValue_eq_fiber N φ v hv L
      (Finset.mem_filter.mp hL).1)]
  linarith

def matroidNonemptyChoice (t : ℕ) : ℚ := (2:ℚ)^t - 1
def matroidPlaneSigma {α : Type*} [Fintype α] (N : Matroid α) (F : Finset α) : ℚ :=
  matroidRankThreeValue N matroidNonemptyChoice F

theorem matroidPlaneSigma_scaled_eq_fiberCount {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 3) :
    (2:ℚ)^N.loops.toFinset.card * matroidPlaneSigma N F =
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
  have h := matroidRankThreeValue_eq_fiber N φ matroidNonemptyChoice hv F hF
  change matroidPlaneSigma N F = (matroidClosureFiberPolynomial N F).eval 1 / c at h
  rw [h, matroidClosureFiberPolynomial_eval_one]
  exact mul_div_cancel₀ _ hc.ne'

theorem matroidPlaneSigma_nonneg {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 3) :
    0 ≤ matroidPlaneSigma N F := by
  have h := matroidPlaneSigma_scaled_eq_fiberCount N F hF
  exact nonneg_of_mul_nonneg_right (h.ge.trans' (by positivity)) (by positivity)

theorem matroidHyperplaneFinsets_rank_four {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 4) :
    matroidHyperplaneFinsets N = matroidRankFlatFinsets N 3 := by
  exact matroidHyperplaneFinsets_eq_rankFlats N 3 (by simp [hr])

theorem matroidIndependencePolynomial_dual_rank_four {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 4) :
    faceEnumerator (matroidIndependenceFamily M) =
      (1 + Polynomial.X : Polynomial ℚ) ^ M.E.toFinset.card -
        matroidDualComplementRankLayer M 0 - matroidDualComplementRankLayer M 1 -
        matroidDualComplementRankLayer M 2 - matroidDualComplementRankLayer M 3 := by
  have hs := matroidDualComplementRankLayer_sum M
  simp only [hr, ENat.toNat_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  have hi := matroidIndependencePolynomial_eq_dual_top_layer M
  simp only [hr, ENat.toNat_ofNat] at hi
  rw [hi]
  linear_combination hs

theorem matroidIndependencePhi_dual_rank_four {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 4) :
    faceSpherePolynomialValue (faceEnumerator (matroidIndependenceFamily M)) =
      let n := M.E.toFinset.card
      let l := M✶.loops.toFinset.card
      let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
      matroidBooleanBeta n - matroidFlatContribution n l -
        matroidThroughRankThreeValue M✶ v := by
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
    matroidIndependencePolynomial_dual_rank_four M hr]
  simp only [matroidDualComplementRankLayer_eq_stratum]
  rw [matroidRankStratumPolynomial_zero]
  simp only [matroidRankStratumPolynomial_eq_sum_closureFibers, map_sub, map_sum,
    faceSphereLinearValue_boolean, faceSphereLinearValue_loopFiber]
  unfold matroidThroughRankThreeValue matroidThroughRankTwoValue
  change _ = _ - ( (∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N v P) +
    (∑ L ∈ matroidRankFlatFinsets N 2, matroidRankTwoValue N v L) +
    (∑ F ∈ matroidRankFlatFinsets N 3, matroidRankThreeValue N v F))
  rw [sum_congr rfl (fun P hP => matroidRankOneValue_eq_fiber N φ v hv P hP),
    sum_congr rfl (fun L hL => matroidRankTwoValue_eq_fiber N φ v hv L hL),
    sum_congr rfl (fun F hF => matroidRankThreeValue_eq_fiber N φ v hv F hF)]
  change 1+(_ - _ - ∑ P ∈ matroidRankFlatFinsets N 1, φ (matroidClosureFiberPolynomial N P)
    - ∑ L ∈ matroidRankFlatFinsets N 2, φ (matroidClosureFiberPolynomial N L)
    - ∑ F ∈ matroidRankFlatFinsets N 3, φ (matroidClosureFiberPolynomial N F)) = _
  change N.E.toFinset = M.E.toFinset at hg
  rw [show #M✶.E.toFinset = #M.E.toFinset from congrArg Finset.card hg]
  ring

theorem matroidCircuitCorrection_dual_rank_four {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 4) :
    (matroidCircuitCorrection M : ℚ) =
      (2:ℚ)^M✶.loops.toFinset.card * ∑ F ∈ matroidRankFlatFinsets M✶ 3,
        (((M.E.toFinset.card - F.card - 1).choose 3 : ℕ) : ℚ) *
          matroidPlaneSigma M✶ F := by
  rw [matroidCircuitCorrection, sum_matroidCircuits_eq_dual_hyperplanes,
    matroidHyperplaneFinsets_rank_four M✶ hr, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F hF
  have hFf := ((mem_matroidRankFlatFinsets M✶ 3 F).mp hF).1
  have hsubset := matroidFlatFinset_subset_ground M✶ F hFf
  rw [Set.toFinset_congr M.dual_ground] at hsubset
  rw [Nat.cast_mul, Finset.card_sdiff_of_subset hsubset, matroidCircuitContractionCount,
    Finset.coe_sdiff, matroidContractionCount_complement_flat M F hFf,
    ← matroidPlaneSigma_scaled_eq_fiberCount M✶ F hF]
  ring

private theorem corankFour_faceEnumerator_decEq {α : Type*} [Fintype α]
    (D : Set (Finset α)) (d : DecidableEq α) :
    @faceEnumerator α d _ D = @faceEnumerator α (Classical.decEq α) _ D := by
  have h : d = Classical.decEq α := Subsingleton.elim _ _
  subst d
  rfl

/-- Exact corank-four sphere count with plane spanning counts and lower
incidence terms, on the actual ground. -/
theorem matroidSphereCount_dual_rank_four_incidence {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 4) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      let n := M.E.toFinset.card
      let l := M✶.loops.toFinset.card
      let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
      matroidBooleanBeta n - matroidFlatContribution n l -
        matroidThroughRankThreeValue M✶ v +
        (2:ℚ)^l * ∑ F ∈ matroidRankFlatFinsets M✶ 3,
          (((n - F.card - 1).choose 3 : ℕ) : ℚ) * matroidPlaneSigma M✶ F := by
  rw [matroidExplicitGlobalSphereCount_circuitFormula, Nat.cast_add,
    faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed
      (matroidIndependenceFamily_downClosed M) (matroidIndependenceFamily_nonempty M),
    corankFour_faceEnumerator_decEq, matroidIndependencePhi_dual_rank_four M hr]
  have h := matroidCircuitCorrection_dual_rank_four M hr
  unfold matroidCircuitCorrection at h
  rw [h]

/-- Exact adjoining integral finrank version. -/
theorem matroidScaleTwoRipsIntegralH3_finrank_dual_rank_four_incidence {α : Type}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 4) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
      let n := M.E.toFinset.card
      let l := M✶.loops.toFinset.card
      let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
      matroidBooleanBeta n - matroidFlatContribution n l -
        matroidThroughRankThreeValue M✶ v +
        (2:ℚ)^l * ∑ F ∈ matroidRankFlatFinsets M✶ 3,
          (((n - F.card - 1).choose 3 : ℕ) : ℚ) * matroidPlaneSigma M✶ F := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_dual_rank_four_incidence M hr

theorem matroidRankThreeFlats_max_card_eq_loops_add_max_mass {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 4) :
    (matroidRankFlatFinsets N 3).sup Finset.card = N.loops.toFinset.card +
      (matroidRankFlatFinsets N 3).sup (matroidNonloopMass N) := by
  simpa only [matroidHyperplaneCap, matroidHyperplaneFinsets_rank_four N hr] using
    matroidHyperplaneFinsets_sup_card_eq_loopCard_add_cap N (by simp [hr])

theorem matroidGirth_dual_rank_four {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 4) :
    matroidGirth M = ((M.E.toFinset.card - M✶.loops.toFinset.card -
      (matroidRankFlatFinsets M✶ 3).sup (matroidNonloopMass M✶) : ℕ) : ℕ∞) := by
  simpa only [matroidHyperplaneCap, matroidHyperplaneFinsets_rank_four M✶ hr] using
    matroidGirth_eq_nonloopMass_sub_cap M (by simp [hr])

/-- The actual point bound and analogous line bound both follow from
rank extension, not from a presumed incidence configuration. -/
theorem matroidRankFour_flat_mass_add_rank_gap_le_cap {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 4) (r : ℕ) (hr3 : r ≤ 3)
    (G : Finset α) (hG : G ∈ matroidRankFlatFinsets N r) :
    matroidNonloopMass N G + (3-r) ≤ (matroidRankFlatFinsets N 3).sup (matroidNonloopMass N) := by
  simpa only [matroidHyperplaneCap, matroidHyperplaneFinsets_rank_four N hr] using
    matroidFlat_mass_add_rank_gap_le_cap N 3 r (by simp [hr]) hr3 G hG

/-- Rank four and plane mass at most three force literal uniform
independence on the actual nonloops. -/
theorem matroidRankFour_cap_three_indep_iff {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 4)
    (hc : (matroidRankFlatFinsets N 3).sup (matroidNonloopMass N) ≤ 3) (I : Set α) :
    N.Indep I ↔ I ⊆ N.E \ N.loops ∧ I.ncard ≤ 4 := by
  have hcap : matroidHyperplaneCap N ≤ 3 := by
    simpa only [matroidHyperplaneCap, matroidHyperplaneFinsets_rank_four N hr] using hc
  exact matroidIndep_iff_nonloop_of_cap_le N 3 (by simp [hr]) hcap I

theorem matroidRankCover_sum_card_sdiff {α : Type*} [Fintype α] (N : Matroid α)
    (G F : Finset α) (hG : N.IsFlat (G : Set α)) (hF : N.IsFlat (F : Set α))
    (hGF : G ⊆ F) (r : ℕ) (hr : matroidFinsetRank N G = r) :
    (∑ L ∈ (matroidFlatsBelow N (r+1) F).filter (fun L => G ⊆ L), (L \ G).card) =
      (F \ G).card := by
  let cover := fun x => matroidClosureFinset N (insert x G)
  have hmap : ∀ x ∈ F \ G, cover x ∈
      (matroidFlatsBelow N (r+1) F).filter (fun L => G ⊆ L) := by
    intro x hx
    obtain ⟨hxF,hxG⟩ := Finset.mem_sdiff.mp hx
    have hxE := matroidFlatFinset_subset_ground N F hF hxF
    have hsub := matroidClosureInsert_contains N G hG x hxE
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(mem_matroidRankFlatFinsets N (r+1) _).mpr
          ⟨matroidClosureFinset_isFlat N _, by
            rw [show cover x = matroidClosureFinset N (insert x G) by rfl,
              matroidClosureInsert_rank_succ N G hG x hxE hxG, hr]⟩,
        matroidClosureFinset_subset_flat N _ F hF (Finset.insert_subset hxF hGF)⟩,
      Finset.Subset.trans (Finset.subset_insert _ _) hsub⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro L hL
  obtain ⟨hl0,hGL⟩ := Finset.mem_filter.mp hL
  obtain ⟨hL,hLF⟩ := Finset.mem_filter.mp hl0
  obtain ⟨hLf,hLr⟩ := (mem_matroidRankFlatFinsets N (r+1) L).mp hL
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨hxL,hxG⟩
    have hxE := matroidFlatFinset_subset_ground N L hLf hxL
    have hs := Finset.insert_subset hxL hGL
    have hxrank := matroidClosureInsert_rank_succ N G hG x hxE hxG
    rw [matroidClosureFinset_rank,hr,← hLr] at hxrank
    exact ⟨⟨hLF hxL,hxG⟩,matroidClosureFinset_eq_flat_of_rank_eq N _ L hLf hs hxrank⟩
  · rintro ⟨⟨hxF,hxG⟩,hxL⟩
    refine ⟨?_,hxG⟩
    rw [← hxL]
    exact matroidClosureInsert_contains N G hG x (matroidFlatFinset_subset_ground N F hF hxF)
      (Finset.mem_insert_self _ _)

theorem matroidRankCover_sum_mass {α : Type*} [Fintype α] (N : Matroid α)
    (G F : Finset α) (hF : N.IsFlat (F : Set α)) (r : ℕ)
    (hG : G ∈ matroidFlatsBelow N r F) :
    (∑ L ∈ (matroidFlatsBelow N (r+1) F).filter (fun L => G ⊆ L),
      ((matroidNonloopMass N L : ℚ) - matroidNonloopMass N G)) =
      (matroidNonloopMass N F : ℚ) - matroidNonloopMass N G := by
  obtain ⟨hG,hGF⟩ := Finset.mem_filter.mp hG
  obtain ⟨hGf,hGr⟩ := (mem_matroidRankFlatFinsets N r G).mp hG
  have hf (L : Finset α) (hL : L ∈ (matroidFlatsBelow N (r+1) F).filter (fun L => G ⊆ L)) :
      (matroidNonloopMass N L:ℚ) - matroidNonloopMass N G = ((L \ G).card : ℚ) := by
    obtain ⟨hL,hGL⟩ := Finset.mem_filter.mp hL
    have hLf := ((mem_matroidRankFlatFinsets N (r+1) L).mp (Finset.mem_filter.mp hL).1).1
    rw [← Nat.cast_sub (matroidNonloopMass_mono N hGL),
      matroidNonloopMass_sub_eq_card_sdiff N G L hGf hLf hGL]
  rw [Finset.sum_congr rfl hf, ← Nat.cast_sum, matroidRankCover_sum_card_sdiff N G F hGf hF hGF r hGr,
    ← matroidNonloopMass_sub_eq_card_sdiff N G F hGf hF hGF,
    Nat.cast_sub (matroidNonloopMass_mono N hGF)]

/-- Incidence cancellation in an arbitrary ambient flat: every element
outside a lower flat is allocated to its unique one-rank extension. -/
theorem matroidRankCover_weighted_incidence {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) (hF : N.IsFlat (F : Set α)) (r : ℕ) (v : Finset α → ℚ) :
    (∑ L ∈ matroidFlatsBelow N (r+1) F, ∑ G ∈ matroidFlatsBelow N r L,
      ((matroidNonloopMass N L : ℚ) - matroidNonloopMass N G) * v G) =
      ∑ G ∈ matroidFlatsBelow N r F,
        ((matroidNonloopMass N F : ℚ) - matroidNonloopMass N G) * v G := by
  calc
    _ = ∑ L ∈ matroidFlatsBelow N (r+1) F,
        ∑ G ∈ (matroidFlatsBelow N r F).filter (fun G => G ⊆ L),
          ((matroidNonloopMass N L : ℚ) - matroidNonloopMass N G) * v G := by
      apply Finset.sum_congr rfl
      intro L hL
      have hLF := (Finset.mem_filter.mp hL).2
      congr 1
      ext G
      simp only [matroidFlatsBelow, Finset.mem_filter]
      constructor
      · rintro ⟨hG,hGL⟩
        exact ⟨⟨hG,Finset.Subset.trans hGL hLF⟩,hGL⟩
      · exact fun h => ⟨h.1.1,h.2⟩
    _ = _ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro G hG
      rw [← Finset.sum_filter, ← Finset.sum_mul, matroidRankCover_sum_mass N G F hF r hG]

theorem matroidFlatsBelow_ground {α : Type*} [Fintype α] (N : Matroid α) (r : ℕ) :
    matroidFlatsBelow N r N.E.toFinset = matroidRankFlatFinsets N r := by
  apply Finset.filter_eq_self.mpr
  intro F hF
  exact matroidFlatFinset_subset_ground N F ((mem_matroidRankFlatFinsets N r F).mp hF).1

theorem matroidGround_isFlat_finset {α : Type*} [Fintype α] (N : Matroid α) :
    N.IsFlat (N.E.toFinset : Set α) := by
  rw [Set.coe_toFinset]
  exact Matroid.isFlat_iff_closure_eq.mpr N.closure_ground

theorem matroidRankCover_global_incidence {α : Type*} [Fintype α] (N : Matroid α)
    (r : ℕ) (v : Finset α → ℚ) :
    (∑ L ∈ matroidRankFlatFinsets N (r+1), ∑ G ∈ matroidFlatsBelow N r L,
      ((matroidNonloopMass N L : ℚ) - matroidNonloopMass N G) * v G) =
      ∑ G ∈ matroidRankFlatFinsets N r,
        ((matroidNonloopMass N N.E.toFinset : ℚ) - matroidNonloopMass N G) * v G := by
  simpa only [matroidFlatsBelow_ground] using
    matroidRankCover_weighted_incidence N N.E.toFinset (matroidGround_isFlat_finset N) r v

/-- Chord remainder at a cap. At the cap only the product with the
deficit is used, so no limit value is needed here. -/
def matroidMassChord (A : ℕ) (B : ℚ) (v : ℕ → ℚ) (t : ℕ) : ℚ :=
  (((t:ℚ)/A)*B-v t)/((A:ℚ)-t)

theorem matroidMassChord_repr (A : ℕ) (B : ℚ) (v : ℕ → ℚ) (t : ℕ)
    (h : t ≠ A ∨ v A = B) (hA : 0 < A) :
    v t = (t:ℚ)/A*B - ((A:ℚ)-t)*matroidMassChord A B v t := by
  by_cases he : t=A
  · subst t
    have hAc : (A:ℚ) ≠ 0 := by exact_mod_cast hA.ne'
    rcases h with h | h
    · exact (h rfl).elim
    simp [h,hAc]
  · have h0 : (A:ℚ)-t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm he)
    unfold matroidMassChord
    field_simp
    ring

private theorem matroidRankOne_chord_sum {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F:Set α))
    (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ P ∈ matroidRankFlatFinsets N 1,
      v (matroidNonloopMass N P) =
        (matroidNonloopMass N P:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N P)*k (matroidNonloopMass N P)) :
    (∑ P ∈ matroidFlatsBelow N 1 F, matroidRankOneValue N v P) =
      (matroidNonloopMass N F:ℚ)/A*B -
      ∑ P ∈ matroidFlatsBelow N 1 F, ((A:ℚ)-matroidNonloopMass N P)*matroidRankOneValue N k P := by
  have hmass : (matroidNonloopMass N F:ℚ) =
      ∑ P ∈ matroidFlatsBelow N 1 F, (matroidNonloopMass N P:ℚ) := by
    exact_mod_cast matroidNonloopMass_eq_sum_points N F hF
  unfold matroidRankOneValue
  unfold matroidFlatsBelow at *
  rw [Finset.sum_congr rfl (fun P hP => hv P (Finset.mem_filter.mp hP).1),
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← hmass]

theorem matroidRankTwoValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (L : Finset α) (hL : L ∈ matroidRankFlatFinsets N 2)
    (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ F, (F ∈ matroidRankFlatFinsets N 1 ∨ F ∈ matroidRankFlatFinsets N 2) →
      v (matroidNonloopMass N F) =
        (matroidNonloopMass N F:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N F)*k (matroidNonloopMass N F)) :
    matroidRankTwoValue N v L =
      (∑ P ∈ matroidFlatsBelow N 1 L,
        ((matroidNonloopMass N L:ℚ)-matroidNonloopMass N P)*matroidRankOneValue N k P) -
      ((A:ℚ)-matroidNonloopMass N L)*matroidRankTwoValue N k L := by
  have hf := ((mem_matroidRankFlatFinsets N 2 L).mp hL).1
  have h := matroidRankOne_chord_sum N L hf A B v k (fun P hP => hv P (Or.inl hP))
  unfold matroidRankTwoValue
  rw [h, hv L (Or.inr hL), mul_sub, Finset.mul_sum]
  simp only [matroidRankOneValue]
  have hs : (∑ P ∈ matroidFlatsBelow N 1 L,
      (((A:ℚ)-matroidNonloopMass N L)*k (matroidNonloopMass N P) +
      ((matroidNonloopMass N L:ℚ)-matroidNonloopMass N P)*k (matroidNonloopMass N P))) =
        ∑ P ∈ matroidFlatsBelow N 1 L, ((A:ℚ)-matroidNonloopMass N P)*k (matroidNonloopMass N P) := by
    apply Finset.sum_congr rfl
    intro P hP
    ring
  rw [Finset.sum_add_distrib] at hs
  linarith

theorem matroidRankThreeValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 3)
    (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 3 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    matroidRankThreeValue N v F =
      (∑ L ∈ matroidFlatsBelow N 2 F,
        ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N L)*matroidRankTwoValue N k L) -
      ((A:ℚ)-matroidNonloopMass N F)*matroidRankThreeValue N k F := by
  have hf := ((mem_matroidRankFlatFinsets N 3 F).mp hF).1
  have h := matroidRankOne_chord_sum N F hf A B v k (fun P hP => hv P 1 (by decide) (by decide) hP)
  have h2 (L : Finset α) (hL : L ∈ matroidFlatsBelow N 2 F) := matroidRankTwoValue_chord N L
    (Finset.mem_filter.mp hL).1 A B v k (by
      intro G hg
      rcases hg with h1 | h2
      · exact hv G 1 (by decide) (by decide) h1
      · exact hv G 2 (by decide) (by decide) h2)
  unfold matroidRankThreeValue
  rw [h, hv F 3 (by decide) (by decide) hF, Finset.sum_congr rfl h2,
    Finset.sum_sub_distrib, matroidRankCover_weighted_incidence N F hf 1]
  simp only [mul_sub, Finset.mul_sum]
  have hp :
      (∑ P ∈ matroidFlatsBelow N 1 F, ((A:ℚ)-matroidNonloopMass N P)*matroidRankOneValue N k P)
      = (∑ P ∈ matroidFlatsBelow N 1 F, ((A:ℚ)-matroidNonloopMass N F)*matroidRankOneValue N k P) +
        ∑ P ∈ matroidFlatsBelow N 1 F,
          ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N P)*matroidRankOneValue N k P := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro P hP
    ring
  have hl :
      (∑ L ∈ matroidFlatsBelow N 2 F, ((A:ℚ)-matroidNonloopMass N L)*matroidRankTwoValue N k L)
      = (∑ L ∈ matroidFlatsBelow N 2 F, ((A:ℚ)-matroidNonloopMass N F)*matroidRankTwoValue N k L) +
        ∑ L ∈ matroidFlatsBelow N 2 F,
          ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N L)*matroidRankTwoValue N k L := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro L hL
    ring
  rw [hp,hl]
  simp only [matroidRankOneValue]
  ring

private theorem matroidGlobalPoint_chord_sum {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ P ∈ matroidRankFlatFinsets N 1,
      v (matroidNonloopMass N P) =
        (matroidNonloopMass N P:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N P)*k (matroidNonloopMass N P)) :
    (∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N v P) =
      (matroidNonloopMass N N.E.toFinset:ℚ)/A*B -
      ∑ P ∈ matroidRankFlatFinsets N 1, ((A:ℚ)-matroidNonloopMass N P)*matroidRankOneValue N k P := by
  simpa only [matroidFlatsBelow_ground] using
    matroidRankOne_chord_sum N N.E.toFinset (matroidGround_isFlat_finset N) A B v k hv

theorem matroidThroughRankTwoValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ F, (F ∈ matroidRankFlatFinsets N 1 ∨ F ∈ matroidRankFlatFinsets N 2) →
      v (matroidNonloopMass N F) =
        (matroidNonloopMass N F:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N F)*k (matroidNonloopMass N F)) :
    let m := (matroidNonloopMass N N.E.toFinset:ℚ)
    matroidThroughRankTwoValue N v = m/A*B + (m-A)*(∑ P ∈ matroidRankFlatFinsets N 1,
      matroidRankOneValue N k P) - ∑ L ∈ matroidRankFlatFinsets N 2,
        ((A:ℚ)-matroidNonloopMass N L)*matroidRankTwoValue N k L := by
  dsimp only
  unfold matroidThroughRankTwoValue
  rw [matroidGlobalPoint_chord_sum N A B v k (fun P hP => hv P (Or.inl hP)),
    Finset.sum_congr rfl (fun L hL => matroidRankTwoValue_chord N L hL A B v k hv),
    Finset.sum_sub_distrib, matroidRankCover_global_incidence N 1]
  simp_rw [Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
  ring

/-- Exact telescoping cancellation from planes to lines on the actual ground. -/
theorem matroidThroughRankThreeValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 3 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    let m := (matroidNonloopMass N N.E.toFinset:ℚ)
    matroidThroughRankThreeValue N v = m/A*B + (m-A)*matroidThroughRankTwoValue N k -
      ∑ F ∈ matroidRankFlatFinsets N 3,
        ((A:ℚ)-matroidNonloopMass N F)*matroidRankThreeValue N k F := by
  dsimp only
  unfold matroidThroughRankThreeValue
  have hv2 G (hg : G ∈ matroidRankFlatFinsets N 1 ∨ G ∈ matroidRankFlatFinsets N 2) :=
    hg.elim (hv G 1 (by decide) (by decide)) (hv G 2 (by decide) (by decide))
  rw [matroidThroughRankTwoValue_chord N A B v k hv2,
    Finset.sum_congr rfl (fun F hF => matroidRankThreeValue_chord N F hF A B v k hv),
    Finset.sum_sub_distrib, matroidRankCover_global_incidence N 2]
  unfold matroidThroughRankTwoValue
  simp_rw [mul_add,Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
  ring

end
end DaisyRips
