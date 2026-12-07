/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.CapBridge.Certificate

/-! The finite-cap gap bounds follow by minimizing the bridge polynomials at the origin. -/

namespace DaisyRips

open CorankThreeBridgePoly

private def scalarGapsAtOrigin (A : ℕ) : List ℚ :=
  (List.range (A - 1)).map fun i => eval 0 0 (gapP A (i + 1))

/-- For caps eight through forty, the gap bound in normalized loss units is
the smallest bridge gap at zero loops and girth four over all positive
weights below the cap. Outside this range the function returns zero. -/
def corankThreePublishedGapConstant (A : ℕ) : ℚ :=
  if h : 8 ≤ A ∧ A ≤ 40 then
    (scalarGapsAtOrigin A).min (List.ne_nil_of_mem (by
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩))
  else 0

/-- The gap constant is the least bridge gap at the origin. -/
theorem corankThreePublishedGapConstant_isLeast (A : ℕ) (h₁ : 8 ≤ A) (h₂ : A ≤ 40) :
    IsLeast {q | ∃ a : ℕ, 0 < a ∧ a < A ∧ q = eval 0 0 (gapP A a)}
      (corankThreePublishedGapConstant A) := by
  constructor
  · have hmem : corankThreePublishedGapConstant A ∈ scalarGapsAtOrigin A := by
      rw [corankThreePublishedGapConstant, dite_eq_left ⟨h₁, h₂⟩]
      exact List.min_mem _
    obtain ⟨i, hi, hval⟩ := List.mem_map.mp hmem
    have hi' := List.mem_range.mp hi
    exact ⟨i + 1, by omega, by omega, hval.symm⟩
  · rintro q ⟨a, ha, haA, hq⟩
    rw [hq, corankThreePublishedGapConstant, dite_eq_left ⟨h₁, h₂⟩]
    exact List.min_le_of_mem
      (show eval 0 0 (gapP A a) ∈ scalarGapsAtOrigin A from
        List.mem_map.mpr ⟨a - 1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel ha]⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem capFortyCheck : CorankThreeBridgePoly.check 40 = true := by
  decide +kernel

private theorem finiteBridgeCheck (A : ℕ) (h₁ : 8 ≤ A) (h₂ : A ≤ 40) :
    CorankThreeBridgePoly.check A = true := by
  by_cases h : A < 40
  · exact corankThreeBridge_check A (by omega) h
  · have he : A = 40 := by omega
    subst A
    exact capFortyCheck

/-- The computed minimum is positive throughout the finite bridge range. -/
theorem corankThreePublishedGapConstant_pos (A : ℕ) (h₁ : 8 ≤ A) (h₂ : A ≤ 40) :
    0 < corankThreePublishedGapConstant A := by
  obtain ⟨a, ha, haA, hvalue⟩ := (corankThreePublishedGapConstant_isLeast A h₁ h₂).1
  obtain ⟨hnonneg, hpositive⟩ := check_gapP (finiteBridgeCheck A h₁ h₂) ha haA
  rw [hvalue]
  exact eval_pos 0 0 le_rfl le_rfl _ hnonneg hpositive

private theorem eval_ge_origin (ell u : ℚ) (hl : 0 ≤ ell) (hu : 0 ≤ u) (p : Poly)
    (hp : nonnegCoeffs p = true) : eval 0 0 p ≤ eval ell u p := by
  induction p with
  | nil => exact le_rfl
  | cons t p ih =>
    simp only [nonnegCoeffs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [eval]
    refine add_le_add ?_ (ih hp.2)
    unfold termEval
    have hl' : (0 : ℚ) ^ t.x ≤ ell ^ t.x := pow_le_pow_left₀ (by norm_num) hl t.x
    have hu' : (0 : ℚ) ^ t.y ≤ u ^ t.y := pow_le_pow_left₀ (by norm_num) hu t.y
    exact mul_le_mul (mul_le_mul_of_nonneg_left hl' hp.1) hu'
      (pow_nonneg (by norm_num) _) (mul_nonneg hp.1 (pow_nonneg hl _))

theorem corankThreePublishedGap_le_scalarGap (ell A u a : ℕ)
    (h₁ : 8 ≤ A) (h₂ : A ≤ 40) (ha : 0 < a) (haA : a < A) :
    corankThreePublishedGapConstant A ≤
      corankThreeUniformCandidateLoss A (u + 4) (corankThreeUniformC u)
        (corankThreeUniformQ ell A u 0) (corankThreeUniformQ ell A u 1) (corankThreeUniformQ ell A u 2) -
      corankThreeBridgeLoss ell A u a := by
  have hnon := (check_gapP (finiteBridgeCheck A h₁ h₂) ha haA).1
  rw [← corankThreeBridge_eval_gap ell A u a]
  have hlower : corankThreePublishedGapConstant A ≤ eval 0 0 (gapP A a) :=
    (corankThreePublishedGapConstant_isLeast A h₁ h₂).2 ⟨a, ha, haA, rfl⟩
  exact hlower.trans (eval_ge_origin ell u (by positivity) (by positivity) _ hnon)

theorem corankThreeBridgeK_ratio_through_forty (ell A u z b : ℕ)
    (h₁ : 8 ≤ A) (h₂ : A ≤ 40) (hz : 0 < z) (hzb : z ≤ b) (hb : b < A) :
    corankThreeBridgeK ell A u z / z ≤ corankThreeBridgeK ell A u b / b :=
  corankThreeBridgeK_ratio_of_check ell A u z b (finiteBridgeCheck A h₁ h₂) hz hzb hb

end DaisyRips
