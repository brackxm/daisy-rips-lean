/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.HyperplaneCap

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

theorem matroidFlatIncidenceValue_linear {α : Type*} [Fintype α]
    (N : Matroid α) (v w : ℕ → ℚ) (a b : ℚ) (F : Finset α) :
    matroidFlatIncidenceValue N (fun t => a*v t+b*w t) F =
      a*matroidFlatIncidenceValue N v F+b*matroidFlatIncidenceValue N w F := by
  simp only [matroidFlatIncidenceValue, matroidRemainderLinear, Polynomial.lsum,
    LinearMap.coe_mk, AddHom.coe_mk, Polynomial.sum_def, LinearMap.toSpanSingleton_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem matroidRankIncidenceSum_linear {α : Type*} [Fintype α]
    (N : Matroid α) (v w : ℕ → ℚ) (a b : ℚ) (d : ℕ) :
    matroidRankIncidenceSum N (fun t => a*v t+b*w t) d =
      a*matroidRankIncidenceSum N v d+b*matroidRankIncidenceSum N w d := by
  simp only [matroidRankIncidenceSum, matroidFlatIncidenceValue_linear,
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-- A nonnegative potential difference of the flat rank on its entire
mass grid gives a nonnegative spanning-support incidence. -/
theorem matroidFlatIncidenceValue_nonneg_of_delta {α : Type*} [Fintype α]
    (N : Matroid α) (r : ℕ) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N r)
    (v : ℕ → ℚ) (hΔ : ∀ z, z+r ≤ matroidNonloopMass N F → 0 ≤ matroidGridDelta v r z) :
    0 ≤ matroidFlatIncidenceValue N v F := by
  obtain ⟨hf, hr⟩ := (mem_matroidRankFlatFinsets N r F).mp hF
  apply matroidSupportTransform_value_nonneg N F hf
  simpa only [hr] using hΔ

/-- The scaled circuit coefficient at the largest hyperplane mass. -/
def matroidHyperplaneCapCoefficient {α : Type*} [Fintype α] (M : Matroid α) : ℚ :=
  (2:ℚ)^M✶.loops.toFinset.card *
    ((M.E.toFinset.card-M✶.loops.toFinset.card-matroidHyperplaneCap M✶-1).choose 3 : ℚ)

/-- The positive-rank face potential with the common hyperplane
exponential contribution removed. -/
def matroidHyperplaneCapPotential {α : Type*} [Fintype α] (M : Matroid α) (t : ℕ) : ℚ :=
  matroidFlatContribution M.E.toFinset.card (M✶.loops.toFinset.card+t) -
    matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card -
    matroidHyperplaneCapCoefficient M * matroidNonemptyChoice t

/-- The Boolean-to-matroid loss bound splits into incidence sums through
the hyperplane rank and one rank lower. -/
theorem matroidSphereLoss_rankIncidence_split {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (r : ℕ) (hr : M✶.eRank.toNat = r+1) (hpos : 0 < r) :
    matroidBooleanBeta M.E.toFinset.card -
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ≤
      matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card +
      matroidRankIncidenceSum M✶ (matroidHyperplaneCapPotential M) (r+1) +
      matroidHyperplaneCapCoefficient M * matroidRankIncidenceSum M✶ matroidNonemptyChoice r := by
  let n := M.E.toFinset.card
  let l := M✶.loops.toFinset.card
  let v := fun t => matroidFlatContribution n (l+t) - matroidFlatContribution n l
  let C := matroidHyperplaneCapCoefficient M
  have hcombine : (fun t => 1*matroidHyperplaneCapPotential M t+C*matroidNonemptyChoice t) = v := by
    funext t
    dsimp only [C, v, l, n, matroidHyperplaneCapPotential]
    ring
  have hlin := matroidRankIncidenceSum_linear M✶ (matroidHyperplaneCapPotential M)
    matroidNonemptyChoice 1 C (r+1)
  rw [hcombine, one_mul] at hlin
  have hsplit : matroidRankIncidenceSum M✶ matroidNonemptyChoice (r+1) =
      matroidRankIncidenceSum M✶ matroidNonemptyChoice r +
        ∑ F ∈ matroidRankFlatFinsets M✶ r,
          matroidFlatIncidenceValue M✶ matroidNonemptyChoice F := by
    simp only [matroidRankIncidenceSum, Finset.sum_range_succ]
  rw [hsplit, mul_add] at hlin
  have hdom :
      C*(∑ F ∈ matroidRankFlatFinsets M✶ r, matroidFlatIncidenceValue M✶ matroidNonemptyChoice F) ≤
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ r,
        ((n-F.card-1).choose 3:ℚ)*matroidFlatIncidenceValue M✶ matroidNonemptyChoice F) := by
    dsimp only [C, matroidHyperplaneCapCoefficient, l, n]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro F hF
    apply mul_le_mul_of_nonneg_right _ (matroidFlatIncidenceValue_exp_nonneg M✶ r hpos F hF)
    apply Nat.cast_le.mpr
    apply Nat.choose_le_choose
    have hmass := matroidFlat_mass_add_rank_gap_le_cap M✶ r r hr le_rfl F hF
    rw [matroidFlat_card_eq_loopMass M✶ F ((mem_matroidRankFlatFinsets M✶ r F).mp hF).1]
    omega
  have hs := matroidSphereCount_rankIncidence M r hr hpos
  change (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
    matroidBooleanBeta n - matroidFlatContribution n l - matroidRankIncidenceSum M✶ v (r+1) +
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ r,
        ((n-F.card-1).choose 3:ℚ)*matroidFlatIncidenceValue M✶ matroidNonemptyChoice F) at hs
  rw [hlin] at hs
  change matroidBooleanBeta n - (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ≤
    matroidFlatContribution n l + matroidRankIncidenceSum M✶ (matroidHyperplaneCapPotential M) (r+1) +
      C * matroidRankIncidenceSum M✶ matroidNonemptyChoice r
  linarith only [hs, hdom]

end
end DaisyRips
