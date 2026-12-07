/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformProperFeasibility
import DaisyRips.Matroid.CorankThree.UniformPriceSigns

open Finset
open scoped Classical

namespace DaisyRips

/-- The dense price vector with an arbitrary real discount on the mixed pair. -/
noncomputable def corankThreeUniformRealDiscountedPrice
    (n ell A : ℕ) (anchor : ℚ) (theta : ℝ) (i j : ℕ) : ℝ :=
  (corankThreeUniformDensePrice n ell A anchor corankThreeUniformDiscountWeights i j : ℝ) -
    (if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then (anchor : ℝ) * theta else 0)

theorem corankThreeUniformRealDiscountedPrice_rat (n ell A : ℕ) (anchor theta : ℚ) (i j : ℕ) :
    corankThreeUniformRealDiscountedPrice n ell A anchor theta i j =
      (corankThreeUniformDiscountedPrice n ell A anchor theta i j : ℝ) := by
  rw [corankThreeUniformDiscountedPrice_eq]
  unfold corankThreeUniformRealDiscountedPrice
  split <;> push_cast <;> rfl

private theorem realDiscountedPrice_ge_endpoint (ell A u i j : ℕ) (theta : ℝ)
    (hA : 40 ≤ A) (hθ : theta ≤ (A : ℝ) - 1) :
    let n := ell + A + u + 4
    let anchor := corankThreeUniformSingletonAnchor n ell A
    (corankThreeUniformDiscountedPrice n ell A anchor ((A : ℚ) - 1) i j : ℝ) ≤
      corankThreeUniformRealDiscountedPrice n ell A anchor theta i j := by
  dsimp only
  rw [← corankThreeUniformRealDiscountedPrice_rat]
  unfold corankThreeUniformRealDiscountedPrice
  have ha : (0 : ℝ) ≤ (corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A : ℝ) := by
    exact_mod_cast (corankThreeUniformSingletonAnchor_pos ell A u (by omega)).le
  push_cast
  split
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left hθ ha) _
  · exact le_rfl

theorem corankThreeUniform_realDiscountedPrice_pos (ell A u i j : ℕ) (theta : ℝ)
    (hA : 40 ≤ A) (hθ : theta ≤ (A : ℝ) - 1) (hi : 0 < i) (hj : 0 < j) (hcap : i + j < A) :
    let n := ell + A + u + 4
    0 < corankThreeUniformRealDiscountedPrice n ell A
      (corankThreeUniformSingletonAnchor n ell A) theta i j := by
  have hp := corankThreeUniform_discountedPrice_pos ell A u i j ((A : ℚ) - 1)
    hA le_rfl hi hj hcap
  exact lt_of_lt_of_le (Rat.cast_pos.mpr hp) (realDiscountedPrice_ge_endpoint ell A u i j theta hA hθ)

/-- Total real price over the unordered pairs of the weighted line. -/
noncomputable def corankThreeUniformRealDiscountedPriceSum {ι : Type*}
    (n ell A : ℕ) (anchor : ℚ) (theta : ℝ) (S : Finset ι) (a : ι → ℕ) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S.erase i, corankThreeUniformRealDiscountedPrice n ell A anchor theta (a i) (a j)) / 2

private theorem realDiscountedPriceSum_ge_endpoint {ι : Type*} (ell A u : ℕ) (theta : ℝ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hθ : theta ≤ (A : ℝ) - 1) :
    let n := ell + A + u + 4
    let anchor := corankThreeUniformSingletonAnchor n ell A
    (corankThreePairSum S (fun i j => corankThreeUniformDiscountedPrice n ell A anchor
        ((A : ℚ) - 1) (a i) (a j)) : ℝ) ≤
      corankThreeUniformRealDiscountedPriceSum n ell A anchor theta S a := by
  dsimp only [corankThreeUniformRealDiscountedPriceSum, corankThreePairSum]
  push_cast
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    realDiscountedPrice_ge_endpoint ell A u (a i) (a j) theta hA hθ) (by norm_num)

theorem corankThreeUniform_realDiscountedPrice_feasible {ι : Type*} (ell A u : ℕ) (theta : ℝ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hθ : theta ≤ (A : ℝ) - 1)
    (hs : ∑ i ∈ S, a i = A) (ha : ∀ i ∈ S, 0 < a i) (hlt : ∀ i ∈ S, a i < A) :
    let n := ell + A + u + 4
    (↑(((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a)) : ℝ) ≤
      corankThreeUniformRealDiscountedPriceSum n ell A
        (corankThreeUniformSingletonAnchor n ell A) theta S a := by
  have hp := corankThreeUniform_discountedPrice_feasible ell A u ((A : ℚ) - 1) S a
    hA le_rfl hs ha hlt
  exact le_trans (Rat.cast_le.mpr hp) (realDiscountedPriceSum_ge_endpoint ell A u theta S a hA hθ)

theorem corankThreeUniform_proper_realDiscountedPrice_strict {ι : Type*} (ell A u s : ℕ)
    (theta : ℝ) (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hsA : s < A)
    (hθ : theta ≤ (A : ℝ) - 1) (hS : 3 ≤ S.card) (hs : ∑ i ∈ S, a i = s)
    (ha : ∀ i ∈ S, 0 < a i) :
    let n := ell + A + u + 4
    (↑(((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a)) : ℝ) <
      corankThreeUniformRealDiscountedPriceSum n ell A
        (corankThreeUniformSingletonAnchor n ell A) theta S a := by
  have hp := corankThreeUniform_proper_discountedPrice_strict ell A u s ((A : ℚ) - 1) S a
    hA hsA le_rfl hS hs ha
  exact lt_of_lt_of_le (Rat.cast_lt.mpr hp) (realDiscountedPriceSum_ge_endpoint ell A u theta S a hA hθ)

/-- Real-variable bounds for the discounted pair prices and the uniform cubic. -/
theorem corankThreeUniform_realPriceAndCubicBounds.{u} {ι : Type u}
    (ell A gMinusFour : ℕ) (hA : 40 ≤ A) :
    let n := ell + A + gMinusFour + 4
    let anchor := corankThreeUniformSingletonAnchor n ell A
    (∀ theta : ℝ, theta ≤ (A : ℝ) - 1 →
      (∀ i j : ℕ, 0 < i → 0 < j → i + j < A →
        0 < corankThreeUniformRealDiscountedPrice n ell A anchor theta i j) ∧
      ∀ (S : Finset ι) (a : ι → ℕ),
        let required : ℝ := ↑(((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) *
          corankThreeUniformSingletonCost n ell A -
          (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a))
        let price := corankThreeUniformRealDiscountedPriceSum n ell A anchor theta S a
        ((∑ i ∈ S, a i = A) → (∀ i ∈ S, 0 < a i) → (∀ i ∈ S, a i < A) → required ≤ price) ∧
        (∀ s : ℕ, s < A → 3 ≤ S.card → (∑ i ∈ S, a i = s) →
          (∀ i ∈ S, 0 < a i) → required < price)) ∧
    (∀ x : ℝ, 0 ≤ x → 0 < corankThreeUniformRealQ ell A gMinusFour x) ∧
    StrictMonoOn (corankThreeUniformRealQ ell A gMinusFour) (Set.Ici 0) ∧
    AntitoneOn (fun x : ℝ => corankThreeUniformRealQ ell A gMinusFour x / ((A : ℝ) + 2 + x)^3)
      (Set.Ici 0) := by
  refine ⟨?_, fun _ hx => corankThreeUniformRealQ_pos ell A gMinusFour hA hx,
    corankThreeUniformRealQ_strictMonoOn ell A gMinusFour hA,
    corankThreeUniformRealQ_ratio_antitone ell A gMinusFour hA⟩
  intro theta hTheta
  refine ⟨fun i j hi hj hij =>
    corankThreeUniform_realDiscountedPrice_pos ell A gMinusFour i j theta hA hTheta hi hj hij, ?_⟩
  intro S a
  exact ⟨corankThreeUniform_realDiscountedPrice_feasible ell A gMinusFour theta S a hA hTheta,
    fun s hs hSize hMass hWeight =>
      corankThreeUniform_proper_realDiscountedPrice_strict ell A gMinusFour s theta S a
        hA hs hTheta hSize hMass hWeight⟩

end DaisyRips
