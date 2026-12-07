/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.AdjustedResourcePolynomials

/-! Interpretation of local price certificates with a singleton anchor adjustment. -/

open Finset
open scoped Classical

namespace DaisyRips.CorankThreeWeightedLine

open CorankThreeWeightedGap

/-- The checked prices with an anchor adjustment pay for the normalized line cost. -/
theorem anchoredPrice_line_bound {α : Type*} (A : ℕ) (hA : 3 ≤ A) {scaleFactor : ℚ}
    (hscale : 0 < scaleFactor)
    (adjustment : ℕ → ℕ → ℚ) (hcomm : ∀ i j, adjustment i j = adjustment j i)
    (hcheck : (anchoredLocalRows A scaleFactor adjustment).all integerCubicRow = true)
    (ell u : ℕ) (waivePrices : Bool)
    (S : Finset α) (a : α → ℕ) (hlen : 2 ≤ S.card)
    (hpos : ∀ i ∈ S, 0 < a i) (hcap : (∑ i ∈ S, a i) ≤ A)
    (hwaive : waivePrices = true → ∀ i ∈ S, a i = 1 ∨ a i = A - 1) :
    let n := ell + A + (u + 4)
    ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) *
        corankThreeUniformSingletonCost n ell A -
      corankThreePairSum S (fun i j => cappedResourcePrice A (fun ell u => anchoredPrice A ell u adjustment) ell u waivePrices (a i) (a j)) ≤
      (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) := by
  dsimp only
  let n := ell + A + (u + 4)
  have hc : corankThreeUniformSingletonCost n ell A < 0 := singletonCost_neg_of_anchoredRows A hA hscale hcheck ell u
  let raw := fun ell u => anchoredPrice A ell u adjustment
  have hr : ∀ l g i j, raw l g i j = raw l g j i := fun l g i j =>
    anchoredPrice_comm A l g adjustment hcomm i j
  refine line_bound_of_weighted_slack A ell u waivePrices S a hlen hpos hcap hwaive
    raw hc hr (anchoredPrice_pos A hA hscale hcheck ell u) ?_
  intro weights hlen' hpos' hm hsort hmixed
  have hs := anchoredSlack_nonneg A hA hscale hcheck ell u weights hlen' hpos' hm hsort hmixed
  let anchor := corankThreeUniformSingletonAnchor n ell A
  have hprice : ((weightPairs weights).map fun (i, j) => raw ell u i j).sum =
      ((weightPairs weights).map fun (i, j) => corankThreeUniformFullMassPrice n ell A anchor i j).sum +
        anchor * weightPairAdjustment adjustment weights := by
    unfold weightPairAdjustment
    rw [← List.sum_map_mul_left, ← List.sum_map_add]
    rfl
  rw [hprice]
  unfold anchoredSlack slack at hs
  linarith only [hs]

end DaisyRips.CorankThreeWeightedLine
