/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.WeightedLines

/-! Polynomial certificates for resource prices adjusted by a multiple of
the singleton anchor. -/

namespace DaisyRips.CorankThreeWeightedLine

open CorankThreeBridgePoly

def anchoredPrice (A ell u : ℕ) (adjustment : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  let n := ell + A + (u + 4)
  let a := corankThreeUniformSingletonAnchor n ell A
  corankThreeUniformFullMassPrice n ell A a i j + a * adjustment i j

theorem anchoredPrice_comm (A ell u : ℕ) (adjustment : ℕ → ℕ → ℚ)
    (h : ∀ i j, adjustment i j = adjustment j i) (i j : ℕ) :
    anchoredPrice A ell u adjustment i j = anchoredPrice A ell u adjustment j i := by
  simp only [anchoredPrice, corankThreeUniformFullMassPrice_comm _ _ _ _ i j, h i j]

/-- The extra price, in the same loop and girth parameters as the original price. -/
def priceIncrementP (A : ℕ) (adjustment : ℕ → ℕ → ℚ) (i j : ℕ) : Poly :=
  scale (adjustment i j) (priceP A 1 1)

theorem eval_priceIncrementP (A : ℕ) (hA : 3 ≤ A) (ell u : ℕ)
    (adjustment : ℕ → ℕ → ℚ) (i j : ℕ) :
    eval ell u (priceIncrementP A adjustment i j) =
      corankThreeUniformSingletonAnchor (ell + A + (u+4)) ell A * adjustment i j := by
  rw [priceIncrementP, eval_scale, eval_priceP A hA ell u 1 1 (by omega),
    corankThreeUniformFullMassPrice_one_one, mul_comm]

def anchoredPriceP (A : ℕ) (adjustment : ℕ → ℕ → ℚ) (i j : ℕ) : Poly :=
  add (priceP A i j) (priceIncrementP A adjustment i j)

theorem eval_anchoredPriceP (A : ℕ) (hA : 3 ≤ A) (ell u : ℕ)
    (adjustment : ℕ → ℕ → ℚ) (i j : ℕ) (hij : i + j ≤ A) :
    eval ell u (anchoredPriceP A adjustment i j) = anchoredPrice A ell u adjustment i j := by
  rw [anchoredPriceP, eval_add, eval_priceP A hA ell u i j hij, eval_priceIncrementP A hA]
  rfl

def weightPairAdjustment (adjustment : ℕ → ℕ → ℚ) (weights : List ℕ) : ℚ :=
  ((weightPairs weights).map fun (i, j) => adjustment i j).sum

def anchoredSlackP (A : ℕ) (adjustment : ℕ → ℕ → ℚ) (weights : List ℕ) : Poly :=
  add (slackP A weights) (scale (weightPairAdjustment adjustment weights) (priceP A 1 1))

def anchoredSlack (A ell u : ℕ) (adjustment : ℕ → ℕ → ℚ) (weights : List ℕ) : ℚ :=
  let anchor := corankThreeUniformSingletonAnchor (ell + A + (u+4)) ell A
  slack A ell u weights + anchor * weightPairAdjustment adjustment weights

theorem eval_anchoredSlackP (A : ℕ) (hA : 3 ≤ A) (ell u : ℕ)
    (adjustment : ℕ → ℕ → ℚ) (weights : List ℕ) (h : weights.sum ≤ A) :
    eval ell u (anchoredSlackP A adjustment weights) = anchoredSlack A ell u adjustment weights := by
  rw [anchoredSlackP, eval_add, eval_scale, eval_slackP A hA ell u weights h,
    eval_priceP A hA ell u 1 1 (by omega), corankThreeUniformFullMassPrice_one_one, mul_comm]
  rfl

def anchoredLocalRows (A : ℕ) (scaleFactor : ℚ) (adjustment : ℕ → ℕ → ℚ) : List Poly :=
  localRowsUsing A scaleFactor (anchoredPriceP A adjustment) (anchoredSlackP A adjustment)

theorem singletonCost_neg_of_anchoredRows (A : ℕ) (hA : 3 ≤ A) {scaleFactor : ℚ}
    {adjustment : ℕ → ℕ → ℚ} (hscale : 0 < scaleFactor)
    (hcheck : (anchoredLocalRows A scaleFactor adjustment).all integerCubicRow = true)
    (ell u : ℕ) : corankThreeUniformSingletonCost (ell + A + (u+4)) ell A < 0 :=
  singletonCost_neg_of_rows A hA hscale hcheck ell u

theorem anchoredPrice_pos (A : ℕ) (hA : 3 ≤ A) {scaleFactor : ℚ}
    {adjustment : ℕ → ℕ → ℚ} (hscale : 0 < scaleFactor)
    (hcheck : (anchoredLocalRows A scaleFactor adjustment).all integerCubicRow = true)
    (ell u i j : ℕ) (hi : 0 < i) (hij : i ≤ j) (hcap : i + j < A) :
    0 < anchoredPrice A ell u adjustment i j := by
  rw [← eval_anchoredPriceP A hA ell u adjustment i j hcap.le]
  exact eval_price_pos_of_rows hscale hcheck ell u (pair_mem_pairTypes A i j hi hij hcap)

theorem anchoredSlack_nonneg (A : ℕ) (hA : 3 ≤ A) {scaleFactor : ℚ}
    {adjustment : ℕ → ℕ → ℚ} (hscale : 0 < scaleFactor)
    (hcheck : (anchoredLocalRows A scaleFactor adjustment).all integerCubicRow = true)
    (ell u : ℕ) (weights : List ℕ) (hlen : 3 ≤ weights.length)
    (hpos : ∀ i ∈ weights, 0 < i) (hcap : weights.sum ≤ A) (hs : weights.Pairwise (· ≥ ·))
    (hmixed : ∃ i ∈ weights, 1 < i) :
    0 ≤ anchoredSlack A ell u adjustment weights := by
  rw [← eval_anchoredSlackP A hA ell u adjustment weights hcap]
  rcases eval_slack_eq_zero_or_pos_of_rows hscale hcheck
      (mem_mixedPatterns A hlen hpos hcap hs hmixed) with h | h
  · exact (h ell u).ge
  · exact (h ell u).le

end DaisyRips.CorankThreeWeightedLine
