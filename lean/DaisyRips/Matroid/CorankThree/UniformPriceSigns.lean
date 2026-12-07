/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformProperDefect
import DaisyRips.Matroid.CorankThree.UniformDensePrices

/-!
# Positivity of the uniform corank-three prices

The pair replacement cost is zero. Consequently the discounted price of
a pair other than two singletons is its normalized defect plus its
deviation from the reference price.
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private theorem weightedLineDelta_eq_zero_of_card_two {ι : Type*} (n ell : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hS : S.card = 2) :
    matroidWeightedLineDelta n ell S a = 0 := by
  unfold matroidWeightedLineDelta
  rw [← hS, Finset.powersetCard_self, Finset.sum_singleton, sub_self]

private theorem pairDefect_eq_neg_pairPotential {ι : Type*} [DecidableEq ι] (n ell A : ℕ) (a : ι → ℕ)
    (i j : ι) (hij : i ≠ j) :
    corankThreeUniformPriceDefect n ell A {i, j} a =
      -corankThreeUniformFullMassPair n ell A (a i) (a j) := by
  have hh := corankThreeUniform_normalizedCost_eq_pairs_add_defect n ell A {i, j} a
  have hz := weightedLineDelta_eq_zero_of_card_two n ell {i, j} a (Finset.card_pair hij)
  unfold matroidWeightedLineDelta at hh hz
  rw [hz, mul_zero, corankThreePairSum_eq_pair i j hij _
    (fun v w => corankThreeUniformFullMassPair_comm n ell A (a v) (a w))] at hh
  linarith only [hh]

private theorem pairDefect_eq_neg_fullMassPair (n ell A i j : ℕ) :
    corankThreeUniformPriceDefect n ell A ({false, true} : Finset Bool) (fun b => cond b j i) =
      -corankThreeUniformFullMassPair n ell A i j :=
  pairDefect_eq_neg_pairPotential n ell A (fun b => cond b j i) false true Bool.false_ne_true

private theorem nonsingletonPair_priceDefect_pos (ell A u i j : ℕ)
    (hA : 40 ≤ A) (hi : 2 ≤ i) (hj : 2 ≤ j) (hcap : i + j < A) :
    0 < corankThreeUniformPriceDefect (ell + A + u + 4) ell A
      ({false, true} : Finset Bool) (fun b => cond b j i) := by
  let C : Finset Bool := {false, true}
  let a (b : Bool) : ℕ := cond b j i
  have hs : ∑ b ∈ C, a b = i + j := by simp [C, a, Finset.sum_pair Bool.false_ne_true]
  have ha (b : Bool) (_ : b ∈ C) : 0 < a b := by cases b <;> simp [a] <;> omega
  have ho (b : Bool) (_ : b ∈ C) : a b + 2 ≤ i + j := by cases b <;> simp [a] <;> omega
  exact corankThreeUniform_priceDefect_pos_of_otherMass ell A u (i + j) C a hA hcap (by omega) hs ha ho

private theorem singletonPair_priceDefect_pos (ell A u w : ℕ)
    (hA : 40 ≤ A) (hw : 0 < w) (hcap : 1 + w < A) :
    0 < corankThreeUniformPriceDefect (ell + A + u + 4) ell A
      ({false, true} : Finset Bool) (fun b => cond b w 1) := by
  by_cases hw₂ : w ≤ 2
  · exact corankThreeUniform_smallPair_priceDefect_pos ell A u w hA hw hw₂
  have hh := corankThreeUniform_singletonPair_priceDefect_strict ell A u w hA (by omega) (by omega)
  have ha := corankThreeUniformSingletonAnchor_pos ell A u (by omega)
  have h := (show (0 : ℚ) ≤ corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A *
      (A - (w + 1) : ℕ) / 2 by positivity).trans_lt hh
  exact pos_of_mul_pos_right h (by positivity)

/-- Each pair of proper mass has negative full-cap pair potential,
including the pairs with weights `(1,1)` and `(1,2)`. -/
theorem corankThreeUniform_fullMassPair_neg_of_proper (ell A u i j : ℕ)
    (hA : 40 ≤ A) (hi : 0 < i) (hj : 0 < j) (hcap : i + j < A) :
    corankThreeUniformFullMassPair (ell + A + u + 4) ell A i j < 0 := by
  have hs (w : ℕ) (hw : 0 < w) (hc : 1 + w < A) :
      corankThreeUniformFullMassPair (ell + A + u + 4) ell A 1 w < 0 := by
    have h := singletonPair_priceDefect_pos ell A u w hA hw hc
    rw [pairDefect_eq_neg_fullMassPair] at h
    linarith only [h]
  by_cases hi₁ : i = 1
  · subst i
    exact hs j hj hcap
  by_cases hj₁ : j = 1
  · subst j
    rw [corankThreeUniformFullMassPair_comm _ ell A i 1]
    exact hs i hi (by omega)
  have h := nonsingletonPair_priceDefect_pos ell A u i j hA (by omega) (by omega) hcap
  rw [pairDefect_eq_neg_fullMassPair] at h
  linarith only [h]

/-- All smaller lines, including two-point lines, have strictly
positive defect with respect to the full-cap pair potentials. -/
theorem corankThreeUniform_priceDefect_pos_of_proper {ι : Type*} (ell A u s : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hsA : s < A)
    (hS : 2 ≤ S.card) (hs : ∑ i ∈ S, a i = s) (ha : ∀ i ∈ S, 0 < a i) :
    0 < corankThreeUniformPriceDefect (ell + A + u + 4) ell A S a := by
  by_cases hlong : 3 ≤ S.card
  · exact corankThreeUniform_priceDefect_pos ell A u s S a hA hsA hlong hs ha
  have hcard : S.card = 2 := by omega
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
  rw [Finset.sum_pair hij] at hs
  rw [pairDefect_eq_neg_pairPotential _ ell A a i j hij]
  exact neg_pos.mpr (corankThreeUniform_fullMassPair_neg_of_proper ell A u (a i) (a j) hA
    (ha i (by simp)) (ha j (by simp)) (by simpa only [hs] using hsA))

private theorem discountedPrice_pair_eq (n ell A i j : ℕ) (anchor theta : ℚ)
    (h : i ≠ 1 ∨ j ≠ 1) :
    corankThreeUniformDiscountedPrice n ell A anchor theta i j =
      (A.choose 2 : ℚ) * corankThreeUniformPriceDefect n ell A
        ({false, true} : Finset Bool) (fun b => cond b j i) +
      anchor * corankThreeUniformDiscountDeviation A theta i j := by
  let C : Finset Bool := {false, true}
  let a (b : Bool) : ℕ := cond b j i
  have hprice : corankThreePairSum C (fun v w => corankThreeUniformDiscountedPrice n ell A anchor theta (a v) (a w)) =
      corankThreeUniformDiscountedPrice n ell A anchor theta i j :=
    corankThreePairSum_eq_pair false true Bool.false_ne_true _
      (fun v w => corankThreeUniformDiscountedPrice_comm n ell A anchor theta (a v) (a w))
  have hdev : corankThreePairSum C (fun v w => corankThreeUniformDiscountDeviation A theta (a v) (a w)) =
      corankThreeUniformDiscountDeviation A theta i j :=
    corankThreePairSum_eq_pair false true Bool.false_ne_true _
      (fun v w => corankThreeUniformDiscountDeviation_comm A theta (a v) (a w))
  have hd : matroidWeightedLineDelta n ell C a = 0 :=
    weightedLineDelta_eq_zero_of_card_two n ell C a (Finset.card_pair Bool.false_ne_true)
  have hfilter : ((C.filter (fun v => a v = 1)).card.choose 2) = 0 := by
    rcases h with hi | hj
    · by_cases h : j = 1 <;> simp [C, a, hi, h, Finset.filter_insert, Finset.filter_singleton]
    · by_cases h : i = 1 <;> simp [C, a, hj, h, Finset.filter_insert, Finset.filter_singleton]
  have hh := corankThreeUniform_discountedPrice_slack_eq n ell A anchor theta C a
  unfold matroidWeightedLineDelta at hh hd
  rw [hprice, hdev, hfilter, hd] at hh
  simpa only [Nat.cast_zero, zero_mul, mul_zero, sub_zero] using hh

private theorem discountedPrice_eq_fullMassPrice_of_weight_le_two (n ell A i j : ℕ) (anchor theta : ℚ)
    (hi : i ≤ 2) (hj : j ≤ 2) :
    corankThreeUniformDiscountedPrice n ell A anchor theta i j =
      corankThreeUniformFullMassPrice n ell A anchor i j := by
  have hiW : i ∉ corankThreeUniformDiscountWeights :=
    fun h => by have := (corankThreeUniform_discountWeights_bounds 40 (by decide) i h).1; omega
  have hjW : j ∉ corankThreeUniformDiscountWeights :=
    fun h => by have := (corankThreeUniform_discountWeights_bounds 40 (by decide) j h).1; omega
  rw [corankThreeUniformDiscountedPrice_eq,
    corankThreeUniformDensePrice_eq_fullMassPrice _ _ _ _ _ _ _ (fun _ => hjW) (fun _ => hiW) (fun _ => hiW)]
  have h34 : ¬ ((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)) := by omega
  simp only [ite_eq_right h34, sub_zero]

private theorem discountedPrice_one_pos (ell A u j : ℕ) (theta : ℚ)
    (hA : 40 ≤ A) (hj : 0 < j) (hcap : 1 + j < A) :
    0 < corankThreeUniformDiscountedPrice (ell + A + u + 4) ell A
      (corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A) theta 1 j := by
  let n := ell + A + u + 4
  let anchor := corankThreeUniformSingletonAnchor n ell A
  have ha : 0 < anchor := corankThreeUniformSingletonAnchor_pos ell A u (by omega)
  change 0 < corankThreeUniformDiscountedPrice n ell A anchor theta 1 j
  by_cases h₁ : j = 1
  · subst j
    rw [discountedPrice_eq_fullMassPrice_of_weight_le_two _ _ _ _ _ _ _ (by decide) (by decide),
      corankThreeUniformFullMassPrice_one_one]
    exact ha
  by_cases h₂ : j = 2
  · subst j
    rw [discountedPrice_eq_fullMassPrice_of_weight_le_two _ _ _ _ _ _ _ (by decide) (by decide)]
    change 0 < corankThreeUniformFullMassPrice n ell A (corankThreeUniformSingletonAnchor n ell A) 1 2
    rw [corankThreeUniformFullMassPrice_one_two n ell A (by omega)]
    exact mul_pos ha (corankThreeUniform_mixedMultiplier_bounds A (by omega)).1
  have hR := corankThreeUniform_singletonPair_priceDefect_strict ell A u j hA (by omega) (by omega)
  have hdev := (corankThreeUniform_discountDeviation_one_weight_bounds A j theta hA (by omega)).1
  have hr : (A : ℚ) - j - 1 = ((A - (j + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_sub (show j + 1 ≤ A by omega), Nat.cast_add, Nat.cast_one]
    ring
  rw [hr] at hdev
  have hdev' := mul_le_mul_of_nonneg_left hdev ha.le
  rw [discountedPrice_pair_eq n ell A 1 j anchor theta (Or.inr h₁)]
  dsimp only [n, anchor] at hdev' ⊢
  linarith only [hR, hdev']

/-- Every resource that can occur on a long line has a strictly positive
discounted price at every cap of at least forty. -/
theorem corankThreeUniform_discountedPrice_pos (ell A u i j : ℕ) (theta : ℚ)
    (hA : 40 ≤ A) (hθ : theta ≤ (A : ℚ) - 1) (hi : 0 < i) (hj : 0 < j) (hcap : i + j < A) :
    0 < corankThreeUniformDiscountedPrice (ell + A + u + 4) ell A
      (corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A) theta i j := by
  by_cases hi₁ : i = 1
  · subst i
    exact discountedPrice_one_pos ell A u j theta hA hj hcap
  by_cases hj₁ : j = 1
  · subst j
    rw [corankThreeUniformDiscountedPrice_comm _ _ _ _ _ i 1]
    exact discountedPrice_one_pos ell A u i theta hA hi (by omega)
  let C : Finset Bool := {false, true}
  let a (b : Bool) : ℕ := cond b j i
  let n := ell + A + u + 4
  let anchor := corankThreeUniformSingletonAnchor n ell A
  have hR : 0 < corankThreeUniformPriceDefect n ell A C a :=
    nonsingletonPair_priceDefect_pos ell A u i j hA (by omega) (by omega) hcap
  have hdev := corankThreeUniform_discountDeviation_nonSingleton_nonneg A theta i j hA hθ
    (by omega) (by omega) hcap.le
  have hN : (0 : ℚ) < A.choose 2 := by exact_mod_cast Nat.choose_pos (show 2 ≤ A by omega)
  have ha₀ : 0 ≤ anchor := (corankThreeUniformSingletonAnchor_pos ell A u (by omega)).le
  change 0 < corankThreeUniformDiscountedPrice n ell A anchor theta i j
  rw [discountedPrice_pair_eq n ell A i j anchor theta (Or.inl hi₁)]
  exact add_pos_of_pos_of_nonneg (mul_pos hN hR) (mul_nonneg ha₀ hdev)

end
end DaisyRips
