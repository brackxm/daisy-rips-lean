/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformFullMassSlack

/-!
# Corank-three triangular prices at full mass

The adjustment to the reference prices has a pair sum determined entirely
by the numbers of double and heavier points.
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The adjustment to the reference price, per unit of singleton anchor. -/
def corankThreeUniformPriceAdjustment (A i j : ℕ) : ℚ :=
  let B := corankThreeUniformMixedMultiplier A
  let h := ((A / 2 : ℕ) : ℚ)
  if i = 1 ∧ j = 1 then 1
  else if i = 1 then -((A : ℚ) - j - 1) / 2 + (if j = 2 then B else 0)
  else if j = 1 then -((A : ℚ) - i - 1) / 2 + (if i = 2 then B else 0)
  else ((A : ℚ) - 1) * ((A : ℚ) - i - j) / 2 -
    (if i = 2 ∧ j = 2 then (A.choose 2 : ℚ) * (h - 2) / h
     else if i = 2 ∨ j = 2 then ((A : ℚ) - i - j) * B else 0)

/-- The corrected triangular price in terms of the reference price and the
singleton anchor. -/
def corankThreeUniformFullMassPrice (n ell A : ℕ) (anchor : ℚ) (i j : ℕ) : ℚ :=
  corankThreeUniformReferencePrice n ell A i j + anchor * corankThreeUniformPriceAdjustment A i j

/-- The anchor from the pattern with one double point and all remaining
points singletons, expressed using the reference prices. -/
def corankThreeUniformSingletonAnchor (n ell A : ℕ) : ℚ :=
  2 * corankThreeUniformReferencePrice n ell A 1 2 / ((A : ℚ) - 3)

/-- The anchor from the pattern with as many double points as possible. -/
def corankThreeUniformDoubleAnchor (n ell A : ℕ) : ℚ :=
  corankThreeUniformReferencePrice n ell A 2 2 +
    (2 * ((A % 2 : ℕ) : ℚ) / (((A / 2 : ℕ) : ℚ) - 1)) *
      corankThreeUniformReferencePrice n ell A 1 2

theorem corankThreeUniformFullMassPrice_comm (n ell A : ℕ) (anchor : ℚ) (i j : ℕ) :
    corankThreeUniformFullMassPrice n ell A anchor i j =
      corankThreeUniformFullMassPrice n ell A anchor j i := by
  unfold corankThreeUniformFullMassPrice corankThreeUniformReferencePrice
  rw [corankThreeUniformFullMassPair_comm n ell A j i]
  by_cases hi : i = 1 <;> by_cases hj : j = 1 <;>
    by_cases hi₂ : i = 2 <;> by_cases hj₂ : j = 2 <;>
    simp [corankThreeUniformPriceAdjustment, hi, hj, hi₂, hj₂, sub_right_comm]

@[simp] theorem corankThreeUniformFullMassPrice_one_one (n ell A : ℕ) (anchor : ℚ) :
    corankThreeUniformFullMassPrice n ell A anchor 1 1 = anchor := by
  simp [corankThreeUniformFullMassPrice, corankThreeUniformPriceAdjustment]

private theorem uniformSingletonAnchor_mul (n ell A : ℕ) (hA : 6 ≤ A) :
    corankThreeUniformSingletonAnchor n ell A * ((A : ℚ) - 3) =
      2 * corankThreeUniformReferencePrice n ell A 1 2 := by
  have hc : (3 : ℚ) < A := by exact_mod_cast (show 3 < A by omega)
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hc.ne')

/-- The anchor times the number of singleton pairs equals the required
price sum of the pattern with one double point. -/
theorem corankThreeUniformSingletonAnchor_mul_choose (n ell A : ℕ) (hA : 6 ≤ A) :
    (((A - 2).choose 2 : ℕ) : ℚ) * corankThreeUniformSingletonAnchor n ell A =
      ((A - 2 : ℕ) : ℚ) * corankThreeUniformReferencePrice n ell A 1 2 := by
  rw [Nat.cast_choose_two ℚ (A - 2), Nat.cast_sub (show 2 ≤ A by omega), Nat.cast_two]
  linear_combination ((A : ℚ) - 2) / 2 * uniformSingletonAnchor_mul n ell A hA

/-- The double-point anchor times the number of double pairs equals the
required price sum of the pattern with the maximum number of double points. -/
theorem corankThreeUniformDoubleAnchor_mul_choose (n ell A : ℕ) (hA : 6 ≤ A) :
    (((A / 2).choose 2 : ℕ) : ℚ) * corankThreeUniformDoubleAnchor n ell A =
      (((A / 2).choose 2 : ℕ) : ℚ) * corankThreeUniformReferencePrice n ell A 2 2 +
      ((A / 2 : ℕ) : ℚ) * ((A % 2 : ℕ) : ℚ) * corankThreeUniformReferencePrice n ell A 1 2 := by
  have hh : (1 : ℚ) < (A / 2 : ℕ) := by
    exact_mod_cast (show 1 < A / 2 by omega)
  unfold corankThreeUniformDoubleAnchor
  simp only [Nat.cast_choose_two ℚ (A / 2)]
  field_simp [sub_ne_zero.mpr hh.ne']

private theorem uniformDoubleAnchor_eq (n ell A : ℕ) (hA : 6 ≤ A) :
    corankThreeUniformDoubleAnchor n ell A = corankThreeUniformReferencePrice n ell A 2 2 +
      2 * ((A % 2 : ℕ) : ℚ) * corankThreeUniformSingletonAnchor n ell A := by
  have he := uniformSingletonAnchor_mul n ell A hA
  have hh : (1 : ℚ) < (A / 2 : ℕ) := by exact_mod_cast (show 1 < A / 2 by omega)
  have hc : (A : ℚ) = 2 * (A / 2 : ℕ) + (A % 2 : ℕ) := by
    exact_mod_cast (show A = 2 * (A / 2) + A % 2 by omega)
  unfold corankThreeUniformDoubleAnchor
  rcases Nat.mod_two_eq_zero_or_one A with hr | hr
  · simp [hr]
  · rw [hr] at hc ⊢
    push_cast at hc ⊢
    rw [hc] at he
    field_simp [sub_ne_zero.mpr hh.ne']
    linear_combination -he

/-- On a full-mass one/two-point pattern, subtracting the singleton and
double anchor charges leaves the quadratic residual for the mixed price. -/
theorem corankThreeUniform_oneTwo_residual (n ell A q : ℕ) (hA : 6 ≤ A) (hq : q ≤ A / 2) :
    let t := A - 2 * q
    (t : ℚ) * q * corankThreeUniformReferencePrice n ell A 1 2 +
        (q.choose 2 : ℚ) * corankThreeUniformReferencePrice n ell A 2 2 -
      (t.choose 2 : ℚ) * corankThreeUniformSingletonAnchor n ell A -
      (q.choose 2 : ℚ) * corankThreeUniformDoubleAnchor n ell A =
      (A.choose 2 : ℚ) / (A / 2 : ℕ) * corankThreeUniformSingletonAnchor n ell A *
        ((q : ℚ) - 1) * ((A / 2 : ℕ) - (q : ℚ)) := by
  have he : corankThreeUniformReferencePrice n ell A 1 2 =
      corankThreeUniformSingletonAnchor n ell A * ((A : ℚ) - 3) / 2 := by
    linarith only [uniformSingletonAnchor_mul n ell A hA]
  have hh : ((A / 2 : ℕ) : ℚ) ≠ 0 := by
    have hh' : (0 : ℚ) < (A / 2 : ℕ) := by exact_mod_cast (show 0 < A / 2 by omega)
    exact hh'.ne'
  have hc : (A : ℚ) = 2 * (A / 2 : ℕ) + (A % 2 : ℕ) := by
    exact_mod_cast (show A = 2 * (A / 2) + A % 2 by omega)
  dsimp only
  rw [he, uniformDoubleAnchor_eq n ell A hA, Nat.cast_choose_two ℚ q,
    Nat.cast_choose_two ℚ A, Nat.cast_choose_two ℚ (A - 2 * q),
    Nat.cast_sub (show 2 * q ≤ A by omega), Nat.cast_mul, Nat.cast_two]
  rcases Nat.mod_two_eq_zero_or_one A with hr | hr <;>
    rw [hr] at hc ⊢ <;> push_cast at hc ⊢ <;> rw [hc] <;> field_simp [hh] <;> ring

theorem corankThreeUniformFullMassPrice_one_two (n ell A : ℕ) (hA : 6 ≤ A) :
    corankThreeUniformFullMassPrice n ell A (corankThreeUniformSingletonAnchor n ell A) 1 2 =
      corankThreeUniformSingletonAnchor n ell A * corankThreeUniformMixedMultiplier A := by
  have he := uniformSingletonAnchor_mul n ell A hA
  simp [corankThreeUniformFullMassPrice, corankThreeUniformPriceAdjustment]
  linear_combination -he / 2

theorem corankThreeUniformFullMassPrice_two_two (n ell A : ℕ) (hA : 6 ≤ A) :
    corankThreeUniformFullMassPrice n ell A (corankThreeUniformSingletonAnchor n ell A) 2 2 =
      corankThreeUniformDoubleAnchor n ell A := by
  let h : ℚ := (A / 2 : ℕ)
  have he := uniformSingletonAnchor_mul n ell A hA
  have hh : (2 : ℚ) < h := by
    dsimp only [h]
    exact_mod_cast (show 2 < A / 2 by omega)
  have hh₀ : h ≠ 0 := by linarith
  have hh₁ : h - 1 ≠ 0 := by linarith
  have hdiv : (A : ℚ) = 2 * h + ((A % 2 : ℕ) : ℚ) := by
    dsimp only [h]
    exact_mod_cast (show A = 2 * (A / 2) + A % 2 by omega)
  simp only [corankThreeUniformFullMassPrice, corankThreeUniformPriceAdjustment,
    corankThreeUniformDoubleAnchor, Nat.reduceEqDiff, and_self, ite_false, ite_true,
    Nat.cast_ofNat, Nat.cast_choose_two ℚ A]
  change _ + corankThreeUniformSingletonAnchor n ell A *
      (((A : ℚ) - 1) * ((A : ℚ) - 2 - 2) / 2 -
        ((A : ℚ) * ((A : ℚ) - 1) / 2) * (h - 2) / h) =
    _ + (2 * ((A % 2 : ℕ) : ℚ) / (h - 1)) * corankThreeUniformReferencePrice n ell A 1 2
  rcases Nat.mod_two_eq_zero_or_one A with hp | hp <;>
    rw [hp] at hdiv ⊢ <;> push_cast at hdiv ⊢ <;>
    rw [hdiv] at he ⊢
  · field_simp [hh₀]
    ring
  · have ha : corankThreeUniformSingletonAnchor n ell A * (h - 1) =
        corankThreeUniformReferencePrice n ell A 1 2 := by linarith only [he]
    rw [← ha]
    field_simp [hh₀, hh₁]
    ring

/-- The singleton/heavier-point price satisfies the first triangular
equation when the pattern has full mass. -/
theorem corankThreeUniformFullMassPrice_one_weight (n ell A i : ℕ) (anchor : ℚ)
    (hi : 3 ≤ i) (hA : i ≤ A) :
    let t := A - i
    (t : ℚ) * corankThreeUniformFullMassPrice n ell A anchor 1 i +
      (t.choose 2 : ℚ) * anchor =
      (t : ℚ) * corankThreeUniformReferencePrice n ell A 1 i := by
  have hi₁ : i ≠ 1 := by omega
  have hi₂ : i ≠ 2 := by omega
  dsimp only
  rw [Nat.cast_choose_two ℚ (A - i), Nat.cast_sub hA]
  simp [corankThreeUniformFullMassPrice, corankThreeUniformPriceAdjustment, hi₁, hi₂]
  ring

/-- The price of a pair of nonsingletons other than two double points
satisfies the second triangular equation. -/
theorem corankThreeUniformFullMassPrice_weight_weight (n ell A i j : ℕ) (anchor : ℚ)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hij : ¬ (i = 2 ∧ j = 2)) (hA : i + j ≤ A) :
    let t := A - (i + j)
    corankThreeUniformFullMassPrice n ell A anchor i j + (t.choose 2 : ℚ) * anchor +
        (t : ℚ) * (corankThreeUniformFullMassPrice n ell A anchor 1 i +
          corankThreeUniformFullMassPrice n ell A anchor 1 j) =
      corankThreeUniformReferencePrice n ell A i j + (t : ℚ) *
        (corankThreeUniformReferencePrice n ell A 1 i + corankThreeUniformReferencePrice n ell A 1 j) := by
  have hi₁ : i ≠ 1 := by omega
  have hj₁ : j ≠ 1 := by omega
  dsimp only
  rw [Nat.cast_choose_two ℚ (A - (i + j)), Nat.cast_sub hA, Nat.cast_add]
  by_cases hi₂ : i = 2 <;> by_cases hj₂ : j = 2 <;>
    simp [corankThreeUniformFullMassPrice, corankThreeUniformPriceAdjustment,
      hi₁, hj₁, hi₂, hj₂] at * <;> ring

/-- The total adjustment on a full-mass line has a quadratic formula. -/
theorem corankThreeUniform_priceAdjustment_sum {ι : Type*} (A : ℕ) (S : Finset ι) (a : ι → ℕ)
    (hs : ∑ i ∈ S, a i = A) (ha : ∀ i ∈ S, 0 < a i) :
    corankThreePairSum S (fun i j => corankThreeUniformPriceAdjustment A (a i) (a j)) =
      corankThreeUniformFullMassSlack A (S.filter (fun i => a i = 2)).card
        (S.filter (fun i => 3 ≤ a i)).card := by
  let o (i : ι) : ℚ := if a i = 1 then 1 else 0
  let d (i : ι) : ℚ := if a i = 2 then 1 else 0
  let l (i : ι) : ℚ := if 3 ≤ a i then 1 else 0
  let k (i : ι) : ℚ := if 2 ≤ a i then 1 else 0
  let w (i : ι) : ℚ := k i * a i
  let v (i : ι) : ℚ := l i * a i
  let B := corankThreeUniformMixedMultiplier A
  let D := (A.choose 2 : ℚ) * (((A / 2 : ℕ) : ℚ) - 2) / (A / 2 : ℕ)
  let t : ℚ := (S.filter (fun i => a i = 1)).card
  let x : ℚ := (S.filter (fun i => a i = 2)).card
  let y : ℚ := (S.filter (fun i => 3 ≤ a i)).card
  -- Use an oriented polynomial so each correction can be summed as a product.
  let p (i j : ι) : ℚ :=
    o i * o j + (-((A : ℚ) - 1)) * (o i * k j) + o i * w j +
    ((A : ℚ) * (A - 1) / 2) * (k i * k j) + (-((A : ℚ) - 1)) * (w i * k j) +
    (2 * B) * (o i * d j) + (-D) * (d i * d j) +
    (-(2 * B * ((A : ℚ) - 2))) * (d i * l j) + (2 * B) * (d i * v j)
  have weightCases (i : ι) (hi : i ∈ S) : a i = 1 ∨ a i = 2 ∨ 3 ≤ a i := by
    have := ha i hi
    omega
  have he (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      corankThreeUniformPriceAdjustment A (a i) (a j) = (p i j + p j i) / 2 := by
    rcases weightCases i hi with hi | hi | hi <;>
      rcases weightCases j hj with hj | hj | hj <;>
      simp [corankThreeUniformPriceAdjustment, p, w, v, o, d, l, k, B, D, hi, hj,
        show 3 ≤ a i → a i ≠ 1 by omega, show 3 ≤ a j → a j ≠ 1 by omega,
        show 3 ≤ a i → a i ≠ 2 by omega, show 3 ≤ a j → a j ≠ 2 by omega,
        show 3 ≤ a i → 2 ≤ a i by omega, show 3 ≤ a j → 2 ≤ a j by omega] <;> ring
  have hsymm : corankThreePairSum S (fun i j => corankThreeUniformPriceAdjustment A (a i) (a j)) =
      corankThreePairSum S (fun i j => (p i j + p j i) / 2) := by
    unfold corankThreePairSum
    congr 1
    exact Finset.sum_congr rfl fun i hi =>
      Finset.sum_congr rfl fun j hj => he i j hi (Finset.mem_of_mem_erase hj)
  have ho : (∑ i ∈ S, o i) = t := by simp [o, t]
  have hd : (∑ i ∈ S, d i) = x := by simp [d, x]
  have hl : (∑ i ∈ S, l i) = y := by simp [l, y]
  have hk : (∑ i ∈ S, k i) = x + y := by
    have he (i : ι) (hi : i ∈ S) : k i = d i + l i := by
      rcases weightCases i hi with hi | hi | hi <;>
        simp [k, d, l, hi, show 3 ≤ a i → a i ≠ 2 by omega, show 3 ≤ a i → 2 ≤ a i by omega]
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, hd, hl]
  have hw : (∑ i ∈ S, w i) = (A : ℚ) - t := by
    have he (i : ι) : w i = (a i : ℚ) - o i := by
      by_cases hi : a i = 1
      · simp [w, k, o, hi]
      · by_cases hi' : 2 ≤ a i
        · simp [w, k, o, hi, hi']
        · have hz : a i = 0 := by omega
          simp [w, k, o, hz]
    rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_sub_distrib, ho, ← Nat.cast_sum, hs]
  have hv : (∑ i ∈ S, v i) = (A : ℚ) - t - 2 * x := by
    have he (i : ι) (hi : i ∈ S) : v i = w i - 2 * d i := by
      rcases weightCases i hi with hi | hi | hi <;>
        simp [v, w, l, k, d, hi, show 3 ≤ a i → a i ≠ 2 by omega, show 3 ≤ a i → 2 ≤ a i by omega]
    rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hd]
  have hdiag (i : ι) (hi : i ∈ S) :
      o i * o i = o i ∧ o i * k i = 0 ∧ o i * w i = 0 ∧
        k i * k i = k i ∧ w i * k i = w i ∧ o i * d i = 0 ∧
        d i * d i = d i ∧ d i * l i = 0 ∧ d i * v i = 0 := by
    rcases weightCases i hi with hi | hi | hi <;>
      simp [w, v, o, d, l, k, hi, show 3 ≤ a i → a i ≠ 1 by omega,
        show 3 ≤ a i → a i ≠ 2 by omega, show 3 ≤ a i → 2 ≤ a i by omega]
  rw [hsymm, corankThreePairSum_average_flip]
  dsimp only [p]
  simp only [corankThreePairSum_add, corankThreePairSum_mul_left, corankThreePairSum_prod]
  rw [Finset.sum_congr rfl (fun i hi => (hdiag i hi).1),
    Finset.sum_congr rfl (fun i hi => (hdiag i hi).2.1),
    Finset.sum_congr rfl (fun i hi => (hdiag i hi).2.2.1),
    Finset.sum_congr rfl (fun i hi => (hdiag i hi).2.2.2.1),
    Finset.sum_congr rfl (fun i hi => (hdiag i hi).2.2.2.2.1),
    Finset.sum_congr rfl (fun i hi => (hdiag i hi).2.2.2.2.2.1),
    Finset.sum_congr rfl (fun i hi => (hdiag i hi).2.2.2.2.2.2.1),
    Finset.sum_congr rfl (fun i hi => (hdiag i hi).2.2.2.2.2.2.2.1),
    Finset.sum_congr rfl (fun i hi => (hdiag i hi).2.2.2.2.2.2.2.2)]
  simp only [Finset.sum_const_zero, ho, hd, hl, hk, hw, hv]
  unfold corankThreeUniformFullMassSlack
  rw [Nat.cast_choose_two ℚ A, Nat.cast_choose_two ℚ (S.filter (fun i => a i = 2)).card]
  dsimp only [D, B, x, y]
  rw [Nat.cast_choose_two ℚ A]
  ring

/-- The sum of the triangular prices exceeds the full-mass requirement
by the singleton anchor times the slack quadratic. -/
theorem corankThreeUniform_fullMassPrice_sum {ι : Type*}
    (n ell A : ℕ) (anchor : ℚ) (S : Finset ι) (a : ι → ℕ)
    (hA : 0 < A) (hs : ∑ i ∈ S, a i = A) (ha : ∀ i ∈ S, 0 < a i)
    (hlt : ∀ i ∈ S, a i < A) :
    corankThreePairSum S (fun i j => corankThreeUniformFullMassPrice n ell A anchor (a i) (a j)) =
      ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) +
        anchor * corankThreeUniformFullMassSlack A (S.filter (fun i => a i = 2)).card
          (S.filter (fun i => 3 ≤ a i)).card := by
  unfold corankThreeUniformFullMassPrice
  rw [corankThreePairSum_add, corankThreePairSum_mul_left,
    corankThreeUniform_referencePrice_sum n ell A S a hs hA hlt,
    corankThreeUniform_priceAdjustment_sum A S a hs ha]

/-- Full-mass feasibility for the triangular prices when the singleton
anchor is nonnegative. -/
theorem corankThreeUniform_fullMassPrice_feasible {ι : Type*}
    (n ell A : ℕ) (anchor : ℚ) (S : Finset ι) (a : ι → ℕ)
    (hA : 6 ≤ A) (ha₀ : 0 ≤ anchor)
    (hs : ∑ i ∈ S, a i = A) (ha : ∀ i ∈ S, 0 < a i) (hlt : ∀ i ∈ S, a i < A) :
    ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
      (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) ≤
      corankThreePairSum S (fun i j => corankThreeUniformFullMassPrice n ell A anchor (a i) (a j)) := by
  let T := S.filter (fun i => a i = 2)
  have hx : T.card ≤ A / 2 := by
    have he : (∑ i ∈ T, a i) = T.card * 2 := by
      calc
        _ = ∑ _i ∈ T, (2 : ℕ) := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = _ := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
    have hle := Finset.sum_le_sum_of_subset (Finset.filter_subset (fun i => a i = 2) S)
      (f := a)
    change (∑ i ∈ T, a i) ≤ ∑ i ∈ S, a i at hle
    omega
  rw [corankThreeUniform_fullMassPrice_sum n ell A anchor S a (by omega) hs ha hlt]
  exact le_add_of_nonneg_right (mul_nonneg ha₀ (corankThreeUniform_fullMassSlack_nonneg A _ _ hA hx))

end
end DaisyRips
