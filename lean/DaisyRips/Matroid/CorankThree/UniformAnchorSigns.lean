/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformFullMassPrices
import DaisyRips.Certificates.CorankThree.Uniform.Cubic

/-!
# Positivity of the two uniform corank-three anchors

After shifting the cap to its first admissible value, quadratic lower
bounds on the exponential terms leave polynomials with positive
constant terms and nonnegative coefficients.
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private def anchorChooseThree (x : ℚ) : ℚ := x * (x - 1) * (x - 2) / 6

private def anchorKernel (ell A u z e : ℚ) : ℚ :=
  let n := ell + A + u + 4
  let t := ell + z
  e * ((2 * n - t - 3) * (t^2 - 4 * t * n + 9 * t + 4 * n^2 - 12 * n + 8))

private def anchorPoint (ell A u z e : ℚ) : ℚ :=
  anchorKernel ell A u z e - anchorKernel ell A u 0 1 -
    24 * (e - 1) * anchorChooseThree (u + 3)

private def anchorPair (ell A u i j ei ej : ℚ) : ℚ :=
  anchorKernel ell A u (i + j) (ei * ej) - anchorKernel ell A u i ei -
    anchorKernel ell A u j ej + anchorKernel ell A u 0 1 -
    24 * (ei - 1) * (ej - 1) * anchorChooseThree (A + u + 3 - i - j)

private theorem flatKernel_eq_anchorKernel (ell A u z : ℕ) :
    corankThreeUniformFlatKernel (ell + A + u + 4) ell z =
      anchorKernel ell A u z (2 ^ z) := by
  rw [corankThreeUniformFlatKernel_eq_cubic]
  simp only [anchorKernel, Nat.cast_add, Nat.cast_ofNat]

private theorem shiftedChooseThree_eq (ell A u z : ℕ) (hz : z ≤ A) :
    (((ell + A + u + 4 - ell - z - 1).choose 3 : ℕ) : ℚ) =
      anchorChooseThree ((A : ℚ) + u + 3 - z) := by
  rw [show ell + A + u + 4 - ell - z - 1 = A + u + 3 - z by omega,
    candidateChooseThreeCast, Nat.cast_sub (show z ≤ A + u + 3 by omega)]
  simp only [anchorChooseThree, Nat.cast_add, Nat.cast_ofNat]

private theorem scaledV_eq_anchorPoint (ell A u z : ℕ) :
    corankThreePriceScale ell * corankThreeUniformV (ell + A + u + 4) ell A z =
      anchorPoint ell A u z (2 ^ z) := by
  rw [corankThreeUniform_scaledV_eq_flatKernel, flatKernel_eq_anchorKernel,
    flatKernel_eq_anchorKernel, shiftedChooseThree_eq _ _ _ _ le_rfl]
  have he : (A : ℚ) + u + 3 - A = (u : ℚ) + 3 := by ring
  simp [anchorPoint, he]

private theorem pairTerm_eq_anchorPair (ell A u i j : ℕ) (hij : i + j ≤ A) :
    corankThreeUniformPairTerm (ell + A + u + 4) ell i j =
      anchorPair ell A u i j (2 ^ i) (2 ^ j) := by
  simp only [corankThreeUniformPairTerm_eq_flatKernel, flatKernel_eq_anchorKernel,
    shiftedChooseThree_eq ell A u (i + j) hij, anchorPair, Nat.cast_add, Nat.cast_zero,
    pow_add, pow_zero, sub_add_eq_sub_sub]

private theorem fullMassPair_eq_anchor (ell A u i j : ℕ) (hij : i + j ≤ A) :
    corankThreeUniformFullMassPair (ell + A + u + 4) ell A i j =
      anchorPair ell A u i j (2 ^ i) (2 ^ j) +
      (j : ℚ) * ((anchorPoint ell A u i (2 ^ i) - (i : ℚ) / A * anchorPoint ell A u A (2 ^ A)) /
        ((A : ℚ) - i)) +
      (i : ℚ) * ((anchorPoint ell A u j (2 ^ j) - (j : ℚ) / A * anchorPoint ell A u A (2 ^ A)) /
        ((A : ℚ) - j)) := by
  rw [corankThreeUniformFullMassPair, pairTerm_eq_anchorPair ell A u i j hij]
  have hJ (z : ℕ) :
      corankThreePriceScale ell * corankThreeUniformJ (ell + A + u + 4) ell A z =
      anchorPoint ell A u z (2 ^ z) - (z : ℚ) / A * anchorPoint ell A u A (2 ^ A) := by
    rw [corankThreeUniformJ, mul_sub, scaledV_eq_anchorPoint, mul_left_comm,
      scaledV_eq_anchorPoint]
  rw [← hJ i, ← hJ j]
  ring

private def singletonAnchorNumerator (ell A u e : ℚ) : ℚ :=
  -A * (A - 1) * (A - 2) * anchorPair ell A u 1 2 2 4 -
    A * (A - 1) * anchorPoint ell A u 2 4 -
    2 * A * (A - 2) * anchorPoint ell A u 1 2 +
    2 * (2 * A - 3) * anchorPoint ell A u A e

private theorem singletonAnchorNumerator_eq (ell A u : ℕ) (hA : 6 ≤ A) :
    ((A : ℚ) - 2) * ((A : ℚ) - 3) *
      corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A =
      singletonAnchorNumerator ell A u (2 ^ A) := by
  have hc : (5 : ℚ) < A := by exact_mod_cast (show 5 < A by omega)
  have hc₀ : (A : ℚ) ≠ 0 := by linarith
  have hc₁ : (A : ℚ) - 1 ≠ 0 := by linarith
  have hc₂ : (A : ℚ) - 2 ≠ 0 := by linarith
  have hc₃ : (A : ℚ) - 3 ≠ 0 := by linarith
  rw [corankThreeUniformSingletonAnchor, corankThreeUniformReferencePrice,
    fullMassPair_eq_anchor ell A u 1 2 (by omega), Nat.cast_choose_two ℚ A]
  norm_num [singletonAnchorNumerator]
  field_simp [hc₀, hc₁, hc₂, hc₃]
  ring

private def doubleAnchorNumerator (ell A u h r e : ℚ) : ℚ :=
  anchorPoint ell A u A e - h * anchorPoint ell A u 2 4 -
    r * anchorPoint ell A u 1 2 - h * (h - 1) / 2 * anchorPair ell A u 2 2 4 4 -
    h * r * anchorPair ell A u 1 2 2 4

private theorem doubleAnchorNumerator_eq (ell A u : ℕ) (hA : 6 ≤ A) :
    (((A / 2).choose 2 : ℕ) : ℚ) * corankThreeUniformDoubleAnchor (ell + A + u + 4) ell A =
      (A.choose 2 : ℚ) * doubleAnchorNumerator ell A u (A / 2 : ℕ) (A % 2 : ℕ) (2 ^ A) := by
  let h : ℚ := (A / 2 : ℕ)
  have hh : (2 : ℚ) < h := by
    dsimp only [h]
    exact_mod_cast (show 2 < A / 2 by omega)
  have hdiv : (A : ℚ) = 2 * h + ((A % 2 : ℕ) : ℚ) := by
    dsimp only [h]
    exact_mod_cast (show A = 2 * (A / 2) + A % 2 by omega)
  have hc : (5 : ℚ) < A := by exact_mod_cast (show 5 < A by omega)
  have hc₀ : (A : ℚ) ≠ 0 := by linarith
  have hc₁ : (A : ℚ) - 1 ≠ 0 := by linarith
  have hc₂ : (A : ℚ) - 2 ≠ 0 := by linarith
  rw [corankThreeUniformDoubleAnchor_mul_choose _ _ _ hA]
  simp only [corankThreeUniformReferencePrice, fullMassPair_eq_anchor ell A u 2 2 (by omega),
    fullMassPair_eq_anchor ell A u 1 2 (by omega), Nat.cast_choose_two ℚ (A / 2),
    doubleAnchorNumerator]
  norm_num
  dsimp only [h] at hdiv
  rcases Nat.mod_two_eq_zero_or_one A with hr | hr <;>
    rw [hr] at hdiv ⊢ <;> push_cast at hdiv ⊢ <;>
    field_simp [hc₀, hc₁, hc₂] <;> rw [hdiv] <;> ring

private theorem two_pow_lower_quadratic (t : ℕ) :
    (1 : ℚ) + (t : ℚ) / 2 + (t : ℚ)^2 / 2 ≤ 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [show (2 : ℚ) ^ (t + 1) = 2 ^ t * 2 from pow_succ _ _, Nat.cast_succ]
    have h : (0 : ℚ) ≤ (t : ℚ) * ((t : ℚ) - 1) := by
      cases t with
      | zero => simp
      | succ t =>
        rw [Nat.cast_succ, add_sub_cancel_right]
        positivity
    nlinarith only [ih, h]

private theorem four_pow_lower_quadratic (t : ℕ) : ((t : ℚ) + 1)^2 ≤ 4 ^ t := by
  have ht : (t : ℚ) + 1 ≤ 2 ^ t := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith only [ih, Nat.cast_nonneg (α := ℚ) t]
  calc
    _ ≤ ((2 : ℚ)^t)^2 := by gcongr
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

private theorem singletonNumerator_pos (ell u t s : ℚ)
    (hell : 0 ≤ ell) (hu : 0 ≤ u) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    0 < singletonAnchorNumerator ell (t + 6) u (64 * (1 + t / 2 + t^2 / 2 + s)) := by
  unfold singletonAnchorNumerator anchorPair anchorPoint anchorKernel anchorChooseThree
  ring_nf
  positivity

private theorem doubleNumerator_pos (ell u t s : ℚ) (r : Fin 2)
    (hell : 0 ≤ ell) (hu : 0 ≤ u) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    0 < doubleAnchorNumerator ell (2 * (3 + t) + r.val) u (3 + t) r.val
      ((2 : ℚ)^r.val * 64 * ((t + 1)^2 + s)) := by
  fin_cases r <;>
    simp only [Nat.cast_zero, Nat.cast_one, pow_zero, pow_one,
      doubleAnchorNumerator, anchorPair, anchorPoint, anchorKernel, anchorChooseThree] <;>
    ring_nf <;> positivity

/-- The singleton anchor is strictly positive for every cap at least six,
every loop count, and every girth at least four. -/
theorem corankThreeUniformSingletonAnchor_pos (ell A u : ℕ) (hA : 6 ≤ A) :
    0 < corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A := by
  let t := A - 6
  have hAnat : A = t + 6 := by dsimp only [t]; omega
  have hAcast : (A : ℚ) = (t : ℚ) + 6 := by exact_mod_cast hAnat
  have hpow : (2 : ℚ)^A = 64 * (2 : ℚ)^t := by rw [hAnat, pow_add]; norm_num; ring
  let P : ℚ := 1 + (t : ℚ) / 2 + (t : ℚ)^2 / 2
  have hP : P ≤ (2 : ℚ)^t := two_pow_lower_quadratic t
  have hp := singletonNumerator_pos (ell : ℚ) u t ((2 : ℚ)^t - P)
    (by positivity) (by positivity) (by positivity) (sub_nonneg.mpr hP)
  change 0 < singletonAnchorNumerator ell ((t : ℚ) + 6) u (64 * (P + (2^t - P))) at hp
  rw [add_sub_cancel, ← hpow, ← hAcast, ← singletonAnchorNumerator_eq ell A u hA] at hp
  have hA' : (6 : ℚ) ≤ A := by exact_mod_cast hA
  exact pos_of_mul_pos_right hp (mul_nonneg (by linarith) (by linarith))

/-- The double-point anchor is strictly positive for both parities of
every cap at least six. -/
theorem corankThreeUniformDoubleAnchor_pos (ell A u : ℕ) (hA : 6 ≤ A) :
    0 < corankThreeUniformDoubleAnchor (ell + A + u + 4) ell A := by
  let t := A / 2 - 3
  let r : Fin 2 := ⟨A % 2, Nat.mod_lt _ (by decide)⟩
  have hhnat : A / 2 = 3 + t := by dsimp only [t]; omega
  have hAnat : A = 2 * (3 + t) + r.val := by dsimp only [r]; omega
  have hhcast : ((A / 2 : ℕ) : ℚ) = 3 + (t : ℚ) := by exact_mod_cast hhnat
  have hAcast : (A : ℚ) = 2 * (3 + (t : ℚ)) + r.val := by exact_mod_cast hAnat
  have hpow : (2 : ℚ)^A = (2 : ℚ)^r.val * 64 * (4 : ℚ)^t := by
    rw [hAnat, pow_add, pow_mul]
    norm_num [pow_add]
    ring
  let P : ℚ := ((t : ℚ) + 1)^2
  have hP : P ≤ (4 : ℚ)^t := four_pow_lower_quadratic t
  have hp := doubleNumerator_pos (ell : ℚ) u t ((4 : ℚ)^t - P) r
    (by positivity) (by positivity) (by positivity) (sub_nonneg.mpr hP)
  change 0 < doubleAnchorNumerator ell (2 * (3 + (t : ℚ)) + r.val) u (3 + (t : ℚ)) r.val
      ((2 : ℚ)^r.val * 64 * (P + (4^t - P))) at hp
  rw [add_sub_cancel, ← hpow, ← hAcast, ← hhcast] at hp
  have hN : (0 : ℚ) < A.choose 2 := by exact_mod_cast Nat.choose_pos (show 2 ≤ A by omega)
  have he := mul_pos hN hp
  change 0 < (A.choose 2 : ℚ) * doubleAnchorNumerator ell A u (A / 2 : ℕ) (A % 2 : ℕ) (2 ^ A) at he
  rw [← doubleAnchorNumerator_eq ell A u hA] at he
  exact pos_of_mul_pos_right he (by positivity)

theorem corankThreeUniform_priceScale_mul_scale (ell : ℕ) :
    corankThreePriceScale ell * corankThreeUniformScale ell = 1 := by
  unfold corankThreePriceScale corankThreeUniformScale
  field_simp

/-- The normalized price potential agrees with the cubic potential used
in the uniform comparison. -/
theorem corankThreeUniform_scaledV_eq_Vnorm (ell A u z : ℕ) :
    corankThreePriceScale ell * corankThreeUniformV (ell + A + u + 4) ell A z =
      corankThreeUniformVnorm ell A u z := by
  rw [show ell + A + u + 4 = ell + A + (u + 4) by omega, corankThreeUniformV_eq, ← mul_assoc]
  rw [corankThreeUniform_priceScale_mul_scale, one_mul]

theorem corankThreeUniform_pairTerm_one_two_pos (ell A u : ℕ) (hA : 6 ≤ A) :
    0 < corankThreeUniformPairTerm (ell + A + u + 4) ell 1 2 := by
  let t : ℚ := (A : ℚ) + u
  have ht : (6 : ℚ) ≤ t := by
    have h : (6 : ℚ) ≤ A := by exact_mod_cast hA
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have he : corankThreeUniformPairTerm (ell + A + u + 4) ell 1 2 =
      3 * (ell : ℚ)^3 + (18 * t + 12) * (ell : ℚ)^2 + (36 * t^2 + 30 * t + 9) * ell +
        12 * t * (t^2 + 4 * t - 1) := by
    rw [pairTerm_eq_anchorPair ell A u 1 2 (by omega)]
    norm_num [anchorPair, anchorKernel, anchorChooseThree, t]
    ring
  have ht₀ : 0 < t := by linarith only [ht]
  have hpoly : 0 < t^2 + 4 * t - 1 := by nlinarith only [sq_nonneg t, ht]
  rw [he]
  positivity

private theorem singletonAnchor_upper_coefficient (A : ℚ) (hA : 40 ≤ A) :
    4 / (A * (A - 3)) * (1 / (A - 1) + 1 / (A - 2)) <
      44 / (5 * A^2 * (A - 1)) := by
  let D := 5 * A^2 * (A - 1) * (A - 2) * (A - 3)
  have h₀ : 0 < A := by linarith only [hA]
  have h₁ : 0 < A - 1 := by linarith only [hA]
  have h₂ : 0 < A - 2 := by linarith only [hA]
  have h₃ : 0 < A - 3 := by linarith only [hA]
  have hD : 0 < D := by dsimp only [D]; positivity
  have he₁ : 4 / (A * (A - 3)) * (1 / (A - 1) + 1 / (A - 2)) =
      20 * A * (2 * A - 3) / D := by
    dsimp only [D]
    field_simp [h₀.ne', h₁.ne', h₂.ne', h₃.ne']
    ring
  have he₂ : 44 / (5 * A^2 * (A - 1)) =
      44 * (A - 2) * (A - 3) / D := by
    dsimp only [D]
    field_simp [h₀.ne', h₁.ne', h₂.ne', h₃.ne']
  rw [he₁, he₂]
  apply div_lt_div_of_pos_right _ hD
  nlinarith only [mul_nonneg h₀.le (sub_nonneg.mpr hA)]

/-- The scale of the singleton anchor compared with the full-cap
potential. This is the bound used to pay the price corrections below
the cap. -/
theorem corankThreeUniform_singletonAnchor_upper (ell A u : ℕ) (hA : 40 ≤ A) :
    corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A / (A.choose 2 : ℚ) <
      44 * corankThreeUniformVnorm ell A u A / (5 * (A : ℚ)^2 * ((A : ℚ) - 1)) := by
  let n := ell + A + u + 4
  let V := corankThreeUniformVnorm ell A u
  let P := 1 / ((A : ℚ) - 1) + 1 / ((A : ℚ) - 2)
  have hA' : (40 : ℚ) ≤ A := by exact_mod_cast hA
  have h₀ : (0 : ℚ) < A := by linarith only [hA']
  have h₁ : (0 : ℚ) < (A : ℚ) - 1 := by linarith only [hA']
  have h₂ : (0 : ℚ) < (A : ℚ) - 2 := by linarith only [hA']
  have h₃ : (0 : ℚ) < (A : ℚ) - 3 := by linarith only [hA']
  have hN : (0 : ℚ) < A.choose 2 := by exact_mod_cast Nat.choose_pos (show 2 ≤ A by omega)
  have hV (z : ℕ) : anchorPoint ell A u z (2 ^ z) = V z := by
    rw [← scaledV_eq_anchorPoint, corankThreeUniform_scaledV_eq_Vnorm]
  have hH : corankThreeUniformFullMassPair n ell A 1 2 =
      corankThreeUniformPairTerm n ell 1 2 + 2 * (V 1 / ((A : ℚ) - 1)) + V 2 / ((A : ℚ) - 2) -
        (2 * V A / A) * P := by
    dsimp only [n]
    rw [fullMassPair_eq_anchor ell A u 1 2 (by omega), hV 1, hV 2, hV A,
      ← pairTerm_eq_anchorPair ell A u 1 2 (by omega)]
    dsimp only [P]
    simp only [Nat.cast_one, Nat.cast_two, one_mul]
    ring
  have hVA : 0 < V A := corankThreeUniformVnorm_pos ell A u A hA (by omega) le_rfl
  have hG := corankThreeUniform_pairTerm_one_two_pos ell A u (by omega)
  have hV₁ := corankThreeUniformVnorm_pos ell A u 1 hA (by norm_num) (by omega)
  have hV₂ := corankThreeUniformVnorm_pos ell A u 2 hA (by norm_num) (by omega)
  change 0 < corankThreeUniformPairTerm n ell 1 2 at hG
  change 0 < V 1 at hV₁
  change 0 < V 2 at hV₂
  have hL : -(2 * V A / A) * P ≤ corankThreeUniformFullMassPair n ell A 1 2 := by
    rw [hH]
    linarith only [hG, div_nonneg hV₁.le h₁.le, div_nonneg hV₂.le h₂.le]
  have ha : corankThreeUniformSingletonAnchor n ell A / (A.choose 2 : ℚ) =
      -(2 * corankThreeUniformFullMassPair n ell A 1 2) / ((A : ℚ) - 3) := by
    unfold corankThreeUniformSingletonAnchor corankThreeUniformReferencePrice
    norm_num
    field_simp [hN.ne', h₃.ne']
  rw [ha]
  calc
    _ ≤ (4 / ((A : ℚ) * ((A : ℚ) - 3)) * P) * V A := by
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_neg hL)
        (by decide : (0 : ℚ) ≤ 2)) h₃.le
      convert h using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring
    _ < (44 / (5 * (A : ℚ)^2 * ((A : ℚ) - 1))) * V A :=
      mul_lt_mul_of_pos_right (singletonAnchor_upper_coefficient A hA') hVA
    _ = _ := by ring

/-- The full-mass triangular prices satisfy every full-mass
requirement, with the singleton anchor of the one-double-point pattern. -/
theorem corankThreeUniform_fullMassPrice_feasible_of_cap {ι : Type*}
    (ell A u : ℕ) (S : Finset ι) (a : ι → ℕ)
    (hA : 6 ≤ A) (hs : ∑ i ∈ S, a i = A)
    (ha : ∀ i ∈ S, 0 < a i) (hlt : ∀ i ∈ S, a i < A) :
    let n := ell + A + u + 4
    ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
      (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) ≤
      corankThreePairSum S (fun i j => corankThreeUniformFullMassPrice n ell A
        (corankThreeUniformSingletonAnchor n ell A) (a i) (a j)) :=
  corankThreeUniform_fullMassPrice_feasible _ ell A _ S a hA
    (corankThreeUniformSingletonAnchor_pos ell A u hA).le hs ha hlt

end
end DaisyRips
