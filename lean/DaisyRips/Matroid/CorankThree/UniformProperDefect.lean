/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformAnchorSigns
import DaisyRips.Certificates.CorankThree.Uniform.Local

/-!
# Quantitative defect below the corank-three uniform cap

Close to the cap, the defect pays for adding the missing singleton
points. Far below the cap, it pays a fixed fraction of the weighted
product of the distinct pairs.
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The ordered sum of distinct-pair weight products. -/
def corankThreeUniformMassProduct {ι : Type*} (s : ℕ) (S : Finset ι) (a : ι → ℕ) : ℚ :=
  (s : ℚ)^2 - ∑ i ∈ S, (a i : ℚ)^2

/-- The charge obtained by comparing each point's other mass with the
remaining space at the cap. -/
def corankThreeUniformPointCharge {ι : Type*} (A s : ℕ) (S : Finset ι) (a : ι → ℕ) : ℚ :=
  ∑ i ∈ S, (a i : ℚ) * ((s : ℚ) - a i) / ((A : ℚ) - a i)

theorem corankThreeUniform_massProduct_eq_pairSum {ι : Type*} (s : ℕ) (S : Finset ι) (a : ι → ℕ)
    (hs : ∑ i ∈ S, a i = s) :
    corankThreeUniformMassProduct s S a =
      2 * corankThreePairSum S (fun i j => (a i : ℚ) * a j) := by
  rw [corankThreePairSum_prod]
  have hsum : (∑ i ∈ S, (a i : ℚ)) = s := by exact_mod_cast hs
  rw [hsum]
  simp only [corankThreeUniformMassProduct, pow_two]
  ring

theorem corankThreeUniform_massProduct_nonneg {ι : Type*} (s : ℕ) (S : Finset ι) (a : ι → ℕ)
    (hs : ∑ i ∈ S, a i = s) : 0 ≤ corankThreeUniformMassProduct s S a := by
  rw [corankThreeUniform_massProduct_eq_pairSum s S a hs]
  unfold corankThreePairSum
  positivity

private theorem otherMass_ge {ι : Type*} (S : Finset ι) (a : ι → ℕ) (s k : ℕ)
    (hS : k + 1 ≤ S.card) (hs : ∑ i ∈ S, a i = s) (ha : ∀ i ∈ S, 0 < a i)
    {i : ι} (hi : i ∈ S) : a i + k ≤ s := by
  have hc : k ≤ (S.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  have hle : (S.erase i).card ≤ ∑ j ∈ S.erase i, a j := by
    simpa using Finset.sum_le_sum (s := S.erase i) (f := fun _ => 1) (g := a)
      (fun j hj => ha j (Finset.mem_of_mem_erase hj))
  have he := Finset.add_sum_erase S a hi
  omega

private theorem pointCharge_ge_massProduct {ι : Type*} (A s : ℕ) (S : Finset ι) (a : ι → ℕ)
    (hs : ∑ i ∈ S, a i = s) (ha : ∀ i ∈ S, a i < A) :
    corankThreeUniformMassProduct s S a / A ≤ corankThreeUniformPointCharge A s S a := by
  have hsum : (∑ i ∈ S, (a i : ℚ)) = s := by exact_mod_cast hs
  have he : corankThreeUniformMassProduct s S a = ∑ i ∈ S, (a i : ℚ) * ((s : ℚ) - a i) := by
    simp only [corankThreeUniformMassProduct, mul_sub, sum_sub_distrib, ← sum_mul, hsum, pow_two]
  rw [he, Finset.sum_div]
  unfold corankThreeUniformPointCharge
  apply Finset.sum_le_sum
  intro i hi
  have hlt : (a i : ℚ) < A := by exact_mod_cast ha i hi
  have his : (a i : ℚ) ≤ s := by
    exact_mod_cast (show a i ≤ s from hs ▸ Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi)
  exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr his))
    (sub_pos.mpr hlt) (by linarith [show (0 : ℚ) ≤ a i by positivity])

private theorem priceDefect_lower_with_sum {ι : Type*} (ell A u s : ℕ) (S : Finset ι) (a : ι → ℕ)
    (hA : 0 < A) (hsA : s ≤ A) (hs : ∑ i ∈ S, a i = s) (hlt : ∀ i ∈ S, a i < A) :
    let V := corankThreeUniformVnorm ell A u
    V A / A * corankThreeUniformPointCharge A s S a - V s +
        ((A : ℚ) - s) * (∑ i ∈ S, V (a i) / ((A : ℚ) - a i)) ≤
      corankThreeUniformPriceDefect (ell + A + u + 4) ell A S a := by
  let n := ell + A + u + 4
  have h := corankThreeUniform_priceDefect_eq n ell A s S a hs hA hlt
  dsimp only [n] at h
  simp only [corankThreeUniform_scaledV_eq_Vnorm] at h
  rw [h]
  have ht : ((n - ell - A - 1).choose 3 : ℚ) ≤ ((n - ell - s - 1).choose 3 : ℚ) := by
    exact_mod_cast Nat.choose_le_choose 3 (show n - ell - A - 1 ≤ n - ell - s - 1 by omega)
  have hσ := corankThreeUniform_sigma_nonneg S a
  rw [hs] at hσ
  have hc := mul_nonneg (mul_nonneg (by decide : (0 : ℚ) ≤ 24) (sub_nonneg.mpr ht)) hσ
  dsimp only [n] at hc
  unfold corankThreeUniformPointCharge
  exact le_add_of_nonneg_right hc

private theorem priceDefect_lower {ι : Type*} (ell A u s : ℕ) (S : Finset ι) (a : ι → ℕ)
    (hA : 40 ≤ A) (hsA : s ≤ A) (hs : ∑ i ∈ S, a i = s)
    (ha : ∀ i ∈ S, 0 < a i) (hlt : ∀ i ∈ S, a i < A) :
    corankThreeUniformVnorm ell A u A / A * corankThreeUniformPointCharge A s S a -
        corankThreeUniformVnorm ell A u s ≤
      corankThreeUniformPriceDefect (ell + A + u + 4) ell A S a := by
  have hv : 0 ≤ ((A : ℚ) - s) * ∑ i ∈ S, corankThreeUniformVnorm ell A u (a i) / ((A : ℚ) - a i) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hsA)) (Finset.sum_nonneg fun i hi =>
      div_nonneg (corankThreeUniformVnorm_pos ell A u _ hA (ha i hi) (hlt i hi).le).le
        (sub_nonneg.mpr (by exact_mod_cast (hlt i hi).le)))
  exact (le_add_of_nonneg_right hv).trans (priceDefect_lower_with_sum ell A u s S a (by omega) hsA hs hlt)

private theorem nearDefect_scalar (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 10) :
    44 * (r : ℚ) / (5 * 40 * 39) <
      2 * (1 - (r : ℚ) / 40) / ((r : ℚ) + 2) - (1 + (r : ℚ) / 42)^3 / (2 : ℚ)^r := by
  interval_cases r <;> norm_num

private theorem near_priceDefect_strict_of_otherMass {ι : Type*} (ell A u s : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hsA : s < A) (hr : A - s ≤ 10)
    (hs : ∑ i ∈ S, a i = s) (ha : ∀ i ∈ S, 0 < a i) (hother : ∀ i ∈ S, a i + 2 ≤ s) :
    corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A * (A - s : ℕ) * A <
      (A.choose 2 : ℚ) * corankThreeUniformPriceDefect (ell + A + u + 4) ell A S a := by
  let r := A - s
  let n := ell + A + u + 4
  let V := corankThreeUniformVnorm ell A u
  let P := corankThreeUniformPointCharge A s S a
  let R := corankThreeUniformPriceDefect n ell A S a
  let anchor := corankThreeUniformSingletonAnchor n ell A
  let N : ℚ := A.choose 2
  have hposA : (0 : ℚ) < A := by exact_mod_cast (show 0 < A by omega)
  have hA' : (40 : ℚ) ≤ A := by exact_mod_cast hA
  have hA₁ : (39 : ℚ) ≤ (A : ℚ) - 1 := by linarith only [hA']
  have hr₀ : 0 < r := by dsimp only [r]; omega
  have hAr : A = s + r := by dsimp only [r]; omega
  have hAr' : (A : ℚ) = (s : ℚ) + r := by exact_mod_cast hAr
  have hlt (i : ι) (hi : i ∈ S) : a i < A := by have := hother i hi; omega
  have hVA : 0 < V A := corankThreeUniformVnorm_pos ell A u A hA (by omega) le_rfl
  have hR : V A / A * P - V s ≤ R := priceDefect_lower ell A u s S a hA hsA.le hs ha hlt
  have hP : (2 : ℚ) * s / ((r : ℚ) + 2) ≤ P := corankThreeUniform_pointCharge_lower A s r 2 S a
    hAr (by decide) hs hother
  have hratio : 1 - (r : ℚ) / 40 ≤ (s : ℚ) / A := by
    have h := div_le_div_of_nonneg_left (show (0 : ℚ) ≤ r by positivity) (by decide : (0 : ℚ) < 40) hA'
    have he : (s : ℚ) / A = 1 - (r : ℚ) / A := by
      field_simp [hposA.ne']
      linarith only [hAr']
    rw [he]
    linarith only [h]
  have hsupply : V A * (2 * (1 - (r : ℚ) / 40) / ((r : ℚ) + 2)) ≤ V A / A * P := by
    calc
      _ ≤ V A * (2 * ((s : ℚ) / A) / ((r : ℚ) + 2)) := by gcongr
      _ = V A / A * (2 * s / ((r : ℚ) + 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (div_nonneg hVA.le hposA.le)
  have hV : V s ≤ ((1 + (r : ℚ) / 42)^3 / (2 : ℚ)^r) * V A := by
    have h := corankThreeUniformVnorm_mass_deficit_upper ell A u r hA (by dsimp only [r]; omega)
    rw [show A - r = s by omega] at h
    apply h.trans
    have h₄₂ : (42 : ℚ) ≤ (A : ℚ) + 2 := by linarith only [hA']
    gcongr
  have hscale : anchor / N <
      44 * V A / (5 * (A : ℚ)^2 * ((A : ℚ) - 1)) :=
    corankThreeUniform_singletonAnchor_upper ell A u hA
  have hcharge : anchor / N * r * A <
      V A * (44 * (r : ℚ) / (5 * 40 * 39)) := by
    have hr' : (0 : ℚ) < r := by exact_mod_cast hr₀
    calc
      _ < (44 * V A / (5 * (A : ℚ)^2 * ((A : ℚ) - 1))) * r * A :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hscale hr') hposA
      _ = (44 * V A * r) / (5 * (A : ℚ) * ((A : ℚ) - 1)) := by
        field_simp [hposA.ne', show (A : ℚ) - 1 ≠ 0 by linarith]
      _ ≤ (44 * V A * r) / (5 * 40 * 39) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        gcongr
      _ = _ := by ring
  have hscalar := mul_lt_mul_of_pos_left (nearDefect_scalar r (by omega) hr) hVA
  have hgood : anchor / N * r * A < R := by nlinarith only [hR, hsupply, hV, hscalar, hcharge]
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast Nat.choose_pos (show 2 ≤ A by omega)
  have h := mul_lt_mul_of_pos_left hgood hN
  have hcancel : N * (anchor / N * r * A) = anchor * r * A := by
    field_simp [hN.ne']
  rw [hcancel] at h
  exact h

/-- When at most ten singleton weights are missing, the defect is
strictly larger than the maximum padding charge. -/
theorem corankThreeUniform_near_priceDefect_strict {ι : Type*} (ell A u s : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hsA : s < A) (hr : A - s ≤ 10)
    (hS : 3 ≤ S.card) (hs : ∑ i ∈ S, a i = s) (ha : ∀ i ∈ S, 0 < a i) :
    corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A * (A - s : ℕ) * A <
      (A.choose 2 : ℚ) * corankThreeUniformPriceDefect (ell + A + u + 4) ell A S a := by
  exact near_priceDefect_strict_of_otherMass ell A u s S a hA hsA hr hs ha
    (fun _ hi => otherMass_ge S a s 2 hS hs ha hi)

private theorem farDefect_scalar (r : ℕ) (hr : 11 ≤ r) :
    (8 : ℚ) / (2 : ℚ)^r ≤ 18 / (25 * ((r : ℚ) + 2) * ((r : ℚ) + 3)) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [show (2 : ℚ) ^ (r + 1) = 2 ^ r * 2 from pow_succ _ _, Nat.cast_succ]
    have h : (0 : ℚ) ≤ r := by positivity
    nlinarith only [ih, h, sq_nonneg (r : ℚ)]

private theorem far_priceDefect_strict_of_tail {ι : Type*} (ell A u s k m : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hsA : s < A) (hk : 0 < k) (hm : 0 < m)
    (hms : m ≤ s) (hs : ∑ i ∈ S, a i = s) (ha : ∀ i ∈ S, 0 < a i)
    (hother : ∀ i ∈ S, a i + k ≤ s)
    (htail : let r := ((A - s : ℕ) : ℚ)
      (8 : ℚ) / (2 : ℚ)^(A - s) ≤ (3 / 25 : ℚ) * ((k : ℚ) * m / ((r + k) * (r + m)))) :
    (22 / 25 : ℚ) * corankThreeUniformVnorm ell A u A / (A : ℚ)^2 *
        corankThreeUniformMassProduct s S a <
      corankThreeUniformPriceDefect (ell + A + u + 4) ell A S a := by
  let r := A - s
  let V := corankThreeUniformVnorm ell A u
  let P := corankThreeUniformPointCharge A s S a
  let D := corankThreeUniformMassProduct s S a
  let R := corankThreeUniformPriceDefect (ell + A + u + 4) ell A S a
  have hposA : (0 : ℚ) < A := by exact_mod_cast (show 0 < A by omega)
  have hAr : A = s + r := by dsimp only [r]; omega
  have hAr' : (A : ℚ) = (s : ℚ) + r := by exact_mod_cast hAr
  have hlt (i : ι) (hi : i ∈ S) : a i < A := by have := hother i hi; omega
  have hms' : (m : ℚ) ≤ s := by exact_mod_cast hms
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have hmpos : (0 : ℚ) < m := by exact_mod_cast hm
  have hr₀ : (0 : ℚ) ≤ r := by positivity
  have hVA : 0 < V A := corankThreeUniformVnorm_pos ell A u A hA (by omega) le_rfl
  have hR : V A / A * P - V s ≤ R := priceDefect_lower ell A u s S a hA hsA.le hs ha hlt
  have hP : (k : ℚ) * s / ((r : ℚ) + k) ≤ P := corankThreeUniform_pointCharge_lower A s r k S a
    hAr hk hs hother
  have hD : D / A ≤ P := pointCharge_ge_massProduct A s S a hs hlt
  have hsratio : (m : ℚ) / ((r : ℚ) + m) ≤ (s : ℚ) / A := by
    apply (div_le_div_iff₀ (by positivity) hposA).mpr
    rw [hAr']
    nlinarith only [mul_nonneg hr₀ (sub_nonneg.mpr hms')]
  have hcharge : (k : ℚ) * m / (((r : ℚ) + k) * ((r : ℚ) + m)) ≤ P / A := by
    calc
      _ = ((k : ℚ) * ((m : ℚ) / ((r : ℚ) + m))) / ((r : ℚ) + k) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ ((k : ℚ) * ((s : ℚ) / A)) / ((r : ℚ) + k) := by gcongr
      _ = ((k : ℚ) * s / ((r : ℚ) + k)) / A := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hP hposA.le
  have hV : V s < ((8 : ℚ) / (2 : ℚ)^r) * V A := by
    have h := corankThreeUniformVnorm_mass_deficit_upper ell A u r hA (by dsimp only [r]; omega)
    rw [show A - r = s by omega] at h
    apply h.trans_lt
    apply mul_lt_mul_of_pos_right _ hVA
    apply div_lt_div_of_pos_right _ (by positivity)
    have hratio : (r : ℚ) / ((A : ℚ) + 2) < 1 := by
      apply (div_lt_one (by positivity)).mpr
      linarith only [hAr', hms', hmpos]
    calc
      _ < (2 : ℚ)^3 := by gcongr; linarith only [hratio]
      _ = _ := by norm_num
  have hpay : V s < (3 / 25 : ℚ) * (V A / A * P) := by
    calc
      _ < ((8 : ℚ) / (2 : ℚ)^r) * V A := hV
      _ ≤ ((3 / 25 : ℚ) * ((k : ℚ) * m / (((r : ℚ) + k) * ((r : ℚ) + m)))) * V A :=
        mul_le_mul_of_nonneg_right htail hVA.le
      _ ≤ (3 / 25 : ℚ) * (P / A) * V A := by gcongr
      _ = _ := by ring
  calc
    _ = ((22 / 25 : ℚ) * (V A / A)) * (D / A) := by
      simp only [pow_two, div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ ((22 / 25 : ℚ) * (V A / A)) * P :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ < R := by nlinarith only [hR, hpay]

/-- Far below the cap the defect retains a strict fraction of the
weighted distinct-pair budget, uniformly in girth and loop count. -/
theorem corankThreeUniform_far_priceDefect_strict {ι : Type*} (ell A u s : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hsA : s < A) (hr : 11 ≤ A - s)
    (hS : 3 ≤ S.card) (hs : ∑ i ∈ S, a i = s) (ha : ∀ i ∈ S, 0 < a i) :
    (22 / 25 : ℚ) * corankThreeUniformVnorm ell A u A / (A : ℚ)^2 *
        corankThreeUniformMassProduct s S a <
      corankThreeUniformPriceDefect (ell + A + u + 4) ell A S a := by
  have ho (i : ι) (hi : i ∈ S) : a i + 2 ≤ s := otherMass_ge S a s 2 hS hs ha hi
  have hmin : 3 ≤ s := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have := ho i hi
    have := ha i hi
    omega
  apply far_priceDefect_strict_of_tail ell A u s 2 3 S a hA hsA (by decide) (by decide) hmin hs ha ho
  have h := farDefect_scalar (A - s) hr
  dsimp only
  convert h using 1
  simp only [Nat.cast_ofNat, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Two nonsingletons have strictly positive reference-price defect
whenever the sum of their weights lies below the cap. -/
theorem corankThreeUniform_priceDefect_pos_of_otherMass {ι : Type*} (ell A u s : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hsA : s < A) (hmin : 3 ≤ s)
    (hs : ∑ i ∈ S, a i = s) (ha : ∀ i ∈ S, 0 < a i) (ho : ∀ i ∈ S, a i + 2 ≤ s) :
    0 < corankThreeUniformPriceDefect (ell + A + u + 4) ell A S a := by
  by_cases hr : A - s ≤ 10
  · have hh := near_priceDefect_strict_of_otherMass ell A u s S a hA hsA hr hs ha ho
    have ha₀ := corankThreeUniformSingletonAnchor_pos ell A u (by omega)
    have h := (show (0 : ℚ) ≤ corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A *
        (A - s : ℕ) * A by positivity).trans_lt hh
    exact pos_of_mul_pos_right h (by positivity)
  · have hh := far_priceDefect_strict_of_tail ell A u s 2 3 S a hA hsA
      (by decide) (by decide) hmin hs ha ho
    have htail : let r := ((A - s : ℕ) : ℚ)
        (8 : ℚ) / (2 : ℚ)^(A - s) ≤ (3 / 25 : ℚ) * ((2 : ℕ) * (3 : ℕ) / ((r + 2) * (r + 3))) := by
      have h := farDefect_scalar (A - s) (by omega)
      dsimp only
      convert h using 1
      simp only [Nat.cast_ofNat, div_eq_mul_inv, mul_inv_rev]
      ring
    have hv := corankThreeUniformVnorm_pos ell A u A hA (by omega) le_rfl
    have hD := corankThreeUniform_massProduct_nonneg s S a hs
    exact (show (0 : ℚ) ≤ (22 / 25 : ℚ) * corankThreeUniformVnorm ell A u A / (A : ℚ)^2 *
      corankThreeUniformMassProduct s S a by positivity).trans_lt (hh htail)

/-- At every proper mass, a line with at least three points has
strictly positive reference-price defect. -/
theorem corankThreeUniform_priceDefect_pos {ι : Type*} (ell A u s : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hsA : s < A)
    (hS : 3 ≤ S.card) (hs : ∑ i ∈ S, a i = s) (ha : ∀ i ∈ S, 0 < a i) :
    0 < corankThreeUniformPriceDefect (ell + A + u + 4) ell A S a := by
  have ho (i : ι) (hi : i ∈ S) : a i + 2 ≤ s := otherMass_ge S a s 2 hS hs ha hi
  have hmin : 3 ≤ s := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have := ho i hi
    have := ha i hi
    omega
  exact corankThreeUniform_priceDefect_pos_of_otherMass ell A u s S a hA hsA hmin hs ha ho

/-- A proper all-singleton line has strictly greater normalized density
than the all-singleton line at full mass. -/
theorem corankThreeUniform_properSingleton_density (ell A u s : ℕ) (hA : 40 ≤ A)
    (hs : 3 ≤ s) (hsA : s < A) :
    (s.choose 2 : ℚ) * corankThreeUniformSingletonCost (ell + A + u + 4) ell A <
      (A.choose 2 : ℚ) * (corankThreePriceScale ell *
        matroidWeightedLineDelta (ell + A + u + 4) ell (Finset.univ : Finset (Fin s)) (fun _ => 1)) := by
  let S : Finset (Fin s) := Finset.univ
  let n := ell + A + u + 4
  have hr := corankThreeUniform_priceDefect_pos ell A u s S (fun _ => 1) hA hsA
    (by simpa [S]) (by simp [S]) (by simp)
  have he := corankThreeUniform_referencePrice_sum_eq_requirement_add_defect n ell A S (fun _ => 1)
  have hN : (0 : ℚ) < A.choose 2 := by exact_mod_cast Nat.choose_pos (show 2 ≤ A by omega)
  simp [corankThreePairSum, S] at he
  unfold matroidWeightedLineDelta at he ⊢
  linarith only [he, mul_pos hN hr]

private theorem singletonPair_nearScalar (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 11) :
    22 * (r : ℚ) / (5 * 40^2 * 39) <
      (1 - ((r : ℚ) + 1) / 40) / ((r : ℚ) + 1) -
        (1 + (r : ℚ) / 42)^3 / (2 : ℚ)^r +
        (r : ℚ) / ((r : ℚ) + 1) * (1 / (2 : ℚ)^(r + 1) - 1 / (2 : ℚ)^37) := by
  interval_cases r <;> norm_num

private theorem singletonPair_farScalar (r : ℕ) (hr : 12 ≤ r) :
    (8 : ℚ) / (2 : ℚ)^r ≤ 12 / (25 * ((r : ℚ) + 1) * ((r : ℚ) + 4)) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [show (2 : ℚ) ^ (r + 1) = 2 ^ r * 2 from pow_succ _ _, Nat.cast_succ]
    have h : (12 : ℚ) ≤ r := by exact_mod_cast hr
    nlinarith only [ih, h, sq_nonneg (r : ℚ)]

/-- The defect of a proper pair of weights `1,w` pays for the worst
negative singleton correction. -/
theorem corankThreeUniform_singletonPair_priceDefect_strict (ell A u w : ℕ)
    (hA : 40 ≤ A) (hw : 3 ≤ w) (hsA : w + 1 < A) :
    corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A * (A - (w + 1) : ℕ) / 2 <
      (A.choose 2 : ℚ) * corankThreeUniformPriceDefect (ell + A + u + 4) ell A
        ({false, true} : Finset Bool) (fun i => cond i w 1) := by
  let s := w + 1
  let r := A - s
  let n := ell + A + u + 4
  let C : Finset Bool := {false, true}
  let a (i : Bool) : ℕ := cond i w 1
  let V := corankThreeUniformVnorm ell A u
  let P := corankThreeUniformPointCharge A s C a
  let R := corankThreeUniformPriceDefect n ell A C a
  let D := corankThreeUniformMassProduct s C a
  let anchor := corankThreeUniformSingletonAnchor n ell A
  let N : ℚ := A.choose 2
  have hs : ∑ i ∈ C, a i = s := by simp [C, a, s, Finset.sum_pair Bool.false_ne_true, add_comm]
  have hD : D = 2 * (w : ℚ) := by
    simp [D, corankThreeUniformMassProduct, C, a, s, Finset.sum_pair Bool.false_ne_true]
    ring
  have ha (i : Bool) (_ : i ∈ C) : 0 < a i := by
    cases i
    · exact Nat.one_pos
    · change 0 < w
      omega
  have ho (i : Bool) (_ : i ∈ C) : a i + 1 ≤ s := by
    cases i
    · change 2 ≤ w + 1
      omega
    · exact le_rfl
  have hlt (i : Bool) (hi : i ∈ C) : a i < A := by have := ho i hi; omega
  have hA' : (40 : ℚ) ≤ A := by exact_mod_cast hA
  have hA₀ : (0 : ℚ) < A := by linarith only [hA']
  have hA₁ : (39 : ℚ) ≤ (A : ℚ) - 1 := by linarith only [hA']
  have hA₁' : (0 : ℚ) < (A : ℚ) - 1 := by linarith only [hA₁]
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast Nat.choose_pos (show 2 ≤ A by omega)
  have hAr : A = s + r := by dsimp only [r, s]; omega
  have hAr' : (A : ℚ) = (s : ℚ) + r := by exact_mod_cast hAr
  have hrw : w = A - (r + 1) := by dsimp only [s, r]; omega
  have hre : (A : ℚ) - w = (r : ℚ) + 1 := by
    dsimp only [s] at hAr'
    push_cast at hAr'
    linarith only [hAr']
  have hVA : 0 < V A := corankThreeUniformVnorm_pos ell A u A hA (by omega) le_rfl
  have hscale : anchor / N <
      44 * V A / (5 * (A : ℚ)^2 * ((A : ℚ) - 1)) := corankThreeUniform_singletonAnchor_upper ell A u hA
  have hcancel : N * (anchor / N * ((r : ℚ) / 2)) = anchor * r / 2 := by
    field_simp [hN.ne']
  suffices hh : anchor / N * ((r : ℚ) / 2) < R by
    have hh' := mul_lt_mul_of_pos_left hh hN
    rw [hcancel] at hh'
    exact hh'
  by_cases hr : r ≤ 11
  · have hP : (s : ℚ) / ((r : ℚ) + 1) ≤ P := by
      have hh := corankThreeUniform_pointCharge_lower A s r 1 C a hAr (by decide) hs ho
      simpa only [P, corankThreeUniformPointCharge, Nat.cast_one, one_mul] using hh
    have hratio : 1 - ((r : ℚ) + 1) / 40 ≤ (s : ℚ) / A := by
      have h := div_le_div_of_nonneg_left (show (0 : ℚ) ≤ r by positivity) (by norm_num : (0 : ℚ) < 40) hA'
      have hsa : (s : ℚ) / A = 1 - (r : ℚ) / A := by
        field_simp [hA₀.ne']
        linarith only [hAr']
      rw [hsa]
      linarith only [h]
    have hSupply : V A * ((1 - ((r : ℚ) + 1) / 40) / ((r : ℚ) + 1)) ≤ V A / A * P := by
      calc
        _ ≤ V A * (((s : ℚ) / A) / ((r : ℚ) + 1)) := by gcongr
        _ = V A / A * ((s : ℚ) / ((r : ℚ) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP (div_nonneg hVA.le hA₀.le)
    have hV : V s ≤ ((1 + (r : ℚ) / 42)^3 / (2 : ℚ)^r) * V A := by
      have h := corankThreeUniformVnorm_mass_deficit_upper ell A u r hA (by omega)
      rw [show A - r = s by omega] at h
      apply h.trans
      have h₄₂ : (42 : ℚ) ≤ (A : ℚ) + 2 := by linarith only [hA']
      gcongr
    let E := 1 / (2 : ℚ)^(r + 1) - 1 / (2 : ℚ)^37
    have hW : E * V A ≤ V w := by
      rw [hrw]
      exact corankThreeUniformVnorm_near_lower ell A u r hA hr
    have hsum : V w / ((A : ℚ) - w) ≤ ∑ i ∈ C, V (a i) / ((A : ℚ) - a i) := by
      apply Finset.single_le_sum (f := fun i => V (a i) / ((A : ℚ) - a i)) _ (show true ∈ C by simp [C])
      intro i hi
      exact div_nonneg (corankThreeUniformVnorm_pos ell A u _ hA (ha i hi) (hlt i hi).le).le
        (sub_nonneg.mpr (by exact_mod_cast (hlt i hi).le))
    have hkeep : V A * ((r : ℚ) / ((r : ℚ) + 1) * E) ≤
        ((A : ℚ) - s) * ∑ i ∈ C, V (a i) / ((A : ℚ) - a i) := by
      have he : (A : ℚ) - s = r := by linarith only [hAr']
      calc
        _ = (r : ℚ) / ((r : ℚ) + 1) * (E * V A) := by ring
        _ ≤ (r : ℚ) / ((r : ℚ) + 1) * V w := mul_le_mul_of_nonneg_left hW (by positivity)
        _ = (r : ℚ) * (V w / ((A : ℚ) - w)) := by rw [hre]; ring
        _ ≤ _ := by rw [he]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have hR := priceDefect_lower_with_sum ell A u s C a (by omega) (by omega) hs hlt
    change V A / A * P - V s + ((A : ℚ) - s) * (∑ i ∈ C, V (a i) / ((A : ℚ) - a i)) ≤ R at hR
    have hAnchor : anchor / N * ((r : ℚ) / 2) ≤ V A * (22 * (r : ℚ) / (5 * 40^2 * 39)) := by
      calc
        _ ≤ (44 * V A / (5 * (A : ℚ)^2 * ((A : ℚ) - 1))) * ((r : ℚ) / 2) :=
          mul_le_mul_of_nonneg_right hscale.le (by positivity)
        _ = (22 * V A * r) / (5 * (A : ℚ)^2 * ((A : ℚ) - 1)) := by ring
        _ ≤ (22 * V A * r) / (5 * 40^2 * 39) := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
          gcongr
        _ = _ := by ring
    have hscalar := mul_lt_mul_of_pos_left (singletonPair_nearScalar r (by omega) hr) hVA
    change _ < V A * ((1 - ((r : ℚ) + 1) / 40) / ((r : ℚ) + 1) -
      (1 + (r : ℚ) / 42)^3 / (2 : ℚ)^r + (r : ℚ) / ((r : ℚ) + 1) * E) at hscalar
    nlinarith only [hAnchor, hR, hSupply, hV, hkeep, hscalar]
  · have htail : (8 : ℚ) / (2 : ℚ)^r ≤ (3 / 25 : ℚ) * ((1 : ℚ) * 4 / (((r : ℚ) + 1) * ((r : ℚ) + 4))) := by
      have h := singletonPair_farScalar r (by omega)
      convert h using 1
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have hDlo : (5 : ℚ) ≤ D := by
      rw [hD]
      have h : (3 : ℚ) ≤ w := by exact_mod_cast hw
      linarith only [h]
    have hR : (22 / 25 : ℚ) * V A / (A : ℚ)^2 * D < R :=
      far_priceDefect_strict_of_tail ell A u s 1 4 C a hA (by omega) (by decide) (by decide)
        (by omega) hs ha ho (by simpa only [Nat.cast_one, Nat.cast_ofNat] using htail)
    have hratio : (r : ℚ) / ((A : ℚ) - 1) ≤ 1 := by
      apply (div_le_one hA₁').mpr
      have hs' : (1 : ℚ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
      linarith only [hAr', hs']
    calc
      _ ≤ (44 * V A / (5 * (A : ℚ)^2 * ((A : ℚ) - 1))) * ((r : ℚ) / 2) :=
        mul_le_mul_of_nonneg_right hscale.le (by positivity)
      _ = ((22 / 5 : ℚ) * V A / (A : ℚ)^2) * ((r : ℚ) / ((A : ℚ) - 1)) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (22 / 5 : ℚ) * V A / (A : ℚ)^2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio (by positivity :
          0 ≤ (22 / 5 : ℚ) * V A / (A : ℚ)^2)
      _ ≤ (22 / 25 : ℚ) * V A / (A : ℚ)^2 * D := by
        have h := mul_le_mul_of_nonneg_left hDlo
          (show (0 : ℚ) ≤ (22 / 25 : ℚ) * V A / (A : ℚ)^2 by positivity)
        convert h using 1
        ring
      _ < R := hR

private theorem smallPair_tailScalar (r : ℕ) (hr : 13 ≤ r) :
    (8 : ℚ) / (2 : ℚ)^r ≤ 6 / (25 * ((r : ℚ) + 1) * ((r : ℚ) + 2)) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [show (2 : ℚ) ^ (r + 1) = 2 ^ r * 2 from pow_succ _ _, Nat.cast_succ]
    have h : (13 : ℚ) ≤ r := by exact_mod_cast hr
    nlinarith only [ih, h, sq_nonneg (r : ℚ)]

/-- The pairs `(1,1)` and `(1,2)` also have strictly positive defect.
Their small total mass puts them within the far-range estimate. -/
theorem corankThreeUniform_smallPair_priceDefect_pos (ell A u w : ℕ)
    (hA : 40 ≤ A) (hw₁ : 1 ≤ w) (hw₂ : w ≤ 2) :
    0 < corankThreeUniformPriceDefect (ell + A + u + 4) ell A
        ({false, true} : Finset Bool) (fun i => cond i w 1) := by
  let s := w + 1
  let r := A - s
  let C : Finset Bool := {false, true}
  let a (i : Bool) : ℕ := cond i w 1
  have hs : ∑ i ∈ C, a i = s := by simp [C, a, s, Finset.sum_pair Bool.false_ne_true, add_comm]
  have ha (i : Bool) (_ : i ∈ C) : 0 < a i := by
    cases i
    · exact Nat.one_pos
    · exact hw₁
  have ho (i : Bool) (_ : i ∈ C) : a i + 1 ≤ s := by
    cases i
    · change 2 ≤ w + 1
      omega
    · exact le_rfl
  have htail : (8 : ℚ) / (2 : ℚ)^r ≤ (3 / 25 : ℚ) * ((1 : ℚ) * 2 / (((r : ℚ) + 1) * ((r : ℚ) + 2))) := by
    have h := smallPair_tailScalar r (by dsimp only [r, s]; omega)
    convert h using 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hR := far_priceDefect_strict_of_tail ell A u s 1 2 C a hA (by dsimp only [s]; omega)
    (by decide) (by decide) (by dsimp only [s]; omega) hs ha ho
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using htail)
  have hV := corankThreeUniformVnorm_pos ell A u A hA (by omega) le_rfl
  have hD := corankThreeUniform_massProduct_nonneg s C a hs
  exact (show (0 : ℚ) ≤ (22 / 25 : ℚ) * corankThreeUniformVnorm ell A u A / (A : ℚ)^2 *
    corankThreeUniformMassProduct s C a by positivity).trans_lt hR

/-- Every weighted line with at least two points and mass at most the
cap satisfies the normalized pair-potential bound. -/
theorem corankThreeUniform_normalizedCost_ge_fullMassPairs {ι : Type*} (ell A u : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hS : 2 ≤ S.card)
    (hs : ∑ i ∈ S, a i ≤ A) (ha : ∀ i ∈ S, 0 < a i) :
    let n := ell + A + u + 4
    corankThreePairSum S (fun i j => corankThreeUniformFullMassPair n ell A (a i) (a j)) ≤
      corankThreePriceScale ell * matroidWeightedLineDelta n ell S a := by
  dsimp only
  rw [corankThreeUniform_normalizedCost_eq_pairs_add_defect, corankThreeUniformPriceDefect]
  have h := corankThreeUniform_linePotential_le ell A u S a hA hS hs ha
  have hn : ell + A + (u + 4) = ell + A + u + 4 := by omega
  rw [hn] at h
  have hp : 0 ≤ corankThreePriceScale ell := by unfold corankThreePriceScale; positivity
  exact le_add_of_nonneg_right (mul_nonneg hp (sub_nonneg.mpr h))

end
end DaisyRips
