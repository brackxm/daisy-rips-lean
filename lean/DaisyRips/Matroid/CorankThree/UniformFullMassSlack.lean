/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformPairPrices
import Mathlib.Data.Nat.Choose.Cast

/-!
# The scalar full-mass price bound

The optimized one/two-point ratio determines the mixed price. The
full-mass slack is nonnegative for every possible pair of double-point
and heavier-point counts.
-/

open Finset
open scoped Classical

namespace DaisyRips

noncomputable section

/-- The ratio maximized when choosing the mixed one/two price. -/
def corankThreeUniformOneTwoRatio (A q : ℕ) : ℚ :=
  ((q : ℚ) - 1) * ((A / 2 : ℕ) - (q : ℚ)) /
    ((q : ℚ) * ((A : ℚ) - 2 * q))

private theorem ratioIndices_nonempty (h : ℕ) (hh : 2 ≤ h) :
    ((Finset.range h).erase 0).Nonempty :=
  ⟨1, Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩⟩

/-- The normalized mixed-price multiplier `B`. -/
def corankThreeUniformMixedMultiplier (A : ℕ) : ℚ :=
  if h : 2 ≤ A / 2 then
    (A.choose 2 : ℚ) / (A / 2 : ℕ) *
      ((Finset.range (A / 2)).erase 0).sup' (ratioIndices_nonempty (A / 2) h)
        (corankThreeUniformOneTwoRatio A)
  else 0

private theorem ratioDenom_pos (A q : ℕ) (hq : 0 < q) (hq' : q < A / 2) :
    0 < (q : ℚ) * ((A : ℚ) - 2 * q) := by
  have hA : 2 * q < A := by omega
  have hA' : (2 : ℚ) * q < A := by exact_mod_cast hA
  exact mul_pos (by exact_mod_cast hq) (sub_pos.mpr hA')

theorem corankThreeUniformOneTwoRatio_lt_half (A q : ℕ) (hq : 0 < q) (hq' : q < A / 2) :
    corankThreeUniformOneTwoRatio A q < 1 / 2 := by
  let h := A / 2
  have hh : (q : ℚ) < h := by exact_mod_cast hq'
  have hA : (2 : ℚ) * h ≤ A := by
    exact_mod_cast (show 2 * h ≤ A by dsimp only [h]; omega)
  have hq0 : (0 : ℚ) ≤ q := by positivity
  have hp := mul_nonneg hq0 (sub_nonneg.mpr hA)
  rw [corankThreeUniformOneTwoRatio, div_lt_iff₀ (ratioDenom_pos A q hq hq')]
  change ((q : ℚ) - 1) * ((h : ℚ) - q) < 1 / 2 * ((q : ℚ) * (A - 2 * q))
  nlinarith only [hh, hp]

theorem corankThreeUniform_ratio_le_mixedMultiplier (A q : ℕ)
    (hq : 0 < q) (hq' : q < A / 2) :
    (A.choose 2 : ℚ) / (A / 2 : ℕ) * corankThreeUniformOneTwoRatio A q ≤
      corankThreeUniformMixedMultiplier A := by
  rw [corankThreeUniformMixedMultiplier, dite_eq_left (show 2 ≤ A / 2 by omega)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.le_sup' _ (Finset.mem_erase.mpr ⟨hq.ne', Finset.mem_range.mpr hq'⟩)

theorem corankThreeUniform_mixedMultiplier_attained (A : ℕ) (hA : 4 ≤ A) :
    ∃ q : ℕ, 0 < q ∧ q < A / 2 ∧
      corankThreeUniformMixedMultiplier A =
        (A.choose 2 : ℚ) / (A / 2 : ℕ) * corankThreeUniformOneTwoRatio A q := by
  obtain ⟨q, hq, he⟩ := Finset.exists_mem_eq_sup' (ratioIndices_nonempty (A / 2) (by omega))
    (corankThreeUniformOneTwoRatio A)
  obtain ⟨hq₀, hq₁⟩ := Finset.mem_erase.mp hq
  refine ⟨q, Nat.pos_of_ne_zero hq₀, Finset.mem_range.mp hq₁, ?_⟩
  rw [corankThreeUniformMixedMultiplier, dite_eq_left (show 2 ≤ A / 2 by omega), he]

/-- The mixed multiplier is the smallest simultaneous upper bound for
the scaled one/two-point ratios. -/
theorem corankThreeUniform_mixedMultiplier_le_iff (A : ℕ) (hA : 6 ≤ A) (b : ℚ) :
    corankThreeUniformMixedMultiplier A ≤ b ↔
      ∀ q : ℕ, 0 < q → q < A / 2 →
        (A.choose 2 : ℚ) / (A / 2 : ℕ) * corankThreeUniformOneTwoRatio A q ≤ b := by
  constructor
  · intro hb q hq hq'
    exact (corankThreeUniform_ratio_le_mixedMultiplier A q hq hq').trans hb
  · intro hb
    let c : ℚ := (A.choose 2 : ℚ) / (A / 2 : ℕ)
    have hN : (0 : ℚ) < A.choose 2 := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ A by omega)
    have hh : (0 : ℚ) < (A / 2 : ℕ) := by
      exact_mod_cast (show 0 < A / 2 by omega)
    have hc : 0 < c := div_pos hN hh
    rw [corankThreeUniformMixedMultiplier, dite_eq_left (show 2 ≤ A / 2 by omega)]
    change c * _ ≤ b
    rw [mul_comm c, ← le_div_iff₀ hc]
    apply Finset.sup'_le (ratioIndices_nonempty (A / 2) (by omega))
    intro q hq
    obtain ⟨hne, hrange⟩ := Finset.mem_erase.mp hq
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact hb q (Nat.pos_of_ne_zero hne) (Finset.mem_range.mp hrange)

theorem corankThreeUniform_mixedMultiplier_bounds (A : ℕ) (hA : 6 ≤ A) :
    0 < corankThreeUniformMixedMultiplier A ∧
      corankThreeUniformMixedMultiplier A < (A.choose 2 : ℚ) / (2 * (A / 2 : ℕ)) := by
  have hN : (0 : ℚ) < A.choose 2 := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ A by omega)
  have hh : (0 : ℚ) < (A / 2 : ℕ) := by exact_mod_cast (show 0 < A / 2 by omega)
  have htwo : 2 < A / 2 := by omega
  have hratio : 0 < corankThreeUniformOneTwoRatio A 2 := by
    have hh₂ : (2 : ℚ) < (A / 2 : ℕ) := by exact_mod_cast htwo
    unfold corankThreeUniformOneTwoRatio
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hh₂)) (ratioDenom_pos A 2 (by decide) htwo)
  refine ⟨(mul_pos (div_pos hN hh) hratio).trans_le
    (corankThreeUniform_ratio_le_mixedMultiplier A 2 (by decide) htwo), ?_⟩
  rw [corankThreeUniformMixedMultiplier, dite_eq_left (show 2 ≤ A / 2 by omega)]
  have hs : ((Finset.range (A / 2)).erase 0).sup' (ratioIndices_nonempty (A / 2) (by omega))
      (corankThreeUniformOneTwoRatio A) < 1 / 2 := by
    rw [Finset.sup'_lt_iff]
    intro q hq
    have h := Finset.mem_erase.mp hq
    exact corankThreeUniformOneTwoRatio_lt_half A q (Nat.pos_of_ne_zero h.1) (Finset.mem_range.mp h.2)
  calc
    _ < (A.choose 2 : ℚ) / (A / 2 : ℕ) * (1 / 2) :=
      mul_lt_mul_of_pos_left hs (div_pos hN hh)
    _ = _ := by ring

/-- The multiplier is the smallest mixed price, in units of the singleton
anchor, that pays the residual for every full-mass one/two-point pattern. -/
theorem corankThreeUniform_mixedMultiplier_le_iff_oneTwo (A : ℕ) (hA : 6 ≤ A) (b : ℚ) :
    corankThreeUniformMixedMultiplier A ≤ b ↔
      ∀ q : ℕ, q ≤ A / 2 →
        (A.choose 2 : ℚ) / (A / 2 : ℕ) * ((q : ℚ) - 1) * ((A / 2 : ℕ) - (q : ℚ)) ≤
          b * q * ((A : ℚ) - 2 * q) := by
  have he (q : ℕ) (hq₀ : 0 < q) (hq : q < A / 2) :
      ((A.choose 2 : ℚ) / (A / 2 : ℕ) * corankThreeUniformOneTwoRatio A q ≤ b) ↔
        (A.choose 2 : ℚ) / (A / 2 : ℕ) * ((q : ℚ) - 1) * ((A / 2 : ℕ) - (q : ℚ)) ≤
          b * q * ((A : ℚ) - 2 * q) := by
    rw [corankThreeUniformOneTwoRatio, ← mul_div_assoc, div_le_iff₀ (ratioDenom_pos A q hq₀ hq)]
    simp only [mul_assoc]
  constructor
  · intro hb q hq
    rcases Nat.eq_zero_or_pos q with rfl | hq₀
    · have hN : (0 : ℚ) ≤ A.choose 2 := by positivity
      have hh : (0 : ℚ) ≤ (A / 2 : ℕ) := by positivity
      have hm := mul_nonneg (div_nonneg hN hh) hh
      norm_num
      linarith only [hm]
    rcases hq.eq_or_lt with rfl | hlt
    · have hhalf : (2 : ℚ) * (A / 2 : ℕ) ≤ A := by exact_mod_cast (show 2 * (A / 2) ≤ A by omega)
      have hb₀ := (corankThreeUniform_mixedMultiplier_bounds A hA).1.le.trans hb
      simp only [sub_self, mul_zero]
      exact mul_nonneg (mul_nonneg hb₀ (by positivity)) (sub_nonneg.mpr hhalf)
    exact (he q hq₀ hlt).mp ((corankThreeUniform_ratio_le_mixedMultiplier A q hq₀ hlt).trans hb)
  · intro hb
    apply (corankThreeUniform_mixedMultiplier_le_iff A hA b).mpr
    intro q hq₀ hq
    exact (he q hq₀ hq).mpr (hb q hq.le)

/-- At an even cap, the largest ratio occurs at the last admissible
number of double points. -/
theorem corankThreeUniform_mixedMultiplier_even (h : ℕ) (hh : 3 ≤ h) :
    corankThreeUniformMixedMultiplier (2 * h) =
      ((2 : ℚ) * h - 1) * ((h : ℚ) - 2) / (2 * ((h : ℚ) - 1)) := by
  have hdiv : 2 * h / 2 = h := by omega
  have hq : (0 : ℚ) < ((h - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < h - 1 by omega)
  have he (q : ℕ) (hq₀ : 0 < q) (hq' : q < h) :
      corankThreeUniformOneTwoRatio (2 * h) q = ((q : ℚ) - 1) / (2 * q) := by
    have hc : (q : ℚ) < h := by exact_mod_cast hq'
    have hq₀' : (0 : ℚ) < q := by exact_mod_cast hq₀
    rw [corankThreeUniformOneTwoRatio, hdiv, Nat.cast_mul, Nat.cast_two]
    have hsub : (0 : ℚ) < 2 * h - 2 * q := by linarith
    field_simp [hq₀'.ne', hsub.ne']
  have hm : h - 1 ∈ (Finset.range h).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  have hsup : ((Finset.range h).erase 0).sup' (ratioIndices_nonempty h (by omega))
      (corankThreeUniformOneTwoRatio (2 * h)) = corankThreeUniformOneTwoRatio (2 * h) (h - 1) := by
    apply le_antisymm _ (Finset.le_sup' _ hm)
    apply Finset.sup'_le (ratioIndices_nonempty h (by omega))
    intro q hqmem
    obtain ⟨hq₀, hq'⟩ := Finset.mem_erase.mp hqmem
    have hq₀' : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq₀
    have hq' := Finset.mem_range.mp hq'
    have hle : (q : ℚ) ≤ (h - 1 : ℕ) := by exact_mod_cast (show q ≤ h - 1 by omega)
    rw [he q (Nat.pos_of_ne_zero hq₀) hq', he (h - 1) (by omega) (by omega),
      div_le_div_iff₀ (mul_pos (by norm_num) hq₀') (mul_pos (by norm_num) hq)]
    linarith only [hle]
  simp only [corankThreeUniformMixedMultiplier, hdiv, dite_eq_left (show 2 ≤ h by omega), hsup]
  rw [he (h - 1) (by omega) (by omega), Nat.cast_choose_two ℚ (2 * h),
    Nat.cast_mul, Nat.cast_two, Nat.cast_sub (show 1 ≤ h by omega), Nat.cast_one]
  have hh' : (2 : ℚ) < h := by exact_mod_cast (show 2 < h by omega)
  have hn : (h : ℚ) - 1 ≠ 0 := by linarith
  have hn' : (h : ℚ) ≠ 0 := by linarith
  field_simp [hn, hn']
  ring

/-- The quadratic full-mass slack, divided by the singleton anchor. -/
def corankThreeUniformFullMassSlack (A x y : ℕ) : ℚ :=
  let N := (A.choose 2 : ℚ)
  let h := ((A / 2 : ℕ) : ℚ)
  let B := corankThreeUniformMixedMultiplier A
  N / 2 * ((x : ℚ) + y - 1) * ((x : ℚ) + y - 2) +
    B * x * ((A : ℚ) - 2 * x - ((A : ℚ) - 2) * y) -
    N * (h - 2) / h * (x.choose 2 : ℚ)

/-- The normalized price slack is nonnegative for every full-mass line. -/
theorem corankThreeUniform_fullMassSlack_nonneg (A x y : ℕ) (hA : 6 ≤ A) (hx : x ≤ A / 2) :
    0 ≤ corankThreeUniformFullMassSlack A x y := by
  let N : ℚ := A.choose 2
  let h : ℚ := (A / 2 : ℕ)
  let B := corankThreeUniformMixedMultiplier A
  have hh : (0 : ℚ) < h := by
    dsimp only [h]
    exact_mod_cast (show 0 < A / 2 by omega)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  obtain ⟨hB, hB'⟩ := corankThreeUniform_mixedMultiplier_bounds A hA
  change 0 < B at hB
  change B < N / (2 * h) at hB'
  have hmul := (lt_div_iff₀ (mul_pos (by norm_num) hh)).mp hB'
  have hhalf : (2 : ℚ) * h ≤ A := by
    dsimp only [h]
    exact_mod_cast (show 2 * (A / 2) ≤ A by omega)
  by_cases hy : y = 0
  · subst y
    have he : corankThreeUniformFullMassSlack A x 0 =
        N / h * ((x : ℚ) - 1) * ((x : ℚ) - h) +
          B * x * ((A : ℚ) - 2 * x) := by
      unfold corankThreeUniformFullMassSlack
      rw [Nat.cast_choose_two ℚ x]
      dsimp only [N, h, B] at hh ⊢
      field_simp [hh.ne']
      ring
    rw [he]
    rcases Nat.eq_zero_or_pos x with rfl | hx₀
    · have hp := mul_nonneg (div_nonneg hN hh.le) hh.le
      norm_num
      linarith only [hp]
    rcases hx.eq_or_lt with heq | hlt
    · have hxeq : (x : ℚ) = h := by dsimp only [h]; exact_mod_cast heq
      rw [hxeq, sub_self, mul_zero, zero_add]
      exact mul_nonneg (mul_nonneg hB.le hh.le) (sub_nonneg.mpr hhalf)
    · have hle := corankThreeUniform_ratio_le_mixedMultiplier A x hx₀ hlt
      change N / h * corankThreeUniformOneTwoRatio A x ≤ B at hle
      have hp := ratioDenom_pos A x hx₀ hlt
      have hm := mul_le_mul_of_nonneg_right hle hp.le
      have heq : N / h * corankThreeUniformOneTwoRatio A x * ((x : ℚ) * ((A : ℚ) - 2 * x)) =
          N / h * ((x : ℚ) - 1) * (h - x) := by
        unfold corankThreeUniformOneTwoRatio
        change N / h * (((x : ℚ) - 1) * (h - x) / ((x : ℚ) * ((A : ℚ) - 2 * x))) *
          ((x : ℚ) * ((A : ℚ) - 2 * x)) = _
        rw [mul_assoc, div_mul_cancel₀ _ hp.ne', ← mul_assoc]
      rw [heq] at hm
      linarith only [hm]
  · have hy' : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hy
    clear hy
    have hb : 0 ≤ corankThreeUniformFullMassSlack A x 1 := by
      have he : corankThreeUniformFullMassSlack A x 1 =
          2 * (x.choose 2 : ℚ) * (N / h - 2 * B) := by
        unfold corankThreeUniformFullMassSlack
        rw [Nat.cast_choose_two ℚ x]
        dsimp only [N, h, B] at hh ⊢
        field_simp [hh.ne']
        ring
      rw [he]
      have hgood : 0 ≤ N / h - 2 * B := by
        apply sub_nonneg.mpr
        apply (le_div_iff₀ hh).mpr
        linarith only [hmul]
      positivity
    have hstep (t : ℕ) (ht : 1 ≤ t) :
        corankThreeUniformFullMassSlack A x t ≤ corankThreeUniformFullMassSlack A x (t + 1) := by
      have he : corankThreeUniformFullMassSlack A x (t + 1) - corankThreeUniformFullMassSlack A x t =
          (x : ℚ) * (N - B * ((A : ℚ) - 2)) + N * ((t : ℚ) - 1) := by
        simp only [corankThreeUniformFullMassSlack, N, B, Nat.cast_add, Nat.cast_one]
        ring
      have hA' : (A : ℚ) - 2 ≤ 2 * h := by
        dsimp only [h]
        have hn : A ≤ 2 * (A / 2) + 2 := by omega
        have hn' : (A : ℚ) ≤ 2 * (A / 2 : ℕ) + 2 := by exact_mod_cast hn
        linarith
      have hm := mul_le_mul_of_nonneg_left hA' hB.le
      have hn : 0 ≤ N - B * ((A : ℚ) - 2) := by linarith only [hm, hmul]
      have ht' : (0 : ℚ) ≤ (t : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast ht)
      apply sub_nonneg.mp
      rw [he]
      positivity
    have hle : corankThreeUniformFullMassSlack A x 1 ≤ corankThreeUniformFullMassSlack A x y := by
      induction y, hy' using Nat.le_induction with
      | base => exact le_rfl
      | succ t ht ih => exact ih.trans (hstep t ht)
    exact hb.trans hle

end
end DaisyRips
