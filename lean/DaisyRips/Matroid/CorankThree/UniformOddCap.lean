/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformFullMassSlack
import Mathlib.Analysis.Real.Sqrt

/-!
# The two candidate indices at an odd cap

The difference of the real ratios at two ordered arguments factors.
This gives strict monotonicity on each side of the turning point.
-/

open scoped Classical

namespace DaisyRips

noncomputable section

/-- The turning point for the one/two-point ratio at cap `2h+1`. -/
def corankThreeUniformOddPivot (h : ℕ) : ℝ :=
  2 * h - Real.sqrt ((h : ℝ) * (2 * h - 1))

private def oddRatio (h x : ℝ) : ℝ :=
  (x - 1) * (h - x) / (x * (2 * h + 1 - 2 * x))

private theorem oddDenominator_pos {h x : ℝ} (hx : 0 < x) (hxh : x < h) :
    0 < x * (2 * h + 1 - 2 * x) :=
  mul_pos hx (by linarith)

private theorem oddRatio_sub {h x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < h) :
    oddRatio h y - oddRatio h x =
      (y - x) * ((2 * h - x) * (2 * h - y) - h * (2 * h - 1)) /
        ((x * (2 * h + 1 - 2 * x)) * (y * (2 * h + 1 - 2 * y))) := by
  have hxD := oddDenominator_pos hx (hxy.trans hy)
  have hyD := oddDenominator_pos (hx.trans hxy) hy
  unfold oddRatio
  rw [div_sub_div _ _ hyD.ne' hxD.ne']
  congr 1 <;> ring

private theorem oddRatio_lt_on_sides (h : ℕ) (hh : 3 ≤ h) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (hy : y < h) :
    (y ≤ corankThreeUniformOddPivot h → oddRatio h x < oddRatio h y) ∧
      (corankThreeUniformOddPivot h ≤ x → oddRatio h y < oddRatio h x) := by
  let s := Real.sqrt ((h : ℝ) * (2 * h - 1))
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hrad : 0 < (h : ℝ) * (2 * h - 1) := mul_pos (by linarith) (by linarith)
  have hs : 0 < s := Real.sqrt_pos.2 hrad
  have hs₂ : s * s = (h : ℝ) * (2 * h - 1) := Real.mul_self_sqrt hrad.le
  have hd := mul_pos (oddDenominator_pos hx (hxy.trans hy)) (oddDenominator_pos (hx.trans hxy) hy)
  have hxy' := sub_pos.mpr hxy
  constructor
  · intro hm
    change y ≤ 2 * (h : ℝ) - s at hm
    have hsx : s < 2 * (h : ℝ) - x := by linarith
    have hsy : s ≤ 2 * (h : ℝ) - y := by linarith
    have hprod : (h : ℝ) * (2 * h - 1) < (2 * h - x) * (2 * h - y) := by
      rw [← hs₂]
      exact (mul_lt_mul_of_pos_right hsx hs).trans_le
        (mul_le_mul_of_nonneg_left hsy (hs.trans hsx).le)
    apply sub_pos.mp
    rw [oddRatio_sub hx hxy hy]
    exact div_pos (mul_pos hxy' (sub_pos.mpr hprod)) hd
  · intro hm
    change 2 * (h : ℝ) - s ≤ x at hm
    have hsx : 2 * (h : ℝ) - x ≤ s := by linarith
    have hsy : 2 * (h : ℝ) - y < s := by linarith
    have hxn : 0 < 2 * (h : ℝ) - x := by linarith
    have hprod : (2 * (h : ℝ) - x) * (2 * h - y) < (h : ℝ) * (2 * h - 1) := by
      rw [← hs₂]
      exact (mul_lt_mul_of_pos_left hsy hxn).trans_le (mul_le_mul_of_nonneg_right hsx hs.le)
    apply sub_neg.mp
    rw [oddRatio_sub hx hxy hy]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hxy' (sub_neg.mpr hprod)) hd

private theorem oddRatio_eq_rat (h q : ℕ) :
    (corankThreeUniformOneTwoRatio (2 * h + 1) q : ℝ) = oddRatio h q := by
  have he : (2 * h + 1) / 2 = h := by omega
  simp only [corankThreeUniformOneTwoRatio, oddRatio, he, Rat.cast_div, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  push_cast
  norm_num

/-- At every odd cap, a maximizing index lies among the admissible integers
immediately below and above the turning point. -/
theorem corankThreeUniform_mixedMultiplier_odd (h : ℕ) (hh : 3 ≤ h) :
    ∃ q : ℕ, 0 < q ∧ q < h ∧
      (q = ⌊corankThreeUniformOddPivot h⌋₊ ∨ q = ⌈corankThreeUniformOddPivot h⌉₊) ∧
      corankThreeUniformMixedMultiplier (2 * h + 1) =
        ((2 * h + 1).choose 2 : ℚ) / h * corankThreeUniformOneTwoRatio (2 * h + 1) q := by
  let p := corankThreeUniformOddPivot h
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hp₁ : 1 ≤ p := by
    have hs : Real.sqrt ((h : ℝ) * (2 * h - 1)) ≤ 2 * h - 1 :=
      (Real.sqrt_le_left (by linarith)).mpr (by
        nlinarith only [mul_nonneg (show (0 : ℝ) ≤ (h : ℝ) - 1 by linarith)
          (show (0 : ℝ) ≤ 2 * (h : ℝ) - 1 by linarith)])
    dsimp only [p, corankThreeUniformOddPivot]
    linarith
  have hp₂ : p < h := by
    have hs : (h : ℝ) < Real.sqrt ((h : ℝ) * (2 * h - 1)) :=
      (Real.lt_sqrt (by positivity)).mpr (by
        nlinarith only [mul_pos (show (0 : ℝ) < (h : ℝ) - 1 by linarith)
          (show (0 : ℝ) < h by linarith)])
    dsimp only [p, corankThreeUniformOddPivot]
    linarith
  have hp₀ : 0 ≤ p := by linarith
  have hfloor₀ : 0 < ⌊p⌋₊ := (Nat.floor_pos).2 hp₁
  have hfloor : ⌊p⌋₊ < h := (Nat.floor_lt hp₀).2 hp₂
  have hbetween := Nat.ceil_le_floor_add_one p
  have hdiv : (2 * h + 1) / 2 = h := by omega
  obtain ⟨q, hq₀, hq, he⟩ := corankThreeUniform_mixedMultiplier_attained (2 * h + 1) (by omega)
  rw [hdiv] at hq he
  refine ⟨q, hq₀, hq, ?_, he⟩
  have hc : (0 : ℚ) < ((2 * h + 1).choose 2 : ℚ) / h := by
    have hn : (0 : ℚ) < ((2 * h + 1).choose 2 : ℚ) := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ 2 * h + 1 by omega)
    exact div_pos hn (by exact_mod_cast (show 0 < h by omega))
  have hmax (i : ℕ) (hi₀ : 0 < i) (hi : i < h) : oddRatio h i ≤ oddRatio h q := by
    have hi' := corankThreeUniform_ratio_le_mixedMultiplier (2 * h + 1) i hi₀ (by omega)
    rw [hdiv, he] at hi'
    have hrat := le_of_mul_le_mul_left hi' hc
    have hreal : (corankThreeUniformOneTwoRatio (2 * h + 1) i : ℝ) ≤
        (corankThreeUniformOneTwoRatio (2 * h + 1) q : ℝ) := by exact_mod_cast hrat
    simpa only [oddRatio_eq_rat] using hreal
  change q = ⌊p⌋₊ ∨ q = ⌈p⌉₊
  by_contra! hne
  have hside : q < ⌊p⌋₊ ∨ ⌈p⌉₊ < q := by omega
  rcases hside with hqf | hcq
  · have hm := (oddRatio_lt_on_sides h hh
      (show (0 : ℝ) < q by exact_mod_cast hq₀)
      (show (q : ℝ) < ⌊p⌋₊ by exact_mod_cast hqf)
      (show (⌊p⌋₊ : ℝ) < h by exact_mod_cast hfloor)).1 (Nat.floor_le hp₀)
    exact hm.not_ge (hmax _ hfloor₀ hfloor)
  · have hceil₀ : 0 < ⌈p⌉₊ := hfloor₀.trans_le (Nat.floor_le_ceil p)
    have hceil : ⌈p⌉₊ < h := hcq.trans hq
    have hm := (oddRatio_lt_on_sides h hh
      (show (0 : ℝ) < ⌈p⌉₊ by exact_mod_cast hceil₀)
      (show (⌈p⌉₊ : ℝ) < q by exact_mod_cast hcq)
      (show (q : ℝ) < h by exact_mod_cast hq)).2 (Nat.le_ceil p)
    exact hm.not_ge (hmax _ hceil₀ hceil)

end
end DaisyRips
