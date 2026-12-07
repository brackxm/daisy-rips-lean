/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformFullMassSlack

/-!
# Dense-weight corrections at full mass

These are the scalar coefficients used to raise singleton/weight prices
and lower the corresponding diagonal prices.
-/

open Finset
open scoped Classical

namespace DaisyRips

noncomputable section

/-- Increase in the singleton/weight price per unit of singleton anchor. -/
def corankThreeUniformDenseGamma (A w : ℕ) : ℚ :=
  (A.choose 2 : ℚ) * (((A / w : ℕ) : ℚ) - 2) / ((A / w : ℕ) * ((A : ℚ) - w))

/-- Decrease in the diagonal price per unit of singleton anchor. -/
def corankThreeUniformDenseDelta (A w : ℕ) : ℚ :=
  (A.choose 2 : ℚ) * (((A / w : ℕ) : ℚ) - 2) / (A / w : ℕ) +
    2 * (A % w : ℕ) * corankThreeUniformDenseGamma A w / (((A / w : ℕ) : ℚ) - 1)

theorem corankThreeUniform_denseGamma_bounds (A w : ℕ) (hw : 3 ≤ w) (hA : 3 * w ≤ A) :
    0 < corankThreeUniformDenseGamma A w ∧
      corankThreeUniformDenseGamma A w < ((A : ℚ) - 1) / 2 := by
  let k : ℚ := (A / w : ℕ)
  have hw₀ : 0 < w := by omega
  have hk : (3 : ℚ) ≤ k := by
    dsimp only [k]
    exact_mod_cast (Nat.le_div_iff_mul_le hw₀).mpr hA
  have hA' : (3 : ℚ) * w ≤ A := by exact_mod_cast hA
  have hw' : (3 : ℚ) ≤ w := by exact_mod_cast hw
  have hN : (0 : ℚ) < A.choose 2 := by exact_mod_cast Nat.choose_pos (show 2 ≤ A by omega)
  have hkw : k * (w : ℚ) ≤ A := by
    dsimp only [k]
    exact_mod_cast Nat.div_mul_le_self A w
  have hd : 0 < k * ((A : ℚ) - w) := mul_pos (by linarith) (by linarith)
  unfold corankThreeUniformDenseGamma
  change 0 < (A.choose 2 : ℚ) * (k - 2) / _ ∧ _ < _
  refine ⟨div_pos (mul_pos hN (by linarith)) hd, ?_⟩
  rw [div_lt_iff₀ hd, Nat.cast_choose_two ℚ A]
  have hlt : (A : ℚ) * (k - 2) < k * ((A : ℚ) - w) := by
    nlinarith only [hkw, hA', hw']
  have hm := mul_lt_mul_of_pos_right hlt (show 0 < ((A : ℚ) - 1) / 2 by linarith)
  linarith only [hm]

theorem corankThreeUniform_denseDelta_bounds (A w : ℕ) (hw : 3 ≤ w) (hA : 3 * w ≤ A) :
    0 < corankThreeUniformDenseDelta A w ∧
      corankThreeUniformDenseDelta A w < (A.choose 2 : ℚ) := by
  let k : ℚ := (A / w : ℕ)
  let r : ℚ := (A % w : ℕ)
  let N : ℚ := A.choose 2
  have hw₀ : 0 < w := by omega
  have hk : (3 : ℚ) ≤ k := by
    dsimp only [k]
    exact_mod_cast (Nat.le_div_iff_mul_le hw₀).mpr hA
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw₀
  have hA' : (3 : ℚ) * w ≤ A := by exact_mod_cast hA
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast Nat.choose_pos (show 2 ≤ A by omega)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hm : (A : ℚ) = (w : ℚ) * k + r := by
    dsimp only [k, r]
    exact_mod_cast (Nat.div_add_mod A w).symm
  have hk₀ : 0 < k := by linarith
  have hk₁ : 0 < k - 1 := by linarith
  have hAw : 0 < (A : ℚ) - w := by linarith
  have hg := (corankThreeUniform_denseGamma_bounds A w hw hA).1
  unfold corankThreeUniformDenseDelta
  change 0 < N * (k - 2) / k + 2 * r * corankThreeUniformDenseGamma A w / (k - 1) ∧
    N * (k - 2) / k + 2 * r * corankThreeUniformDenseGamma A w / (k - 1) < N
  refine ⟨add_pos_of_pos_of_nonneg (div_pos (mul_pos hN (by linarith)) hk₀)
    (div_nonneg (mul_nonneg (by positivity) hg.le) hk₁.le), ?_⟩
  have he : N - (N * (k - 2) / k + 2 * r * corankThreeUniformDenseGamma A w / (k - 1)) =
      (2 * N) * ((w : ℚ) * (k - 1)^2 + r) / (k * ((A : ℚ) - w) * (k - 1)) := by
    unfold corankThreeUniformDenseGamma
    change N - (N * (k - 2) / k + 2 * r * (N * (k - 2) / (k * ((A : ℚ) - w))) / (k - 1)) = _
    field_simp [hk₀.ne', hk₁.ne', hAw.ne']
    rw [hm]
    ring
  apply sub_pos.mp
  rw [he]
  exact div_pos (mul_pos (by positivity) (add_pos_of_pos_of_nonneg (by positivity) hr))
    (mul_pos (mul_pos hk₀ hAw) hk₁)

private theorem oddRatio_le_denseBound (h q : ℕ) (hh : 3 ≤ h) (hq : 0 < q) (hq' : q < h) :
    corankThreeUniformOneTwoRatio (2 * h + 1) q ≤ ((h : ℚ) - 2) / (2 * h - 1) := by
  have hh' : (3 : ℚ) ≤ h := by exact_mod_cast hh
  have hq₀ : (0 : ℚ) < q := by exact_mod_cast hq
  have hq'' : (q : ℚ) < h := by exact_mod_cast hq'
  have hdiv : (2 * h + 1) / 2 = h := by omega
  rw [corankThreeUniformOneTwoRatio, hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one,
    div_le_div_iff₀ (mul_pos hq₀ (by linarith)) (by linarith)]
  nlinarith only [sq_nonneg ((6 : ℚ) * q - (4 * h + 1)), sq_nonneg ((h : ℚ) - 3), hh']

/-- The coefficient of the mixed double/heavier term covers the dense
singleton/weight increases. -/
theorem corankThreeUniform_denseMixedCoefficient_bound (A : ℕ) (hA : 6 ≤ A) :
    2 * ((A : ℚ) - 1) ≤ (A.choose 2 : ℚ) - corankThreeUniformMixedMultiplier A * ((A : ℚ) - 2) := by
  let h := A / 2
  have hh : 3 ≤ h := by dsimp only [h]; omega
  have hh' : (3 : ℚ) ≤ h := by exact_mod_cast hh
  have h₀ : (h : ℚ) ≠ 0 := by linarith
  rcases Nat.mod_two_eq_zero_or_one A with he | ho
  · have hAnat : A = 2 * h := by dsimp only [h]; omega
    rw [hAnat, Nat.cast_choose_two ℚ (2 * h), corankThreeUniform_mixedMultiplier_even h hh,
      Nat.cast_mul, Nat.cast_two]
    have hn : (h : ℚ) - 1 ≠ 0 := by linarith
    have eq : ((2 : ℚ) * h - 1) * ((h : ℚ) - 2) / (2 * ((h : ℚ) - 1)) *
        ((2 : ℚ) * h - 2) = ((2 : ℚ) * h - 1) * ((h : ℚ) - 2) := by
      field_simp [hn]
    rw [eq]
    ring_nf
    exact le_rfl
  · have hAnat : A = 2 * h + 1 := by dsimp only [h]; omega
    have hc : (0 : ℚ) < 2 * h - 1 := by linarith
    have hb : corankThreeUniformMixedMultiplier (2 * h + 1) ≤
        (2 * (h : ℚ) + 1) * ((h : ℚ) - 2) / (2 * h - 1) := by
      apply (corankThreeUniform_mixedMultiplier_le_iff _ (by omega) _).mpr
      intro q hq hq'
      have hdiv : (2 * h + 1) / 2 = h := by omega
      rw [hdiv] at hq' ⊢
      have heq : (((2 * h + 1).choose 2 : ℕ) : ℚ) / h = 2 * (h : ℚ) + 1 := by
        rw [Nat.cast_choose_two ℚ (2 * h + 1), Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
        field_simp [h₀]
        ring
      rw [heq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (oddRatio_le_denseBound h q hh hq hq') (by positivity)
    have hmul := (le_div_iff₀ hc).mp hb
    rw [hAnat, Nat.cast_choose_two ℚ (2 * h + 1), Nat.cast_add, Nat.cast_mul, Nat.cast_two,
      Nat.cast_one]
    nlinarith only [hmul]

/-- At least one heavier point allows the full-mass slack to be written
as a sum of the three resource terms used in the dense bound. -/
theorem corankThreeUniform_fullMassSlack_factor (A x y : ℕ) (hA : 6 ≤ A) (hy : 0 < y) :
    corankThreeUniformFullMassSlack A x y =
      ((A.choose 2 : ℚ) / (A / 2 : ℕ) - 2 * corankThreeUniformMixedMultiplier A) * x * ((x : ℚ) - 1) +
        (x : ℚ) * ((A.choose 2 : ℚ) - corankThreeUniformMixedMultiplier A * ((A : ℚ) - 2)) *
          ((y : ℚ) - 1) +
        (A.choose 2 : ℚ) * ((y - 1).choose 2 : ℚ) := by
  have hh : ((A / 2 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show A / 2 ≠ 0 by omega)
  unfold corankThreeUniformFullMassSlack
  rw [Nat.cast_choose_two ℚ x, Nat.cast_choose_two ℚ (y - 1),
    Nat.cast_sub (show 1 ≤ y by omega), Nat.cast_one]
  field_simp [hh]
  ring

/-- With one heavier weight, the pure slack vanishes at the two
densest admissible counts. -/
theorem corankThreeUniform_densePureSlack_eq (A w y : ℕ) (hw : 3 ≤ w) (hA : 3 * w ≤ A) :
    corankThreeUniformFullMassSlack A 0 y +
        corankThreeUniformDenseGamma A w * y * ((A : ℚ) - (w : ℚ) * y) -
        corankThreeUniformDenseDelta A w * (y.choose 2 : ℚ) =
      (A.choose 2 : ℚ) * ((y : ℚ) - (A / w : ℕ)) * ((y : ℚ) - (A / w : ℕ) + 1) /
        ((A / w : ℕ) * (((A / w : ℕ) : ℚ) - 1)) := by
  let k : ℚ := (A / w : ℕ)
  let r : ℚ := (A % w : ℕ)
  have hw₀ : 0 < w := by omega
  have hk : (3 : ℚ) ≤ k := by
    dsimp only [k]
    exact_mod_cast (Nat.le_div_iff_mul_le hw₀).mpr hA
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw₀
  have hA' : (3 : ℚ) * w ≤ A := by exact_mod_cast hA
  have hm : (A : ℚ) = (w : ℚ) * k + r := by
    dsimp only [k, r]
    exact_mod_cast (Nat.div_add_mod A w).symm
  have hk₀ : k ≠ 0 := by linarith
  have hk₁ : k - 1 ≠ 0 := by linarith
  have hAw : (A : ℚ) - w ≠ 0 := by linarith
  unfold corankThreeUniformFullMassSlack corankThreeUniformDenseDelta corankThreeUniformDenseGamma
  simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, add_zero, Nat.choose_zero_succ, sub_zero,
    Nat.cast_choose_two ℚ y]
  dsimp only [k, r] at *
  field_simp [hk₀, hk₁, hAw]
  rw [hm]
  ring

theorem corankThreeUniform_densePureSlack_nonneg (A w y : ℕ) (hw : 3 ≤ w) (hA : 3 * w ≤ A) :
    0 ≤ corankThreeUniformFullMassSlack A 0 y +
        corankThreeUniformDenseGamma A w * y * ((A : ℚ) - (w : ℚ) * y) -
        corankThreeUniformDenseDelta A w * (y.choose 2 : ℚ) := by
  have hw₀ : 0 < w := by omega
  have hk : 3 ≤ A / w := (Nat.le_div_iff_mul_le hw₀).mpr hA
  have hk' : (3 : ℚ) ≤ (A / w : ℕ) := by exact_mod_cast hk
  rw [corankThreeUniform_densePureSlack_eq A w y hw hA]
  have hp : (0 : ℚ) ≤ ((y : ℚ) - (A / w : ℕ)) * ((y : ℚ) - (A / w : ℕ) + 1) := by
    by_cases hy : A / w ≤ y
    · have h : (0 : ℚ) ≤ (y : ℚ) - (A / w : ℕ) := sub_nonneg.mpr (by exact_mod_cast hy)
      exact mul_nonneg h (by linarith)
    · have h : (y : ℚ) + 1 ≤ (A / w : ℕ) := by exact_mod_cast (show y + 1 ≤ A / w by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  rw [mul_assoc]
  exact div_nonneg (mul_nonneg (by positivity) hp) (mul_nonneg (by positivity) (by linarith))

private theorem cast_mul_sub_one_nonneg (x : ℕ) : (0 : ℚ) ≤ (x : ℚ) * ((x : ℚ) - 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hx))

private theorem denseDoubleCoefficient_nonneg (A : ℕ) (hA : 6 ≤ A) :
    0 ≤ (A.choose 2 : ℚ) / (A / 2 : ℕ) - 2 * corankThreeUniformMixedMultiplier A := by
  have hh : (0 : ℚ) < (A / 2 : ℕ) := by exact_mod_cast (show 0 < A / 2 by omega)
  have he := (lt_div_iff₀ (mul_pos (by decide : (0 : ℚ) < 2) hh)).mp
    (corankThreeUniform_mixedMultiplier_bounds A hA).2
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hh).mpr
  linarith only [he]

private theorem fullMassSlack_diagonal_le (A x y : ℕ) (hA : 6 ≤ A) (hy : 0 < y) :
    (A.choose 2 : ℚ) * ((y - 1).choose 2 : ℚ) ≤ corankThreeUniformFullMassSlack A x y := by
  let D := (A.choose 2 : ℚ) / (A / 2 : ℕ) - 2 * corankThreeUniformMixedMultiplier A
  let K := (A.choose 2 : ℚ) - corankThreeUniformMixedMultiplier A * ((A : ℚ) - 2)
  have hD : 0 ≤ D := denseDoubleCoefficient_nonneg A hA
  have hK : 0 ≤ K := by
    have h := corankThreeUniform_denseMixedCoefficient_bound A hA
    have hA' : (6 : ℚ) ≤ A := by exact_mod_cast hA
    linarith only [h, hA']
  have hy' : (0 : ℚ) ≤ (y : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast hy)
  have hd : 0 ≤ D * x * ((x : ℚ) - 1) := by
    rw [mul_assoc]
    exact mul_nonneg hD (cast_mul_sub_one_nonneg x)
  have hk : 0 ≤ (x : ℚ) * K * ((y : ℚ) - 1) := by positivity
  rw [corankThreeUniform_fullMassSlack_factor A x y hA hy]
  linarith only [hd, hk]

private theorem denseSlack_single_weight (A p x w y : ℕ)
    (hw : 3 ≤ w) (hA : 3 * w ≤ A) (hy : 0 < y) (hmass : p + 2 * x + w * y = A) :
    0 ≤ corankThreeUniformFullMassSlack A x y +
        (p : ℚ) * (corankThreeUniformDenseGamma A w * y) -
        corankThreeUniformDenseDelta A w * (y.choose 2 : ℚ) := by
  have hA₆ : 6 ≤ A := by omega
  have hx : x ≤ A / 2 := by omega
  obtain ⟨hg, hg'⟩ := corankThreeUniform_denseGamma_bounds A w hw hA
  by_cases hy₁ : y = 1
  · subst y
    simp only [Nat.cast_one, mul_one, Nat.choose_eq_zero_of_lt (by decide : 1 < 2),
      Nat.cast_zero, mul_zero, sub_zero]
    exact add_nonneg (corankThreeUniform_fullMassSlack_nonneg A x 1 hA₆ hx) (by positivity)
  have hy₂ : (2 : ℚ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
  let D := (A.choose 2 : ℚ) / (A / 2 : ℕ) - 2 * corankThreeUniformMixedMultiplier A
  let K := (A.choose 2 : ℚ) - corankThreeUniformMixedMultiplier A * ((A : ℚ) - 2)
  let gamma := corankThreeUniformDenseGamma A w
  have hD : 0 ≤ D := denseDoubleCoefficient_nonneg A hA₆
  have hK : 4 * gamma ≤ K := by
    have h := corankThreeUniform_denseMixedCoefficient_bound A hA₆
    linarith only [hg', h]
  have hpay : 2 * gamma * y ≤ K * ((y : ℚ) - 1) := by
    calc
      _ ≤ (4 * gamma) * ((y : ℚ) - 1) := by
        have h := mul_nonneg hg.le (sub_nonneg.mpr hy₂)
        linarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by linarith)
  have hp : (p : ℚ) = (A : ℚ) - 2 * x - (w : ℚ) * y := by
    have h : (p : ℚ) + 2 * x + (w : ℚ) * y = A := by exact_mod_cast hmass
    linarith only [h]
  have hF : corankThreeUniformFullMassSlack A x y = corankThreeUniformFullMassSlack A 0 y +
      D * x * ((x : ℚ) - 1) + (x : ℚ) * K * ((y : ℚ) - 1) := by
    rw [corankThreeUniform_fullMassSlack_factor A x y hA₆ hy,
      corankThreeUniform_fullMassSlack_factor A 0 y hA₆ hy]
    simp only [D, K, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    ring
  calc
    _ = (corankThreeUniformFullMassSlack A 0 y +
        gamma * y * ((A : ℚ) - (w : ℚ) * y) -
        corankThreeUniformDenseDelta A w * (y.choose 2 : ℚ)) +
      (D * ((x : ℚ) * ((x : ℚ) - 1)) + x * (K * ((y : ℚ) - 1) - 2 * gamma * y)) := by
        rw [hF, hp]
        dsimp only [gamma]
        ring
    _ ≥ 0 := add_nonneg (corankThreeUniform_densePureSlack_nonneg A w y hw hA)
      (add_nonneg (mul_nonneg hD (cast_mul_sub_one_nonneg x))
        (mul_nonneg (by positivity) (sub_nonneg.mpr hpay)))

private theorem sum_choose_two_le {ι : Type*} (T : Finset ι) (n : ι → ℕ) :
    (∑ w ∈ T, ((n w).choose 2 : ℚ)) ≤ ((∑ w ∈ T, n w).choose 2 : ℚ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert w T hw ih =>
    rw [Finset.sum_insert hw, Finset.sum_insert hw]
    refine (add_le_add le_rfl ih).trans ?_
    simp only [Nat.cast_choose_two ℚ, Nat.cast_add]
    have h : 0 ≤ (n w : ℚ) * ((∑ i ∈ T, n i : ℕ) : ℚ) := by positivity
    linarith only [h]

private theorem sum_choose_two_le_of_two_weights {ι : Type*} (T : Finset ι) (n : ι → ℕ)
    (hT : 2 ≤ T.card) (hn : ∀ w ∈ T, 0 < n w) :
    (∑ w ∈ T, ((n w).choose 2 : ℚ)) ≤ (((∑ w ∈ T, n w) - 1).choose 2 : ℚ) := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let s := ∑ i ∈ T.erase w, n i
  have hsum : ∑ i ∈ T, n i = n w + s := (Finset.add_sum_erase T n hw).symm
  have hs : 0 < s := by
    have hpos : 0 < (T.erase w).card := by rw [Finset.card_erase_of_mem hw]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨v, hv, hn v (Finset.mem_of_mem_erase hv)⟩
  have hw₀ := hn w hw
  calc
    _ = ((n w).choose 2 : ℚ) + ∑ i ∈ T.erase w, ((n i).choose 2 : ℚ) := by
      exact (Finset.add_sum_erase T (fun i => ((n i).choose 2 : ℚ)) hw).symm
    _ ≤ ((n w).choose 2 : ℚ) + (s.choose 2 : ℚ) := add_le_add le_rfl (sum_choose_two_le (T.erase w) n)
    _ ≤ _ := by
      rw [hsum]
      simp only [Nat.cast_choose_two ℚ, Nat.cast_sub (show 1 ≤ n w + s by omega),
        Nat.cast_add, Nat.cast_one]
      have h := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hw₀ : (1 : ℚ) ≤ n w))
        (sub_nonneg.mpr (by exact_mod_cast hs : (1 : ℚ) ≤ s))
      linarith only [h]

/-- Slack after all selected dense-weight changes, on the finite support
of the positive heavier-weight counts. -/
def corankThreeUniformDenseSlack (A p x : ℕ) (T W : Finset ℕ) (n : ℕ → ℕ) : ℚ :=
  corankThreeUniformFullMassSlack A x (∑ w ∈ T, n w) +
    p * (∑ w ∈ T, (if w ∈ W then corankThreeUniformDenseGamma A w else 0) * n w) -
    ∑ w ∈ T, (if w ∈ W then corankThreeUniformDenseDelta A w else 0) * ((n w).choose 2 : ℚ)

/-- All of the dense-weight changes can be made simultaneously at full
mass. The selected weights need at least three copies within the cap. -/
theorem corankThreeUniform_denseSlack_nonneg (A p x : ℕ) (T W : Finset ℕ) (n : ℕ → ℕ)
    (hA : 9 ≤ A) (hT : ∀ w ∈ T, 0 < n w) (hW : ∀ w ∈ W, 3 ≤ w ∧ 3 * w ≤ A)
    (hmass : p + 2 * x + ∑ w ∈ T, w * n w = A) :
    0 ≤ corankThreeUniformDenseSlack A p x T W n := by
  have hA₆ : 6 ≤ A := by omega
  have hx : x ≤ A / 2 := by omega
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0] at *
    simpa [corankThreeUniformDenseSlack] using corankThreeUniform_fullMassSlack_nonneg A x 0 hA₆ hx
  by_cases h1 : T.card = 1
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
    by_cases hw : w ∈ W
    · simpa only [corankThreeUniformDenseSlack, Finset.sum_singleton, ite_eq_left hw] using
        denseSlack_single_weight A p x w (n w) (hW w hw).1 (hW w hw).2
          (hT w (Finset.mem_singleton_self _)) (by simpa only [Finset.sum_singleton] using hmass)
    · simpa [corankThreeUniformDenseSlack, hw] using
        corankThreeUniform_fullMassSlack_nonneg A x (n w) hA₆ hx
  have h2 : 2 ≤ T.card := by omega
  have hy : 0 < ∑ w ∈ T, n w := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨w, hw, hT w hw⟩
  have hgamma (w : ℕ) : 0 ≤ if w ∈ W then corankThreeUniformDenseGamma A w else 0 := by
    split_ifs with hw
    · exact (corankThreeUniform_denseGamma_bounds A w (hW w hw).1 (hW w hw).2).1.le
    · exact le_rfl
  have hδ (w : ℕ) : (if w ∈ W then corankThreeUniformDenseDelta A w else 0) ≤ (A.choose 2 : ℚ) := by
    split_ifs with hw
    · exact (corankThreeUniform_denseDelta_bounds A w (hW w hw).1 (hW w hw).2).2.le
    · positivity
  have hdiag :
      (∑ w ∈ T, (if w ∈ W then corankThreeUniformDenseDelta A w else 0) * ((n w).choose 2 : ℚ)) ≤
        (A.choose 2 : ℚ) * (((∑ w ∈ T, n w) - 1).choose 2 : ℚ) := by
    calc
      _ ≤ ∑ w ∈ T, (A.choose 2 : ℚ) * ((n w).choose 2 : ℚ) :=
        Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_right (hδ w) (by positivity))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_choose_two_le_of_two_weights T n h2 hT) (by positivity)
  have hF := fullMassSlack_diagonal_le A x (∑ w ∈ T, n w) hA₆ hy
  have hadd : 0 ≤ (p : ℚ) *
      (∑ w ∈ T, (if w ∈ W then corankThreeUniformDenseGamma A w else 0) * n w) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => mul_nonneg (hgamma w) (by positivity))
  unfold corankThreeUniformDenseSlack
  linarith only [hdiag, hF, hadd]

/-- At the caps for the mixed-pair discount the increase for a selected
weight with at least four copies is at least a quarter of the cap minus one. -/
theorem corankThreeUniform_denseGamma_ge_quarter (A w : ℕ) (hw : 3 ≤ w) (hA : 4 * w ≤ A) :
    ((A : ℚ) - 1) / 4 ≤ corankThreeUniformDenseGamma A w := by
  let k : ℚ := (A / w : ℕ)
  have hk : (4 : ℚ) ≤ k := by
    dsimp only [k]
    exact_mod_cast (Nat.le_div_iff_mul_le (show 0 < w by omega)).mpr hA
  have hw' : (3 : ℚ) ≤ w := by exact_mod_cast hw
  have hA' : (4 : ℚ) * w ≤ A := by exact_mod_cast hA
  have hd : 0 < k * ((A : ℚ) - w) := mul_pos (by linarith) (by linarith)
  have hle : k * ((A : ℚ) - w) ≤ 2 * A * (k - 2) := by
    have hm := mul_nonneg (show (0 : ℚ) ≤ A by positivity) (sub_nonneg.mpr hk)
    have hwk := mul_nonneg (show 0 ≤ k by linarith) (show (0 : ℚ) ≤ w by positivity)
    nlinarith only [hm, hwk]
  have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ ((A : ℚ) - 1) / 4 by linarith)
  unfold corankThreeUniformDenseGamma
  rw [le_div_iff₀ hd, Nat.cast_choose_two ℚ A]
  linarith only [hm]

/-- Enough remainder room leaves at least two units of (A-1) per
selected diagonal pair after decreasing its price. -/
theorem corankThreeUniform_denseDiagonalReserve (A w : ℕ) (hw : 3 ≤ w)
    (hA : 3 * w ≤ A) (hr : A % w + 1 ≤ A / w) :
    2 * ((A : ℚ) - 1) ≤ (A.choose 2 : ℚ) - corankThreeUniformDenseDelta A w := by
  let k : ℚ := (A / w : ℕ)
  let r : ℚ := (A % w : ℕ)
  let gamma := corankThreeUniformDenseGamma A w
  have hw₀ : 0 < w := by omega
  have hk : (3 : ℚ) ≤ k := by
    dsimp only [k]
    exact_mod_cast (Nat.le_div_iff_mul_le hw₀).mpr hA
  have hk₀ : 0 < k := by linarith
  have hk₁ : 0 < k - 1 := by linarith
  have hr' : r + 1 ≤ k := by dsimp only [r, k]; exact_mod_cast hr
  have hr₀ : 0 ≤ r := by dsimp only [r]; positivity
  have hw' : (3 : ℚ) ≤ w := by exact_mod_cast hw
  have hA' : (3 : ℚ) * w ≤ A := by exact_mod_cast hA
  have hkw : (w : ℚ) * k ≤ A := by
    dsimp only [k]
    exact_mod_cast (Nat.mul_comm (A / w) w ▸ Nat.div_mul_le_self A w)
  have hgamma : 2 * gamma ≤ (A : ℚ) - 1 := by
    have h := (corankThreeUniform_denseGamma_bounds A w hw hA).2
    linarith only [h]
  have hsub : 2 * r * gamma / (k - 1) ≤ ((A : ℚ) - 1) * (r / (k - 1)) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hk₁.le
    have h := mul_le_mul_of_nonneg_left hgamma hr₀
    linarith only [h]
  have hwdiv : (w : ℚ) ≤ A / k := (le_div_iff₀ hk₀).mpr hkw
  have hrdiv : r / (k - 1) ≤ 1 := by
    apply (div_le_iff₀ hk₁).mpr
    linarith only [hr']
  have h := mul_le_mul_of_nonneg_left
    (show (2 : ℚ) ≤ A / k - r / (k - 1) by linarith only [hw', hwdiv, hrdiv])
    (show (0 : ℚ) ≤ (A : ℚ) - 1 by linarith)
  have he : (A.choose 2 : ℚ) - corankThreeUniformDenseDelta A w =
      ((A : ℚ) - 1) * (A / k) - 2 * r * gamma / (k - 1) := by
    unfold corankThreeUniformDenseDelta
    rw [Nat.cast_choose_two ℚ A]
    dsimp only [r, k, gamma] at *
    field_simp [hk₀.ne']
    ring
  rw [he]
  linarith only [h, hsub]

/-- The selected weights for the `(3,4)` discount. -/
def corankThreeUniformDiscountWeights : Finset ℕ := {3, 4, 5}

theorem corankThreeUniform_discountWeights_bounds (A : ℕ) (hA : 40 ≤ A) :
    ∀ w ∈ corankThreeUniformDiscountWeights, 3 ≤ w ∧ 3 * w ≤ A := by
  intro w hw
  simp only [corankThreeUniformDiscountWeights, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> omega

private theorem mixedWeightCounts_split (T : Finset ℕ) (h3 : 3 ∈ T) (h4 : 4 ∈ T)
    {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ w ∈ T, f w = f 3 + f 4 + ∑ w ∈ (T.erase 3).erase 4, f w := by
  have h4' : 4 ∈ T.erase 3 := Finset.mem_erase.mpr ⟨by decide, h4⟩
  rw [← Finset.add_sum_erase T f h3, ← Finset.add_sum_erase (T.erase 3) f h4', add_assoc]

/-- Two specified weights contribute the product of their decremented
counts to the mixed reserve. Each additional heavy point contributes
at least the combined count of the two weights minus one. -/
theorem corankThreeUniform_mixedWeightReserve (T : Finset ℕ) (n : ℕ → ℕ)
    (h3 : 3 ∈ T) (h4 : 4 ∈ T) (hm : 0 < n 3) (hn : 0 < n 4) :
    let z := ∑ w ∈ (T.erase 3).erase 4, n w
    ((n 3 : ℚ) - 1) * ((n 4 : ℚ) - 1) + (z : ℚ) * ((n 3 : ℚ) + n 4 - 1) ≤
      (((∑ w ∈ T, n w) - 1).choose 2 : ℚ) - ∑ w ∈ T, ((n w).choose 2 : ℚ) := by
  let z := ∑ w ∈ (T.erase 3).erase 4, n w
  have hsum : ∑ w ∈ T, n w = n 3 + n 4 + z := mixedWeightCounts_split T h3 h4 n
  have hdiag : ∑ w ∈ T, ((n w).choose 2 : ℚ) ≤
      ((n 3).choose 2 : ℚ) + ((n 4).choose 2 : ℚ) + (z.choose 2 : ℚ) := by
    rw [mixedWeightCounts_split T h3 h4]
    exact add_le_add le_rfl (sum_choose_two_le ((T.erase 3).erase 4) n)
  have he : ((n 3 : ℚ) - 1) * ((n 4 : ℚ) - 1) + (z : ℚ) * ((n 3 : ℚ) + n 4 - 1) =
      (((n 3 + n 4 + z - 1).choose 2 : ℕ) : ℚ) -
        ((n 3).choose 2 : ℚ) - ((n 4).choose 2 : ℚ) - (z.choose 2 : ℚ) := by
    simp only [Nat.cast_choose_two ℚ, Nat.cast_sub (show 1 ≤ n 3 + n 4 + z by omega),
      Nat.cast_add, Nat.cast_one]
    ring
  dsimp only
  rw [hsum]
  change ((n 3 : ℚ) - 1) * ((n 4 : ℚ) - 1) + (z : ℚ) * ((n 3 : ℚ) + n 4 - 1) ≤ _
  rw [he]
  linarith only [hdiag]

/-- At full mass, the simultaneous dense changes leave enough slack to
discount every `(3,4)` pair by (A-1) units of the singleton anchor. -/
theorem corankThreeUniform_denseSlack_covers_discount (A p x : ℕ) (T : Finset ℕ) (n : ℕ → ℕ)
    (hA : 40 ≤ A) (hn : ∀ w ∈ T, 0 < n w) (hs : ∀ w, 3 ≤ w → 0 < n w → w ∈ T)
    (hmass : p + 2 * x + ∑ w ∈ T, w * n w = A) :
    ((A : ℚ) - 1) * (n 3 : ℚ) * n 4 ≤
      corankThreeUniformDenseSlack A p x T corankThreeUniformDiscountWeights n := by
  let W := corankThreeUniformDiscountWeights
  let N : ℚ := A.choose 2
  let D := N / (A / 2 : ℕ) - 2 * corankThreeUniformMixedMultiplier A
  let K := N - corankThreeUniformMixedMultiplier A * ((A : ℚ) - 2)
  let Y := ∑ w ∈ T, n w
  let z := ∑ w ∈ (T.erase 3).erase 4, n w
  let E := ((Y - 1).choose 2 : ℚ) - ∑ w ∈ T, ((n w).choose 2 : ℚ)
  let reserve (w : ℕ) := (N - (if w ∈ W then corankThreeUniformDenseDelta A w else 0)) *
    ((n w).choose 2 : ℚ)
  let charge (w : ℕ) := (if w ∈ W then corankThreeUniformDenseGamma A w else 0) * (n w : ℚ)
  let slack := corankThreeUniformDenseSlack A p x T W n
  have hW := corankThreeUniform_discountWeights_bounds A hA
  have hA₆ : 6 ≤ A := by omega
  have hA' : (40 : ℚ) ≤ A := by exact_mod_cast hA
  have hA₁ : (0 : ℚ) ≤ (A : ℚ) - 1 := by linarith only [hA']
  have hslack : 0 ≤ slack :=
    corankThreeUniform_denseSlack_nonneg A p x T W n (by omega) hn hW hmass
  by_cases hm : n 3 = 0
  · simpa only [hm, Nat.cast_zero, mul_zero, zero_mul] using hslack
  by_cases hq : n 4 = 0
  · simpa only [hq, Nat.cast_zero, mul_zero] using hslack
  have hm₀ := Nat.pos_of_ne_zero hm
  have hq₀ := Nat.pos_of_ne_zero hq
  have h3 := hs 3 (by decide) hm₀
  have h4 := hs 4 (by decide) hq₀
  have h3W : 3 ∈ W := by decide
  have h4W : 4 ∈ W := by decide
  have hm₁ : (1 : ℚ) ≤ n 3 := by exact_mod_cast hm₀
  have hq₁ : (1 : ℚ) ≤ n 4 := by exact_mod_cast hq₀
  have hY : Y = n 3 + n 4 + z := mixedWeightCounts_split T h3 h4 n
  have hy : 0 < Y := by omega
  have hE : ((n 3 : ℚ) - 1) * ((n 4 : ℚ) - 1) + (z : ℚ) * ((n 3 : ℚ) + n 4 - 1) ≤ E :=
    corankThreeUniform_mixedWeightReserve T n h3 h4 hm₀ hq₀
  have hEm : ((n 3 : ℚ) - 1) * ((n 4 : ℚ) - 1) ≤ E := by
    have hs' : 0 ≤ (z : ℚ) * ((n 3 : ℚ) + n 4 - 1) :=
      mul_nonneg (by positivity) (by linarith only [hm₁, hq₁])
    linarith only [hE, hs']
  have hE₀ : 0 ≤ E :=
    (mul_nonneg (sub_nonneg.mpr hm₁) (sub_nonneg.mpr hq₁)).trans hEm
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hD : 0 ≤ D := denseDoubleCoefficient_nonneg A hA₆
  have hK := corankThreeUniform_denseMixedCoefficient_bound A hA₆
  change 2 * ((A : ℚ) - 1) ≤ K at hK
  have hK₀ : 0 ≤ K := by linarith only [hK, hA₁]
  have hDterm : 0 ≤ D * x * ((x : ℚ) - 1) := by
    rw [mul_assoc]
    exact mul_nonneg hD (cast_mul_sub_one_nonneg x)
  have hKterm : 0 ≤ (x : ℚ) * K * ((Y : ℚ) - 1) :=
    mul_nonneg (mul_nonneg (by positivity) hK₀) (sub_nonneg.mpr (by exact_mod_cast hy))
  have hr₀ (w : ℕ) : 0 ≤ reserve w := by
    refine mul_nonneg (sub_nonneg.mpr ?_) (by positivity)
    split_ifs with h
    · exact (corankThreeUniform_denseDelta_bounds A w (hW w h).1 (hW w h).2).2.le
    · exact hN
  have hc₀ (w : ℕ) : 0 ≤ charge w := by
    refine mul_nonneg ?_ (by positivity)
    split_ifs with h
    · exact (corankThreeUniform_denseGamma_bounds A w (hW w h).1 (hW w h).2).1.le
    · exact le_rfl
  have hRes : 0 ≤ ∑ w ∈ T, reserve w := Finset.sum_nonneg fun w _ => hr₀ w
  have hCh : 0 ≤ (p : ℚ) * ∑ w ∈ T, charge w :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => hc₀ w)
  have hdecomp : slack =
      D * x * ((x : ℚ) - 1) + x * K * ((Y : ℚ) - 1) + N * E +
        (∑ w ∈ T, reserve w) + p * (∑ w ∈ T, charge w) := by
    dsimp only [slack, corankThreeUniformDenseSlack, reserve, charge, E]
    rw [corankThreeUniform_fullMassSlack_factor A x Y hA₆ hy]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [D, K, N, Y]
    ring
  have hEs : N * E ≤ slack := by rw [hdecomp]; linarith only [hDterm, hKterm, hCh, hRes]
  have hRs : (∑ w ∈ T, reserve w) ≤ slack := by
    rw [hdecomp]
    linarith only [hDterm, hKterm, hCh, mul_nonneg hN hE₀]
  have hdiag_pay (w : ℕ) (hw : w = 3 ∨ w = 4) (hw' : 2 ≤ n w) :
      ((A : ℚ) - 1) * (n w : ℚ) ≤ reserve w := by
    have hw₃ : 3 ≤ w := by omega
    have hwA : 3 * w ≤ A := by omega
    have hwW : w ∈ W := by rcases hw with rfl | rfl <;> assumption
    have hk : 10 ≤ A / w := (Nat.le_div_iff_mul_le (show 0 < w by omega)).mpr (by omega)
    have hr := Nat.mod_lt A (show 0 < w by omega)
    have hdelta := corankThreeUniform_denseDiagonalReserve A w hw₃ hwA (by omega)
    have hn' : (n w : ℚ) ≤ 2 * ((n w).choose 2 : ℚ) := by
      rw [Nat.cast_choose_two ℚ (n w)]
      have hn₂ : (2 : ℚ) ≤ n w := by exact_mod_cast hw'
      nlinarith only [mul_nonneg (show (0 : ℚ) ≤ n w by positivity) (sub_nonneg.mpr hn₂)]
    calc
      _ ≤ (2 * ((A : ℚ) - 1)) * ((n w).choose 2 : ℚ) := by
        have h := mul_le_mul_of_nonneg_left hn' hA₁
        linarith only [h]
      _ ≤ _ := by
        simpa only [reserve, ite_eq_left hwW] using
          mul_le_mul_of_nonneg_right hdelta (show (0 : ℚ) ≤ (n w).choose 2 by positivity)
  have hAquarter : (A : ℚ) - 1 ≤ N / 4 := by
    dsimp only [N]
    rw [Nat.cast_choose_two ℚ A]
    nlinarith only [mul_nonneg hA₁ (show (0 : ℚ) ≤ (A : ℚ) - 8 by linarith only [hA'])]
  change ((A : ℚ) - 1) * (n 3 : ℚ) * n 4 ≤ slack
  by_cases hm₂ : 2 ≤ n 3
  · by_cases hq₂ : 2 ≤ n 4
    · have hm' : (2 : ℚ) ≤ n 3 := by exact_mod_cast hm₂
      have hq' : (2 : ℚ) ≤ n 4 := by exact_mod_cast hq₂
      have hmix : (n 3 : ℚ) * n 4 / 4 ≤ E := by
        nlinarith only [hEm, hm', hq', mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hq')]
      calc
        _ ≤ N * ((n 3 : ℚ) * n 4 / 4) := by
          have h := mul_le_mul_of_nonneg_right hAquarter (show (0 : ℚ) ≤ (n 3 : ℚ) * n 4 by positivity)
          linarith only [h]
        _ ≤ N * E := mul_le_mul_of_nonneg_left hmix hN
        _ ≤ slack := hEs
    · have hq' : n 4 = 1 := by omega
      simpa only [hq', Nat.cast_one, mul_one] using
        (hdiag_pay 3 (Or.inl rfl) hm₂).trans
          ((Finset.single_le_sum (f := reserve) (fun w _ => hr₀ w) h3).trans hRs)
  have hm' : n 3 = 1 := by omega
  by_cases hq₂ : 2 ≤ n 4
  · simpa only [hm', Nat.cast_one, mul_one] using
      (hdiag_pay 4 (Or.inr rfl) hq₂).trans
        ((Finset.single_le_sum (f := reserve) (fun w _ => hr₀ w) h4).trans hRs)
  have hq' : n 4 = 1 := by omega
  rw [hm', hq', Nat.cast_one, mul_one, mul_one]
  by_cases hz : 0 < z
  · have hz' : (1 : ℚ) ≤ z := by exact_mod_cast hz
    have hE' : 1 ≤ E := by
      simp only [hm', hq', Nat.cast_one, sub_self, zero_mul, zero_add] at hE
      linarith only [hE, hz']
    calc
      _ ≤ N := by linarith only [hAquarter, hN]
      _ ≤ N * E := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE' hN
      _ ≤ slack := hEs
  have hU : (T.erase 3).erase 4 = ∅ := by
    by_contra h
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact hz (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨w, hw, hn w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))⟩)
  have hT : T = {3, 4} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_contra! hne
      have he := Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, hw⟩⟩
      rw [hU] at he
      exact Finset.notMem_empty w he
    · rintro (rfl | rfl)
      · exact h3
      · exact h4
  let G := corankThreeUniformDenseGamma A 3 + corankThreeUniformDenseGamma A 4
  have hG : ((A : ℚ) - 1) / 4 ≤ G := by
    have h := corankThreeUniform_denseGamma_ge_quarter A 3 (by decide) (by omega)
    have h4g := (corankThreeUniform_denseGamma_bounds A 4 (by decide) (by omega)).1
    dsimp only [G]
    linarith only [h, h4g]
  have hKG : 0 ≤ K - 2 * G := by
    have h3g := (corankThreeUniform_denseGamma_bounds A 3 (by decide) (by omega)).2
    have h4g := (corankThreeUniform_denseGamma_bounds A 4 (by decide) (by omega)).2
    dsimp only [G]
    linarith only [hK, h3g, h4g]
  have hG₀ : 0 ≤ G := by linarith only [hG, hA₁]
  have hpay : (A : ℚ) - 1 ≤ ((A : ℚ) - 7) * G := by
    have h := mul_le_mul_of_nonneg_right (show (4 : ℚ) ≤ (A : ℚ) - 7 by linarith only [hA']) hG₀
    linarith only [hG, h]
  have hxpay : 0 ≤ (x : ℚ) * (K - 2 * G) := mul_nonneg (by positivity) hKG
  have hp : (p : ℚ) + 2 * x + 7 = A := by
    have h : p + 2 * x + 7 = A := by simpa [hT, hm', hq'] using hmass
    exact_mod_cast h
  have hform : slack = D * x * ((x : ℚ) - 1) + x * K + p * G := by
    dsimp only [slack, corankThreeUniformDenseSlack]
    simp [hT, hm', hq', W, corankThreeUniformDiscountWeights]
    rw [corankThreeUniform_fullMassSlack_factor A x 2 hA₆ (by decide)]
    norm_num
    dsimp only [D, K, N, G]
  rw [hform]
  nlinarith only [hDterm, hpay, hxpay, congrArg (fun z : ℚ => z * G) hp]

end
end DaisyRips
