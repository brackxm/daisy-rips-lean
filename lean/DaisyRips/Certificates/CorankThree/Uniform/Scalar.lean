/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformPotential

open Finset
open scoped Classical

namespace DaisyRips
noncomputable section

/-- The three unscaled cubic values in the candidate loss formula are
abstracted as q₀, q₁ and q₂ here. -/
def corankThreeUniformCandidateLoss (A g : ℕ) (C q₀ q₁ q₂ : ℚ) : ℚ :=
  (2 : ℚ)^A * (((g : ℚ)+2)*((g : ℚ)+1)/2 * (q₀+3*C/4) -
    (g : ℚ)*((g : ℚ)+2)/2 * (q₁+C) + (g : ℚ)*((g : ℚ)+1)/8 * (q₂+C))

def corankThreeUniformLossUpper (A g : ℕ) (C U : ℚ) : ℚ :=
  U * ((1+(g:ℚ)/A)*(1+2*(g:ℚ)/A)+(g:ℚ)/2+1/8) +
    (2:ℚ)^A*C*(1+(g:ℚ)/A+1/8)

def corankThreeUniformCandidateLower (A g : ℕ) (C U : ℚ) : ℚ :=
  U*(1+13*(g:ℚ)/24+(g:ℚ)^2/12) + (2:ℚ)^A*C*((g:ℚ)+3)/4

theorem corankThreeUniformCandidateLower_le (A g : ℕ) (C q₀ q₁ q₂ : ℚ)
    (hq₁ : q₁ ≤ 13/12*q₀) (hq₂ : q₀ ≤ q₂) :
    corankThreeUniformCandidateLower A g C ((2:ℚ)^A*q₀) ≤
      corankThreeUniformCandidateLoss A g C q₀ q₁ q₂ := by
  unfold corankThreeUniformCandidateLower corankThreeUniformCandidateLoss
  calc
    _ = (2:ℚ)^A * (((g : ℚ)+2)*((g : ℚ)+1)/2 * (q₀+3*C/4) -
      (g : ℚ)*((g : ℚ)+2)/2 * (13/12*q₀+C) + (g : ℚ)*((g : ℚ)+1)/8 * (q₀+C)) := by ring
    _ ≤ _ := by gcongr

/-- The normalized gap in the uniform large-cap comparison. -/
def corankThreeUniformGap (A g : ℕ) (C U : ℚ) : ℚ :=
  U * (197 * (g : ℚ)^2 / 2400 - (g : ℚ) / 30 - 1 / 8) +
    (2 : ℚ)^A * C * (9 * (g : ℚ) / 40 - 3 / 8)

theorem corankThreeUniformGap_pos (A g : ℕ) (C U : ℚ)
    (hg : 4 ≤ g) (hC : 0 ≤ C) (hU : 0 < U) :
    0 < corankThreeUniformGap A g C U := by
  have hg' : (4 : ℚ) ≤ g := by exact_mod_cast hg
  have hquad : (g : ℚ)^2 / 16 ≥ (g : ℚ) / 4 := by
    nlinarith [mul_nonneg (show 0 ≤ (g : ℚ) by positivity)
      (show 0 ≤ (g : ℚ) - 4 by linarith)]
  have hq : 0 < 197 * (g : ℚ)^2 / 2400 - (g : ℚ) / 30 - 1 / 8 := by
    nlinarith [sq_nonneg (g : ℚ)]
  have hc : 0 ≤ 9 * (g : ℚ) / 40 - 3 / 8 := by linarith
  unfold corankThreeUniformGap
  exact add_pos_of_pos_of_nonneg (mul_pos hU hq) (mul_nonneg (by positivity) hc)

/-- Substituting the endpoint A = 40 in the loss upper bound gives the
explicit margin, including the contribution from the heaviest class. -/
theorem corankThreeUniformGap_le_candidateLower_sub_lossUpper (A g : ℕ) (C U : ℚ)
    (hA : 40 ≤ A) (hC : 0 ≤ C) (hU : 0 ≤ U) :
    corankThreeUniformGap A g C U ≤
      corankThreeUniformCandidateLower A g C U - corankThreeUniformLossUpper A g C U := by
  have hA' : (40 : ℚ) ≤ A := by exact_mod_cast hA
  have hr : (g : ℚ) / A ≤ (g : ℚ) / 40 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hA'
  have hr₂ : 2 * (g : ℚ) / A ≤ 2 * (g : ℚ) / 40 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hA'
  have hmul : (1 + (g : ℚ) / A) * (1 + 2 * (g : ℚ) / A) ≤
      (1 + (g : ℚ) / 40) * (1 + 2 * (g : ℚ) / 40) := by
    gcongr
  have hUpper : corankThreeUniformLossUpper A g C U ≤
      U * ((1 + (g : ℚ) / 40) * (1 + 2 * (g : ℚ) / 40) + (g : ℚ) / 2 + 1 / 8) +
        (2 : ℚ)^A * C * (1 + (g : ℚ) / 40 + 1 / 8) := by
    unfold corankThreeUniformLossUpper
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hmul]) hU)
      (mul_le_mul_of_nonneg_left (by linarith only [hr]) (by positivity))
  calc
    _ = corankThreeUniformCandidateLower A g C U -
        (U * ((1 + (g : ℚ) / 40) * (1 + 2 * (g : ℚ) / 40) + (g : ℚ) / 2 + 1 / 8) +
          (2 : ℚ)^A * C * (1 + (g : ℚ) / 40 + 1 / 8)) := by
      unfold corankThreeUniformGap corankThreeUniformCandidateLower
      ring
    _ ≤ _ := sub_le_sub_left hUpper _

/-- A bound with a uniformly positive margin, even when the maximum
possible heavy-class contribution U/2 is allowed. -/
theorem corankThreeUniformLossUpper_lt_candidateLower (A g : ℕ) (C U : ℚ)
    (hA : 40 ≤ A) (hg : 4 ≤ g) (hC : 0 ≤ C) (hU : 0 < U) :
    corankThreeUniformLossUpper A g C U < corankThreeUniformCandidateLower A g C U :=
  sub_pos.mp (lt_of_lt_of_le (corankThreeUniformGap_pos A g C U hg hC hU)
    (corankThreeUniformGap_le_candidateLower_sub_lossUpper A g C U hA hC hU.le))

theorem corankThreeUniformLossUpper_lt_candidateLoss (A g : ℕ) (C q₀ q₁ q₂ : ℚ)
    (hA : 40 ≤ A) (hg : 4 ≤ g) (hC : 0 ≤ C) (hq₀ : 0 < q₀)
    (hq₁ : q₁ ≤ 13/12*q₀) (hq₂ : q₀ ≤ q₂) :
    corankThreeUniformLossUpper A g C ((2:ℚ)^A*q₀) <
      corankThreeUniformCandidateLoss A g C q₀ q₁ q₂ :=
  (corankThreeUniformLossUpper_lt_candidateLower A g C _ hA hg hC (by positivity)).trans_le
    (corankThreeUniformCandidateLower_le A g C q₀ q₁ q₂ hq₁ hq₂)

private theorem succ_le_two_pow (d : ℕ) : d + 1 ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ]
    omega

/-- A soft endpoint estimate for each exponential class term. -/
theorem corankThreeUniform_pow_class_le (A i : ℕ) (hi : 0 < i) (hiA : i ≤ A) :
    (2:ℚ)^i - 1 ≤ (2:ℚ)^A * (i:ℚ)/A := by
  have hA : (0:ℚ) < A := by exact_mod_cast (lt_of_lt_of_le hi hiA)
  let d := A-i
  have he : A = i+d := by omega
  have hmass : A ≤ i*2^d := calc
    A = i+d := he
    _ ≤ i+i*d := by
      have hh := Nat.mul_le_mul_right d hi
      exact Nat.add_le_add_left (by simpa [Nat.mul_comm] using hh) i
    _ = i*(d+1) := by ring
    _ ≤ i*2^d := Nat.mul_le_mul_left i (succ_le_two_pow d)
  have hmass' : (A : ℚ) ≤ (i : ℚ) * (2:ℚ)^d := by exact_mod_cast hmass
  apply (le_div_iff₀ hA).2
  calc
    _ ≤ (2:ℚ)^i * A := by gcongr; linarith
    _ ≤ (2:ℚ)^i * ((i:ℚ) * (2:ℚ)^d) := mul_le_mul_of_nonneg_left hmass' (by positivity)
    _ = _ := by
      conv_rhs => rw [he, pow_add]
      ring

/-- The separate class-charge expression in the uniform global proof. -/
def corankThreeUniformClassLoss {ι : Type*} (A g : ℕ) (F₀ C : ℚ)
    (V : ℕ → ℚ) (S : Finset ι) (a : ι → ℕ) : ℚ :=
  F₀ + C*(∑ i ∈ S, ((2:ℚ)^(a i)-1)) + (1+(g:ℚ)/A)*V A +
    (g:ℚ)*(∑ i ∈ S, ((a i:ℚ)/A*V A - V (a i)) / ((A:ℚ)-(a i:ℚ)))

/-- The global loss estimate follows from positivity of the scalar potential
and the single endpoint estimate at A-1. At most one class can be heavy. -/
theorem corankThreeUniformClassLoss_le {ι : Type*} (A g : ℕ) (F₀ C U : ℚ)
    (V : ℕ → ℚ) (S : Finset ι) (a : ι → ℕ)
    (hA : 40 ≤ A) (hC : 0 ≤ C) (hU : 0 < U) (hVA : V A ≤ U)
    (hF : F₀ ≤ U/8 + C) (hV : ∀ z, 0 < z → z < A → 0 ≤ V z)
    (hTop : (((A-1:ℕ):ℚ)/A*V A - V (A-1)) ≤ U/2)
    (hs : ∑ i ∈ S, a i = A+g) (ha : ∀ i ∈ S, 0 < a i ∧ a i < A)
    (hPair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i + a j ≤ A) :
    corankThreeUniformClassLoss A g F₀ C V S a ≤ corankThreeUniformLossUpper A g C U := by
  have hAr : (0:ℚ) < A := by exact_mod_cast (show 0 < A by omega)
  have hcast : (∑ i ∈ S, (a i:ℚ)) = (A:ℚ)+g := by exact_mod_cast hs
  have hW : (∑ i ∈ S, ((2:ℚ)^(a i)-1)) ≤ (2:ℚ)^A * (1+(g:ℚ)/A) := by
    calc
      _ ≤ ∑ i ∈ S, (2:ℚ)^A*(a i:ℚ)/A := Finset.sum_le_sum fun i hi =>
        corankThreeUniform_pow_class_le A (a i) (ha i hi).1 (ha i hi).2.le
      _ = _ := by
        simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, hcast]
        field_simp
  let R := S.filter (fun i => A < 2*a i)
  have hR : R.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hne
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    have hh := hPair i hi'.1 j hj'.1 hne
    omega
  have hsmall (i : ι) (hi : i∈S) (h : 2*a i ≤ A) :
      ((a i:ℚ)/A*V A-V (a i))/((A:ℚ)-a i) ≤ 2*(a i:ℚ)*U/(A:ℚ)^2 := by
    have hw := ha i hi
    have hpos : (0:ℚ) ≤ a i := by positivity
    have hden : (0:ℚ) < (A:ℚ)-a i := sub_pos.mpr (by exact_mod_cast hw.2)
    have htwo : (2:ℚ)*a i ≤ A := by exact_mod_cast h
    have hv := hV (a i) hw.1 hw.2
    calc
      _ ≤ ((a i:ℚ)/A*U)/((A:ℚ)-a i) := (div_le_div_iff_of_pos_right hden).mpr (by
        have hl := mul_le_mul_of_nonneg_left hVA (show 0 ≤ (a i:ℚ)/A by positivity)
        linarith)
      _ ≤ ((a i:ℚ)/A*U)/((A:ℚ)/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by field_simp
  have hheavy (i : ι) (hi : i∈S) :
      ((a i:ℚ)/A*V A - V (a i))/((A:ℚ)-a i) ≤ U/2 := by
    obtain ⟨hpos, hlt⟩ := ha i hi
    by_cases he : a i = A-1
    · rw [he]
      have hh : (A:ℚ) - ((A-1:ℕ):ℚ) = 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      simpa only [hh, div_one] using hTop
    · have hd : (2:ℚ) ≤ (A:ℚ)-a i := by
        have h : 2+a i ≤ A := by omega
        have hr : (2:ℚ)+a i ≤ A := by exact_mod_cast h
        linarith
      have hden : (0:ℚ) < (A:ℚ)-a i := by linarith
      have hg₁ : (a i:ℚ)/A ≤ 1 := (div_le_one hAr).mpr (by exact_mod_cast hlt.le)
      have hUV : (a i:ℚ)/A*V A - V (a i) ≤ U := by
        have hl := mul_le_mul_of_nonneg_left hVA (show 0 ≤ (a i:ℚ)/A by positivity)
        have hh := mul_le_mul_of_nonneg_right hg₁ hU.le
        have hv := hV _ hpos hlt
        linarith
      exact ((div_le_div_iff_of_pos_right hden).mpr hUV).trans
        (div_le_div_of_nonneg_left hU.le (by norm_num) hd)
  have hJ : (∑ i ∈ S, ((a i:ℚ)/A*V A-V (a i))/((A:ℚ)-a i)) ≤
      (2*U/(A:ℚ)^2)*((A:ℚ)+g)+U/2 := by
    calc
      _ ≤ ∑ i ∈ S, ((2*U/(A:ℚ)^2)*(a i:ℚ) +
          (if A < 2*a i then U/2 else 0)) := by
        apply Finset.sum_le_sum
        intro i hi
        split
        · have hh := hheavy i hi
          have hh' : 0 ≤ (2*U/(A:ℚ)^2)*(a i:ℚ) := by positivity
          linarith
        · have hh := hsmall i hi (by omega)
          calc
            _ ≤ 2*(a i:ℚ)*U/(A:ℚ)^2 := hh
            _ = _ := by ring
      _ = (2*U/(A:ℚ)^2)*((A:ℚ)+g) + (R.card:ℚ)*(U/2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcast, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, R]
      _ ≤ _ := by
        have hc : (R.card:ℚ) ≤ 1 := by exact_mod_cast hR
        nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ U/2 by positivity)]
  have hCscale : C ≤ (2:ℚ)^A*C/8 := by
    have hp : (8:ℚ) ≤ (2:ℚ)^A := by
      have hh : (2:ℚ)^3 ≤ (2:ℚ)^A := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hh
      exact hh
    nlinarith [mul_le_mul_of_nonneg_right hp hC]
  unfold corankThreeUniformClassLoss corankThreeUniformLossUpper
  calc
    _ ≤ U/8 + (2:ℚ)^A*C/8 + C*((2:ℚ)^A*(1+(g:ℚ)/A)) +
      (1+(g:ℚ)/A)*U + (g:ℚ)*((2*U/(A:ℚ)^2)*((A:ℚ)+g)+U/2) := by
        gcongr; linarith
    _ = _ := by field_simp; ring

end
end DaisyRips
