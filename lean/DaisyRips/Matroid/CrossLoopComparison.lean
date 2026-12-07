/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CrossLoopCertificates

open Finset Set Multiset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

theorem matroidCrossLoopGap_large_pos (ell A t r : ℕ)
    (hA : 5 ≤ A) (hr : r < A) (hg : 4 ≤ t * A + r) :
    0 < matroidCrossLoopGap ell A t r := by
  have hMN : 0 < matroidCrossLoopM ell A t r ∧ 0 < matroidCrossLoopN ell A t r := by
    by_cases ht : t = 0
    · subst t
      have hr4 : 4 ≤ r := by omega
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hr4
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show r + 1 ≤ A by omega)
      have heR : r = x + 4 := by omega
      have heA : A = x + 4 + 1 + b := by omega
      rw [heA, heR]
      exact ⟨matroidCrossLoopM_low_pos ell x b, matroidCrossLoopN_low_pos ell x b⟩
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hA
      have heT : t = s + 1 := by omega
      have heA : A = x + 5 := by omega
      rw [heA, heT]
      exact ⟨matroidCrossLoopM_high_pos ell x r s, matroidCrossLoopN_high_pos ell x r s⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show 1 ≤ A by omega)
  have heA : A = a + 1 := by omega
  rw [heA] at hr hg hA hMN ⊢
  have hc := matroidCrossLoopGap_decomposition ell a t r hr hg
  have hR := matroidCrossLoopR_pos ell (a + 1) t r hA
  have hp : (2 : ℚ) ^ r ≤ (2 : ℚ) ^ a :=
    pow_le_pow_right₀ (by norm_num) (show r ≤ a by omega)
  have hmid : 0 ≤ ((2 : ℚ) ^ a - (2 : ℚ) ^ r) * matroidCrossLoopR ell (a + 1) t r :=
    mul_nonneg (sub_nonneg.mpr hp) hR.le
  have hprod : 0 < (2 : ℚ) ^ ell *
      ((2 : ℚ) ^ a * matroidCrossLoopM ell (a + 1) t r +
        ((2 : ℚ) ^ a - (2 : ℚ) ^ r) * matroidCrossLoopR ell (a + 1) t r +
        matroidCrossLoopN ell (a + 1) t r) := by
    have ht : 0 < (2 : ℚ) ^ a * matroidCrossLoopM ell (a + 1) t r :=
      mul_pos (by positivity) hMN.1
    apply mul_pos (by positivity)
    linarith [hMN.2]
  linarith

/-- Every admissible nontrivial cap has larger actual canonical value than
cap one. Small residue cases and the uniform all-large-cap proof cover all A. -/
theorem matroidCrossLoopGap_pos (ell A t r : ℕ)
    (hA : 2 ≤ A) (hr : r < A) (hg : 4 ≤ t * A + r) :
    0 < matroidCrossLoopGap ell A t r := by
  by_cases h2 : A = 2
  · subst A
    interval_cases r
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      rw [show t = s + 2 by omega]
      exact matroidCrossLoopGap_cap2_residue0_pos ell s
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      rw [show t = s + 2 by omega]
      exact matroidCrossLoopGap_cap2_residue1_pos ell s
  by_cases h3 : A = 3
  · subst A
    interval_cases r
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      rw [show t = s + 2 by omega]
      exact matroidCrossLoopGap_cap3_residue0_pos ell s
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      rw [show t = s + 1 by omega]
      exact matroidCrossLoopGap_cap3_residue1_pos ell s
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      rw [show t = s + 1 by omega]
      exact matroidCrossLoopGap_cap3_residue2_pos ell s
  by_cases h4 : A = 4
  · subst A
    interval_cases r
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      rw [show t = s + 1 by omega]
      exact matroidCrossLoopGap_cap4_residue0_pos ell s
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      rw [show t = s + 1 by omega]
      exact matroidCrossLoopGap_cap4_residue1_pos ell s
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      rw [show t = s + 1 by omega]
      exact matroidCrossLoopGap_cap4_residue2_pos ell s
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      rw [show t = s + 1 by omega]
      exact matroidCrossLoopGap_cap4_residue3_pos ell s
  exact matroidCrossLoopGap_large_pos ell A t r (by omega) hr hg

def matroidCorankTwoGlobalReference (n g : ℕ) : ℚ :=
  matroidFixedLoopCanonicalValue n (n - g - 1) 1 g

theorem matroidFixedLoopCanonicalValue_cross_loop_strict (n ell A g : ℕ)
    (hg : 4 ≤ g) (hA : 2 ≤ A) (hn : n = ell + A + g) :
    matroidCorankTwoGlobalReference n g < matroidFixedLoopCanonicalValue n ell A g := by
  have hr : g % A < A := Nat.mod_lt g (by omega)
  have heG : g / A * A + g % A = g := by simpa only [Nat.mul_comm] using Nat.div_add_mod g A
  have h := matroidCrossLoopGap_pos ell A (g / A) (g % A) hA hr (by omega)
  have heN : ell + (g / A * A + g % A) + A = n := by omega
  have heL : ell + A - 1 = n - g - 1 := by omega
  unfold matroidCrossLoopGap at h
  dsimp only at h
  rw [heN, heG, heL] at h
  exact sub_pos.mp h

theorem matroidFixedLoopCanonicalValue_cross_loop_all_admissible (n g A : ℕ)
    (hg : 4 ≤ g) (hA : 2 ≤ A) (hadm : g + A ≤ n) :
    matroidCorankTwoGlobalReference n g <
      matroidFixedLoopCanonicalValue n (n - g - A) A g := by
  exact matroidFixedLoopCanonicalValue_cross_loop_strict n (n - g - A) A g hg hA (by omega)

end

end DaisyRips
