/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.AdditiveFlatFormula

open Finset
open scoped Classical

namespace DaisyRips

noncomputable section

theorem matroidPartitionQ_zero (n ell : ℕ) : matroidPartitionQ n ell 0 = 0 := by
  simp [matroidPartitionQ]

private theorem choose_three_cast (k : ℕ) :
    (k.choose 3 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by
  have hd : (k.descFactorial 3 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
    cases k with
    | zero => norm_num [Nat.descFactorial]
    | succ k =>
      cases k with
      | zero => norm_num [Nat.descFactorial]
      | succ k =>
        simp only [Nat.descFactorial, Nat.add_sub_cancel, Nat.sub_zero, mul_one,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.reduceSubDiff]
        ring
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.descFactorial_eq_factorial_mul_choose k 3)
  norm_num only [Nat.cast_mul, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat] at h
  rw [hd] at h
  linarith

theorem matroidPartitionQ_rational_formula (n ell a : ℕ) (h : ell + a + 1 ≤ n) :
    matroidPartitionQ n ell a = matroidFlatContribution n ell - matroidFlatContribution n (ell + a) +
      (2 : ℚ) ^ ell * ((2 : ℚ) ^ a - 1) *
        ((n : ℚ) - ell - a - 1) * ((n : ℚ) - ell - a - 2) * ((n : ℚ) - ell - a - 3) / 6 := by
  have hp : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have hk : ((n - ell - a - 1 : ℕ) : ℚ) = (n : ℚ) - ell - a - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n - ell - a by omega),
      Nat.cast_sub (show a ≤ n - ell by omega), Nat.cast_sub (show ell ≤ n by omega)]
    norm_num
  simp only [matroidPartitionQ, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, choose_three_cast, hk]
  ring

/-- The positive-coefficient polynomial certificate from the fixed-loop argument.
All variables are rational casts of natural parameters. -/
def matroidQConcavityCertificate (a d u ell : ℕ) : ℚ :=
  (a : ℚ)^3 + 6*a^2*d + 3*a^2*ell + 6*a^2*u + 9*a^2 +
  12*a*d^2 + 12*a*d*ell + 24*a*d*u + 30*a*d +
  3*a*ell^2 + 12*a*ell*u + 18*a*ell + 12*a*u^2 + 30*a*u + 14*a +
  4*d^3 + 12*d^2*ell + 12*d^2*u + 36*d^2 +
  6*d*ell^2 + 24*d*ell*u + 30*d*ell + 12*d*u^2 + 72*d*u + 56*d +
  ell^3 + 6*ell^2*u + 9*ell^2 + 12*ell*u^2 + 30*ell*u + 14*ell +
  4*u^3 + 36*u^2 + 56*u

theorem matroidQConcavityCertificate_nonneg (a d u ell : ℕ) :
    0 ≤ matroidQConcavityCertificate a d u ell := by
  unfold matroidQConcavityCertificate
  positivity

/-- A literal algebraic identity in nonnegative parameters, derived from the
actual Q definition. The center a+1 and deficit d+1 avoid predecessor powers. -/
theorem matroidPartitionQ_second_difference_certificate (a d u ell : ℕ) :
    let n := ell + a + d + u + 6;
    -48 * (matroidPartitionQ n ell (a + 2) - 2 * matroidPartitionQ n ell (a + 1) +
      matroidPartitionQ n ell a) =
      (2 : ℚ) ^ ell * ((2 : ℚ) ^ (a + 1) *
        matroidQConcavityCertificate (a + 1) (d + 1) u ell + 48 * ((d : ℚ) + u + 3)) := by
  dsimp only
  rw [matroidPartitionQ_rational_formula _ ell (a + 2) (by omega),
    matroidPartitionQ_rational_formula _ ell (a + 1) (by omega),
    matroidPartitionQ_rational_formula _ ell a (by omega)]
  simp only [matroidFlatContribution, matroidQConcavityCertificate, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one, pow_add, pow_succ]
  ring

theorem matroidPartitionQ_strict_second_difference (n ell A g a : ℕ)
    (hg : 4 ≤ g) (hn : n = ell + A + g) (ha : 1 ≤ a) (haA : a < A) :
    matroidPartitionQ n ell (a + 1) - 2 * matroidPartitionQ n ell a +
      matroidPartitionQ n ell (a - 1) < 0 := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ A by omega)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hg
  have hc := matroidPartitionQ_second_difference_certificate b d u ell
  dsimp only at hc
  have he : n = ell + b + d + u + 6 := by omega
  have ha0 : a - 1 = b := by omega
  have ha1 : a = b + 1 := by omega
  have ha2 : a + 1 = b + 2 := by omega
  have hpos : 0 < (2 : ℚ) ^ ell * ((2 : ℚ) ^ (b + 1) *
      matroidQConcavityCertificate (b + 1) (d + 1) u ell + 48 * ((d : ℚ) + u + 3)) := by
    have hp := matroidQConcavityCertificate_nonneg (b + 1) (d + 1) u ell
    positivity
  rw [he, ha0, ha2, ha1]
  linarith

theorem matroidPartitionQ_strict_decreasing_differences (n ell A g i : ℕ)
    (hg : 4 ≤ g) (hn : n = ell + A + g) (hi : 1 ≤ i) :
    ∀ j, i < j → j ≤ A →
      matroidPartitionQ n ell j - matroidPartitionQ n ell (j - 1) <
        matroidPartitionQ n ell i - matroidPartitionQ n ell (i - 1) := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hij hjA
    have hj : 1 ≤ j := by omega
    have hstep := matroidPartitionQ_strict_second_difference n ell A g j hg hn hj (by omega)
    simp only [Nat.add_sub_cancel] at *
    by_cases h : i = j
    · subst j
      linarith
    · have hprev := ih (by omega) (by omega)
      linarith

/-- A mass transfer from the smaller positive part to the larger strictly
improves the objective when both lie below the cap. -/
theorem matroidPartitionQ_strict_transfer (n ell A g x y : ℕ)
    (hg : 4 ≤ g) (hn : n = ell + A + g) (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y < A) :
    matroidPartitionQ n ell (x - 1) + matroidPartitionQ n ell (y + 1) <
      matroidPartitionQ n ell x + matroidPartitionQ n ell y := by
  have h := matroidPartitionQ_strict_decreasing_differences n ell A g x hg hn hx (y + 1)
    (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h
  linarith

theorem matroidPartitionQ_strict_subadditive (n ell A g x y : ℕ)
    (hg : 4 ≤ g) (hn : n = ell + A + g) (hx : 1 ≤ x) (hy : 1 ≤ y) (hcap : x + y ≤ A) :
    matroidPartitionQ n ell (x + y) < matroidPartitionQ n ell x + matroidPartitionQ n ell y := by
  induction y with
  | zero => omega
  | succ y ih =>
    have h := matroidPartitionQ_strict_decreasing_differences n ell A g (y + 1) hg hn (by omega)
      (x + y + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h
    by_cases hy0 : y = 0
    · subst y
      simp only [Nat.add_zero, matroidPartitionQ_zero] at h ⊢
      linarith
    · have hp := ih (by omega) (by omega)
      have he : x + (y + 1) = x + y + 1 := by omega
      rw [he]
      linarith

end

end DaisyRips
