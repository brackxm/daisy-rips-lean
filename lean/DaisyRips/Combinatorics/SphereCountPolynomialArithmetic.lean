/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace DaisyRips

/-- Pascal cancellation gives the face weight without truncated rational
subtraction. The positive-cardinality condition excludes only the empty face. -/
theorem sphereCount_weight_binomial (n : ℕ) (hn : 0<n) :
    ((n.choose 3+(n-1).choose 3 : ℕ) : ℚ) =
      -1+(n : ℚ)-(n.choose 2 : ℚ)+2*(n.choose 3 : ℚ) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one,Nat.choose_succ_succ,Nat.choose_one_right,
      Nat.cast_add,Nat.cast_one]
    ring

/-- The second and third falling factorials are the coefficients appearing
when the monomial is differentiated and then evaluated at one. -/
theorem sphereCount_weight_descFactorial (n : ℕ) (hn : 0<n) :
    ((n.choose 3+(n-1).choose 3 : ℕ) : ℚ) =
      -1+(n : ℚ)-(n.descFactorial 2 : ℚ)/2+(n.descFactorial 3 : ℚ)/3 := by
  have h2 : (n.descFactorial 2 : ℚ)=2*(n.choose 2 : ℚ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    norm_num
  have h3 : (n.descFactorial 3 : ℚ)=6*(n.choose 3 : ℚ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    norm_num
  calc
    _ = -1+(n : ℚ)-(n.choose 2 : ℚ)+2*(n.choose 3 : ℚ) := sphereCount_weight_binomial n hn
    _ = _ := by rw [h2,h3];ring

/-- The exact empty-face correction makes the identity uniform for every
natural cardinality. It will contribute one precisely when the family
contains its unique empty face. -/
theorem sphereCount_weight_descFactorial_all (n : ℕ) :
    ((n.choose 3+(n-1).choose 3 : ℕ) : ℚ) =
      (if n=0 then (1 : ℚ) else 0)-1+(n : ℚ)-
        (n.descFactorial 2 : ℚ)/2+(n.descFactorial 3 : ℚ)/3 := by
  by_cases hn : n=0
  · subst n
    norm_num [Nat.descFactorial]
  · rw [ite_eq_right hn]
    simpa only [zero_sub] using sphereCount_weight_descFactorial n (Nat.pos_of_ne_zero hn)

end DaisyRips
