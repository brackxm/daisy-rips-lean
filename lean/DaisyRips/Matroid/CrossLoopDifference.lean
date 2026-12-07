/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.PartitionQOptimization

open scoped Classical

namespace DaisyRips

noncomputable section

def matroidCrossLoopC (v : ℚ) : ℚ := (v - 1) * (v - 2) * (v - 3)

def matroidCrossLoopJ (z h : ℚ) : ℚ :=
  (z + 2 * h - 3) * (z^2 + (4 * h - 3) * z + 4 * h^2 - 12 * h + 8)

def matroidCrossLoopR (ell A t r : ℕ) : ℚ :=
  matroidCrossLoopJ ((ell : ℚ) + r) ((A : ℚ) * (t + 1)) -
    4 * matroidCrossLoopC ((A : ℚ) * (t + 1))

def matroidCrossLoopT (ell A t r : ℕ) : ℚ :=
  let g : ℚ := (t : ℚ) * A + r;
  -g / 2 * matroidCrossLoopJ ((ell : ℚ) + A - 1) (g + 1) +
    (g - t) * matroidCrossLoopJ ((ell : ℚ) + A) g +
    (4 * t + 2 - 2 * g) * matroidCrossLoopC g

def matroidCrossLoopN (ell A t r : ℕ) : ℚ :=
  let g : ℚ := (t : ℚ) * A + r;
  (t + 1) * matroidCrossLoopJ ell (g + A) -
    4 * (t + 1) * matroidCrossLoopC g - 4 * matroidCrossLoopC ((A : ℚ) * (t + 1))

def matroidCrossLoopM (ell A t r : ℕ) : ℚ :=
  2 * matroidCrossLoopT ell A t r - matroidCrossLoopR ell A t r

/-- Difference of the ACTUAL two canonical partition values with equal n,g.
The reference cap-one loop count is ell+A-1, not ell. -/
def matroidCrossLoopGap (ell A t r : ℕ) : ℚ :=
  let g := t * A + r
  let n := ell + g + A
  matroidFixedLoopCanonicalValue n ell A g -
    matroidFixedLoopCanonicalValue n (ell + A - 1) 1 g

theorem matroidCrossLoopGap_residue_formula (ell A t r : ℕ)
    (hA : 0 < A) (hr : r < A) :
    let g := t * A + r
    let n := ell + g + A
    matroidCrossLoopGap ell A t r =
      matroidFlatContribution n (ell + A - 1) - matroidFlatContribution n ell +
      (t + 1 : ℕ) * matroidPartitionQ n ell A + matroidPartitionQ n ell r -
      (g + 1 : ℕ) * matroidPartitionQ n (ell + A - 1) 1 := by
  have hd : (t * A + r) / A = t := by
    rw [show t * A + r = r + A * t by ring,
      Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hr, zero_add]
  have hm : (t * A + r) % A = r := by
    rw [show t * A + r = r + A * t by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  simp only [matroidCrossLoopGap, matroidFixedLoopCanonicalValue, hd, hm,
    Nat.div_one, Nat.mod_one, matroidPartitionQ_zero, add_zero]
  ring

/-- The all-cap decomposition is derived by rational polynomial arithmetic
from actual F and Q. Writing A=a+1 guards every predecessor power. -/
theorem matroidCrossLoopGap_decomposition (ell a t r : ℕ)
    (hr : r < a + 1) (hg : 4 ≤ t * (a + 1) + r) :
    24 * matroidCrossLoopGap ell (a + 1) t r = (2 : ℚ) ^ ell *
      ((2 : ℚ) ^ a * matroidCrossLoopM ell (a + 1) t r +
        ((2 : ℚ) ^ a - (2 : ℚ) ^ r) * matroidCrossLoopR ell (a + 1) t r +
        matroidCrossLoopN ell (a + 1) t r) := by
  rw [matroidCrossLoopGap_residue_formula ell (a + 1) t r (by omega) hr]
  have hl : ell + (a + 1) - 1 = ell + a := by omega
  rw [hl]
  rw [matroidPartitionQ_rational_formula _ ell (a + 1) (by omega),
    matroidPartitionQ_rational_formula _ ell r (by omega),
    matroidPartitionQ_rational_formula _ (ell + a) 1 (by omega)]
  simp only [matroidFlatContribution, matroidCrossLoopM, matroidCrossLoopT,
    matroidCrossLoopR, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_add, pow_succ]
  ring

theorem matroidCrossLoopR_pos (ell A t r : ℕ) (hA : 5 ≤ A) :
    0 < matroidCrossLoopR ell A t r := by
  let z : ℚ := (ell : ℚ) + r
  let h : ℚ := (A : ℚ) * (t + 1)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hAq : (5 : ℚ) ≤ A := by exact_mod_cast hA
  have htq : (0 : ℚ) ≤ t := by positivity
  have hh : 5 ≤ h := by dsimp [h]; nlinarith
  have h1 : 0 < h - 1 := by linarith
  have h2 : 0 < h - 2 := by linarith
  have hhpos : 0 < h := by linarith
  have he : matroidCrossLoopR ell A t r =
      z^3 + 6 * (h - 1) * z^2 + (12 * (h - 2)^2 + 18 * (h - 2) + 5) * z +
        4 * h * (h - 1) * (h - 2) := by
    dsimp [z, h, matroidCrossLoopR, matroidCrossLoopJ, matroidCrossLoopC]
    ring
  rw [he]
  positivity

end

end DaisyRips
