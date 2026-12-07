/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CrossLoopDifference

open scoped Classical

namespace DaisyRips

noncomputable section

/- Literal positive polynomial expansions. Python only emits expressions; all
identities and positivity are independently proved below by Lean. -/

private def matroidCrossLoopCertificateMH (l x r s : ℕ) : ℚ :=
  (l : ℚ)^3 * (x : ℚ) * (s : ℚ) +
  (l : ℚ)^3 * (x : ℚ) +
  (l : ℚ)^3 * (r : ℚ) +
  3 * (l : ℚ)^3 * (s : ℚ) +
  2 * (l : ℚ)^3 +
  6 * (l : ℚ)^2 * (x : ℚ)^2 * (s : ℚ)^2 +
  15 * (l : ℚ)^2 * (x : ℚ)^2 * (s : ℚ) +
  9 * (l : ℚ)^2 * (x : ℚ)^2 +
  12 * (l : ℚ)^2 * (x : ℚ) * (r : ℚ) * (s : ℚ) +
  15 * (l : ℚ)^2 * (x : ℚ) * (r : ℚ) +
  48 * (l : ℚ)^2 * (x : ℚ) * (s : ℚ)^2 +
  105 * (l : ℚ)^2 * (x : ℚ) * (s : ℚ) +
  51 * (l : ℚ)^2 * (x : ℚ) +
  6 * (l : ℚ)^2 * (r : ℚ)^2 +
  48 * (l : ℚ)^2 * (r : ℚ) * (s : ℚ) +
  51 * (l : ℚ)^2 * (r : ℚ) +
  90 * (l : ℚ)^2 * (s : ℚ)^2 +
  162 * (l : ℚ)^2 * (s : ℚ) +
  48 * (l : ℚ)^2 +
  12 * (l : ℚ) * (x : ℚ)^3 * (s : ℚ)^3 +
  48 * (l : ℚ) * (x : ℚ)^3 * (s : ℚ)^2 +
  63 * (l : ℚ) * (x : ℚ)^3 * (s : ℚ) +
  27 * (l : ℚ) * (x : ℚ)^3 +
  36 * (l : ℚ) * (x : ℚ)^2 * (r : ℚ) * (s : ℚ)^2 +
  96 * (l : ℚ) * (x : ℚ)^2 * (r : ℚ) * (s : ℚ) +
  63 * (l : ℚ) * (x : ℚ)^2 * (r : ℚ) +
  156 * (l : ℚ) * (x : ℚ)^2 * (s : ℚ)^3 +
  570 * (l : ℚ) * (x : ℚ)^2 * (s : ℚ)^2 +
  669 * (l : ℚ) * (x : ℚ)^2 * (s : ℚ) +
  243 * (l : ℚ) * (x : ℚ)^2 +
  36 * (l : ℚ) * (x : ℚ) * (r : ℚ)^2 * (s : ℚ) +
  48 * (l : ℚ) * (x : ℚ) * (r : ℚ)^2 +
  312 * (l : ℚ) * (x : ℚ) * (r : ℚ) * (s : ℚ)^2 +
  744 * (l : ℚ) * (x : ℚ) * (r : ℚ) * (s : ℚ) +
  432 * (l : ℚ) * (x : ℚ) * (r : ℚ) +
  660 * (l : ℚ) * (x : ℚ) * (s : ℚ)^3 +
  2160 * (l : ℚ) * (x : ℚ) * (s : ℚ)^2 +
  2171 * (l : ℚ) * (x : ℚ) * (s : ℚ) +
  581 * (l : ℚ) * (x : ℚ) +
  12 * (l : ℚ) * (r : ℚ)^3 +
  156 * (l : ℚ) * (r : ℚ)^2 * (s : ℚ) +
  171 * (l : ℚ) * (r : ℚ)^2 +
  660 * (l : ℚ) * (r : ℚ) * (s : ℚ)^2 +
  1380 * (l : ℚ) * (r : ℚ) * (s : ℚ) +
  689 * (l : ℚ) * (r : ℚ) +
  900 * (l : ℚ) * (s : ℚ)^3 +
  2550 * (l : ℚ) * (s : ℚ)^2 +
  1971 * (l : ℚ) * (s : ℚ) +
  154 * (l : ℚ) +
  4 * (x : ℚ)^4 * (s : ℚ)^4 +
  28 * (x : ℚ)^4 * (s : ℚ)^3 +
  66 * (x : ℚ)^4 * (s : ℚ)^2 +
  65 * (x : ℚ)^4 * (s : ℚ) +
  23 * (x : ℚ)^4 +
  16 * (x : ℚ)^3 * (r : ℚ) * (s : ℚ)^3 +
  84 * (x : ℚ)^3 * (r : ℚ) * (s : ℚ)^2 +
  132 * (x : ℚ)^3 * (r : ℚ) * (s : ℚ) +
  65 * (x : ℚ)^3 * (r : ℚ) +
  72 * (x : ℚ)^3 * (s : ℚ)^4 +
  480 * (x : ℚ)^3 * (s : ℚ)^3 +
  1062 * (x : ℚ)^3 * (s : ℚ)^2 +
  969 * (x : ℚ)^3 * (s : ℚ) +
  311 * (x : ℚ)^3 +
  24 * (x : ℚ)^2 * (r : ℚ)^2 * (s : ℚ)^2 +
  84 * (x : ℚ)^2 * (r : ℚ)^2 * (s : ℚ) +
  66 * (x : ℚ)^2 * (r : ℚ)^2 +
  216 * (x : ℚ)^2 * (r : ℚ) * (s : ℚ)^3 +
  1068 * (x : ℚ)^2 * (r : ℚ) * (s : ℚ)^2 +
  1548 * (x : ℚ)^2 * (r : ℚ) * (s : ℚ) +
  690 * (x : ℚ)^2 * (r : ℚ) +
  480 * (x : ℚ)^2 * (s : ℚ)^4 +
  3024 * (x : ℚ)^2 * (s : ℚ)^3 +
  6194 * (x : ℚ)^2 * (s : ℚ)^2 +
  5109 * (x : ℚ)^2 * (s : ℚ) +
  1411 * (x : ℚ)^2 +
  16 * (x : ℚ) * (r : ℚ)^3 * (s : ℚ) +
  28 * (x : ℚ) * (r : ℚ)^3 +
  216 * (x : ℚ) * (r : ℚ)^2 * (s : ℚ)^2 +
  702 * (x : ℚ) * (r : ℚ)^2 * (s : ℚ) +
  498 * (x : ℚ) * (r : ℚ)^2 +
  960 * (x : ℚ) * (r : ℚ) * (s : ℚ)^3 +
  4428 * (x : ℚ) * (r : ℚ) * (s : ℚ)^2 +
  5806 * (x : ℚ) * (r : ℚ) * (s : ℚ) +
  2265 * (x : ℚ) * (r : ℚ) +
  1400 * (x : ℚ) * (s : ℚ)^4 +
  8240 * (x : ℚ) * (s : ℚ)^3 +
  15274 * (x : ℚ) * (s : ℚ)^2 +
  10861 * (x : ℚ) * (s : ℚ) +
  2239 * (x : ℚ) +
  4 * (r : ℚ)^4 +
  72 * (r : ℚ)^3 * (s : ℚ) +
  111 * (r : ℚ)^3 +
  480 * (r : ℚ)^2 * (s : ℚ)^2 +
  1434 * (r : ℚ)^2 * (s : ℚ) +
  890 * (r : ℚ)^2 +
  1400 * (r : ℚ) * (s : ℚ)^3 +
  5940 * (r : ℚ) * (s : ℚ)^2 +
  6814 * (r : ℚ) * (s : ℚ) +
  2187 * (r : ℚ) +
  1500 * (s : ℚ)^4 +
  8100 * (s : ℚ)^3 +
  13020 * (s : ℚ)^2 +
  7080 * (s : ℚ) +
  396

private theorem matroidCrossLoopCertificateMH_identity (l x r s : ℕ) :
    matroidCrossLoopM l (x + 5) (s + 1) r = matroidCrossLoopCertificateMH l x r s := by
  simp only [matroidCrossLoopCertificateMH, matroidCrossLoopM, matroidCrossLoopT, matroidCrossLoopR, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem matroidCrossLoopM_high_pos (l x r s : ℕ) :
    0 < matroidCrossLoopM l (x + 5) (s + 1) r := by
  rw [matroidCrossLoopCertificateMH_identity]
  unfold matroidCrossLoopCertificateMH
  positivity

private def matroidCrossLoopCertificateNH (l x r s : ℕ) : ℚ :=
  (l : ℚ)^3 * (s : ℚ) +
  2 * (l : ℚ)^3 +
  6 * (l : ℚ)^2 * (x : ℚ) * (s : ℚ)^2 +
  24 * (l : ℚ)^2 * (x : ℚ) * (s : ℚ) +
  24 * (l : ℚ)^2 * (x : ℚ) +
  6 * (l : ℚ)^2 * (r : ℚ) * (s : ℚ) +
  12 * (l : ℚ)^2 * (r : ℚ) +
  30 * (l : ℚ)^2 * (s : ℚ)^2 +
  114 * (l : ℚ)^2 * (s : ℚ) +
  108 * (l : ℚ)^2 +
  12 * (l : ℚ) * (x : ℚ)^2 * (s : ℚ)^3 +
  72 * (l : ℚ) * (x : ℚ)^2 * (s : ℚ)^2 +
  144 * (l : ℚ) * (x : ℚ)^2 * (s : ℚ) +
  96 * (l : ℚ) * (x : ℚ)^2 +
  24 * (l : ℚ) * (x : ℚ) * (r : ℚ) * (s : ℚ)^2 +
  96 * (l : ℚ) * (x : ℚ) * (r : ℚ) * (s : ℚ) +
  96 * (l : ℚ) * (x : ℚ) * (r : ℚ) +
  120 * (l : ℚ) * (x : ℚ) * (s : ℚ)^3 +
  690 * (l : ℚ) * (x : ℚ) * (s : ℚ)^2 +
  1320 * (l : ℚ) * (x : ℚ) * (s : ℚ) +
  840 * (l : ℚ) * (x : ℚ) +
  12 * (l : ℚ) * (r : ℚ)^2 * (s : ℚ) +
  24 * (l : ℚ) * (r : ℚ)^2 +
  120 * (l : ℚ) * (r : ℚ) * (s : ℚ)^2 +
  450 * (l : ℚ) * (r : ℚ) * (s : ℚ) +
  420 * (l : ℚ) * (r : ℚ) +
  300 * (l : ℚ) * (s : ℚ)^3 +
  1650 * (l : ℚ) * (s : ℚ)^2 +
  3017 * (l : ℚ) * (s : ℚ) +
  1834 * (l : ℚ) +
  4 * (x : ℚ)^3 * (s : ℚ)^4 +
  40 * (x : ℚ)^3 * (s : ℚ)^3 +
  132 * (x : ℚ)^3 * (s : ℚ)^2 +
  180 * (x : ℚ)^3 * (s : ℚ) +
  88 * (x : ℚ)^3 +
  12 * (x : ℚ)^2 * (r : ℚ) * (s : ℚ)^3 +
  96 * (x : ℚ)^2 * (r : ℚ) * (s : ℚ)^2 +
  228 * (x : ℚ)^2 * (r : ℚ) * (s : ℚ) +
  168 * (x : ℚ)^2 * (r : ℚ) +
  60 * (x : ℚ)^2 * (s : ℚ)^4 +
  588 * (x : ℚ)^2 * (s : ℚ)^3 +
  1884 * (x : ℚ)^2 * (s : ℚ)^2 +
  2484 * (x : ℚ)^2 * (s : ℚ) +
  1176 * (x : ℚ)^2 +
  12 * (x : ℚ) * (r : ℚ)^2 * (s : ℚ)^2 +
  60 * (x : ℚ) * (r : ℚ)^2 * (s : ℚ) +
  72 * (x : ℚ) * (r : ℚ)^2 +
  120 * (x : ℚ) * (r : ℚ) * (s : ℚ)^3 +
  936 * (x : ℚ) * (r : ℚ) * (s : ℚ)^2 +
  2136 * (x : ℚ) * (r : ℚ) * (s : ℚ) +
  1488 * (x : ℚ) * (r : ℚ) +
  300 * (x : ℚ) * (s : ℚ)^4 +
  2880 * (x : ℚ) * (s : ℚ)^3 +
  8948 * (x : ℚ) * (s : ℚ)^2 +
  11372 * (x : ℚ) * (s : ℚ) +
  5192 * (x : ℚ) +
  4 * (r : ℚ)^3 * (s : ℚ) +
  8 * (r : ℚ)^3 +
  60 * (r : ℚ)^2 * (s : ℚ)^2 +
  288 * (r : ℚ)^2 * (s : ℚ) +
  336 * (r : ℚ)^2 +
  300 * (r : ℚ) * (s : ℚ)^3 +
  2280 * (r : ℚ) * (s : ℚ)^2 +
  4988 * (r : ℚ) * (s : ℚ) +
  3256 * (r : ℚ) +
  500 * (s : ℚ)^4 +
  4700 * (s : ℚ)^3 +
  14140 * (s : ℚ)^2 +
  17260 * (s : ℚ) +
  7584

private theorem matroidCrossLoopCertificateNH_identity (l x r s : ℕ) :
    matroidCrossLoopN l (x + 5) (s + 1) r = matroidCrossLoopCertificateNH l x r s := by
  simp only [matroidCrossLoopCertificateNH, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem matroidCrossLoopN_high_pos (l x r s : ℕ) :
    0 < matroidCrossLoopN l (x + 5) (s + 1) r := by
  rw [matroidCrossLoopCertificateNH_identity]
  unfold matroidCrossLoopCertificateNH
  positivity

private def matroidCrossLoopCertificateML (l x b : ℕ) : ℚ :=
  (l : ℚ)^3 * (x : ℚ) +
  3 * (l : ℚ)^3 +
  9 * (l : ℚ)^2 * (x : ℚ)^2 +
  3 * (l : ℚ)^2 * (x : ℚ) * (b : ℚ) +
  57 * (l : ℚ)^2 * (x : ℚ) +
  6 * (l : ℚ)^2 * (b : ℚ) +
  84 * (l : ℚ)^2 +
  27 * (l : ℚ) * (x : ℚ)^3 +
  18 * (l : ℚ) * (x : ℚ)^2 * (b : ℚ) +
  255 * (l : ℚ) * (x : ℚ)^2 +
  3 * (l : ℚ) * (x : ℚ) * (b : ℚ)^2 +
  96 * (l : ℚ) * (x : ℚ) * (b : ℚ) +
  767 * (l : ℚ) * (x : ℚ) +
  102 * (l : ℚ) * (b : ℚ) +
  717 * (l : ℚ) +
  23 * (x : ℚ)^4 +
  27 * (x : ℚ)^3 * (b : ℚ) +
  301 * (x : ℚ)^3 +
  9 * (x : ℚ)^2 * (b : ℚ)^2 +
  240 * (x : ℚ)^2 * (b : ℚ) +
  1411 * (x : ℚ)^2 +
  (x : ℚ) * (b : ℚ)^3 +
  42 * (x : ℚ) * (b : ℚ)^2 +
  647 * (x : ℚ) * (b : ℚ) +
  2777 * (x : ℚ) +
  24 * (b : ℚ)^2 +
  480 * (b : ℚ) +
  1884

private theorem matroidCrossLoopCertificateML_identity (l x b : ℕ) :
    matroidCrossLoopM l (x + 4 + 1 + b) 0 (x + 4) = matroidCrossLoopCertificateML l x b := by
  simp only [matroidCrossLoopCertificateML, matroidCrossLoopM, matroidCrossLoopT, matroidCrossLoopR, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem matroidCrossLoopM_low_pos (l x b : ℕ) :
    0 < matroidCrossLoopM l (x + 4 + 1 + b) 0 (x + 4) := by
  rw [matroidCrossLoopCertificateML_identity]
  unfold matroidCrossLoopCertificateML
  positivity

private def matroidCrossLoopCertificateNL (l x b : ℕ) : ℚ :=
  (l : ℚ)^3 +
  12 * (l : ℚ)^2 * (x : ℚ) +
  6 * (l : ℚ)^2 * (b : ℚ) +
  48 * (l : ℚ)^2 +
  48 * (l : ℚ) * (x : ℚ)^2 +
  48 * (l : ℚ) * (x : ℚ) * (b : ℚ) +
  372 * (l : ℚ) * (x : ℚ) +
  12 * (l : ℚ) * (b : ℚ)^2 +
  186 * (l : ℚ) * (b : ℚ) +
  719 * (l : ℚ) +
  56 * (x : ℚ)^3 +
  84 * (x : ℚ)^2 * (b : ℚ) +
  660 * (x : ℚ)^2 +
  36 * (x : ℚ) * (b : ℚ)^2 +
  648 * (x : ℚ) * (b : ℚ) +
  2548 * (x : ℚ) +
  4 * (b : ℚ)^3 +
  144 * (b : ℚ)^2 +
  1244 * (b : ℚ) +
  3240

private theorem matroidCrossLoopCertificateNL_identity (l x b : ℕ) :
    matroidCrossLoopN l (x + 4 + 1 + b) 0 (x + 4) = matroidCrossLoopCertificateNL l x b := by
  simp only [matroidCrossLoopCertificateNL, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem matroidCrossLoopN_low_pos (l x b : ℕ) :
    0 < matroidCrossLoopN l (x + 4 + 1 + b) 0 (x + 4) := by
  rw [matroidCrossLoopCertificateNL_identity]
  unfold matroidCrossLoopCertificateNL
  positivity

private def matroidCrossLoopSmall20 (l s : ℕ) : ℚ :=
  (l : ℚ)^3 * (s : ℚ) +
  2 * (l : ℚ)^3 +
  12 * (l : ℚ)^2 * (s : ℚ)^2 +
  42 * (l : ℚ)^2 * (s : ℚ) +
  36 * (l : ℚ)^2 +
  48 * (l : ℚ) * (s : ℚ)^3 +
  228 * (l : ℚ) * (s : ℚ)^2 +
  353 * (l : ℚ) * (s : ℚ) +
  178 * (l : ℚ) +
  32 * (s : ℚ)^4 +
  240 * (s : ℚ)^3 +
  592 * (s : ℚ)^2 +
  600 * (s : ℚ) +
  216

theorem matroidCrossLoopGap_cap2_residue0_pos (l s : ℕ) :
    0 < matroidCrossLoopGap l 2 (s + 2) 0 := by
  have he : 24 * matroidCrossLoopGap l 2 (s + 2) 0 =
      (2 : ℚ) ^ l * matroidCrossLoopSmall20 l s := by
    rw [matroidCrossLoopGap_decomposition l 1 (s + 2) 0 (by omega) (by omega)]
    simp only [matroidCrossLoopSmall20, matroidCrossLoopM, matroidCrossLoopT, matroidCrossLoopR, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hp : 0 < (2 : ℚ) ^ l * matroidCrossLoopSmall20 l s := by
    unfold matroidCrossLoopSmall20
    positivity
  linarith

private def matroidCrossLoopSmall21 (l s : ℕ) : ℚ :=
  (l : ℚ)^3 * (s : ℚ) +
  3 * (l : ℚ)^3 +
  12 * (l : ℚ)^2 * (s : ℚ)^2 +
  60 * (l : ℚ)^2 * (s : ℚ) +
  72 * (l : ℚ)^2 +
  48 * (l : ℚ) * (s : ℚ)^3 +
  324 * (l : ℚ) * (s : ℚ)^2 +
  707 * (l : ℚ) * (s : ℚ) +
  501 * (l : ℚ) +
  32 * (s : ℚ)^4 +
  320 * (s : ℚ)^3 +
  1144 * (s : ℚ)^2 +
  1744 * (s : ℚ) +
  960

theorem matroidCrossLoopGap_cap2_residue1_pos (l s : ℕ) :
    0 < matroidCrossLoopGap l 2 (s + 2) 1 := by
  have he : 24 * matroidCrossLoopGap l 2 (s + 2) 1 =
      (2 : ℚ) ^ l * matroidCrossLoopSmall21 l s := by
    rw [matroidCrossLoopGap_decomposition l 1 (s + 2) 1 (by omega) (by omega)]
    simp only [matroidCrossLoopSmall21, matroidCrossLoopM, matroidCrossLoopT, matroidCrossLoopR, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hp : 0 < (2 : ℚ) ^ l * matroidCrossLoopSmall21 l s := by
    unfold matroidCrossLoopSmall21
    positivity
  linarith

private def matroidCrossLoopSmall30 (l s : ℕ) : ℚ :=
  5 * (l : ℚ)^3 * (s : ℚ) +
  10 * (l : ℚ)^3 +
  90 * (l : ℚ)^2 * (s : ℚ)^2 +
  348 * (l : ℚ)^2 * (s : ℚ) +
  336 * (l : ℚ)^2 +
  540 * (l : ℚ) * (s : ℚ)^3 +
  3006 * (l : ℚ) * (s : ℚ)^2 +
  5575 * (l : ℚ) * (s : ℚ) +
  3446 * (l : ℚ) +
  540 * (s : ℚ)^4 +
  4752 * (s : ℚ)^3 +
  14592 * (s : ℚ)^2 +
  19092 * (s : ℚ) +
  9120

theorem matroidCrossLoopGap_cap3_residue0_pos (l s : ℕ) :
    0 < matroidCrossLoopGap l 3 (s + 2) 0 := by
  have he : 24 * matroidCrossLoopGap l 3 (s + 2) 0 =
      (2 : ℚ) ^ l * matroidCrossLoopSmall30 l s := by
    rw [matroidCrossLoopGap_decomposition l 2 (s + 2) 0 (by omega) (by omega)]
    simp only [matroidCrossLoopSmall30, matroidCrossLoopM, matroidCrossLoopT, matroidCrossLoopR, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hp : 0 < (2 : ℚ) ^ l * matroidCrossLoopSmall30 l s := by
    unfold matroidCrossLoopSmall30
    positivity
  linarith

private def matroidCrossLoopSmall31 (l s : ℕ) : ℚ :=
  5 * (l : ℚ)^3 * (s : ℚ) +
  8 * (l : ℚ)^3 +
  90 * (l : ℚ)^2 * (s : ℚ)^2 +
  252 * (l : ℚ)^2 * (s : ℚ) +
  174 * (l : ℚ)^2 +
  540 * (l : ℚ) * (s : ℚ)^3 +
  2070 * (l : ℚ) * (s : ℚ)^2 +
  2623 * (l : ℚ) * (s : ℚ) +
  1102 * (l : ℚ) +
  540 * (s : ℚ)^4 +
  3456 * (s : ℚ)^3 +
  7392 * (s : ℚ)^2 +
  6612 * (s : ℚ) +
  2136

theorem matroidCrossLoopGap_cap3_residue1_pos (l s : ℕ) :
    0 < matroidCrossLoopGap l 3 (s + 1) 1 := by
  have he : 24 * matroidCrossLoopGap l 3 (s + 1) 1 =
      (2 : ℚ) ^ l * matroidCrossLoopSmall31 l s := by
    rw [matroidCrossLoopGap_decomposition l 2 (s + 1) 1 (by omega) (by omega)]
    simp only [matroidCrossLoopSmall31, matroidCrossLoopM, matroidCrossLoopT, matroidCrossLoopR, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hp : 0 < (2 : ℚ) ^ l * matroidCrossLoopSmall31 l s := by
    unfold matroidCrossLoopSmall31
    positivity
  linarith

private def matroidCrossLoopSmall32 (l s : ℕ) : ℚ :=
  5 * (l : ℚ)^3 * (s : ℚ) +
  10 * (l : ℚ)^3 +
  90 * (l : ℚ)^2 * (s : ℚ)^2 +
  318 * (l : ℚ)^2 * (s : ℚ) +
  276 * (l : ℚ)^2 +
  540 * (l : ℚ) * (s : ℚ)^3 +
  2646 * (l : ℚ) * (s : ℚ)^2 +
  4273 * (l : ℚ) * (s : ℚ) +
  2282 * (l : ℚ) +
  540 * (s : ℚ)^4 +
  4212 * (s : ℚ)^3 +
  11460 * (s : ℚ)^2 +
  13140 * (s : ℚ) +
  5424

theorem matroidCrossLoopGap_cap3_residue2_pos (l s : ℕ) :
    0 < matroidCrossLoopGap l 3 (s + 1) 2 := by
  have he : 24 * matroidCrossLoopGap l 3 (s + 1) 2 =
      (2 : ℚ) ^ l * matroidCrossLoopSmall32 l s := by
    rw [matroidCrossLoopGap_decomposition l 2 (s + 1) 2 (by omega) (by omega)]
    simp only [matroidCrossLoopSmall32, matroidCrossLoopM, matroidCrossLoopT, matroidCrossLoopR, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hp : 0 < (2 : ℚ) ^ l * matroidCrossLoopSmall32 l s := by
    unfold matroidCrossLoopSmall32
    positivity
  linarith

private def matroidCrossLoopSmall40 (l s : ℕ) : ℚ :=
  17 * (l : ℚ)^3 * (s : ℚ) +
  17 * (l : ℚ)^3 +
  408 * (l : ℚ)^2 * (s : ℚ)^2 +
  834 * (l : ℚ)^2 * (s : ℚ) +
  426 * (l : ℚ)^2 +
  3264 * (l : ℚ) * (s : ℚ)^3 +
  9672 * (l : ℚ) * (s : ℚ)^2 +
  9625 * (l : ℚ) * (s : ℚ) +
  3217 * (l : ℚ) +
  4352 * (s : ℚ)^4 +
  23616 * (s : ℚ)^3 +
  39904 * (s : ℚ)^2 +
  27936 * (s : ℚ) +
  7128

theorem matroidCrossLoopGap_cap4_residue0_pos (l s : ℕ) :
    0 < matroidCrossLoopGap l 4 (s + 1) 0 := by
  have he : 24 * matroidCrossLoopGap l 4 (s + 1) 0 =
      (2 : ℚ) ^ l * matroidCrossLoopSmall40 l s := by
    rw [matroidCrossLoopGap_decomposition l 3 (s + 1) 0 (by omega) (by omega)]
    simp only [matroidCrossLoopSmall40, matroidCrossLoopM, matroidCrossLoopT, matroidCrossLoopR, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hp : 0 < (2 : ℚ) ^ l * matroidCrossLoopSmall40 l s := by
    unfold matroidCrossLoopSmall40
    positivity
  linarith

private def matroidCrossLoopSmall41 (l s : ℕ) : ℚ :=
  17 * (l : ℚ)^3 * (s : ℚ) +
  24 * (l : ℚ)^3 +
  408 * (l : ℚ)^2 * (s : ℚ)^2 +
  1104 * (l : ℚ)^2 * (s : ℚ) +
  750 * (l : ℚ)^2 +
  3264 * (l : ℚ) * (s : ℚ)^3 +
  12648 * (l : ℚ) * (s : ℚ)^2 +
  16447 * (l : ℚ) * (s : ℚ) +
  7182 * (l : ℚ) +
  4352 * (s : ℚ)^4 +
  28672 * (s : ℚ)^3 +
  63472 * (s : ℚ)^2 +
  59312 * (s : ℚ) +
  20256

theorem matroidCrossLoopGap_cap4_residue1_pos (l s : ℕ) :
    0 < matroidCrossLoopGap l 4 (s + 1) 1 := by
  have he : 24 * matroidCrossLoopGap l 4 (s + 1) 1 =
      (2 : ℚ) ^ l * matroidCrossLoopSmall41 l s := by
    rw [matroidCrossLoopGap_decomposition l 3 (s + 1) 1 (by omega) (by omega)]
    simp only [matroidCrossLoopSmall41, matroidCrossLoopM, matroidCrossLoopT, matroidCrossLoopR, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hp : 0 < (2 : ℚ) ^ l * matroidCrossLoopSmall41 l s := by
    unfold matroidCrossLoopSmall41
    positivity
  linarith

private def matroidCrossLoopSmall42 (l s : ℕ) : ℚ :=
  17 * (l : ℚ)^3 * (s : ℚ) +
  30 * (l : ℚ)^3 +
  408 * (l : ℚ)^2 * (s : ℚ)^2 +
  1350 * (l : ℚ)^2 * (s : ℚ) +
  1116 * (l : ℚ)^2 +
  3264 * (l : ℚ) * (s : ℚ)^3 +
  15432 * (l : ℚ) * (s : ℚ)^2 +
  24373 * (l : ℚ) * (s : ℚ) +
  12870 * (l : ℚ) +
  4352 * (s : ℚ)^4 +
  33472 * (s : ℚ)^3 +
  89632 * (s : ℚ)^2 +
  102080 * (s : ℚ) +
  42384

theorem matroidCrossLoopGap_cap4_residue2_pos (l s : ℕ) :
    0 < matroidCrossLoopGap l 4 (s + 1) 2 := by
  have he : 24 * matroidCrossLoopGap l 4 (s + 1) 2 =
      (2 : ℚ) ^ l * matroidCrossLoopSmall42 l s := by
    rw [matroidCrossLoopGap_decomposition l 3 (s + 1) 2 (by omega) (by omega)]
    simp only [matroidCrossLoopSmall42, matroidCrossLoopM, matroidCrossLoopT, matroidCrossLoopR, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hp : 0 < (2 : ℚ) ^ l * matroidCrossLoopSmall42 l s := by
    unfold matroidCrossLoopSmall42
    positivity
  linarith

private def matroidCrossLoopSmall43 (l s : ℕ) : ℚ :=
  17 * (l : ℚ)^3 * (s : ℚ) +
  34 * (l : ℚ)^3 +
  408 * (l : ℚ)^2 * (s : ℚ)^2 +
  1548 * (l : ℚ)^2 * (s : ℚ) +
  1464 * (l : ℚ)^2 +
  3264 * (l : ℚ) * (s : ℚ)^3 +
  17832 * (l : ℚ) * (s : ℚ)^2 +
  32467 * (l : ℚ) * (s : ℚ) +
  19718 * (l : ℚ) +
  4352 * (s : ℚ)^4 +
  37760 * (s : ℚ)^3 +
  115888 * (s : ℚ)^2 +
  152008 * (s : ℚ) +
  72744

theorem matroidCrossLoopGap_cap4_residue3_pos (l s : ℕ) :
    0 < matroidCrossLoopGap l 4 (s + 1) 3 := by
  have he : 24 * matroidCrossLoopGap l 4 (s + 1) 3 =
      (2 : ℚ) ^ l * matroidCrossLoopSmall43 l s := by
    rw [matroidCrossLoopGap_decomposition l 3 (s + 1) 3 (by omega) (by omega)]
    simp only [matroidCrossLoopSmall43, matroidCrossLoopM, matroidCrossLoopT, matroidCrossLoopR, matroidCrossLoopN, matroidCrossLoopJ, matroidCrossLoopC, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hp : 0 < (2 : ℚ) ^ l * matroidCrossLoopSmall43 l s := by
    unfold matroidCrossLoopSmall43
    positivity
  linarith

end

end DaisyRips
