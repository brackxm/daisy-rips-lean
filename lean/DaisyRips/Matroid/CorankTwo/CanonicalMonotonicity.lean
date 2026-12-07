/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.PartitionQOptimization

/-!
# Adjacent canonical values at fixed girth in corank two

At fixed size and girth, the canonical value increases with the cap.
To compare adjacent caps, use fixed-loop optimization over a partition
formed from the larger-cap profile.
-/

open Finset
open scoped Classical

namespace DaisyRips

private def flatCore {R : Type*} [CommRing R] (z h : R) : R :=
  (z + 2 * h - 3) * (z ^ 2 + (4 * h - 3) * z + 4 * h ^ 2 - 12 * h + 8)

private def circuitCore {R : Type*} [CommRing R] (h : R) : R :=
  (h - 1) * (h - 2) * (h - 3)

private theorem flatCore_succ (z h : ℚ) :
    2 * flatCore (z + 1) h = flatCore z (h + 1) + flatCore z h := by
  unfold flatCore
  ring

private theorem flatCore_mono_height (z h a : ℚ) (hz : 0 ≤ z) (hh : 3 ≤ h) (ha : 0 ≤ a) :
    flatCore z h ≤ flatCore z (h + a) := by
  let u := h - 3
  have hu : 0 ≤ u := sub_nonneg.mpr hh
  have he : flatCore z (h + a) - flatCore z h =
      6 * a * z ^ 2 + (24 * u * a + 12 * a ^ 2 + 42 * a) * z +
        8 * (3 * u ^ 2 * a + 3 * u * a ^ 2 + a ^ 3) + 36 * (2 * u * a + a ^ 2) + 52 * a := by
    unfold flatCore
    dsimp only [u]
    ring
  apply sub_nonneg.mp
  rw [he]
  positivity

private theorem eightCircuitCore_le_flatCore (z h : ℚ) (hz : 0 ≤ z) (hh : 3 ≤ h) :
    8 * circuitCore h ≤ flatCore z h := by
  let u := h - 3
  have hu : 0 ≤ u := sub_nonneg.mpr hh
  have he : flatCore z h - 8 * circuitCore h =
      z ^ 3 + (6 * u + 12) * z ^ 2 + (12 * u ^ 2 + 42 * u + 35) * z +
        12 * (u + 1) * (u + 2) := by
    unfold flatCore circuitCore
    dsimp only [u]
    ring
  apply sub_nonneg.mp
  rw [he]
  positivity

/-- Removing the summand with all of the new class elements absent leaves
at least `2^a - 1` copies of the smallest flat weight. -/
private theorem flatCore_power_difference_ge (z h : ℚ) (hz : 0 ≤ z) (hh : 3 ≤ h) (a : ℕ) :
    ((2 : ℚ) ^ a - 1) * flatCore z h ≤
      (2 : ℚ) ^ a * flatCore (z + a) h - flatCore z (h + a) := by
  induction a generalizing h with
  | zero => simp
  | succ a ih =>
    have h₀ := ih h hh
    have h₁ := ih (h + 1) (by linarith)
    have hmono := flatCore_mono_height z h (a : ℚ) hz hh (by positivity)
    have hs := flatCore_mono_height z h 1 hz hh (by norm_num)
    have hp : (0 : ℚ) ≤ (2 : ℚ) ^ a - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
    have hmul := mul_le_mul_of_nonneg_left hs hp
    have he : (2 : ℚ) ^ (a + 1) * flatCore (z + (↑(a + 1) : ℚ)) h =
        (2 : ℚ) ^ a * flatCore (z + a) (h + 1) + (2 : ℚ) ^ a * flatCore (z + a) h := by
      rw [pow_succ, Nat.cast_add, Nat.cast_one, ← add_assoc, mul_assoc, flatCore_succ, mul_add]
    rw [he, pow_succ, Nat.cast_succ, show h + ((a : ℚ) + 1) = h + 1 + a by ring]
    linarith

private theorem flatContribution_succ_sub (n ell : ℕ) :
    24 * (matroidFlatContribution n (ell + 1) - matroidFlatContribution n ell) =
      (2 : ℚ) ^ ell * flatCore (ell : ℚ) ((n : ℚ) - ell - 1) := by
  simp only [matroidFlatContribution, flatCore, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem matroidPartitionQ_loop_succ_le (n ell a : ℕ) (hn : ell + a + 4 ≤ n) :
    matroidPartitionQ n (ell + 1) a ≤ matroidPartitionQ n ell a := by
  let h := (n : ℚ) - ell - a - 1
  have hnq : (ell : ℚ) + a + 4 ≤ n := by exact_mod_cast hn
  have hh : 3 ≤ h := by dsimp only [h]; linarith
  have hz : (0 : ℚ) ≤ ell := by positivity
  have hdiff := flatCore_power_difference_ge (ell : ℚ) h hz hh a
  have hcore := eightCircuitCore_le_flatCore (ell : ℚ) h hz hh
  have hp : (0 : ℚ) ≤ (2 : ℚ) ^ a - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
  have hm := (mul_le_mul_of_nonneg_left hcore hp).trans hdiff
  have hc : 0 ≤ circuitCore (h + 1) := by
    have h0 : 0 ≤ h + 1 - 1 := by linarith
    have h1 : 0 ≤ h + 1 - 2 := by linarith
    have h2 : 0 ≤ h + 1 - 3 := by linarith
    unfold circuitCore
    positivity
  have he : 24 * (matroidPartitionQ n ell a - matroidPartitionQ n (ell + 1) a) =
      (2 : ℚ) ^ ell *
        ((2 : ℚ) ^ a * flatCore ((ell : ℚ) + a) h - flatCore (ell : ℚ) (h + a) +
          4 * ((2 : ℚ) ^ a - 1) * circuitCore (h + 1) - 8 * ((2 : ℚ) ^ a - 1) * circuitCore h) := by
    rw [matroidPartitionQ_rational_formula _ _ _ (by omega),
      matroidPartitionQ_rational_formula _ _ _ (by omega)]
    have hf := flatContribution_succ_sub n (ell + a)
    have hf' := flatContribution_succ_sub n ell
    rw [show (ell + a) + 1 = ell + 1 + a by omega] at hf
    simp only [h, circuitCore, flatCore, Nat.cast_add, Nat.cast_one, pow_add, pow_succ]
      at hf hf' ⊢
    linear_combination hf - hf'
  have hb : 0 ≤ (2 : ℚ) ^ a * flatCore ((ell : ℚ) + a) h - flatCore (ell : ℚ) (h + a) +
      4 * ((2 : ℚ) ^ a - 1) * circuitCore (h + 1) - 8 * ((2 : ℚ) ^ a - 1) * circuitCore h := by
    have hpos := mul_nonneg hp hc
    linarith
  have hwhole := mul_nonneg (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) ell) hb
  rw [← he] at hwhole
  linarith

private theorem matroidPartitionQ_loop_succ_one_le (n ell : ℕ) (hn : ell + 5 ≤ n) :
    matroidPartitionQ n (ell + 1) 1 ≤ matroidFlatContribution n ell - matroidFlatContribution n (ell + 1) := by
  let h := (n : ℚ) - ell - 2
  have hnq : (ell : ℚ) + 5 ≤ n := by exact_mod_cast hn
  have hh : 3 ≤ h := by dsimp only [h]; linarith
  have hcore := eightCircuitCore_le_flatCore (ell : ℚ) h (by positivity) hh
  have he : 24 * (matroidFlatContribution n ell - matroidFlatContribution n (ell + 1) -
      matroidPartitionQ n (ell + 1) 1) =
        (2 : ℚ) ^ ell * (flatCore (ell : ℚ) h - 8 * circuitCore h) := by
    rw [matroidPartitionQ_rational_formula _ _ _ (by omega)]
    have hf := flatContribution_succ_sub n (ell + 1)
    have hf' := flatContribution_succ_sub n ell
    have hs := flatCore_succ (ell : ℚ) h
    simp only [h, circuitCore, flatCore, Nat.cast_add, Nat.cast_one, pow_succ] at hf hf' hs ⊢
    linear_combination hf - hf' - (2 : ℚ) ^ ell * hs
  have hwhole := mul_nonneg (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) ell) (sub_nonneg.mpr hcore)
  rw [← he] at hwhole
  linarith

private theorem matroidPartitionQ_adjacent_fullClass (ell g A : ℕ) (hg : 4 ≤ g) :
    let n := ell + g + A + 1
    matroidPartitionQ n ell (A + 1) =
      matroidPartitionQ n (ell + 1) A +
        (matroidFlatContribution n ell - matroidFlatContribution n (ell + 1)) +
        (2 : ℚ) ^ ell * circuitCore (g : ℚ) / 6 := by
  dsimp only
  rw [matroidPartitionQ_rational_formula _ _ _ (by omega),
    matroidPartitionQ_rational_formula _ _ _ (by omega),
    show ell + (A + 1) = (ell + 1) + A by omega]
  simp only [circuitCore, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- At fixed size and girth, every admissible step to a larger cap
strictly increases the canonical corank-two value. -/
theorem matroidFixedLoopCanonicalValue_adjacent_strict_all (n g A : ℕ) (hg : 4 ≤ g)
    (hA : 0 < A) (hn : g + A + 1 ≤ n) :
    matroidFixedLoopCanonicalValue n (n - g - A) A g <
      matroidFixedLoopCanonicalValue n (n - g - (A + 1)) (A + 1) g := by
  let ell := n - g - (A + 1)
  have he : n = ell + g + A + 1 := by dsimp only [ell]; omega
  have he' : n - g - A = ell + 1 := by dsimp only [ell]; omega
  rw [he']
  change matroidFixedLoopCanonicalValue n (ell + 1) A g < matroidFixedLoopCanonicalValue n ell (A + 1) g
  let u := g / (A + 1)
  let r := g % (A + 1)
  have hr : r ≤ A := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have hu : (u + 1) * A + u + r = g + A := by
    have h := Nat.mod_add_div g (A + 1)
    change r + (A + 1) * u = g at h
    calc
      (u + 1) * A + u + r = r + (A + 1) * u + A := by ring
      _ = g + A := by rw [h]
  -- Use the new quotient and remainder to make an admissible old-cap
  -- partition, replacing each increase from A to A+1 by a singleton.
  let parts := Multiset.replicate (u + 1) A + Multiset.replicate u 1 +
    if r = 0 then 0 else {r}
  let p : Nat.Partition (g + A) :=
    ⟨parts, fun {a} ha => by
      simp only [parts, Multiset.mem_add, Multiset.mem_replicate] at ha
      rcases ha with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ha
      · exact hA
      · exact Nat.one_pos
      · split_ifs at ha with hz
        · simp at ha
        · obtain rfl := Multiset.mem_singleton.mp ha
          exact Nat.pos_of_ne_zero hz,
    by
      by_cases hz : r = 0
      · simpa only [parts, hz, ite_true, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul,
          Nat.cast_id, mul_one, Multiset.sum_zero, add_zero] using hu
      · simpa only [parts, hz, ite_false, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul,
          Nat.cast_id, mul_one, Multiset.sum_singleton] using hu⟩
  have hcap (a : ℕ) (ha : a ∈ p.parts) : a ≤ A := by
    change a ∈ parts at ha
    simp only [parts, Multiset.mem_add, Multiset.mem_replicate] at ha
    rcases ha with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ha
    · exact le_rfl
    · exact hA
    · split_ifs at ha
      · simp at ha
      · exact (Multiset.mem_singleton.mp ha).symm ▸ hr
  have hmin := (matroidPartitionQ_capped_partition_minimum n (ell + 1) A g hg (by omega) hA p hcap).1
  have hcost : cappedPartitionCost (matroidPartitionQ n (ell + 1)) p.parts =
      ((u + 1 : ℕ) : ℚ) * matroidPartitionQ n (ell + 1) A +
        (u : ℚ) * matroidPartitionQ n (ell + 1) 1 + matroidPartitionQ n (ell + 1) r := by
    change cappedPartitionCost (matroidPartitionQ n (ell + 1)) parts = _
    by_cases hz : r = 0 <;>
      simp [parts, hz, cappedPartitionCost, Multiset.sum_replicate, nsmul_eq_mul, matroidPartitionQ_zero] <;> ring
  rw [hcost] at hmin
  have h1 := matroidPartitionQ_loop_succ_one_le n ell (by omega)
  have h2 := matroidPartitionQ_loop_succ_le n ell r (by omega)
  have hu0 : (0 : ℚ) ≤ u := by positivity
  have h1' := mul_le_mul_of_nonneg_left h1 hu0
  have hfull := matroidPartitionQ_adjacent_fullClass ell g A hg
  rw [← he] at hfull
  have hgq : (4 : ℚ) ≤ g := by exact_mod_cast hg
  have hg1 : (0 : ℚ) < g - 1 := by linarith
  have hg2 : (0 : ℚ) < g - 2 := by linarith
  have hg3 : (0 : ℚ) < g - 3 := by linarith
  have hstrict : 0 < ((u : ℚ) + 1) * ((2 : ℚ) ^ ell * circuitCore (g : ℚ) / 6) := by
    unfold circuitCore
    positivity
  unfold matroidFixedLoopCanonicalValue
  change _ < matroidBooleanBeta n - matroidFlatContribution n ell +
    ((u + 1 : ℕ) : ℚ) * matroidPartitionQ n ell (A + 1) + matroidPartitionQ n ell r
  rw [hfull]
  push_cast at hmin ⊢
  nlinarith only [hmin, h1', h2, hstrict]

/-- At fixed size and girth, canonical corank-two values are strictly
increasing over the entire admissible cap interval. -/
theorem matroidFixedLoopCanonicalValue_strictMonoOn (n g : ℕ) (hg : 4 ≤ g) :
    StrictMonoOn (fun A => matroidFixedLoopCanonicalValue n (n - g - A) A g) (Set.Icc 1 (n - g)) := by
  apply strictMonoOn_of_lt_add_one Set.ordConnected_Icc
  intro A _ hA hB
  have ha := hA.1
  have hb := hB.2
  exact matroidFixedLoopCanonicalValue_adjacent_strict_all n g A hg (by omega) (by omega)

set_option linter.unusedVariables false in
/-- The unrestricted adjacent comparison specializes to the earlier scope.
The scope hypothesis is retained for compatibility. -/
theorem matroidFixedLoopCanonicalValue_adjacent_strict (n g A : ℕ) (hg : 4 ≤ g) (hA : 0 < A)
    (hn : g + A + 1 ≤ n) (h : g ≤ A ∨ g + A + 1 ≤ 200) :
    matroidFixedLoopCanonicalValue n (n - g - A) A g <
      matroidFixedLoopCanonicalValue n (n - g - (A + 1)) (A + 1) g := by
  exact matroidFixedLoopCanonicalValue_adjacent_strict_all n g A hg hA hn

set_option linter.unusedVariables false in
/-- The unrestricted monotonicity theorem specializes to ground sizes through 200.
The ground size bound is retained for compatibility. -/
theorem matroidFixedLoopCanonicalValue_strictMonoOn_twoHundred (n g : ℕ)
    (hn : n ≤ 200) (hg : 4 ≤ g) :
    StrictMonoOn (fun A => matroidFixedLoopCanonicalValue n (n - g - A) A g) (Set.Icc 1 (n - g)) := by
  exact matroidFixedLoopCanonicalValue_strictMonoOn n g hg

end DaisyRips
