/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Finset

namespace DaisyRips

/-- The complete core contributes choose(s,3) to t-e+v-1. -/
theorem sphereCount_core_euler_identity (s : ℕ) :
    ((s+1).choose 3 : ℤ) - ((s+1).choose 2 : ℤ) + s = (s.choose 3 : ℤ) := by
  simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
  ring

/-- Each active outside vertex contributes choose(a-1,2). -/
theorem sphereCount_outside_euler_identity {a : ℕ} (ha : 0 < a) :
    (a.choose 2 : ℤ) - a + 1 = ((a-1).choose 2 : ℤ) := by
  cases a with
  | zero => omega
  | succ b =>
    simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.succ_sub_one,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Cancellation of the actual split-graph vertex, edge and triangle
statistics. This is an integer identity, so no truncated subtraction is
hidden in the local count. -/
theorem sphereCount_split_euler_identity {β : Type*} (s : ℕ)
    (I : Finset β) (a : β → ℕ) (ha : ∀ i ∈ I, 0 < a i) :
    ((s+1).choose 3 : ℤ) + (∑ i ∈ I, ((a i).choose 2 : ℤ)) -
      (((s+1).choose 2 : ℤ) + ∑ i ∈ I, (a i : ℤ)) +
      ((s+1+I.card : ℕ) : ℤ) - 1 =
      (s.choose 3 : ℤ) + ∑ i ∈ I, (((a i)-1).choose 2 : ℤ) := by
  have hc := sphereCount_core_euler_identity s
  have hout : (∑ i ∈ I, (((a i).choose 2 : ℤ) - a i + 1)) =
      ∑ i ∈ I, (((a i)-1).choose 2 : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact sphereCount_outside_euler_identity (ha i hi)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hout
  push_cast
  linarith

theorem sphereCount_nonempty_core_identity {c : ℕ} (hc : 0<c) :
    (c.choose 3 : ℤ)-(c.choose 2 : ℤ)+c-1=((c-1).choose 3 : ℤ) := by
  cases c with
  | zero => omega
  | succ s =>
    have h := sphereCount_core_euler_identity s
    simp only [Nat.succ_sub_one]
    push_cast
    linarith

end DaisyRips
