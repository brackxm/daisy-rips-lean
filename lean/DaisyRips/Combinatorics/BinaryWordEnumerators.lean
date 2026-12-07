/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.MarkedDownsetLanguages
import DaisyRips.Combinatorics.SphereCountPolynomial

open Polynomial Finset
open scoped Classical

namespace DaisyRips

/-- Count accepted words by the number of letters marked by p. -/
noncomputable def markedWordEnumerator {α : Type*} [Fintype α]
    (p : α → Bool) (L : Language α) (n : ℕ) : Polynomial ℚ :=
  ∑ w : Fin n → α, if List.ofFn w ∈ L then X ^ (List.ofFn w).countP p else 0

theorem markedWordEnumerator_zero {α : Type*} [Fintype α] (p : α → Bool) (L : Language α) :
    markedWordEnumerator p L 0 = if [] ∈ L then 1 else 0 := by
  simp [markedWordEnumerator]

/-- Strip the first letter, with a factor X if it is marked. -/
theorem markedWordEnumerator_succ {α : Type*} [Fintype α] (p : α → Bool)
    (L : Language α) (n : ℕ) :
    markedWordEnumerator p L (n + 1) =
      ∑ a : α, (if p a then X else 1) * markedWordEnumerator p {w | a :: w ∈ L} n := by
  let f (a : α) (w : Fin n → α) : Polynomial ℚ :=
    if a :: List.ofFn w ∈ L then X ^ (List.ofFn w).countP p else 0
  let g (a : α) (w : Fin n → α) : Polynomial ℚ := (if p a then X else 1) * f a w
  unfold markedWordEnumerator
  change _ = ∑ a : α, (if p a then X else 1) * ∑ w, f a w
  simp_rw [Finset.mul_sum]
  change _ = ∑ a : α, ∑ w, g a w
  rw [← Fintype.sum_prod_type' g]
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => α)
  apply Fintype.sum_equiv e.symm
  intro w
  rw [← e.apply_symm_apply w]
  cases e.symm w with
  | mk a v =>
    cases h : p a <;> simp [e, f, g, h, pow_succ']

theorem markedWordEnumerator_empty {α : Type*} [Fintype α] (p : α → Bool) (n : ℕ) :
    markedWordEnumerator p (0 : Language α) n = 0 := by
  simp [markedWordEnumerator]

/-- Count accepted binary words by their number of true coordinates. -/
noncomputable def binaryWordEnumerator (L : Language Bool) (n : ℕ) : Polynomial ℚ :=
  markedWordEnumerator id L n

theorem binaryWordEnumerator_eq_faceEnumerator (L : Language Bool) (n : ℕ) :
    binaryWordEnumerator L n = faceEnumerator (regularDownsetSlice L n) := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    ⟨bitsSupport, supportWordBit, supportWordBit_bitsSupport, bitsSupport_supportWordBit⟩
  have he : (regularDownsetSlice L n).toFinset =
      Finset.univ.filter (fun S : Finset (Fin n) => List.ofFn (supportWordBit S) ∈ L) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Set.mem_toFinset
  rw [faceEnumerator, he, Finset.sum_filter, binaryWordEnumerator, markedWordEnumerator]
  apply Fintype.sum_equiv e
  intro w
  change (if List.ofFn w ∈ L then _ else _) =
    if List.ofFn (supportWordBit (bitsSupport w)) ∈ L then X ^ (bitsSupport w).card else 0
  rw [supportWordBit_bitsSupport, ofFn_countP_eq_card]
  rfl

theorem binaryWordEnumerator_zero (L : Language Bool) :
    binaryWordEnumerator L 0 = if [] ∈ L then 1 else 0 := by
  exact markedWordEnumerator_zero id L

/-- Strip the first bit and mark it with a factor of X exactly when it is true. -/
theorem binaryWordEnumerator_succ (L : Language Bool) (n : ℕ) :
    binaryWordEnumerator L (n + 1) =
      binaryWordEnumerator {w | false :: w ∈ L} n +
        X * binaryWordEnumerator {w | true :: w ∈ L} n := by
  have he := markedWordEnumerator_succ id L n
  rw [Fintype.sum_bool] at he
  simp only [id_eq, ite_eq_right Bool.false_ne_true, ite_true, one_mul] at he
  simpa only [binaryWordEnumerator, add_comm] using he

end DaisyRips
