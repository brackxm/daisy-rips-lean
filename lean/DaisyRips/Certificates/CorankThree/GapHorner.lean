/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.SparseGapPolynomial

/-! Sparse evaluation after collecting each power of a distinguished variable. -/

namespace DaisyRips.CorankThreeSparseGap

/-- Prepend a variable on which the polynomial does not depend. -/
def prependVariable (p : Poly) : Poly := p.map fun term => ⟨if term.exps.isEmpty then [] else 0 :: term.exps, term.coeff⟩

@[simp] theorem eval_prependVariable (x : ℕ → ℚ) (p : Poly) :
    eval x (prependVariable p) = eval (fun i => x (i + 1)) p := by
  simp only [prependVariable, eval_eq_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨exps, coeff⟩ _
  cases exps <;> simp [evalTerm, Exponents.value]

private def extendCoefficient (term : Term) : ℕ → List Poly → List Poly
  | 0, [] => [[term]]
  | 0, p :: ps => (term :: p) :: ps
  | n + 1, [] => [] :: extendCoefficient term n []
  | n + 1, p :: ps => p :: extendCoefficient term n ps

/-- Remove the first exponent and collect the terms by that exponent. -/
def coefficientsInFirstVariable (p : Poly) : List Poly :=
  p.foldr (fun term => extendCoefficient ⟨term.exps.tail, term.coeff⟩ (term.exps.headD 0)) []

/-- Substitute into the collected polynomial starting at its highest degree. -/
def horner (u : Poly) : List Poly → Poly
  | [] => []
  | p :: ps => add p (mul u (horner u ps))

private theorem eval_horner_extendCoefficient (x : ℕ → ℚ) (u : Poly)
    (term : Term) (degree : ℕ) (ps : List Poly) :
    eval x (horner u (extendCoefficient term degree ps)) =
      eval x u ^ degree * evalTerm x term + eval x (horner u ps) := by
  induction degree generalizing ps with
  | zero =>
    cases ps <;> simp [extendCoefficient, horner, eval, add_assoc]
  | succ degree ih =>
    cases ps <;> simp [extendCoefficient, horner, eval, ih, pow_succ] <;> ring

theorem eval_horner_first_variable (x : ℕ → ℚ) (u p : Poly) :
    eval x (horner u (coefficientsInFirstVariable p)) = eval (Nat.casesOn · (eval x u) x) p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    change eval x (horner u (extendCoefficient ⟨term.exps.tail, term.coeff⟩
      (term.exps.headD 0) (coefficientsInFirstVariable p))) = _
    rw [eval_horner_extendCoefficient, ih, eval]
    congr 1
    rcases term with ⟨exps, coeff⟩
    cases exps <;> simp [evalTerm, Exponents.value, mul_comm, mul_left_comm]

end DaisyRips.CorankThreeSparseGap
