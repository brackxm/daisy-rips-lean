/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Algebra.MvPolynomial.Funext
import DaisyRips.Certificates.CorankThree.GapHorner

/-! Large girth substitutions can be checked by retaining the low count degrees
and verifying the sign of the terms omitted in each Horner step. -/

namespace DaisyRips.CorankThreeSparseGap

/-- Coordinate zero is the loop variable. Limit the total degree in the
remaining, independent count coordinates. -/
def withinCountDegree (degree : ℕ) (term : Term) : Bool :=
  decide (term.exps.tail.sum ≤ degree)

private theorem eval_split (x : ℕ → ℚ) (keep : Term → Bool) (p : Poly) :
    eval x p = eval x (p.filter keep) + eval x (p.filter fun t => !keep t) := by
  induction p with
  | nil => simp [eval]
  | cons term rest ih =>
    cases h : keep term <;> simp only [List.filter_cons, h, Bool.not_true, Bool.not_false, eval,
      ite_true, ite_false, Bool.false_eq_true] <;> rw [ih] <;> ring

def coefficientsNonnegative (p : Poly) : Bool :=
  p.all (fun term => decide (0 ≤ term.coeff))

private theorem coeff_nonneg_of_check {p : Poly} (h : coefficientsNonnegative p = true)
    {t : Term} (ht : t ∈ p) : 0 ≤ t.coeff :=
  of_decide_eq_true (List.all_eq_true.mp h t ht)

private theorem eval_nonneg_of_check (x : ℕ → ℚ) (hx : ∀ i, 0 ≤ x i) (p : Poly)
    (h : coefficientsNonnegative p = true) : 0 ≤ eval x p := by
  rw [eval_eq_sum]
  apply List.sum_nonneg
  rintro _ ht
  obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
  exact mul_nonneg (coeff_nonneg_of_check h hmem) (Exponents.value_nonneg t.exps x hx)

/-- The retained polynomial and whether every discarded coefficient was nonnegative. -/
def truncatedHorner (u : Poly) (degree : ℕ) : List Poly → Poly × Bool
  | [] => ([], true)
  | p :: ps =>
    let prev := truncatedHorner u degree ps
    let step := add p (mul u prev.1)
    (step.filter (withinCountDegree degree),
      prev.2 && coefficientsNonnegative (step.filter (fun t => !withinCountDegree degree t)))

/-- Each discarded term contributes nonnegatively, even after multiplication
by later copies of the nonnegative affine girth. -/
theorem eval_truncatedHorner_le (x : ℕ → ℚ) (hx : ∀ i, 0 ≤ x i)
    (u : Poly) (hu : 0 ≤ eval x u) (degree : ℕ) (ps : List Poly)
    (h : (truncatedHorner u degree ps).2 = true) :
    eval x (truncatedHorner u degree ps).1 ≤ eval x (horner u ps) := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    let prev := truncatedHorner u degree ps
    let step := add p (mul u prev.1)
    change (prev.2 && coefficientsNonnegative (step.filter (fun t => !withinCountDegree degree t))) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hok, hsmall⟩ := h
    have htail := mul_le_mul_of_nonneg_left (ih hok) hu
    have hdiscarded := eval_nonneg_of_check x hx _ hsmall
    calc
      eval x (step.filter (withinCountDegree degree)) ≤ eval x step := by
        rw [eval_split x (withinCountDegree degree) step]
        exact le_add_of_nonneg_right hdiscarded
      _ ≤ eval x (horner u (p :: ps)) := by
        simpa only [step, horner, eval_add, eval_mul] using add_le_add (le_refl (eval x p)) htail

/-- Check the finite Horner computation and lower bound in the low-degree part. -/
def truncatedHornerCheck (u : Poly) (degree : ℕ) (ps : List Poly) (minimum : ℚ) : Bool :=
  let result := truncatedHorner u degree ps
  result.2 && coefficientsNonnegative result.1 && decide (minimum ≤ constant result.1)

theorem minimum_le_eval_of_truncatedHornerCheck (x : ℕ → ℚ) (hx : ∀ i, 0 ≤ x i)
    (u : Poly) (hu : 0 ≤ eval x u) (degree : ℕ) (ps : List Poly) (minimum : ℚ)
    (h : truncatedHornerCheck u degree ps minimum = true) :
    minimum ≤ eval x (horner u ps) := by
  simp only [truncatedHornerCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hok, hcoeff⟩, hconst⟩ := h
  exact hconst.trans ((eval_ge_constant x hx _ (fun _ => coeff_nonneg_of_check hcoeff)).trans
    (eval_truncatedHorner_le x hx u hu degree ps hok))

end DaisyRips.CorankThreeSparseGap

/-! The truncated computation certifies the coefficients of the full
multivariate polynomial. -/

namespace DaisyRips.CorankThreeSparseGap

open MvPolynomial (C X)

private noncomputable def exponentPolynomial {R : Type*} [CommRing R] (i : ℕ) :
    Exponents → MvPolynomial ℕ R
  | [] => 1
  | e :: rest => X i ^ e * exponentPolynomial (i + 1) rest

private theorem eval_exponentPolynomial (x : ℕ → ℚ) (i : ℕ) (e : Exponents) :
    MvPolynomial.eval x (exponentPolynomial i e) = e.value (fun j => x (i + j)) := by
  induction e generalizing i with
  | nil => simp [exponentPolynomial, Exponents.value]
  | cons a rest ih =>
    have hshift : (fun j => x (i + 1 + j)) = fun j => x (i + (j + 1)) := by
      funext j
      congr 1
      omega
    simp [exponentPolynomial, Exponents.value, ih, hshift]

private noncomputable def asPolynomialWith {R : Type*} [CommRing R] (coeff : Term → R)
    (p : Poly) : MvPolynomial ℕ R :=
  (p.map fun t => C (coeff t) * exponentPolynomial 0 t.exps).sum

/-- Interpret the sparse term list as a multivariate polynomial. -/
noncomputable def asPolynomial (p : Poly) : MvPolynomial ℕ ℚ :=
  asPolynomialWith Term.coeff p

@[simp] theorem eval_asPolynomial (x : ℕ → ℚ) (p : Poly) :
    MvPolynomial.eval x (asPolynomial p) = eval x p := by
  simp only [asPolynomial, asPolynomialWith, eval_eq_sum, map_list_sum, List.map_map,
    Function.comp_def, map_mul, MvPolynomial.eval_C, eval_exponentPolynomial, Nat.zero_add]
  rfl

private theorem asPolynomial_add (p q : Poly) : asPolynomial (add p q) = asPolynomial p + asPolynomial q :=
  MvPolynomial.funext fun x => by simp

private theorem asPolynomial_mul (p q : Poly) : asPolynomial (mul p q) = asPolynomial p * asPolynomial q :=
  MvPolynomial.funext fun x => by simp

private theorem asPolynomial_split (keep : Term → Bool) (p : Poly) :
    asPolynomial p = asPolynomial (p.filter keep) + asPolynomial (p.filter fun t => !keep t) :=
  MvPolynomial.funext fun x => by simpa using eval_split x keep p

private def NonnegativeCoefficients (p : MvPolynomial ℕ ℚ) : Prop :=
  ∀ d, 0 ≤ p.coeff d

private theorem nonnegative_add {p q : MvPolynomial ℕ ℚ}
    (hp : NonnegativeCoefficients p) (hq : NonnegativeCoefficients q) :
    NonnegativeCoefficients (p + q) := fun d => by
  simp only [AddMonoidAlgebra.coeff_add]
  exact add_nonneg (hp d) (hq d)

private theorem nonnegative_mul {p q : MvPolynomial ℕ ℚ}
    (hp : NonnegativeCoefficients p) (hq : NonnegativeCoefficients q) :
    NonnegativeCoefficients (p * q) := fun d => by
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i.1) (hq i.2)

private theorem nonnegative_exponentPolynomial (i : ℕ) (e : Exponents) :
    NonnegativeCoefficients (exponentPolynomial i e) := by
  induction e generalizing i with
  | nil =>
    intro d
    simp only [exponentPolynomial, MvPolynomial.coeff_one]
    split <;> norm_num
  | cons a rest ih =>
    apply nonnegative_mul _ (ih (i + 1))
    intro d
    rw [MvPolynomial.coeff_X_pow]
    split <;> positivity

private theorem nonnegative_asPolynomial (p : Poly) (h : coefficientsNonnegative p = true) :
    NonnegativeCoefficients (asPolynomial p) := by
  induction p with
  | nil => intro d; simp [asPolynomial, asPolynomialWith]
  | cons t ts ih =>
    simp only [coefficientsNonnegative, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact nonnegative_add
      (nonnegative_mul (fun d => by rw [MvPolynomial.coeff_C]; split <;> simp [h.1])
        (nonnegative_exponentPolynomial 0 t.exps)) (ih h.2)

private theorem nonnegative_horner_sub_truncated (u : Poly) (hu : coefficientsNonnegative u = true)
    (degree : ℕ) (ps : List Poly) (h : (truncatedHorner u degree ps).2 = true) :
    NonnegativeCoefficients (asPolynomial (horner u ps) - asPolynomial (truncatedHorner u degree ps).1) := by
  induction ps with
  | nil => intro d; simp [asPolynomial, asPolynomialWith, horner, truncatedHorner]
  | cons p ps ih =>
    let prev := truncatedHorner u degree ps
    let step := add p (mul u prev.1)
    let keep := withinCountDegree degree
    change (prev.2 && coefficientsNonnegative (step.filter fun t => !keep t)) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hok, hdiscarded⟩ := h
    have hsplit := asPolynomial_split keep step
    change NonnegativeCoefficients
      (asPolynomial (add p (mul u (horner u ps))) - asPolynomial (step.filter keep))
    have hEq : asPolynomial (add p (mul u (horner u ps))) - asPolynomial (step.filter keep) =
        asPolynomial u * (asPolynomial (horner u ps) - asPolynomial prev.1) +
          asPolynomial (step.filter fun t => !keep t) := by
      simp only [step, asPolynomial_add, asPolynomial_mul] at hsplit
      simp only [asPolynomial_add, asPolynomial_mul]
      linear_combination hsplit
    rw [hEq]
    exact nonnegative_add (nonnegative_mul (nonnegative_asPolynomial u hu) (ih hok))
      (nonnegative_asPolynomial _ hdiscarded)

/-- Checking the low-degree part and each discarded slice proves the sign
of every coefficient of the complete expansion. -/
theorem coefficients_nonnegative_of_truncatedHornerCheck (u : Poly)
    (hu : coefficientsNonnegative u = true) (degree : ℕ) (ps : List Poly) (minimum : ℚ)
    (h : truncatedHornerCheck u degree ps minimum = true) (d : ℕ →₀ ℕ) :
    0 ≤ (asPolynomial (horner u ps)).coeff d := by
  simp only [truncatedHornerCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hok, hcoeff⟩, _⟩ := h
  have he := nonnegative_horner_sub_truncated u hu degree ps hok d
  change 0 ≤ (asPolynomial (horner u ps) - asPolynomial (truncatedHorner u degree ps).1).coeff d at he
  rw [MvPolynomial.coeff_sub] at he
  exact (nonnegative_asPolynomial _ hcoeff d).trans (sub_nonneg.mp he)


def coefficientsIntegral (p : Poly) : Bool :=
  p.all (fun term => decide (term.coeff.den = 1))

private noncomputable def asIntegerPolynomial (p : Poly) : MvPolynomial ℕ ℤ :=
  asPolynomialWith (fun t => t.coeff.num) p

private theorem map_exponentPolynomial (i : ℕ) (e : Exponents) :
    MvPolynomial.map (Int.castRingHom ℚ) (exponentPolynomial i e) = exponentPolynomial i e := by
  induction e generalizing i with
  | nil => simp [exponentPolynomial]
  | cons a rest ih => simp [exponentPolynomial, ih]

private theorem map_asIntegerPolynomial (p : Poly) (h : coefficientsIntegral p = true) :
    MvPolynomial.map (Int.castRingHom ℚ) (asIntegerPolynomial p) = asPolynomial p := by
  simp only [asIntegerPolynomial, asPolynomial, asPolynomialWith, map_list_sum, List.map_map,
    Function.comp_def, map_mul, MvPolynomial.map_C, map_exponentPolynomial]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hd : t.coeff.den = 1 := of_decide_eq_true (List.all_eq_true.mp h t ht)
  rw [show Int.castRingHom ℚ t.coeff.num = t.coeff from Rat.intCast_num_of_den_eq_one hd]

private theorem horner_hasIntegerPolynomial (u : Poly) (hu : coefficientsIntegral u = true)
    (ps : List Poly) (h : ps.all coefficientsIntegral = true) :
    ∃ p : MvPolynomial ℕ ℤ, MvPolynomial.map (Int.castRingHom ℚ) p = asPolynomial (horner u ps) := by
  induction ps with
  | nil => exact ⟨0, by simp [horner, asPolynomial, asPolynomialWith]⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨q, hq⟩ := ih h.2
    refine ⟨asIntegerPolynomial p + asIntegerPolynomial u * q, ?_⟩
    simp [horner, asPolynomial_add, asPolynomial_mul, hq, map_asIntegerPolynomial p h.1,
      map_asIntegerPolynomial u hu]

theorem coefficients_integral_horner (u : Poly) (hu : coefficientsIntegral u = true)
    (ps : List Poly) (h : ps.all coefficientsIntegral = true) (d : ℕ →₀ ℕ) :
    ((asPolynomial (horner u ps)).coeff d).den = 1 := by
  obtain ⟨q, hq⟩ := horner_hasIntegerPolynomial u hu ps h
  rw [← hq, MvPolynomial.coeff_map]
  exact Rat.den_intCast _

end DaisyRips.CorankThreeSparseGap
