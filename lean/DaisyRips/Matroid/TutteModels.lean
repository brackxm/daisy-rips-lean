/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.Tutte
import DaisyRips.Matroid.CircuitModels

open CategoryTheory CategoryTheory.Limits Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The circuit expression formed from actual Tutte polynomials of actual
contractions. `Int.toNat` is exact here by the proved evaluation theorem. -/
def matroidTutteCircuitSphereCount {α : Type*} [Fintype α] (M : Matroid α) : ℕ :=
  (∑ S ∈ (matroidIndependenceFamily M).toFinset,
    (S.card.choose 3 + (S.card - 1).choose 3)) +
  ∑ C ∈ matroidCircuitFinsets M,
    (C.card - 1).choose 3 *
      (MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
        (matroidTuttePolynomial (M ／ M.closure (C : Set α)))).toNat

theorem matroidTutteCircuitSphereCount_eq_circuitCount
    {α : Type*} [Fintype α] (M : Matroid α) :
    matroidTutteCircuitSphereCount M =
      (∑ S ∈ (matroidIndependenceFamily M).toFinset,
        (S.card.choose 3 + (S.card - 1).choose 3)) +
      ∑ C ∈ matroidCircuitFinsets M,
        (C.card - 1).choose 3 * matroidIndependentSetCount (M ／ M.closure (C : Set α)) := by
  unfold matroidTutteCircuitSphereCount
  simp_rw [matroidTuttePolynomial_eval_two_one, Int.toNat_natCast]

/-- The Tutte-valued circuit identity, derived from the independently proved
circuit fiber count and the independently defined rank polynomial. -/
theorem matroidSphereCountTutteFormula {α : Type*} [LinearOrder α] [Fintype α]
    (M : Matroid α) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      matroidTutteCircuitSphereCount M := by
  rw [matroidTutteCircuitSphereCount_eq_circuitCount]
  exact matroidSphereCountCircuitFormula M

/-- The same identity with ordinary integer polynomial evaluations, without
the natural-number conversion used for bouquet copy counts. -/
theorem matroidSphereCountTutteFormula_int {α : Type*} [LinearOrder α] [Fintype α]
    (M : Matroid α) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℤ) =
      (∑ S ∈ (matroidIndependenceFamily M).toFinset,
        ((S.card.choose 3 + (S.card - 1).choose 3 : ℕ) : ℤ)) +
      ∑ C ∈ matroidCircuitFinsets M,
        ((C.card - 1).choose 3 : ℤ) *
          MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
            (matroidTuttePolynomial (M ／ M.closure (C : Set α))) := by
  simp_rw [matroidTuttePolynomial_eval_two_one]
  exact_mod_cast matroidSphereCountCircuitFormula M

/-- The actual singular H3 module is free on the Tutte-valued circuit count. -/
def matroidScaleTwoRipsIntegralH3TutteIso
    {α : Type} [LinearOrder α] [Fintype α] (M : Matroid α) :
    integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M))) ≅
      ModuleCat.of ℤ (Fin (matroidTutteCircuitSphereCount M) → ℤ) := by
  rw [matroidTutteCircuitSphereCount_eq_circuitCount]
  exact matroidScaleTwoRipsIntegralH3CircuitIso M

theorem matroidScaleTwoRipsIntegralH3_finrank_tutteFormula
    {α : Type} [LinearOrder α] [Fintype α] (M : Matroid α) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) =
      matroidTutteCircuitSphereCount M := by
  rw [matroidTutteCircuitSphereCount_eq_circuitCount]
  exact matroidScaleTwoRipsIntegralH3_finrank_circuitFormula M

theorem matroidScaleTwoRipsIntegralH3_rank_tutteFormula
    {α : Type} [LinearOrder α] [Fintype α] (M : Matroid α) :
    Module.rank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) =
      (matroidTutteCircuitSphereCount M : Cardinal) := by
  rw [matroidTutteCircuitSphereCount_eq_circuitCount]
  exact matroidScaleTwoRipsIntegralH3_rank_circuitFormula M

end

end DaisyRips
