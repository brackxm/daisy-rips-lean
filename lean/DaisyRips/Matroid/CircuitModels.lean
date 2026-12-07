/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CircuitCounting
import DaisyRips.Homology.BouquetHomologyModels

open CategoryTheory CategoryTheory.Limits Finset Set
open scoped Classical Matroid

namespace DaisyRips

/-- The circuit-contraction formula, with the contraction coefficient given by
the number of independent sets of `M / closure(C)`.
The ground may be any subset of the finite ambient type; loops are allowed. -/
theorem matroidSphereCountCircuitFormula {α : Type*} [LinearOrder α] [Fintype α]
    (M : Matroid α) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      (∑ S ∈ (matroidIndependenceFamily M).toFinset,
        (S.card.choose 3 + (S.card-1).choose 3)) +
      ∑ C ∈ matroidCircuitFinsets M,
        (C.card-1).choose 3 * matroidIndependentSetCount (M ／ M.closure (C : Set α)) := by
  simpa only [faceSizeSphereCount,matroidCircuitContractionCount] using
    matroidExplicitGlobalSphereCount_circuitFormula M

/-- The explicit local-repair formula therefore has a genuinely order-free
matroid value. The right side was not defined to be the left side. -/
theorem matroidExplicitGlobalSphereCount_order_independent
    {α : Type*} [Fintype α] (M : Matroid α) (o₁ o₂ : LinearOrder α) :
    @explicitGlobalSphereCount α o₁ _ (matroidIndependenceFamily M) =
      @explicitGlobalSphereCount α o₂ _ (matroidIndependenceFamily M) := by
  exact (@matroidSphereCountCircuitFormula α o₁ _ M).trans
    (@matroidSphereCountCircuitFormula α o₂ _ M).symm

/-- The actual integral singular H3 module of the matroid independence-family
Rips realization is free on the actual circuit-formula number of generators. -/
noncomputable def matroidScaleTwoRipsIntegralH3CircuitIso
    {α : Type} [LinearOrder α] [Fintype α] (M : Matroid α) :
    integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M))) ≅
      ModuleCat.of ℤ (Fin
        ((∑ S ∈ (matroidIndependenceFamily M).toFinset,
          (S.card.choose 3 + (S.card-1).choose 3)) +
        ∑ C ∈ matroidCircuitFinsets M,
          (C.card-1).choose 3 * matroidIndependentSetCount (M ／ M.closure (C : Set α))) → ℤ) := by
  have e := scaleTwoRipsIntegralH3Iso (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)
  rw [matroidSphereCountCircuitFormula M] at e
  exact e

/-- This is a formula for the ACTUAL integral singular Betti rank, using the
already proved actual Rips/bouquet homology calculation. No Tutte value,
matroid topology package or homology/circuit-count principle is assumed. -/
theorem matroidScaleTwoRipsIntegralH3_finrank_circuitFormula
    {α : Type} [LinearOrder α] [Fintype α] (M : Matroid α) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) =
      (∑ S ∈ (matroidIndependenceFamily M).toFinset,
        (S.card.choose 3 + (S.card-1).choose 3)) +
      ∑ C ∈ matroidCircuitFinsets M,
        (C.card-1).choose 3 * matroidIndependentSetCount (M ／ M.closure (C : Set α)) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCountCircuitFormula M

theorem matroidScaleTwoRipsIntegralH3_rank_circuitFormula
    {α : Type} [LinearOrder α] [Fintype α] (M : Matroid α) :
    Module.rank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) =
      (((∑ S ∈ (matroidIndependenceFamily M).toFinset,
        (S.card.choose 3 + (S.card-1).choose 3)) +
      ∑ C ∈ matroidCircuitFinsets M,
        (C.card-1).choose 3 * matroidIndependentSetCount (M ／ M.closure (C : Set α))) : ℕ) := by
  rw [scaleTwoRipsIntegralH3_rank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact congrArg (fun n : ℕ => (n : Cardinal)) (matroidSphereCountCircuitFormula M)

end DaisyRips
