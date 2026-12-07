/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.SphereCountCombinatorics
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Circuit

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

/-- The actual independence predicate of the library matroid, applied to
finite subsets of the ambient type. Independence itself enforces the ground. -/
def matroidIndependenceFamily {α : Type*} (M : Matroid α) : Set (Finset α) :=
  {S | M.Indep (S : Set α)}

@[simp] theorem mem_matroidIndependenceFamily {α : Type*} (M : Matroid α) (S : Finset α) :
    S ∈ matroidIndependenceFamily M ↔ M.Indep (S : Set α) := Iff.rfl

/-- The actual circuits, not a statistic defined from the sphere count. -/
noncomputable def matroidCircuitFinsets {α : Type*} [Fintype α]
    (M : Matroid α) : Finset (Finset α) :=
  Finset.univ.filter (fun C => M.IsCircuit (C : Set α))

@[simp] theorem mem_matroidCircuitFinsets {α : Type*} [Fintype α]
    (M : Matroid α) (C : Finset α) :
    C ∈ matroidCircuitFinsets M ↔ M.IsCircuit (C : Set α) := by
  simp [matroidCircuitFinsets]

/-- The number of actual independent finite subsets of a finite matroid.
No Tutte-polynomial interpretation is included in this definition. -/
noncomputable def matroidIndependentSetCount {α : Type*} [Fintype α]
    (M : Matroid α) : ℕ := (matroidIndependenceFamily M).toFinset.card

/-- The independent-set count is the actual cardinality of the independence
subtype; it is insensitive to choices of finite-type enumerations. -/
theorem matroidIndependentSetCount_eq_natCard {α : Type*} [Fintype α]
    (M : Matroid α) :
    matroidIndependentSetCount M = Nat.card {S : Finset α // M.Indep (S : Set α)} := by
  rw [matroidIndependentSetCount, Set.toFinset_card, Nat.card_eq_fintype_card]
  rfl

/-- The correction uses the actual contraction by the actual closure of C. -/
noncomputable def matroidCircuitContractionCount {α : Type*} [Fintype α]
    (M : Matroid α) (C : Finset α) : ℕ :=
  matroidIndependentSetCount (M ／ M.closure (C : Set α))

/-- Actual circuit/marked-element pairs, for the final ordered weight sum. -/
noncomputable def matroidMarkedCircuitPairs {α : Type*} [Fintype α]
    (M : Matroid α) : Finset (Finset α × α) :=
  (matroidCircuitFinsets M ×ˢ Finset.univ).filter (fun p => p.2 ∈ p.1)

@[simp] theorem mem_matroidMarkedCircuitPairs {α : Type*} [Fintype α]
    (M : Matroid α) (C : Finset α) (j : α) :
    (C,j) ∈ matroidMarkedCircuitPairs M ↔ M.IsCircuit (C : Set α) ∧ j∈C := by
  simp [matroidMarkedCircuitPairs]

/-- Off-ground insertions are separated explicitly: such ambient elements
are not matroid circuits and their eligible-repair weight is proved zero. -/
noncomputable def matroidInGroundIllegalPairs {α : Type*} [LinearOrder α] [Fintype α]
    (M : Matroid α) : Finset (Finset α × α) :=
  (illegalInsertionPairs (matroidIndependenceFamily M)).filter (fun p => p.2 ∈ M.E)

@[simp] theorem mem_matroidInGroundIllegalPairs {α : Type*} [LinearOrder α] [Fintype α]
    (M : Matroid α) (S : Finset α) (j : α) :
    (S,j) ∈ matroidInGroundIllegalPairs M ↔
      M.Indep (S : Set α) ∧ j∉S ∧ ¬ M.Indep (insert j S : Set α) ∧ j∈M.E := by
  simp [matroidInGroundIllegalPairs, and_assoc]

end DaisyRips
