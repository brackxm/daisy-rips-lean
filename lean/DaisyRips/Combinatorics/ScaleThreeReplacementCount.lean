/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset

open Finset

namespace DaisyRips

variable {α : Type*} [LinearOrder α]

/-- The coordinates labeling allowed singleton replacements in the layer at `j`. -/
def scaleThreeReplacementSingletons (D : Set (Finset α)) [DecidablePred (· ∈ D)]
    (A : Finset α) (j : α) : Finset α :=
  A.filter (fun i => j < i ∧ insert j (A.erase i) ∈ D)

/-- The triples whose three pair labels are allowed and whose coordinates exclude all
allowed singleton labels. -/
def scaleThreeReplacementTriples (D : Set (Finset α)) [DecidablePred (· ∈ D)]
    (A : Finset α) (j : α) : Finset (Finset α) :=
  (A.powersetCard 3).filter fun B =>
    Disjoint B (scaleThreeReplacementSingletons D A j) ∧
      ∀ P ∈ B.powersetCard 2, insert j (A \ P) ∈ D

/-- The replacement-layer count is zero unless the outside layer has an allowed singleton. -/
def scaleThreeReplacementLayerCount (D : Set (Finset α)) [DecidablePred (· ∈ D)]
    (A : Finset α) (j : α) : ℕ :=
  if j ∉ A ∧ (scaleThreeReplacementSingletons D A j).Nonempty then
    (scaleThreeReplacementTriples D A j).card else 0

/-- The sum of the replacement-layer contributions at one apex. -/
def scaleThreeReplacementLinkCount [Fintype α] (D : Set (Finset α)) [DecidablePred (· ∈ D)]
    (A : Finset α) : ℕ :=
  ∑ j, scaleThreeReplacementLayerCount D A j

/-- The sum of the replacement-layer counts over all faces and outside coordinates. -/
def scaleThreeReplacementCount [Fintype α] (D : Set (Finset α)) [DecidablePred (· ∈ D)] : ℕ :=
  ∑ A ∈ (univ.filter fun A => A ∈ D), scaleThreeReplacementLinkCount D A

end DaisyRips
