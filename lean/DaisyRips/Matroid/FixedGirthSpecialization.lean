/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.FixedGirthMinimum

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

/-- Express the general theorem in terms of ground size and one less
than the dual rank, as in the specialized corank statements. -/
theorem matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ
    {α : Type*} [Fintype α] [LinearOrder α] (M : Matroid α)
    (j : ℕ) (hr : M✶.eRank.toNat = j+1)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    let n := M.E.toFinset.card
    let N := (finiteUniformMatroid (g-1) (Set.univ : Set (Fin (g+j)))).sum
      (Matroid.freeOn (Set.univ : Set (Fin (n-g-j))))
    let b := explicitGlobalSphereCount (matroidIndependenceFamily M)
    let bstar := explicitGlobalSphereCount (matroidIndependenceFamily N)
    (bstar : ℚ) ≤ (b : ℚ) ∧
      ((b : ℚ) = (bstar : ℚ) ↔ Nonempty (MatroidGroundIso M N)) := by
  let P (m d : ℕ) : Prop :=
    let N := (finiteUniformMatroid (g-1) (Set.univ : Set (Fin m))).sum
      (Matroid.freeOn (Set.univ : Set (Fin d)))
    let b := explicitGlobalSphereCount (matroidIndependenceFamily M)
    let bstar := explicitGlobalSphereCount (matroidIndependenceFamily N)
    (bstar : ℚ) ≤ (b : ℚ) ∧
      ((b : ℚ) = (bstar : ℚ) ↔ Nonempty (MatroidGroundIso M N))
  change P (g+j) (M.E.toFinset.card-g-j)
  have h : P (M✶.eRank.toNat+(g-1)) (M.eRank.toNat-(g-1)) :=
    matroidSphereCount_fixedGirth_minimum M g hg hG
  have hsum := matroidRank_add_dual_rank M
  rw [show M✶.eRank.toNat+(g-1) = g+j by omega,
    show M.eRank.toNat-(g-1) = M.E.toFinset.card-g-j by omega] at h
  exact h

end
end DaisyRips
