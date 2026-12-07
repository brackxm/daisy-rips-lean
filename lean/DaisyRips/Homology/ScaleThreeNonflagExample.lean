/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.ScaleThreeCubeRank

open Finset ContinuousMap

namespace DaisyRips

private def missingFourFace : Finset (Fin 5) := {0, 1, 2, 3}

/-- This nonflag example omits one four-element face and its only strict superset. -/
def scaleThreeNonflagFamily : Set (Finset (Fin 5)) := {T | ¬ missingFourFace ⊆ T}

@[instance_reducible] private def scaleThreeNonflagFamily_decidable :
    DecidablePred (· ∈ scaleThreeNonflagFamily) :=
  fun T => inferInstanceAs (Decidable (¬ missingFourFace ⊆ T))

theorem scaleThreeNonflagFamily_downClosed : DownClosed scaleThreeNonflagFamily :=
  fun _ _ hT hST h => hT (h.trans hST)

theorem scaleThreeNonflagFamily_not_flag : ¬ MinimalNonfaceSizeBound scaleThreeNonflagFamily 2 := by
  have h : IsMinimalNonface scaleThreeNonflagFamily missingFourFace := by
    refine ⟨fun h => h Finset.Subset.rfl, fun T hT hFT => ?_⟩
    exact hT.not_ge hFT
  intro hflag
  have hcard : missingFourFace.card = 4 := by decide +kernel
  have hle := hflag missingFourFace h
  omega

theorem scaleThreeNonflagFamily_count_four :
    @scaleThreeReplacementCount (Fin 5) _ _ scaleThreeNonflagFamily scaleThreeNonflagFamily_decidable = 1 :=
  by decide +kernel

open scoped Classical in
theorem scaleThreeNonflagFamily_count_seven : (coordinateCubes scaleThreeNonflagFamily 4).card = 4 := by
  rw [coordinateCubes_card scaleThreeNonflagFamily_downClosed]
  let faces := univ.filter (fun T : Finset (Fin 5) => ¬ missingFourFace ⊆ T)
  have h : (∑ T ∈ faces, T.card.choose 4) = 4 := by decide +kernel
  refine (Finset.sum_congr ?_ fun _ _ => rfl).trans h
  ext T
  rw [Set.mem_toFinset, Finset.mem_filter]
  simp [scaleThreeNonflagFamily]

theorem scaleThreeNonflagFamily_wedge :
    Nonempty (geometricRealization (scaleThreeRipsComplex scaleThreeNonflagFamily) ≃ₕ
      ScaleThreeSphereWedge 1 4) := by
  have hne : scaleThreeNonflagFamily.Nonempty := ⟨∅, by
    change ¬ missingFourFace ⊆ ∅
    decide +kernel⟩
  have h := @scaleThreeRips_downset_wedge 5 scaleThreeNonflagFamily
    scaleThreeNonflagFamily_decidable scaleThreeNonflagFamily_downClosed hne
  rw [scaleThreeNonflagFamily_count_four, scaleThreeNonflagFamily_count_seven] at h
  exact h

end DaisyRips
