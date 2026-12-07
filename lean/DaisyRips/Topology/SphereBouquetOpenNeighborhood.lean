/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.PointedWedgeOpenCover
import DaisyRips.Homology.SphereOpenCoverHomology

open ContinuousMap Set

namespace DaisyRips

/-- The whole zero-bouquet is an actual stationary contractible neighborhood. -/
noncomputable def unitPointedOpenContraction : PointedOpenContraction () where
  carrier := univ
  isOpen := isOpen_univ
  mem_point := mem_univ ()
  contraction :=
    { toFun := fun _ => (⟨(),mem_univ ()⟩ : ↥(univ : Set Unit))
      continuous_toFun := continuous_const
      map_zero_left := fun _ => Subsingleton.elim _ _
      map_one_left := fun _ => rfl }
  stationary := fun _ => rfl

/-- Deleting the antipode is a genuine open neighborhood of the canonical
sphere point; its actual stereographic contraction fixes that point. -/
noncomputable def spherePointedOpenContraction (d : ℕ) :
    PointedOpenContraction (euclideanSphereBasepoint d) where
  carrier := sphereSouthComplement d
  isOpen := sphereSouthComplement_open d
  mem_point := euclideanSphere_poles_ne d
  contraction := puncturedSphereContraction d (euclideanSphereAntipode d)
    (euclideanSphereBasepoint d) (euclideanSphere_poles_ne d)
  stationary := puncturedSphereContraction_point d (euclideanSphereAntipode d)
    (euclideanSphereBasepoint d) (euclideanSphere_poles_ne d)

/-- Every actual finite Euclidean sphere bouquet has an explicitly constructed
open contractible based neighborhood. The recursion uses genuine stationary
contractions and the actual product-axis description of the pointed wedge. -/
noncomputable def sphereBouquetPointedOpenContraction (d : ℕ) :
    (b : ℕ) → PointedOpenContraction (sphereBouquetBasepoint d b)
  | 0 => unitPointedOpenContraction
  | b+1 => wedgePointedOpenContraction (sphereBouquetBasepoint d b)
      (euclideanSphereBasepoint d) (sphereBouquetPointedOpenContraction d b)
      (spherePointedOpenContraction d)

end DaisyRips
