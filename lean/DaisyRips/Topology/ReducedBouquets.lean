/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.ReducedSuspensionWedge

open ContinuousMap

namespace DaisyRips

/-- Reduced suspension of the one-point space really is a point, in contrast
to the unreduced suspension of an empty space. -/
noncomputable def reducedSuspensionUnitHomeomorph : ReducedSuspension () ≃ₜ Unit := by
  refine ⟨⟨fun _ => (),fun _ => reducedSuspensionPoint (),?_,?_⟩,
    continuous_const,continuous_const⟩
  · intro z
    obtain ⟨⟨t,a⟩,rfl⟩ := reducedSuspensionCylinder_surjective () z
    cases a
    exact (reducedSuspensionCylinder_point () t).symm
  · intro u
    cases u
    rfl

/-- The actual reduced suspension of a Euclidean sphere, with its quotient
basepoint. This definition makes no claim of equivalence to the next sphere. -/
noncomputable def reducedSphereSuspensionModel (d : ℕ) : PointedSpaceModel :=
  ⟨TopCat.of (ReducedSuspension (euclideanSphereBasepoint d)),
    reducedSuspensionPoint (euclideanSphereBasepoint d)⟩

/-- A genuine finite wedge of reduced suspensions of the actual spheres. -/
noncomputable def reducedSphereBouquetModel (d : ℕ) : ℕ → PointedSpaceModel
  | 0 => pointedUnitModel
  | n+1 => pointedWedgeModel (reducedSphereBouquetModel d n) (reducedSphereSuspensionModel d)

abbrev ReducedSphereBouquet (d n : ℕ) : Type := (reducedSphereBouquetModel d n).space

noncomputable def reducedSphereBouquetBasepoint (d n : ℕ) : ReducedSphereBouquet d n :=
  (reducedSphereBouquetModel d n).basepoint

/-- Finite distribution over the actual bouquet recursion. Its target is
explicitly the wedge of reduced sphere suspensions, not an assumed B_(d+1). -/
noncomputable def reducedBouquetSuspensionBasedHomeomorph (d : ℕ) :
    (n : ℕ) → BasedHomeomorph (reducedSuspensionPoint (sphereBouquetBasepoint d n))
      (reducedSphereBouquetBasepoint d n)
  | 0 => ⟨reducedSuspensionUnitHomeomorph,rfl⟩
  | n+1 =>
    (reducedSuspensionWedgeBasedHomeomorph (sphereBouquetBasepoint d n)
      (euclideanSphereBasepoint d)).trans
      (basedWedgeCongr (reducedBouquetSuspensionBasedHomeomorph d n)
        (BasedHomeomorph.refl (reducedSuspensionPoint (euclideanSphereBasepoint d))))

/-- Reduced suspension distributes over all finite actual sphere bouquets,
with the canonical chosen point preserved, including zero and positive counts. -/
noncomputable def reducedBouquetSuspensionHomeomorph (d n : ℕ) :
    ReducedSuspension (sphereBouquetBasepoint d n) ≃ₜ ReducedSphereBouquet d n :=
  (reducedBouquetSuspensionBasedHomeomorph d n).toHomeomorph

@[simp] theorem reducedBouquetSuspensionHomeomorph_point (d n : ℕ) :
    reducedBouquetSuspensionHomeomorph d n (reducedSuspensionPoint (sphereBouquetBasepoint d n)) =
      reducedSphereBouquetBasepoint d n := (reducedBouquetSuspensionBasedHomeomorph d n).map_point

/-- This is the actual quotient comparison toward the finite reduced-summand
model. No homotopy-equivalence claim about meridian collapse is inserted. -/
noncomputable def bouquetSuspensionToReducedBouquet (d n : ℕ) :
    C(ConeSuspension (SphereBouquet d n), ReducedSphereBouquet d n) :=
  (⟨reducedBouquetSuspensionHomeomorph d n,(reducedBouquetSuspensionHomeomorph d n).continuous⟩ :
    C(ReducedSuspension (sphereBouquetBasepoint d n),ReducedSphereBouquet d n)).comp
      (reducedSuspensionProjection (sphereBouquetBasepoint d n))

@[simp] theorem bouquetSuspensionToReducedBouquet_south (d n : ℕ) :
    bouquetSuspensionToReducedBouquet d n (coneSuspensionSouth (SphereBouquet d n)) =
      reducedSphereBouquetBasepoint d n := reducedBouquetSuspensionHomeomorph_point d n

@[simp] theorem bouquetSuspensionToReducedBouquet_north (d n : ℕ) :
    bouquetSuspensionToReducedBouquet d n (coneSuspensionNorth (SphereBouquet d n)) =
      reducedSphereBouquetBasepoint d n := by
  change reducedBouquetSuspensionHomeomorph d n
    (reducedSuspensionProjection (sphereBouquetBasepoint d n) (coneSuspensionNorth _)) = _
  rw [reducedSuspensionProjection_north,reducedBouquetSuspensionHomeomorph_point]

end DaisyRips
