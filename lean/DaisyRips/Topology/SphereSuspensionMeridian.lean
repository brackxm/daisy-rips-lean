/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.MeridianSphere

open ContinuousMap

namespace DaisyRips

theorem continuous_spherePointHeight (d : ℕ) : Continuous (spherePointHeight d) := by
  apply Continuous.subtype_mk
  fun_prop

@[simp] theorem euclideanSphereSuspensionHomeomorph_cylinder (d : ℕ)
    (t : unitInterval) (a : EuclideanSphereModel d) :
    euclideanSphereSuspensionHomeomorph d (suspensionCylinder (t,a)) = sphereLatitude d (t,a) := rfl

@[simp] theorem spherePointHeight_sphereLatitude (d : ℕ) (t : unitInterval) (a : EuclideanSphereModel d) :
    spherePointHeight d (sphereLatitude d (t,a)) = t := by
  apply Subtype.ext
  change (1-(1-2*(t:ℝ)))/2=(t:ℝ)
  ring

@[simp] theorem spherePointHeight_basepoint : spherePointHeight 2 (euclideanSphereBasepoint 3)=0 := by
  apply Subtype.ext
  simp [spherePointHeight,euclideanSphereBasepoint,EuclideanSpace.single]

/-- The designated suspension meridian is exactly the upper circle in the
first coordinate plane of the actual three-sphere. -/
theorem sphereLatitude_two_meridian (t : unitInterval) :
    ThreeSphereMeridian (sphereLatitude 2 (t,euclideanSphereBasepoint 2)) := by
  constructor
  · change sphereLatitudeRadius t * (euclideanSphereBasepoint 2).1 1=0
    simp [euclideanSphereBasepoint,EuclideanSpace.single]
  constructor
  · change sphereLatitudeRadius t * (euclideanSphereBasepoint 2).1 2=0
    simp [euclideanSphereBasepoint,EuclideanSpace.single]
  · change 0≤sphereLatitudeRadius t * (euclideanSphereBasepoint 2).1 0
    simpa [euclideanSphereBasepoint,EuclideanSpace.single] using
      (show 0≤sphereLatitudeRadius t from Real.sqrt_nonneg _)

/-- Every upper-meridian point is reconstructed from its first coordinate,
including the two poles; no positive-radius premise is required. -/
theorem sphereLatitude_two_meridian_reconstruct (y : EuclideanSphereModel 3)
    (hy : ThreeSphereMeridian y) :
    sphereLatitude 2 (spherePointHeight 2 y,euclideanSphereBasepoint 2)=y := by
  have hs := euclideanThreeSphere_coords y
  rw [hy.1,hy.2.1] at hs
  have hr := sphereLatitudeRadius_sq (spherePointHeight 2 y)
  rw [spherePointHeight_latitude] at hr
  have hn : 0≤sphereLatitudeRadius (spherePointHeight 2 y) := Real.sqrt_nonneg _
  have he : sphereLatitudeRadius (spherePointHeight 2 y)=y.1 1 := by nlinarith [hy.2.2]
  apply Subtype.ext
  ext i
  fin_cases i
  · exact spherePointHeight_latitude 2 y
  · change sphereLatitudeRadius (spherePointHeight 2 y) * (euclideanSphereBasepoint 2).1 0 = y.1 1
    simpa [euclideanSphereBasepoint,EuclideanSpace.single] using he
  · change sphereLatitudeRadius (spherePointHeight 2 y) * (euclideanSphereBasepoint 2).1 1 = y.1 2
    simpa [euclideanSphereBasepoint,EuclideanSpace.single] using hy.1.symm
  · change sphereLatitudeRadius (spherePointHeight 2 y) * (euclideanSphereBasepoint 2).1 2 = y.1 3
    simpa [euclideanSphereBasepoint,EuclideanSpace.single] using hy.2.1.symm

/-- The shared actual meridian-height contraction extracted from the
three-sphere homotopy. -/
noncomputable def sphereMeridianHeight : C(unitInterval × unitInterval,unitInterval) :=
  ⟨fun z => spherePointHeight 2
    (meridianThreeSphereHomotopy (z.1,sphereLatitude 2 (z.2,euclideanSphereBasepoint 2))),
    (continuous_spherePointHeight 2).comp
      (meridianThreeSphereHomotopy.continuous.comp
        (continuous_fst.prodMk ((sphereLatitude 2).continuous.comp
          (continuous_snd.prodMk continuous_const))))⟩

@[simp] theorem sphereMeridianHeight_zero (t : unitInterval) : sphereMeridianHeight (0,t)=t := by
  change spherePointHeight 2 (meridianThreeSphereHomotopy (0,sphereLatitude 2 (t,euclideanSphereBasepoint 2)))=t
  exact (congrArg (spherePointHeight 2) (meridianThreeSphereHomotopy.map_zero_left _)).trans
    (spherePointHeight_sphereLatitude 2 t _)

@[simp] theorem sphereMeridianHeight_one (t : unitInterval) : sphereMeridianHeight (1,t)=0 := by
  change spherePointHeight 2 (meridianThreeSphereHomotopy (1,sphereLatitude 2 (t,euclideanSphereBasepoint 2)))=0
  exact (congrArg (spherePointHeight 2) (meridianThreeSphereHomotopy.map_one_left _)).trans
    ((congrArg (spherePointHeight 2) (meridianThreeSphereFold_meridian _ (sphereLatitude_two_meridian t))).trans
      spherePointHeight_basepoint)

@[simp] theorem sphereMeridianHeight_south (s : unitInterval) : sphereMeridianHeight (s,0)=0 := by
  change spherePointHeight 2 (meridianThreeSphereHomotopy (s,sphereLatitude 2 (0,euclideanSphereBasepoint 2)))=0
  rw [sphereLatitude_zero,meridianThreeSphereHomotopy_point,spherePointHeight_basepoint]

noncomputable def sphereSuspensionMeridianFold :
    C(ConeSuspension (EuclideanSphereModel 2),ConeSuspension (EuclideanSphereModel 2)) :=
  (⟨(euclideanSphereSuspensionHomeomorph 2).symm,(euclideanSphereSuspensionHomeomorph 2).symm.continuous⟩ :
    C(EuclideanSphereModel 3,ConeSuspension (EuclideanSphereModel 2))).comp
      (meridianThreeSphereFold.comp
        ⟨euclideanSphereSuspensionHomeomorph 2,(euclideanSphereSuspensionHomeomorph 2).continuous⟩)

/-- Pulling back the explicit actual three-sphere homotopy yields a homotopy
on the standard suspension itself. -/
noncomputable def sphereSuspensionMeridianHomotopy :
    Homotopy (ContinuousMap.id (ConeSuspension (EuclideanSphereModel 2))) sphereSuspensionMeridianFold := by
  let e := euclideanSphereSuspensionHomeomorph 2
  let D : C(unitInterval × ConeSuspension (EuclideanSphereModel 2),ConeSuspension (EuclideanSphereModel 2)) :=
    (⟨e.symm,e.symm.continuous⟩ : C(EuclideanSphereModel 3,ConeSuspension (EuclideanSphereModel 2))).comp
      (meridianThreeSphereHomotopy.toContinuousMap.comp
        ⟨fun z => (z.1,e z.2),continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩)
  refine ⟨D,?_,?_⟩
  · intro x
    exact (congrArg e.symm (meridianThreeSphereHomotopy.map_zero_left (e x))).trans
      (e.symm_apply_apply x)
  · intro x
    exact congrArg e.symm (meridianThreeSphereHomotopy.map_one_left (e x))

/-- The entire meridian evolves by one common continuous height function.
This identity is the gluing datum needed for every bouquet summand. -/
theorem sphereSuspensionMeridianHomotopy_meridian (s t : unitInterval) :
    sphereSuspensionMeridianHomotopy (s,suspensionCylinder (t,euclideanSphereBasepoint 2)) =
      suspensionCylinder (sphereMeridianHeight (s,t),euclideanSphereBasepoint 2) := by
  apply (euclideanSphereSuspensionHomeomorph 2).injective
  change euclideanSphereSuspensionHomeomorph 2
    ((euclideanSphereSuspensionHomeomorph 2).symm
      (meridianThreeSphereHomotopy (s,sphereLatitude 2 (t,euclideanSphereBasepoint 2)))) =
    euclideanSphereSuspensionHomeomorph 2 (suspensionCylinder (sphereMeridianHeight (s,t),euclideanSphereBasepoint 2))
  rw [Homeomorph.apply_symm_apply,euclideanSphereSuspensionHomeomorph_cylinder]
  exact (sphereLatitude_two_meridian_reconstruct _
    (meridianThreeSphereHomotopy_preserves s _ (sphereLatitude_two_meridian t))).symm

@[simp] theorem sphereSuspensionMeridianHomotopy_south (s : unitInterval) :
    sphereSuspensionMeridianHomotopy (s,coneSuspensionSouth (EuclideanSphereModel 2)) =
      coneSuspensionSouth (EuclideanSphereModel 2) := by
  rw [← suspensionCylinder_zero (euclideanSphereBasepoint 2),sphereSuspensionMeridianHomotopy_meridian,
    sphereMeridianHeight_south,suspensionCylinder_zero]

end DaisyRips
