/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.BouquetMeridian

open ContinuousMap

namespace DaisyRips

/-- Equatorial inclusion of the actual two-sphere in the actual three-sphere. -/
noncomputable def twoSphereEquatorialInclusion : C(EuclideanSphereModel 2,EuclideanSphereModel 3) := by
  let v (a : EuclideanSphereModel 2) : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![a.1 0,a.1 1,a.1 2,0]
  refine ⟨fun a => ⟨v a,?_⟩,?_⟩
  · have ha : ‖a.1‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.2
    have hs := EuclideanSpace.real_norm_sq_eq a.1
    rw [ha] at hs
    have hv : ‖v a‖^2=1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,v] at hs ⊢
      change 1^2=(a.1 0)^2+((a.1 1)^2+(a.1 2)^2) at hs
      change (a.1 0)^2+((a.1 1)^2+((a.1 2)^2+0^2))=1
      linarith
    have hn : ‖v a‖=1 := by nlinarith [norm_nonneg (v a)]
    simpa only [Metric.mem_sphere,dist_zero_right] using hn
  · apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

@[simp] theorem twoSphereEquatorialInclusion_zero (a : EuclideanSphereModel 2) :
    (twoSphereEquatorialInclusion a).1 0=a.1 0 := rfl
@[simp] theorem twoSphereEquatorialInclusion_one (a : EuclideanSphereModel 2) :
    (twoSphereEquatorialInclusion a).1 1=a.1 1 := rfl
@[simp] theorem twoSphereEquatorialInclusion_two (a : EuclideanSphereModel 2) :
    (twoSphereEquatorialInclusion a).1 2=a.1 2 := rfl
@[simp] theorem twoSphereEquatorialInclusion_three (a : EuclideanSphereModel 2) :
    (twoSphereEquatorialInclusion a).1 3=0 := rfl

theorem twoSphereEquatorialInclusion_injective : Function.Injective twoSphereEquatorialInclusion := by
  intro a b h
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrArg (fun z : EuclideanSphereModel 3 => z.1 0) h
  · exact congrArg (fun z : EuclideanSphereModel 3 => z.1 1) h
  · exact congrArg (fun z : EuclideanSphereModel 3 => z.1 2) h

@[simp] theorem twoSphereEquatorialInclusion_point :
    twoSphereEquatorialInclusion (euclideanSphereBasepoint 2)=euclideanSphereBasepoint 3 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [twoSphereEquatorialInclusion,euclideanSphereBasepoint,EuclideanSpace.single]

/-- The existing three-sphere homotopy fixes its fourth coordinate exactly. -/
theorem meridianThreeSphereHomotopy_equatorial (s : unitInterval) (a : EuclideanSphereModel 2) :
    (meridianThreeSphereHomotopy (s,twoSphereEquatorialInclusion a)).1 3=0 := rfl

/-- Restrict the existing actual three-sphere family to the invariant equator. -/
noncomputable def meridianTwoSphereHomotopyMap :
    C(unitInterval × EuclideanSphereModel 2,EuclideanSphereModel 2) := by
  let D : C(unitInterval × EuclideanSphereModel 2,EuclideanSphereModel 3) :=
    meridianThreeSphereHomotopy.toContinuousMap.comp
      ⟨fun z => (z.1,twoSphereEquatorialInclusion z.2),
        continuous_fst.prodMk (twoSphereEquatorialInclusion.continuous.comp continuous_snd)⟩
  let v (z : unitInterval × EuclideanSphereModel 2) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![(D z).1 0,(D z).1 1,(D z).1 2]
  refine ⟨fun z => ⟨v z,?_⟩,?_⟩
  · have hs := euclideanThreeSphere_coords (D z)
    have hz : (D z).1 3=0 := meridianThreeSphereHomotopy_equatorial z.1 z.2
    rw [hz] at hs
    have hv : ‖v z‖^2=1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,v]
      change (D z).1 0 ^ 2+((D z).1 1 ^ 2+(D z).1 2 ^ 2)=1
      linarith
    have hn : ‖v z‖=1 := by nlinarith [norm_nonneg (v z)]
    simpa only [Metric.mem_sphere,dist_zero_right] using hn
  · apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

/-- Exact intertwining with the existing higher-dimensional meridian family. -/
theorem meridianTwoSphereHomotopyMap_equatorial (s : unitInterval) (a : EuclideanSphereModel 2) :
    twoSphereEquatorialInclusion (meridianTwoSphereHomotopyMap (s,a))=
      meridianThreeSphereHomotopy (s,twoSphereEquatorialInclusion a) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact (meridianThreeSphereHomotopy_equatorial s a).symm

noncomputable def meridianTwoSphereFold : C(EuclideanSphereModel 2,EuclideanSphereModel 2) :=
  meridianTwoSphereHomotopyMap.comp ⟨fun a => (1,a),continuous_const.prodMk continuous_id⟩

noncomputable def meridianTwoSphereHomotopy :
    Homotopy (ContinuousMap.id (EuclideanSphereModel 2)) meridianTwoSphereFold := by
  refine ⟨meridianTwoSphereHomotopyMap,?_,?_⟩
  · intro a
    apply twoSphereEquatorialInclusion_injective
    exact (meridianTwoSphereHomotopyMap_equatorial 0 a).trans
      (meridianThreeSphereHomotopy.map_zero_left _)
  · intro a
    rfl

/-- The closed upper meridian in the actual two-sphere. -/
def TwoSphereMeridian (a : EuclideanSphereModel 2) : Prop :=
  a.1 2=0 ∧ 0≤a.1 1

theorem twoSphereEquatorialInclusion_meridian (a : EuclideanSphereModel 2) :
    ThreeSphereMeridian (twoSphereEquatorialInclusion a) ↔ TwoSphereMeridian a := by
  simp [ThreeSphereMeridian,TwoSphereMeridian]

theorem meridianTwoSphereHomotopy_preserves (s : unitInterval) (a : EuclideanSphereModel 2)
    (ha : TwoSphereMeridian a) : TwoSphereMeridian (meridianTwoSphereHomotopy (s,a)) := by
  apply (twoSphereEquatorialInclusion_meridian _).mp
  change ThreeSphereMeridian (twoSphereEquatorialInclusion (meridianTwoSphereHomotopyMap (s,a)))
  rw [meridianTwoSphereHomotopyMap_equatorial]
  exact meridianThreeSphereHomotopy_preserves s _ ((twoSphereEquatorialInclusion_meridian a).mpr ha)

@[simp] theorem meridianTwoSphereHomotopy_point (s : unitInterval) :
    meridianTwoSphereHomotopy (s,euclideanSphereBasepoint 2)=euclideanSphereBasepoint 2 := by
  apply twoSphereEquatorialInclusion_injective
  change twoSphereEquatorialInclusion (meridianTwoSphereHomotopyMap (s,euclideanSphereBasepoint 2))=_
  rw [meridianTwoSphereHomotopyMap_equatorial,twoSphereEquatorialInclusion_point,
    meridianThreeSphereHomotopy_point]

theorem meridianTwoSphereFold_meridian (a : EuclideanSphereModel 2) (ha : TwoSphereMeridian a) :
    meridianTwoSphereFold a=euclideanSphereBasepoint 2 := by
  apply twoSphereEquatorialInclusion_injective
  change twoSphereEquatorialInclusion (meridianTwoSphereHomotopyMap (1,a))=_
  rw [meridianTwoSphereHomotopyMap_equatorial]
  exact (meridianThreeSphereHomotopy.map_one_left _).trans
    ((meridianThreeSphereFold_meridian _ ((twoSphereEquatorialInclusion_meridian a).mpr ha)).trans
      twoSphereEquatorialInclusion_point.symm)

/-- Equatorial inclusion respects the designated latitude meridian exactly. -/
theorem twoSphereEquatorialInclusion_latitude (t : unitInterval) :
    twoSphereEquatorialInclusion (sphereLatitude 1 (t,euclideanSphereBasepoint 1))=
      sphereLatitude 2 (t,euclideanSphereBasepoint 2) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · rfl
  · change sphereLatitudeRadius t*(euclideanSphereBasepoint 1).1 0=
      sphereLatitudeRadius t*(euclideanSphereBasepoint 2).1 0
    simp [euclideanSphereBasepoint,EuclideanSpace.single]
  · change sphereLatitudeRadius t*(euclideanSphereBasepoint 1).1 1=
      sphereLatitudeRadius t*(euclideanSphereBasepoint 2).1 1
    simp [euclideanSphereBasepoint,EuclideanSpace.single]
  · change 0=sphereLatitudeRadius t*(euclideanSphereBasepoint 2).1 2
    simp [euclideanSphereBasepoint,EuclideanSpace.single]

/-- The restricted homotopy uses the same height contraction as the S3 family. -/
theorem meridianTwoSphereHomotopy_latitude (s t : unitInterval) :
    meridianTwoSphereHomotopy (s,sphereLatitude 1 (t,euclideanSphereBasepoint 1))=
      sphereLatitude 1 (sphereMeridianHeight (s,t),euclideanSphereBasepoint 1) := by
  apply twoSphereEquatorialInclusion_injective
  change twoSphereEquatorialInclusion (meridianTwoSphereHomotopyMap
    (s,sphereLatitude 1 (t,euclideanSphereBasepoint 1)))=_
  rw [meridianTwoSphereHomotopyMap_equatorial,twoSphereEquatorialInclusion_latitude,
    twoSphereEquatorialInclusion_latitude]
  exact (sphereLatitude_two_meridian_reconstruct _
    (meridianThreeSphereHomotopy_preserves s _ (sphereLatitude_two_meridian t))).symm

noncomputable def oneSphereSuspensionMeridianFold :
    C(ConeSuspension (EuclideanSphereModel 1),ConeSuspension (EuclideanSphereModel 1)) :=
  (⟨(euclideanSphereSuspensionHomeomorph 1).symm,(euclideanSphereSuspensionHomeomorph 1).symm.continuous⟩ :
    C(EuclideanSphereModel 2,ConeSuspension (EuclideanSphereModel 1))).comp
      (meridianTwoSphereFold.comp
        ⟨euclideanSphereSuspensionHomeomorph 1,(euclideanSphereSuspensionHomeomorph 1).continuous⟩)

/-- Pull the actual S2 homotopy back to the actual suspension of the circle. -/
noncomputable def oneSphereSuspensionMeridianHomotopy :
    Homotopy (ContinuousMap.id (ConeSuspension (EuclideanSphereModel 1))) oneSphereSuspensionMeridianFold := by
  let e := euclideanSphereSuspensionHomeomorph 1
  let D : C(unitInterval × ConeSuspension (EuclideanSphereModel 1),ConeSuspension (EuclideanSphereModel 1)) :=
    (⟨e.symm,e.symm.continuous⟩ : C(EuclideanSphereModel 2,ConeSuspension (EuclideanSphereModel 1))).comp
      (meridianTwoSphereHomotopy.toContinuousMap.comp
        ⟨fun z => (z.1,e z.2),continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩)
  refine ⟨D,?_,?_⟩
  · intro x
    exact (congrArg e.symm (meridianTwoSphereHomotopy.map_zero_left (e x))).trans (e.symm_apply_apply x)
  · intro x
    exact congrArg e.symm (meridianTwoSphereHomotopy.map_one_left (e x))

theorem oneSphereSuspensionMeridianHomotopy_meridian (s t : unitInterval) :
    oneSphereSuspensionMeridianHomotopy (s,suspensionCylinder (t,euclideanSphereBasepoint 1))=
      suspensionCylinder (sphereMeridianHeight (s,t),euclideanSphereBasepoint 1) := by
  apply (euclideanSphereSuspensionHomeomorph 1).injective
  change euclideanSphereSuspensionHomeomorph 1
    ((euclideanSphereSuspensionHomeomorph 1).symm
      (meridianTwoSphereHomotopy (s,sphereLatitude 1 (t,euclideanSphereBasepoint 1))))=_
  rw [Homeomorph.apply_symm_apply,euclideanSphereSuspensionHomeomorph_cylinder]
  exact meridianTwoSphereHomotopy_latitude s t

@[simp] theorem oneSphereSuspensionMeridianHomotopy_south (s : unitInterval) :
    oneSphereSuspensionMeridianHomotopy (s,coneSuspensionSouth (EuclideanSphereModel 1))=
      coneSuspensionSouth (EuclideanSphereModel 1) := by
  rw [← suspensionCylinder_zero (euclideanSphereBasepoint 1),oneSphereSuspensionMeridianHomotopy_meridian,
    sphereMeridianHeight_south,suspensionCylinder_zero]

/-- Actual common-height meridian data for the pointed circle. -/
noncomputable def oneSphereMeridianHomotopyData : MeridianHomotopyData (euclideanSphereBasepoint 1) :=
  ⟨oneSphereSuspensionMeridianHomotopy.toContinuousMap,oneSphereSuspensionMeridianHomotopy.map_zero_left,
    oneSphereSuspensionMeridianHomotopy_meridian⟩

end DaisyRips
