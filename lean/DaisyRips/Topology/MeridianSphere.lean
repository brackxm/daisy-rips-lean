/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.ConeDisk

open ContinuousMap

namespace DaisyRips

theorem euclideanTwo_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖^2=(v 0)^2+(v 1)^2 := by
  simpa [Fin.sum_univ_succ] using EuclideanSpace.real_norm_sq_eq v

theorem euclideanThreeSphere_coords (a : EuclideanSphereModel 3) :
    (a.1 0)^2+(a.1 1)^2+(a.1 2)^2+(a.1 3)^2=1 := by
  have hn : ‖a.1‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.2
  have hs := EuclideanSpace.real_norm_sq_eq a.1
  rw [hn] at hs
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hs
  change 1^2=(a.1 0)^2+((a.1 1)^2+((a.1 2)^2+(a.1 3)^2)) at hs
  linarith

/-- The first two coordinates of the actual three-sphere lie in the closed
disk; the other two coordinates supply the remaining squared norm. -/
noncomputable def threeSphereDiskProjection : C(EuclideanSphereModel 3,EuclideanUnitDisk 1) := by
  let v (a : EuclideanSphereModel 3) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a.1 0,a.1 1]
  refine ⟨fun a => ⟨v a,?_⟩,?_⟩
  · have hs := euclideanThreeSphere_coords a
    have hv : ‖v a‖^2=(a.1 0)^2+(a.1 1)^2 := by rw [euclideanTwo_norm_sq];rfl
    change ‖v a-0‖≤1
    rw [sub_zero]
    nlinarith [norm_nonneg (v a),sq_nonneg (a.1 2),sq_nonneg (a.1 3)]
  · apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

/-- Extend the radius-preserving disk homotopy in the first coordinate plane,
leaving the last two sphere coordinates unchanged. -/
noncomputable def meridianThreeSphereHomotopyMap :
    C(unitInterval × EuclideanSphereModel 3,EuclideanSphereModel 3) := by
  let D : C(unitInterval × EuclideanSphereModel 3,EuclideanUnitDisk 1) :=
    circleDiskHomotopy.toContinuousMap.comp
      ⟨fun z => (z.1,threeSphereDiskProjection z.2),
        continuous_fst.prodMk (threeSphereDiskProjection.continuous.comp continuous_snd)⟩
  let v (z : unitInterval × EuclideanSphereModel 3) : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![(D z).1 0,(D z).1 1,z.2.1 2,z.2.1 3]
  refine ⟨fun z => ⟨v z,?_⟩,?_⟩
  · have hs := euclideanThreeSphere_coords z.2
    have hn := circleDiskHomotopy_norm z.1 (threeSphereDiskProjection z.2)
    have hsq := congrArg (fun r : ℝ => r^2) hn
    rw [euclideanTwo_norm_sq,euclideanTwo_norm_sq] at hsq
    have hv : ‖v z‖^2=1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,v]
      change (D z).1 0 ^ 2 + ((D z).1 1 ^ 2 + ((z.2.1 2)^2+(z.2.1 3)^2))=1
      change (D z).1 0 ^ 2 + (D z).1 1 ^ 2 = (z.2.1 0)^2+(z.2.1 1)^2 at hsq
      linarith
    have hvn : ‖v z‖=1 := by nlinarith [norm_nonneg (v z)]
    simpa only [Metric.mem_sphere,dist_zero_right] using hvn
  · apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

noncomputable def meridianThreeSphereFold : C(EuclideanSphereModel 3,EuclideanSphereModel 3) :=
  meridianThreeSphereHomotopyMap.comp ⟨fun a => (1,a),continuous_const.prodMk continuous_id⟩

noncomputable def meridianThreeSphereHomotopy :
    Homotopy (ContinuousMap.id (EuclideanSphereModel 3)) meridianThreeSphereFold := by
  refine ⟨meridianThreeSphereHomotopyMap,?_,?_⟩
  · intro a
    have h := circleDiskHomotopy.map_zero_left (threeSphereDiskProjection a)
    apply Subtype.ext
    ext i
    fin_cases i
    · exact congrArg (fun z : EuclideanUnitDisk 1 => z.1 0) h
    · exact congrArg (fun z : EuclideanUnitDisk 1 => z.1 1) h
    · rfl
    · rfl
  · intro a
    rfl

/-- The actual closed upper meridian arc in the first coordinate plane. -/
def ThreeSphereMeridian (a : EuclideanSphereModel 3) : Prop :=
  a.1 2=0 ∧ a.1 3=0 ∧ 0≤a.1 1

/-- A point of the meridian supplies an actual point of the upper circle. -/
noncomputable def threeSphereMeridianCircle (a : EuclideanSphereModel 3) (ha : ThreeSphereMeridian a) :
    EuclideanSphereModel 1 :=
  ⟨(threeSphereDiskProjection a).1,by
    have hs := euclideanThreeSphere_coords a
    have hv := euclideanTwo_norm_sq (threeSphereDiskProjection a).1
    have hn : ‖(threeSphereDiskProjection a).1‖=1 := by
      change ‖(threeSphereDiskProjection a).1‖^2=(a.1 0)^2+(a.1 1)^2 at hv
      rw [ha.1,ha.2.1] at hs
      nlinarith [norm_nonneg (threeSphereDiskProjection a).1]
    simpa only [Metric.mem_sphere,dist_zero_right] using hn⟩

theorem threeSphereMeridian_disk (a : EuclideanSphereModel 3) (ha : ThreeSphereMeridian a) :
    threeSphereDiskProjection a = sphereDiskBase 1 (threeSphereMeridianCircle a ha) := rfl

/-- The entire actual sphere homotopy preserves its upper meridian. -/
theorem meridianThreeSphereHomotopy_preserves (s : unitInterval) (a : EuclideanSphereModel 3)
    (ha : ThreeSphereMeridian a) : ThreeSphereMeridian (meridianThreeSphereHomotopy (s,a)) := by
  refine ⟨ha.1,ha.2.1,?_⟩
  change 0≤(circleDiskHomotopy (s,threeSphereDiskProjection a)).1 1
  rw [threeSphereMeridian_disk a ha,circleDiskHomotopy_sphere]
  exact meridianCircleHomotopy_upper s (threeSphereMeridianCircle a ha) ha.2.2

/-- Its endpoint collapses the meridian to the canonical three-sphere point. -/
theorem meridianThreeSphereFold_meridian (a : EuclideanSphereModel 3) (ha : ThreeSphereMeridian a) :
    meridianThreeSphereFold a = euclideanSphereBasepoint 3 := by
  have hd : circleDiskHomotopy (1,threeSphereDiskProjection a) =
      sphereDiskBase 1 (euclideanSphereBasepoint 1) := by
    rw [threeSphereMeridian_disk a ha,circleDiskHomotopy_sphere]
    exact (congrArg (sphereDiskBase 1) (meridianCircleHomotopy.map_one_left _)).trans
      (congrArg (sphereDiskBase 1) (meridianCircleFold_upper _ ha.2.2))
  apply Subtype.ext
  ext i
  fin_cases i
  · change (circleDiskHomotopy (1,threeSphereDiskProjection a)).1 0 = (euclideanSphereBasepoint 3).1 0
    have h := congrArg (fun z : EuclideanUnitDisk 1 => z.1 0) hd
    simpa [euclideanSphereBasepoint,EuclideanSpace.single,sphereDiskBase] using h
  · change (circleDiskHomotopy (1,threeSphereDiskProjection a)).1 1 = (euclideanSphereBasepoint 3).1 1
    have h := congrArg (fun z : EuclideanUnitDisk 1 => z.1 1) hd
    simpa [euclideanSphereBasepoint,EuclideanSpace.single,sphereDiskBase] using h
  · change a.1 2=(euclideanSphereBasepoint 3).1 2
    simpa [euclideanSphereBasepoint,EuclideanSpace.single] using ha.1
  · change a.1 3=(euclideanSphereBasepoint 3).1 3
    simpa [euclideanSphereBasepoint,EuclideanSpace.single] using ha.2.1

@[simp] theorem meridianThreeSphereHomotopy_point (s : unitInterval) :
    meridianThreeSphereHomotopy (s,euclideanSphereBasepoint 3) = euclideanSphereBasepoint 3 := by
  have hp : threeSphereDiskProjection (euclideanSphereBasepoint 3) =
      sphereDiskBase 1 (euclideanSphereBasepoint 1) := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [threeSphereDiskProjection,sphereDiskBase,euclideanSphereBasepoint,EuclideanSpace.single]
  have hd : circleDiskHomotopy (s,threeSphereDiskProjection (euclideanSphereBasepoint 3)) =
      sphereDiskBase 1 (euclideanSphereBasepoint 1) := by rw [hp,circleDiskHomotopy_point]
  apply Subtype.ext
  ext i
  fin_cases i
  · change (circleDiskHomotopy (s,threeSphereDiskProjection (euclideanSphereBasepoint 3))).1 0 =
      (euclideanSphereBasepoint 3).1 0
    simpa [euclideanSphereBasepoint,EuclideanSpace.single,sphereDiskBase] using
      congrArg (fun z : EuclideanUnitDisk 1 => z.1 0) hd
  · change (circleDiskHomotopy (s,threeSphereDiskProjection (euclideanSphereBasepoint 3))).1 1 =
      (euclideanSphereBasepoint 3).1 1
    simpa [euclideanSphereBasepoint,EuclideanSpace.single,sphereDiskBase] using
      congrArg (fun z : EuclideanUnitDisk 1 => z.1 1) hd
  · rfl
  · rfl

end DaisyRips
