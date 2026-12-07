/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SphereBouquets
import Mathlib.Analysis.Normed.Module.Connected

open ContinuousMap

namespace DaisyRips

/-- The canonical wedge point is joined to every point of either summand. -/
theorem pointedWedge_joined_from_base
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (p : X) (q : Y) (z : PointedWedge p q) :
    Joined (attachmentPushoutInl (ContinuousMap.const Unit p) (ContinuousMap.const Unit q) p) z := by
  let l := attachmentPushoutInl (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)
  let r := attachmentPushoutInr (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)
  refine Quot.inductionOn z ?_
  intro z
  cases z with
  | inl x => exact (PathConnectedSpace.joined p x).map l.continuous
  | inr y =>
    have hbase : l p = r q := Quot.sound (AttachmentGlue.glue ())
    change Joined (l p) (r y)
    rw [hbase]
    exact (PathConnectedSpace.joined q y).map r.continuous

instance pointedWedge_pathConnectedSpace
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (p : X) (q : Y) :
    PathConnectedSpace (PointedWedge p q) where
  nonempty := ⟨attachmentPushoutInl (ContinuousMap.const Unit p) (ContinuousMap.const Unit q) p⟩
  joined z w := (pointedWedge_joined_from_base p q z).symm.trans (pointedWedge_joined_from_base p q w)

/-- Actual positive-dimensional Euclidean unit spheres are path connected. -/
theorem euclideanSphereModel_pathConnectedSpace (d : ℕ) (hd : 1 ≤ d) :
    PathConnectedSpace (EuclideanSphereModel d) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere ?_ _ (by norm_num)
  rw [← Module.finrank_eq_rank', finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < d + 1 by omega)

/-- Finite bouquets of actual positive-dimensional Euclidean spheres are path connected. -/
theorem sphereBouquet_pathConnectedSpace (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    PathConnectedSpace (SphereBouquet d n) := by
  induction n with
  | zero => change PathConnectedSpace Unit; infer_instance
  | succ n ih =>
    let := ih
    let := euclideanSphereModel_pathConnectedSpace d hd
    change PathConnectedSpace (PointedWedge (sphereBouquetBasepoint d n) (euclideanSphereBasepoint d))
    infer_instance

instance sphereBouquetTwo_pathConnectedSpace (n : ℕ) : PathConnectedSpace (SphereBouquetTwo n) :=
  sphereBouquet_pathConnectedSpace 2 (by omega) n

instance sphereBouquetThree_pathConnectedSpace (n : ℕ) : PathConnectedSpace (SphereBouquetThree n) :=
  sphereBouquet_pathConnectedSpace 3 (by omega) n

/-- The unit sphere in ℝ³ is path connected. -/
theorem unit_sphere_real_fin3_pathConnectedSpace :
    PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  euclideanSphereModel_pathConnectedSpace 2 (by omega)

theorem unit_sphere_real_fin4_pathConnectedSpace :
    PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  euclideanSphereModel_pathConnectedSpace 3 (by omega)

end DaisyRips
