/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.NullMapGluing
import DaisyRips.Topology.SphereApproximation
import DaisyRips.Topology.SmoothSphereAvoidance
import DaisyRips.Topology.SpherePointFold
import DaisyRips.Topology.ChordalSkeleton
import DaisyRips.Topology.TopologyBoundary

open ContinuousMap
open scoped Manifold ContDiff ENNReal

namespace DaisyRips

/-- A map from a smaller Euclidean sphere contracts to any specified target
point while keeping its original preimage of that point stationary. -/
theorem sphere_fixedNullhomotopy_of_lt {m d : ℕ} (hmd : m < d)
    (f : C(EuclideanSphereModel m, EuclideanSphereModel d)) (p : EuclideanSphereModel d) :
    Nonempty (FixedPointNullhomotopy f p) := by
  obtain ⟨g, H, hH⟩ := sphere_exists_smoothApproximation_fromSphere d f p
  let g' : C(EuclideanSphereModel m, EuclideanSphereModel d) := ⟨g, g.2.continuous⟩
  let v : EuclideanSphereModel m → EuclideanSpace ℝ (Fin d) := sphereTail ∘ g'
  have hv : ContMDiff (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1 v :=
    (sphereTail_contMDiff d).comp (g.2.of_le (by simp))
  have hdim : dimH (Set.range v) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) := by
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d by simp]
    exact (smoothSphere_range_dimH_le v hv).trans_lt (by exact_mod_cast hmd)
  obtain ⟨a, ha, htail⟩ := sphere_exists_avoided_tail (Nat.zero_lt_of_lt hmd)
    (dense_compl_of_dimH_lt_finrank hdim) p
  have hAvoid (x : EuclideanSphereModel m) : g' x ≠ a := fun h =>
    htail ⟨x, congrArg sphereTail h⟩
  exact ⟨fixedPointNullhomotopy_prepend p H hH
    (sphereMap_fixedNullhomotopy_of_omitted d g' a p ha.symm hAvoid)⟩

/-- Every map from a bouquet of smaller spheres to a finite wedge of two
sphere bouquets in higher dimensions is nullhomotopic. -/
theorem sphereBouquet_to_mixedWedge_nullhomotopic {m d e : ℕ} (hd : m < d) (he : m < e)
    (n b c : ℕ)
    (f : C(SphereBouquet m n, PointedWedge (sphereBouquetBasepoint d b) (sphereBouquetBasepoint e c))) :
    f.Nullhomotopic := by
  let p := f (sphereBouquetBasepoint m n)
  obtain ⟨H⟩ := sphereBouquet_source_fixedNullhomotopy p
    (fun g => pointedWedge_fixedNullhomotopy_at (sphereBouquetBasepoint d b)
      (sphereBouquetBasepoint e c)
      (sphereBouquet_target_fixedNullhomotopy_at d (sphere_fixedNullhomotopy_of_lt hd) b)
      (sphereBouquet_target_fixedNullhomotopy_at e (sphere_fixedNullhomotopy_of_lt he) c) g p)
    n f rfl
  exact H.toNullhomotopic

/-- Every actual two-sphere to three-sphere map has a nullhomotopy which fixes
its entire original canonical-point inverse image. Smooth approximation is
support preserving; the actual smooth image omits a noncanonical point. -/
theorem twoSphere_threeSphere_fixedNullhomotopy
    (f : C(EuclideanSphereModel 2,EuclideanSphereModel 3)) :
    Nonempty (FixedPointNullhomotopy f (euclideanSphereBasepoint 3)) := by
  let p := euclideanSphereBasepoint 3
  obtain ⟨g,H,hH⟩ := sphere_exists_smoothApproximation 3 f p
  obtain ⟨a,ha,hg⟩ := smoothThreeSphere_family_exists_avoided_point
    (fun _ : Unit => (g : EuclideanSphereModel 2 → EuclideanSphereModel 3))
    (fun _ => g.2.of_le (by simp))
  let g' : C(EuclideanSphereModel 2,EuclideanSphereModel 3) := ⟨g,g.2.continuous⟩
  let K := sphereMap_fixedNullhomotopy_of_omitted 3 g' a p (Ne.symm ha) (hg ())
  exact ⟨fixedPointNullhomotopy_prepend p H hH K⟩

/-- Strong nullhomotopies extend to every finite target three-sphere bouquet. -/
theorem twoSphere_threeBouquet_fixedNullhomotopy (n : ℕ)
    (f : C(EuclideanSphereModel 2,SphereBouquetThree n)) :
    Nonempty (FixedPointNullhomotopy f (sphereBouquetBasepoint 3 n)) :=
  sphereBouquet_target_fixedNullhomotopy 3 twoSphere_threeSphere_fixedNullhomotopy n f

/-- Actual based source-bouquet maps contract through the original basepoint
preimage; both zero-copy conventions are included. -/
theorem twoBouquet_threeBouquet_based_fixedNullhomotopy (m n : ℕ)
    (f : C(SphereBouquetTwo m,SphereBouquetThree n))
    (hf : f (sphereBouquetBasepoint 2 m)=sphereBouquetBasepoint 3 n) :
    Nonempty (FixedPointNullhomotopy f (sphereBouquetBasepoint 3 n)) :=
  sphereBouquet_source_fixedNullhomotopy (sphereBouquetBasepoint 3 n)
    (twoSphere_threeBouquet_fixedNullhomotopy n) m f hf

/-- Every unbased map between the actual finite two- and three-sphere bouquets is
nullhomotopic. The initial target self-fold aligns the shared source point;
it is an actual homotopy, not a pointed-rectification assumption. -/
theorem twoBouquet_threeBouquet_nullhomotopic (m n : ℕ)
    (f : C(SphereBouquetTwo m,SphereBouquetThree n)) : f.Nullhomotopic := by
  let P := sphereBouquetThreePointFold n (f (sphereBouquetBasepoint 2 m))
  let g := P.fold.comp f
  have hg : g (sphereBouquetBasepoint 2 m)=sphereBouquetBasepoint 3 n := P.maps_point
  obtain ⟨K⟩ := twoBouquet_threeBouquet_based_fixedNullhomotopy m n g hg
  have H : f.Homotopic g := ⟨P.homotopy.compContinuousMap f⟩
  exact ContinuousMap.Nullhomotopic.of_homotopic H K.toNullhomotopic

/-- The formerly external model-map premise is proved for the actual
Euclidean sphere-bouquet families, for all copy counts. -/
theorem concreteSphereBouquet_modelMapsNull :
    ModelMapsNull SphereBouquetTwo SphereBouquetThree :=
  twoBouquet_threeBouquet_nullhomotopic

/-- Both local topology ingredients are now actual theorems for the concrete
families. This package makes no global-filtration claim by itself. -/
theorem concreteSphereBouquet_localTopologyPackage :
    LocalTopologyPackage SphereBouquetTwo SphereBouquetThree :=
  ⟨chordalLineGraphSphereBouquetTwo,concreteSphereBouquet_modelMapsNull⟩

end DaisyRips
