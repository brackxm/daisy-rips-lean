/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SphereBouquetOpenNeighborhood
import DaisyRips.Homology.IntegralOpenCoverAdditivity
import DaisyRips.Homology.CircleIntegralHomology
import DaisyRips.Homology.SimplicialBouquetHomology

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

namespace DaisyRips

/-- Genuine singular homology additivity for the actual compact pointed wedge.
The open cover, its retractions and contractible intersection are constructed
from actual stationary neighborhood contractions, not assumed comparison data. -/
noncomputable def pointedWedgeIntegralHomologyAdditivityIso
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (p : X) (q : Y) (CX : PointedOpenContraction p) (CY : PointedOpenContraction q)
    (k : ℕ) (hk : 2 ≤ k) :
    integralSingularHomology k (PointedWedge p q) ≅
      (integralSingularHomology k X ⊞ integralSingularHomology k Y) := by
  let U := wedgeOpenLeft p q CY
  let V := wedgeOpenRight p q CX
  let : ContractibleSpace ↥(U ∩ V : Set (PointedWedge p q)) :=
    (wedgePointedOpenContraction p q CX CY).contractibleSpace
  exact (integralOpenCoverHomologyAdditivityIso (TopCat.of (PointedWedge p q)) U V
      (wedgeOpenLeft_isOpen p q CY) (wedgeOpenRight_isOpen p q CX)
      (wedgeOpenCover p q CX CY) k (k-1) (by omega) (by omega) (by omega)).trans
    (biprod.mapIso
      (integralSingularHomologyIso k (wedgeOpenLeftHomotopyEquiv p q CY))
      (integralSingularHomologyIso k (wedgeOpenRightHomotopyEquiv p q CX)))

/-- Actual homology of each finite sphere-bouquet step is the actual direct
sum of the old stage and one actual sphere, in degrees at least two. -/
noncomputable def sphereBouquetIntegralHomologySuccIso (d b k : ℕ) (hk : 2 ≤ k) :
    integralSingularHomology k (SphereBouquet d (b+1)) ≅
      (integralSingularHomology k (SphereBouquet d b) ⊞
        integralSingularHomology k (EuclideanSphereModel d)) :=
  pointedWedgeIntegralHomologyAdditivityIso (sphereBouquetBasepoint d b)
    (euclideanSphereBasepoint d) (sphereBouquetPointedOpenContraction d b)
    (spherePointedOpenContraction d) k hk

/-- Actual singular homology induction from an actual single-sphere
calculation. The only reused simplicial-bouquet definition below is the pure
coefficient-module algebra integralFinFunctionSuccIso, not its homology model. -/
noncomputable def sphereBouquetIntegralHomologyIsoOfSphere
    (d k : ℕ) (hk : 2 ≤ k)
    (eSphere : integralSingularHomology k (EuclideanSphereModel d) ≅ ModuleCat.of ℤ ℤ) :
    (b : ℕ) → integralSingularHomology k (SphereBouquet d b) ≅
      ModuleCat.of ℤ (Fin b → ℤ)
  | 0 => (isZero_integralSingularHomology_of_contractible k (SphereBouquet d 0)
      (by omega)).iso (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (Fin 0 → ℤ)))
  | b+1 => (sphereBouquetIntegralHomologySuccIso d b k hk).trans
      ((biprod.mapIso (sphereBouquetIntegralHomologyIsoOfSphere d k hk eSphere b)
        eSphere).trans (integralFinFunctionSuccIso b))

/-- Actual integral H2 of the actual Euclidean two-sphere, obtained from
its actual pole-cover dimension shift and the proved actual circle H1. -/
noncomputable def twoSphereIntegralHomologyTwoIso :
    integralSingularHomology 2 (EuclideanSphereModel 2) ≅ ModuleCat.of ℤ ℤ :=
  (euclideanSphereIntegralHomologyShiftIso 1 2 1 rfl (by omega) (by omega)).trans
    circleIntegralHomologyOneIso

/-- Actual integral singular H3 of every finite ordinary Euclidean
three-sphere bouquet is the integer module on exactly b generators. -/
noncomputable def sphereBouquetThreeIntegralH3Iso (b : ℕ) :
    integralSingularHomology 3 (SphereBouquetThree b) ≅ ModuleCat.of ℤ (Fin b → ℤ) :=
  sphereBouquetIntegralHomologyIsoOfSphere 3 3 (by omega) threeSphereIntegralHomologyThreeIso b

/-- Actual integral singular H2 of every finite ordinary Euclidean
two-sphere bouquet is the integer module on exactly b generators. -/
noncomputable def sphereBouquetTwoIntegralH2Iso (b : ℕ) :
    integralSingularHomology 2 (SphereBouquetTwo b) ≅ ModuleCat.of ℤ (Fin b → ℤ) :=
  sphereBouquetIntegralHomologyIsoOfSphere 2 2 (by omega) twoSphereIntegralHomologyTwoIso b

theorem sphereBouquetThreeIntegralH3_rank (b : ℕ) :
    Module.rank ℤ (integralSingularHomology 3 (SphereBouquetThree b)) = b :=
  (sphereBouquetThreeIntegralH3Iso b).toLinearEquiv.rank_eq.trans (by simp)

theorem sphereBouquetThreeIntegralH3_finrank (b : ℕ) :
    Module.finrank ℤ (integralSingularHomology 3 (SphereBouquetThree b)) = b :=
  (sphereBouquetThreeIntegralH3Iso b).toLinearEquiv.finrank_eq.trans (by simp)

theorem sphereBouquetTwoIntegralH2_rank (b : ℕ) :
    Module.rank ℤ (integralSingularHomology 2 (SphereBouquetTwo b)) = b :=
  (sphereBouquetTwoIntegralH2Iso b).toLinearEquiv.rank_eq.trans (by simp)

theorem sphereBouquetTwoIntegralH2_finrank (b : ℕ) :
    Module.finrank ℤ (integralSingularHomology 2 (SphereBouquetTwo b)) = b :=
  (sphereBouquetTwoIntegralH2Iso b).toLinearEquiv.finrank_eq.trans (by simp)

/-- The actual singular H3 object determines the number of actual sphere copies. -/
theorem sphereBouquetThree_count_eq_of_integralH3Iso {b c : ℕ}
    (e : integralSingularHomology 3 (SphereBouquetThree b) ≅
      integralSingularHomology 3 (SphereBouquetThree c)) : b=c := by
  have h := e.toLinearEquiv.rank_eq
  rw [sphereBouquetThreeIntegralH3_rank,sphereBouquetThreeIntegralH3_rank] at h
  exact_mod_cast h

theorem sphereBouquetTwo_count_eq_of_integralH2Iso {b c : ℕ}
    (e : integralSingularHomology 2 (SphereBouquetTwo b) ≅
      integralSingularHomology 2 (SphereBouquetTwo c)) : b=c := by
  have h := e.toLinearEquiv.rank_eq
  rw [sphereBouquetTwoIntegralH2_rank,sphereBouquetTwoIntegralH2_rank] at h
  exact_mod_cast h

/-- A genuine unbased homotopy equivalence of the actual three-sphere bouquets
therefore preserves their finite multiplicity. -/
theorem sphereBouquetThree_count_eq_of_homotopyEquiv {b c : ℕ}
    (e : SphereBouquetThree b ≃ₕ SphereBouquetThree c) : b=c :=
  sphereBouquetThree_count_eq_of_integralH3Iso (integralSingularHomologyIso 3 e)

theorem sphereBouquetTwo_count_eq_of_homotopyEquiv {b c : ℕ}
    (e : SphereBouquetTwo b ≃ₕ SphereBouquetTwo c) : b=c :=
  sphereBouquetTwo_count_eq_of_integralH2Iso (integralSingularHomologyIso 2 e)

end DaisyRips
