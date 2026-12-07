/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.BasedHomotopy
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open ContinuousMap Set
open scoped RealInnerProductSpace

namespace DaisyRips

/-- Actual based self-homotopy to a map sending one specified point to the
basepoint. This is data, not an assumed arbitrary pointed rectification. -/
structure BasedPointFoldData {X : Type*} [TopologicalSpace X] (p q : X) where
  fold : C(X,X)
  homotopy : Homotopy (ContinuousMap.id X) fold
  fixed : ∀ t,homotopy (t,p)=p
  maps_point : fold q=p

/-- An orthogonal change of coordinates restricts to the actual unit sphere. -/
noncomputable def sphereLinearIsometryHomeomorph (d : ℕ)
    (e : EuclideanSpace ℝ (Fin (d+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d+1))) :
    EuclideanSphereModel d ≃ₜ EuclideanSphereModel d where
  toFun x := ⟨e x.1,by simpa only [Metric.mem_sphere,dist_zero_right,e.norm_map] using x.2⟩
  invFun x := ⟨e.symm x.1,by simpa only [Metric.mem_sphere,dist_zero_right,e.symm.norm_map] using x.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv x := Subtype.ext (e.apply_symm_apply x.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The spatial component perpendicular to the distinguished first axis. -/
noncomputable def threeSphereSpatial (q : EuclideanSphereModel 3) : EuclideanSpace ℝ (Fin 4) :=
  q.1-q.1 0 • EuclideanSpace.single (0:Fin 4) 1

noncomputable def threeSphereSpatialAxis (q : EuclideanSphereModel 3) : EuclideanSpace ℝ (Fin 4) :=
  ‖threeSphereSpatial q‖ • EuclideanSpace.single (1:Fin 4) 1

@[simp] theorem threeSphereSpatial_zero (q : EuclideanSphereModel 3) : threeSphereSpatial q 0=0 := by
  simp [threeSphereSpatial,EuclideanSpace.single]

@[simp] theorem threeSphereSpatialAxis_zero (q : EuclideanSphereModel 3) : threeSphereSpatialAxis q 0=0 := by
  simp [threeSphereSpatialAxis,EuclideanSpace.single]

theorem threeSphereSpatialAxis_norm (q : EuclideanSphereModel 3) :
    ‖threeSphereSpatialAxis q‖=‖threeSphereSpatial q‖ := by
  simp [threeSphereSpatialAxis,norm_smul,EuclideanSpace.single,PiLp.norm_single]

/-- Householder reflection sends the spatial component to the positive second
axis. The zero/spatial-axis cases are included by reflection_sub itself. -/
noncomputable def threeSpherePointReflection (q : EuclideanSphereModel 3) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ℝ ∙ (threeSphereSpatial q-threeSphereSpatialAxis q))ᗮ.reflection

theorem threeSpherePointReflection_spatial (q : EuclideanSphereModel 3) :
    threeSpherePointReflection q (threeSphereSpatial q)=threeSphereSpatialAxis q :=
  Submodule.reflection_sub (threeSphereSpatialAxis_norm q).symm

theorem threeSpherePointReflection_axis (q : EuclideanSphereModel 3) :
    threeSpherePointReflection q (EuclideanSpace.single (0:Fin 4) 1)=
      EuclideanSpace.single (0:Fin 4) 1 := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [EuclideanSpace.inner_single_left]

theorem threeSpherePointReflection_apply (q : EuclideanSphereModel 3) :
    threeSpherePointReflection q q.1 =
      threeSphereSpatialAxis q+q.1 0 • EuclideanSpace.single (0:Fin 4) 1 := by
  have he : q.1=threeSphereSpatial q+q.1 0 • EuclideanSpace.single (0:Fin 4) 1 := by
    simp only [threeSphereSpatial,sub_add_cancel]
  calc
    threeSpherePointReflection q q.1 =
      threeSpherePointReflection q (threeSphereSpatial q+q.1 0 • EuclideanSpace.single (0:Fin 4) 1) :=
        congrArg (threeSpherePointReflection q) he
    _ = _ := by rw [map_add,map_smul,threeSpherePointReflection_spatial,threeSpherePointReflection_axis]

noncomputable def threeSpherePointRotation (q : EuclideanSphereModel 3) :
    EuclideanSphereModel 3 ≃ₜ EuclideanSphereModel 3 :=
  sphereLinearIsometryHomeomorph 3 (threeSpherePointReflection q)

@[simp] theorem threeSpherePointRotation_basepoint (q : EuclideanSphereModel 3) :
    threeSpherePointRotation q (euclideanSphereBasepoint 3)=euclideanSphereBasepoint 3 := by
  apply Subtype.ext
  exact threeSpherePointReflection_axis q

theorem threeSpherePointRotation_mem_meridian (q : EuclideanSphereModel 3) :
    ThreeSphereMeridian (threeSpherePointRotation q q) := by
  have he := threeSpherePointReflection_apply q
  refine ⟨?_,?_,?_⟩
  · change (threeSpherePointReflection q q.1) 2=0
    rw [he]
    simp [threeSphereSpatialAxis,EuclideanSpace.single]
  · change (threeSpherePointReflection q q.1) 3=0
    rw [he]
    simp [threeSphereSpatialAxis,EuclideanSpace.single]
  · change 0≤(threeSpherePointReflection q q.1) 1
    rw [he]
    simp [threeSphereSpatialAxis,EuclideanSpace.single]

/-- Every actual S3 point is moved to its canonical point by a self-homotopy
which fixes that canonical point at all times. This uses the already proved
meridian fold, conjugated by an actual orthogonal sphere homeomorphism. -/
noncomputable def threeSpherePointFold (q : EuclideanSphereModel 3) :
    BasedPointFoldData (euclideanSphereBasepoint 3) q := by
  let e := threeSpherePointRotation q
  let D : C(unitInterval × EuclideanSphereModel 3,EuclideanSphereModel 3) :=
    (⟨e.symm,e.symm.continuous⟩ : C(_, _)).comp
      (meridianThreeSphereHomotopy.toContinuousMap.comp
        ⟨fun z=>(z.1,e z.2),continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩)
  let f : C(EuclideanSphereModel 3,EuclideanSphereModel 3) := D.curry 1
  have hp : e (euclideanSphereBasepoint 3)=euclideanSphereBasepoint 3 :=
    threeSpherePointRotation_basepoint q
  have hp' : e.symm (euclideanSphereBasepoint 3)=euclideanSphereBasepoint 3 :=
    (congrArg e.symm hp.symm).trans (e.symm_apply_apply _)
  refine ⟨f,?_,?_,?_⟩
  · refine ⟨D,?_,fun _=>rfl⟩
    intro x
    exact (congrArg e.symm (meridianThreeSphereHomotopy.map_zero_left (e x))).trans
      (e.symm_apply_apply x)
  · intro t
    change e.symm (meridianThreeSphereHomotopy (t,e (euclideanSphereBasepoint 3)))=_
    rw [hp,meridianThreeSphereHomotopy_point,hp']
  · change e.symm (meridianThreeSphereHomotopy (1,e q))=_
    exact (congrArg e.symm (meridianThreeSphereHomotopy.map_one_left (e q))).trans
      ((congrArg e.symm (meridianThreeSphereFold_meridian _
        (threeSpherePointRotation_mem_meridian q))).trans hp')

/-- Extend a based self-fold on the left summand, fixing the other summand. -/
noncomputable def BasedPointFoldData.wedgeLeft {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {p a : X} (q : Y)
    (P : BasedPointFoldData p a) :
    BasedPointFoldData (pointedWedgePoint p q) (pointedWedgeLeft p q a) := by
  let D := attachmentPushoutFamilyDesc (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)
    ((pointedWedgeLeft p q).comp P.homotopy.toContinuousMap)
    ((pointedWedgeRight p q).comp (⟨Prod.snd,continuous_snd⟩ : C(unitInterval × Y,Y))) (by
      intro t u
      cases u
      change pointedWedgeLeft p q (P.homotopy (t,p))=pointedWedgeRight p q q
      rw [P.fixed]
      exact pointedWedge_glue p q)
  refine ⟨D.curry 1,?_,?_,?_⟩
  · refine ⟨D,?_,fun _=>rfl⟩
    intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => exact congrArg (pointedWedgeLeft p q) (P.homotopy.map_zero_left x)
    | inr y => rfl
  · intro t
    change pointedWedgeLeft p q (P.homotopy (t,p))=pointedWedgeLeft p q p
    rw [P.fixed]
  · change pointedWedgeLeft p q (P.homotopy (1,a))=pointedWedgeLeft p q p
    exact congrArg (pointedWedgeLeft p q) ((P.homotopy.map_one_left a).trans P.maps_point)

/-- Extend a based self-fold on the right summand, fixing the left summand. -/
noncomputable def BasedPointFoldData.wedgeRight {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (p : X) {q a : Y}
    (P : BasedPointFoldData q a) :
    BasedPointFoldData (pointedWedgePoint p q) (pointedWedgeRight p q a) := by
  let D := attachmentPushoutFamilyDesc (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)
    ((pointedWedgeLeft p q).comp (⟨Prod.snd,continuous_snd⟩ : C(unitInterval × X,X)))
    ((pointedWedgeRight p q).comp P.homotopy.toContinuousMap) (by
      intro t u
      cases u
      change pointedWedgeLeft p q p=pointedWedgeRight p q (P.homotopy (t,q))
      rw [P.fixed]
      exact pointedWedge_glue p q)
  refine ⟨D.curry 1,?_,?_,?_⟩
  · refine ⟨D,?_,fun _=>rfl⟩
    intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => rfl
    | inr y => exact congrArg (pointedWedgeRight p q) (P.homotopy.map_zero_left y)
  · intro t
    rfl
  · change pointedWedgeRight p q (P.homotopy (1,a))=pointedWedgeLeft p q p
    exact (congrArg (pointedWedgeRight p q) ((P.homotopy.map_one_left a).trans P.maps_point)).trans
      (pointedWedge_glue p q).symm

/-- Every point of an actual finite three-sphere bouquet can be moved to its
canonical point by a based self-homotopy. No generic pointed-space hypothesis. -/
theorem sphereBouquetThreePointFold_nonempty :
    ∀ n (q : SphereBouquetThree n),Nonempty (BasedPointFoldData (sphereBouquetBasepoint 3 n) q) := by
  intro n
  induction n with
  | zero =>
    intro q
    refine ⟨⟨ContinuousMap.id _,Homotopy.refl _,fun _=>rfl,?_⟩⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro q
    change Nonempty (BasedPointFoldData
      (pointedWedgePoint (sphereBouquetBasepoint 3 n) (euclideanSphereBasepoint 3)) q)
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl x => exact ⟨(Classical.choice (ih x)).wedgeLeft (euclideanSphereBasepoint 3)⟩
    | inr y => exact ⟨(threeSpherePointFold y).wedgeRight (sphereBouquetBasepoint 3 n)⟩

noncomputable def sphereBouquetThreePointFold (n : ℕ) (q : SphereBouquetThree n) :
    BasedPointFoldData (sphereBouquetBasepoint 3 n) q :=
  Classical.choice (sphereBouquetThreePointFold_nonempty n q)

end DaisyRips
