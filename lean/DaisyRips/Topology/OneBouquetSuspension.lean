/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.MeridianTwoSphere
import DaisyRips.Topology.BouquetSuspension

open ContinuousMap

namespace DaisyRips

/-- Actual common-height meridian data constructs a based quotient
equivalence, with both chosen-point-stationary inverse homotopies. -/
noncomputable def MeridianHomotopyData.collapseBasedHomotopyEquiv
    {A : Type*} [TopologicalSpace A] {p : A} (H : MeridianHomotopyData p) :
    BasedHomotopyEquiv (coneSuspensionSouth A) (reducedSuspensionPoint p) :=
  meridianCollapseBasedHomotopyEquiv p H.fold H.toHomotopy H.south
    (fun s t => ⟨sphereMeridianHeight (s,t),H.meridian s t⟩)
    (by
      intro t
      change H.map (1,suspensionCylinder (t,p))=_
      rw [H.meridian,sphereMeridianHeight_one,suspensionCylinder_zero])

noncomputable def oneSphereMeridianCollapseBasedHomotopyEquiv :
    BasedHomotopyEquiv (coneSuspensionSouth (EuclideanSphereModel 1))
      (reducedSuspensionPoint (euclideanSphereBasepoint 1)) :=
  oneSphereMeridianHomotopyData.collapseBasedHomotopyEquiv

/-- The reduced suspension of the actual pointed circle has the actual
two-sphere as a based model; the quotient inverse is constructed above. -/
noncomputable def reducedOneSphereToTwoSphereBasedHomotopyEquiv :
    BasedHomotopyEquiv (reducedSuspensionPoint (euclideanSphereBasepoint 1))
      (euclideanSphereBasepoint 2) :=
  oneSphereMeridianCollapseBasedHomotopyEquiv.symm.trans
    (BasedHomotopyEquiv.ofHomeomorph
      ⟨euclideanSphereSuspensionHomeomorph 1,euclideanSphereSuspensionHomeomorph_south 1⟩)

/-- Every finite actual circle bouquet has the same constructed meridian
contraction, including the zero-copy point convention. -/
noncomputable def oneBouquetMeridianHomotopyData :
    (n : ℕ) → MeridianHomotopyData (sphereBouquetBasepoint 1 n)
  | 0 => unitMeridianHomotopyData
  | n+1 => wedgeMeridianHomotopyData (oneBouquetMeridianHomotopyData n)
      oneSphereMeridianHomotopyData

noncomputable def oneBouquetMeridianCollapseBasedHomotopyEquiv (n : ℕ) :
    BasedHomotopyEquiv (coneSuspensionSouth (SphereBouquet 1 n))
      (reducedSuspensionPoint (sphereBouquetBasepoint 1 n)) :=
  (oneBouquetMeridianHomotopyData n).collapseBasedHomotopyEquiv

noncomputable def reducedOneBouquetToTwoBouquetBasedHomotopyEquiv :
    (n : ℕ) → BasedHomotopyEquiv (reducedSphereBouquetBasepoint 1 n)
      (sphereBouquetBasepoint 2 n)
  | 0 => BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl ())
  | n+1 => basedWedgeHomotopyEquiv (reducedOneBouquetToTwoBouquetBasedHomotopyEquiv n)
      reducedOneSphereToTwoSphereBasedHomotopyEquiv

/-- Actual suspension comparison for every finite circle bouquet, with
explicit forward/inverse point identities and relative inverse homotopies. -/
noncomputable def oneBouquetSuspensionBasedHomotopyEquiv (n : ℕ) :
    BasedHomotopyEquiv (coneSuspensionSouth (SphereBouquet 1 n))
      (sphereBouquetBasepoint 2 n) :=
  (oneBouquetMeridianCollapseBasedHomotopyEquiv n).trans
    ((BasedHomotopyEquiv.ofHomeomorph (reducedBouquetSuspensionBasedHomeomorph 1 n)).trans
      (reducedOneBouquetToTwoBouquetBasedHomotopyEquiv n))

noncomputable def sphereBouquetOneSuspensionToTwo (n : ℕ) :
    ConeSuspension (SphereBouquet 1 n) ≃ₕ SphereBouquetTwo n :=
  (oneBouquetSuspensionBasedHomotopyEquiv n).toHomotopyEquiv

@[simp] theorem sphereBouquetOneSuspensionToTwo_south (n : ℕ) :
    sphereBouquetOneSuspensionToTwo n (coneSuspensionSouth (SphereBouquet 1 n))=
      sphereBouquetBasepoint 2 n := (oneBouquetSuspensionBasedHomotopyEquiv n).map_point

@[simp] theorem sphereBouquetOneSuspensionToTwo_inv_point (n : ℕ) :
    (sphereBouquetOneSuspensionToTwo n).invFun (sphereBouquetBasepoint 2 n)=
      coneSuspensionSouth (SphereBouquet 1 n) := (oneBouquetSuspensionBasedHomotopyEquiv n).inv_point

theorem oneBouquetSuspension_leftHomotopy_south (n : ℕ) (t : unitInterval) :
    (oneBouquetSuspensionBasedHomotopyEquiv n).leftHomotopy
      (t,coneSuspensionSouth (SphereBouquet 1 n))=coneSuspensionSouth (SphereBouquet 1 n) :=
  (oneBouquetSuspensionBasedHomotopyEquiv n).left_point t

theorem oneBouquetSuspension_rightHomotopy_point (n : ℕ) (t : unitInterval) :
    (oneBouquetSuspensionBasedHomotopyEquiv n).rightHomotopy
      (t,sphereBouquetBasepoint 2 n)=sphereBouquetBasepoint 2 n :=
  (oneBouquetSuspensionBasedHomotopyEquiv n).right_point t

/-- Unbased graph/circle-bouquet models transport through suspension at the
canonical south point, without local compactness assumptions on the base. -/
noncomputable def oneBouquetSuspensionModelBasedHomotopyEquiv (n : ℕ)
    {A : Type*} [TopologicalSpace A] (e : A ≃ₕ SphereBouquet 1 n) :
    BasedHomotopyEquiv (coneSuspensionSouth A) (sphereBouquetBasepoint 2 n) :=
  (basedConeSuspensionHomotopyEquiv e).trans (oneBouquetSuspensionBasedHomotopyEquiv n)

noncomputable def oneBouquetSuspensionModelHomotopyEquiv (n : ℕ)
    {A : Type*} [TopologicalSpace A] (e : A ≃ₕ SphereBouquet 1 n) :
    ConeSuspension A ≃ₕ SphereBouquetTwo n :=
  (oneBouquetSuspensionModelBasedHomotopyEquiv n e).toHomotopyEquiv

@[simp] theorem oneBouquetSuspensionModelHomotopyEquiv_south (n : ℕ)
    {A : Type*} [TopologicalSpace A] (e : A ≃ₕ SphereBouquet 1 n) :
    oneBouquetSuspensionModelHomotopyEquiv n e (coneSuspensionSouth A)=
      sphereBouquetBasepoint 2 n :=
  (oneBouquetSuspensionModelBasedHomotopyEquiv n e).map_point

noncomputable section

/-- The meridian's two coordinate directions in any suspended sphere. -/
private def meridianDiskProjection (d : ℕ) :
    C(EuclideanSphereModel (d + 1), EuclideanUnitDisk 1) := by
  let v (a : EuclideanSphereModel (d + 1)) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![a.val 0, a.val 1]
  refine ⟨fun a => ⟨v a, ?_⟩, ?_⟩
  · have hn : ‖a.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using a.prop
    have hs := EuclideanSpace.real_norm_sq_eq a.val
    rw [hn, Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
    change 1 ^ 2 = (a.val 0) ^ 2 + ((a.val 1) ^ 2 + ∑ i : Fin d, (a.val i.succ.succ) ^ 2) at hs
    have ht : 0 ≤ ∑ i : Fin d, (a.val i.succ.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv : ‖v a‖ ^ 2 = (a.val 0) ^ 2 + (a.val 1) ^ 2 := euclideanTwo_norm_sq _
    change ‖v a - 0‖ ≤ 1
    rw [sub_zero]
    nlinarith [norm_nonneg (v a)]
  · apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

/-- Apply the radius-preserving homotopy in the meridian plane while fixing
every remaining coordinate. -/
private def meridianSphereMap (d : ℕ) :
    C(unitInterval × EuclideanSphereModel (d + 1), EuclideanSphereModel (d + 1)) := by
  let D : C(unitInterval × EuclideanSphereModel (d + 1), EuclideanUnitDisk 1) :=
    circleDiskHomotopy.toContinuousMap.comp
      ⟨fun z => (z.1, meridianDiskProjection d z.2),
        continuous_fst.prodMk ((meridianDiskProjection d).continuous.comp continuous_snd)⟩
  let v (z : unitInterval × EuclideanSphereModel (d + 1)) : EuclideanSpace ℝ (Fin (d + 2)) :=
    WithLp.toLp 2 (Fin.cases ((D z).val 0)
      (Fin.cases ((D z).val 1) fun i : Fin d => z.2.val i.succ.succ))
  refine ⟨fun z => ⟨v z, ?_⟩, ?_⟩
  · have hn : ‖z.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2.prop
    have hs := EuclideanSpace.real_norm_sq_eq z.2.val
    rw [hn, Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
    change 1 ^ 2 = z.2.val 0 ^ 2 + (z.2.val 1 ^ 2 + ∑ i : Fin d, z.2.val i.succ.succ ^ 2) at hs
    have hsq := congrArg (fun r : ℝ => r ^ 2) (circleDiskHomotopy_norm z.1 (meridianDiskProjection d z.2))
    rw [euclideanTwo_norm_sq, euclideanTwo_norm_sq] at hsq
    change (D z).val 0 ^ 2 + (D z).val 1 ^ 2 = z.2.val 0 ^ 2 + z.2.val 1 ^ 2 at hsq
    have hv : ‖v z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
      change (D z).val 0 ^ 2 + ((D z).val 1 ^ 2 + ∑ i : Fin d, z.2.val i.succ.succ ^ 2) = 1
      linarith
    have hvn : ‖v z‖ = 1 := by nlinarith [norm_nonneg (v z)]
    simpa only [Metric.mem_sphere, dist_zero_right] using hvn
  · apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (d + 2) => ℝ)).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
    · change Continuous (fun z => (D z).val 0)
      fun_prop
    · change Continuous (fun z => (D z).val 1)
      fun_prop
    · change Continuous (fun z : unitInterval × EuclideanSphereModel (d + 1) => z.2.val k.succ.succ)
      fun_prop

private theorem meridianSphereMap_initial (d : ℕ) (x : EuclideanSphereModel (d + 1)) :
    meridianSphereMap d (0, x) = x := by
  have h := circleDiskHomotopy.map_zero_left (meridianDiskProjection d x)
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun _ => ?_) i) i
  · exact congrArg (fun z : EuclideanUnitDisk 1 => z.val 0) h
  · exact congrArg (fun z : EuclideanUnitDisk 1 => z.val 1) h
  · rfl

private theorem meridianDiskProjection_latitude (d : ℕ) (t : unitInterval) :
    meridianDiskProjection d (sphereLatitude d (t, euclideanSphereBasepoint d)) =
      threeSphereDiskProjection (sphereLatitude 2 (t, euclideanSphereBasepoint 2)) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · rfl
  · change sphereLatitudeRadius t * (euclideanSphereBasepoint d).val 0 =
      sphereLatitudeRadius t * (euclideanSphereBasepoint 2).val 0
    simp [euclideanSphereBasepoint, EuclideanSpace.single]

private theorem meridianSphereMap_latitude (d : ℕ) (s t : unitInterval) :
    meridianSphereMap d (s, sphereLatitude d (t, euclideanSphereBasepoint d)) =
      sphereLatitude d (sphereMeridianHeight (s, t), euclideanSphereBasepoint d) := by
  let a := sphereLatitude 2 (t, euclideanSphereBasepoint 2)
  let b := meridianThreeSphereHomotopy (s, a)
  have he : b = sphereLatitude 2 (sphereMeridianHeight (s, t), euclideanSphereBasepoint 2) :=
    (sphereLatitude_two_meridian_reconstruct _
      (meridianThreeSphereHomotopy_preserves s _ (sphereLatitude_two_meridian t))).symm
  have hd := meridianDiskProjection_latitude d t
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
  · change (circleDiskHomotopy (s, meridianDiskProjection d
      (sphereLatitude d (t, euclideanSphereBasepoint d)))).val 0 = _
    rw [hd]
    exact congrArg (fun x : EuclideanSphereModel 3 => x.val 0) he
  · change (circleDiskHomotopy (s, meridianDiskProjection d
      (sphereLatitude d (t, euclideanSphereBasepoint d)))).val 1 = _
    rw [hd]
    have h1 := congrArg (fun x : EuclideanSphereModel 3 => x.val 1) he
    change (circleDiskHomotopy (s, threeSphereDiskProjection a)).val 1 =
      sphereLatitudeRadius (sphereMeridianHeight (s, t)) * (euclideanSphereBasepoint 2).val 0 at h1
    change (circleDiskHomotopy (s, threeSphereDiskProjection a)).val 1 =
      sphereLatitudeRadius (sphereMeridianHeight (s, t)) * (euclideanSphereBasepoint d).val 0
    simpa [euclideanSphereBasepoint, EuclideanSpace.single] using h1
  · change sphereLatitudeRadius t * (euclideanSphereBasepoint d).val k.succ =
        sphereLatitudeRadius (sphereMeridianHeight (s, t)) * (euclideanSphereBasepoint d).val k.succ
    simp [euclideanSphereBasepoint, EuclideanSpace.single, Fin.succ_ne_zero]

/-- Every sphere meridian has the same contraction after suspension. -/
def sphereMeridianHomotopyData (d : ℕ) : MeridianHomotopyData (euclideanSphereBasepoint d) := by
  let e := euclideanSphereSuspensionHomeomorph d
  let F : C(unitInterval × ConeSuspension (EuclideanSphereModel d), ConeSuspension (EuclideanSphereModel d)) :=
    (⟨e.symm, e.symm.continuous⟩ : C(EuclideanSphereModel (d + 1), ConeSuspension (EuclideanSphereModel d))).comp
      ((meridianSphereMap d).comp ⟨fun z => (z.1, e z.2),
        continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩)
  refine ⟨F, ?_, ?_⟩
  · intro x
    change e.symm (meridianSphereMap d (0, e x)) = x
    rw [meridianSphereMap_initial, Homeomorph.symm_apply_apply]
  · intro s t
    apply e.injective
    change e (e.symm (meridianSphereMap d (s, e (suspensionCylinder (t, euclideanSphereBasepoint d))))) =
      e (suspensionCylinder (sphereMeridianHeight (s, t), euclideanSphereBasepoint d))
    rw [Homeomorph.apply_symm_apply]
    change meridianSphereMap d (s, sphereLatitude d (t, euclideanSphereBasepoint d)) = _
    exact meridianSphereMap_latitude d s t

/-- Glue the common meridian contractions over the finite pointed bouquet. -/
def sphereBouquetMeridianHomotopyData (d : ℕ) :
    (n : ℕ) → MeridianHomotopyData (sphereBouquetBasepoint d n)
  | 0 => unitMeridianHomotopyData
  | n + 1 => wedgeMeridianHomotopyData (sphereBouquetMeridianHomotopyData d n)
      (sphereMeridianHomotopyData d)

private def reducedSphereSuspensionEquiv (d : ℕ) :
    BasedHomotopyEquiv (reducedSuspensionPoint (euclideanSphereBasepoint d))
      (euclideanSphereBasepoint (d + 1)) :=
  (sphereMeridianHomotopyData d).collapseBasedHomotopyEquiv.symm.trans
    (BasedHomotopyEquiv.ofHomeomorph
      ⟨euclideanSphereSuspensionHomeomorph d, euclideanSphereSuspensionHomeomorph_south d⟩)

private def reducedSphereBouquetSuspensionEquiv (d : ℕ) :
    (n : ℕ) → BasedHomotopyEquiv (reducedSphereBouquetBasepoint d n) (sphereBouquetBasepoint (d + 1) n)
  | 0 => BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl ())
  | n + 1 => basedWedgeHomotopyEquiv (reducedSphereBouquetSuspensionEquiv d n)
      (reducedSphereSuspensionEquiv d)

/-- The unreduced suspension of a finite sphere bouquet is based homotopy
equivalent to the corresponding bouquet one dimension higher. -/
def sphereBouquetSuspensionBasedHomotopyEquiv (d n : ℕ) :
    BasedHomotopyEquiv (coneSuspensionSouth (SphereBouquet d n)) (sphereBouquetBasepoint (d + 1) n) :=
  (sphereBouquetMeridianHomotopyData d n).collapseBasedHomotopyEquiv.trans
    ((BasedHomotopyEquiv.ofHomeomorph (reducedBouquetSuspensionBasedHomeomorph d n)).trans
      (reducedSphereBouquetSuspensionEquiv d n))

/-- The unreduced suspension of a wedge of two sphere bouquets is based
homotopy equivalent to the wedge of their suspended bouquet models. -/
def mixedSphereBouquetSuspensionBasedHomotopyEquiv (d m n q : ℕ) :
    BasedHomotopyEquiv
      (coneSuspensionSouth (PointedWedge (sphereBouquetBasepoint d n) (sphereBouquetBasepoint m q)))
      (pointedWedgePoint (sphereBouquetBasepoint (d + 1) n) (sphereBouquetBasepoint (m + 1) q)) :=
  (wedgeMeridianHomotopyData (sphereBouquetMeridianHomotopyData d n)
    (sphereBouquetMeridianHomotopyData m q)).collapseBasedHomotopyEquiv.trans
    ((BasedHomotopyEquiv.ofHomeomorph
      (reducedSuspensionWedgeBasedHomeomorph (sphereBouquetBasepoint d n)
        (sphereBouquetBasepoint m q))).trans
      (basedWedgeHomotopyEquiv
        ((BasedHomotopyEquiv.ofHomeomorph (reducedBouquetSuspensionBasedHomeomorph d n)).trans
          (reducedSphereBouquetSuspensionEquiv d n))
        ((BasedHomotopyEquiv.ofHomeomorph (reducedBouquetSuspensionBasedHomeomorph m q)).trans
          (reducedSphereBouquetSuspensionEquiv m q))))

end
end DaisyRips
