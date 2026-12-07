/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.BasedHomotopy

open ContinuousMap

namespace DaisyRips

/-- An actual meridian-preserving homotopy ending in a meridian collapse
constructs the quotient inverse and both chosen-point-fixed inverse homotopies.
The concrete sphere/bouquet applications below supply this homotopy. -/
noncomputable def meridianCollapseBasedHomotopyEquiv {A : Type*} [TopologicalSpace A] (p : A)
    (F : C(ConeSuspension A,ConeSuspension A))
    (H : Homotopy (ContinuousMap.id (ConeSuspension A)) F)
    (hp : ∀ s,H (s,coneSuspensionSouth A)=coneSuspensionSouth A)
    (hmer : ∀ s t,∃ r,H (s,suspensionCylinder (t,p))=suspensionCylinder (r,p))
    (hF : ∀ t,F (suspensionCylinder (t,p))=coneSuspensionSouth A) :
    BasedHomotopyEquiv (coneSuspensionSouth A) (reducedSuspensionPoint p) := by
  let q := reducedSuspensionProjection p
  have hFp : F (coneSuspensionSouth A)=coneSuspensionSouth A :=
    (H.map_one_left _).symm.trans (hp 1)
  let r := reducedSuspensionDesc p F (fun t => (hF t).trans hFp.symm)
  let D : C(unitInterval × ReducedSuspension p,ReducedSuspension p) :=
    quotientFamilyLift (ReducedSuspensionRel p) (q.comp H.toContinuousMap) (by
      intro s x y hxy
      cases hxy with
      | meridian t =>
        obtain ⟨u,hu⟩ := hmer s t
        change q (H (s,suspensionCylinder (t,p)))=q (H (s,coneSuspensionSouth A))
        rw [hu,hp]
        exact reducedSuspensionCylinder_point p u)
  let K : Homotopy (ContinuousMap.id (ReducedSuspension p)) (q.comp r) :=
    ⟨D,by
      intro z
      refine Quot.inductionOn z ?_
      intro z
      exact congrArg q (H.map_zero_left z),by
      intro z
      refine Quot.inductionOn z ?_
      intro z
      exact congrArg q (H.map_one_left z)⟩
  have hK (s : unitInterval) : K (s,reducedSuspensionPoint p)=reducedSuspensionPoint p := by
    change q (H (s,coneSuspensionSouth A))=q (coneSuspensionSouth A)
    exact congrArg q (hp s)
  refine ⟨q,r,rfl,hFp,H.symm,K.symm,?_,?_⟩
  · intro s
    exact hp (unitInterval.symm s)
  · intro s
    exact hK (unitInterval.symm s)

/-- For the actual two-sphere this quotient equivalence uses the explicitly
constructed circle/disk/three-sphere homotopy, not an HEP or collapse axiom. -/
noncomputable def sphereMeridianCollapseBasedHomotopyEquiv :
    BasedHomotopyEquiv (coneSuspensionSouth (EuclideanSphereModel 2))
      (reducedSuspensionPoint (euclideanSphereBasepoint 2)) :=
  meridianCollapseBasedHomotopyEquiv (euclideanSphereBasepoint 2) sphereSuspensionMeridianFold
    sphereSuspensionMeridianHomotopy sphereSuspensionMeridianHomotopy_south
    (fun s t => ⟨sphereMeridianHeight (s,t),sphereSuspensionMeridianHomotopy_meridian s t⟩)
    (by
      intro t
      exact (sphereSuspensionMeridianHomotopy.map_one_left _).symm.trans
        ((sphereSuspensionMeridianHomotopy_meridian 1 t).trans (by
          rw [sphereMeridianHeight_one,suspensionCylinder_zero])))

/-- The reduced suspension of the actual pointed two-sphere has the actual
three-sphere as a based homotopy model, with explicit stationary-point
inverse homotopies. -/
noncomputable def reducedTwoSphereToThreeSphereBasedHomotopyEquiv :
    BasedHomotopyEquiv (reducedSuspensionPoint (euclideanSphereBasepoint 2))
      (euclideanSphereBasepoint 3) :=
  sphereMeridianCollapseBasedHomotopyEquiv.symm.trans
    (BasedHomotopyEquiv.ofHomeomorph
      ⟨euclideanSphereSuspensionHomeomorph 2,euclideanSphereSuspensionHomeomorph_south 2⟩)

end DaisyRips
