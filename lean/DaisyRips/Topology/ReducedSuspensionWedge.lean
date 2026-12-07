/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.ReducedSuspension

open ContinuousMap

namespace DaisyRips

/-- On a wedge, the reduced-suspension cylinder is assembled from the two
summand cylinders. Parameterized quotient descent supplies joint continuity. -/
noncomputable def reducedSuspensionWedgeCylinder {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (p : A) (q : B) :
    C(unitInterval × PointedWedge p q,
      PointedWedge (reducedSuspensionPoint p) (reducedSuspensionPoint q)) :=
  attachmentPushoutFamilyDesc (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)
    ((pointedWedgeLeft (reducedSuspensionPoint p) (reducedSuspensionPoint q)).comp
      (reducedSuspensionCylinder p))
    ((pointedWedgeRight (reducedSuspensionPoint p) (reducedSuspensionPoint q)).comp
      (reducedSuspensionCylinder q)) (by
        intro t u
        cases u
        change pointedWedgeLeft _ _ (reducedSuspensionCylinder p (t,p)) =
          pointedWedgeRight _ _ (reducedSuspensionCylinder q (t,q))
        rw [reducedSuspensionCylinder_point,reducedSuspensionCylinder_point]
        exact pointedWedge_glue _ _)

@[simp] theorem reducedSuspensionWedgeCylinder_left {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (p : A) (q : B) (t : unitInterval) (a : A) :
    reducedSuspensionWedgeCylinder p q (t,pointedWedgeLeft p q a) =
      pointedWedgeLeft (reducedSuspensionPoint p) (reducedSuspensionPoint q)
        (reducedSuspensionCylinder p (t,a)) := rfl

@[simp] theorem reducedSuspensionWedgeCylinder_right {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (p : A) (q : B) (t : unitInterval) (b : B) :
    reducedSuspensionWedgeCylinder p q (t,pointedWedgeRight p q b) =
      pointedWedgeRight (reducedSuspensionPoint p) (reducedSuspensionPoint q)
        (reducedSuspensionCylinder q (t,b)) := rfl

@[simp] theorem reducedSuspensionWedgeCylinder_zero {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (p : A) (q : B) (w : PointedWedge p q) :
    reducedSuspensionWedgeCylinder p q (0,w) =
      pointedWedgePoint (reducedSuspensionPoint p) (reducedSuspensionPoint q) := by
  refine Quot.inductionOn w ?_
  intro z
  cases z with
  | inl a =>
    change pointedWedgeLeft _ _ (reducedSuspensionCylinder p (0,a)) = _
    rw [reducedSuspensionCylinder_zero]
    rfl
  | inr b =>
    change pointedWedgeRight _ _ (reducedSuspensionCylinder q (0,b)) = _
    rw [reducedSuspensionCylinder_zero]
    exact (pointedWedge_glue _ _).symm

@[simp] theorem reducedSuspensionWedgeCylinder_one {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (p : A) (q : B) (w : PointedWedge p q) :
    reducedSuspensionWedgeCylinder p q (1,w) =
      pointedWedgePoint (reducedSuspensionPoint p) (reducedSuspensionPoint q) := by
  refine Quot.inductionOn w ?_
  intro z
  cases z with
  | inl a =>
    change pointedWedgeLeft _ _ (reducedSuspensionCylinder p (1,a)) = _
    rw [reducedSuspensionCylinder_one]
    rfl
  | inr b =>
    change pointedWedgeRight _ _ (reducedSuspensionCylinder q (1,b)) = _
    rw [reducedSuspensionCylinder_one]
    exact (pointedWedge_glue _ _).symm

@[simp] theorem reducedSuspensionWedgeCylinder_point {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (p : A) (q : B) (t : unitInterval) :
    reducedSuspensionWedgeCylinder p q (t,pointedWedgePoint p q) =
      pointedWedgePoint (reducedSuspensionPoint p) (reducedSuspensionPoint q) := by
  change pointedWedgeLeft _ _ (reducedSuspensionCylinder p (t,p)) = _
  rw [reducedSuspensionCylinder_point]
  rfl

noncomputable def reducedSuspensionWedgeForward {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (p : A) (q : B) :
    C(ReducedSuspension (pointedWedgePoint p q),
      PointedWedge (reducedSuspensionPoint p) (reducedSuspensionPoint q)) :=
  reducedSuspensionCylinderDesc (pointedWedgePoint p q) (reducedSuspensionWedgeCylinder p q)
    (pointedWedgePoint (reducedSuspensionPoint p) (reducedSuspensionPoint q))
    (reducedSuspensionWedgeCylinder_zero p q) (reducedSuspensionWedgeCylinder_one p q)
    (reducedSuspensionWedgeCylinder_point p q)

noncomputable def reducedSuspensionWedgeBackward {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (p : A) (q : B) :
    C(PointedWedge (reducedSuspensionPoint p) (reducedSuspensionPoint q),
      ReducedSuspension (pointedWedgePoint p q)) :=
  pointedWedgeDesc (reducedSuspensionPoint p) (reducedSuspensionPoint q)
    (reducedSuspensionMap (pointedWedgeLeft p q) rfl)
    (reducedSuspensionMap (pointedWedgeRight p q) (pointedWedge_glue p q).symm) rfl

/-- Reduced suspension distributes over the actual pointed wedge, by explicit
continuous inverse maps on the generating cylinders. No cofibration, HEP,
meridian-collapse equivalence, compactness or separation premise is used. -/
noncomputable def reducedSuspensionWedgeHomeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (p : A) (q : B) :
    ReducedSuspension (pointedWedgePoint p q) ≃ₜ
      PointedWedge (reducedSuspensionPoint p) (reducedSuspensionPoint q) := by
  let f := reducedSuspensionWedgeForward p q
  let g := reducedSuspensionWedgeBackward p q
  refine ⟨⟨f,g,?_,?_⟩,f.continuous,g.continuous⟩
  · intro z
    obtain ⟨⟨t,w⟩,rfl⟩ := reducedSuspensionCylinder_surjective (pointedWedgePoint p q) z
    refine Quot.inductionOn w ?_
    intro w
    cases w <;> rfl
  · intro z
    refine Quot.inductionOn z ?_
    intro w
    cases w with
    | inl a =>
      obtain ⟨⟨t,a⟩,rfl⟩ := reducedSuspensionCylinder_surjective p a
      rfl
    | inr b =>
      obtain ⟨⟨t,b⟩,rfl⟩ := reducedSuspensionCylinder_surjective q b
      rfl

@[simp] theorem reducedSuspensionWedgeHomeomorph_point {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (p : A) (q : B) :
    reducedSuspensionWedgeHomeomorph p q (reducedSuspensionPoint (pointedWedgePoint p q)) =
      pointedWedgePoint (reducedSuspensionPoint p) (reducedSuspensionPoint q) := rfl

noncomputable def reducedSuspensionWedgeBasedHomeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (p : A) (q : B) :
    BasedHomeomorph (reducedSuspensionPoint (pointedWedgePoint p q))
      (pointedWedgePoint (reducedSuspensionPoint p) (reducedSuspensionPoint q)) :=
  ⟨reducedSuspensionWedgeHomeomorph p q,reducedSuspensionWedgeHomeomorph_point p q⟩

end DaisyRips
