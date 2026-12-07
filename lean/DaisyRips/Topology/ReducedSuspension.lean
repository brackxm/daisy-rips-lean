/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SphereSuspension

open ContinuousMap

namespace DaisyRips

/-- The actual reduced suspension collapses the specified meridian in the
already constructed standard unreduced suspension. -/
inductive ReducedSuspensionRel {A : Type*} [TopologicalSpace A] (p : A) :
    ConeSuspension A → ConeSuspension A → Prop
  | meridian (t : unitInterval) :
      ReducedSuspensionRel p (suspensionCylinder (t,p)) (coneSuspensionSouth A)

abbrev ReducedSuspension {A : Type*} [TopologicalSpace A] (p : A) := Quot (ReducedSuspensionRel p)

noncomputable def reducedSuspensionProjection {A : Type*} [TopologicalSpace A] (p : A) :
    C(ConeSuspension A, ReducedSuspension p) := ⟨Quot.mk _, continuous_quot_mk⟩

noncomputable def reducedSuspensionPoint {A : Type*} [TopologicalSpace A] (p : A) :
    ReducedSuspension p := reducedSuspensionProjection p (coneSuspensionSouth A)

noncomputable def reducedSuspensionCylinder {A : Type*} [TopologicalSpace A] (p : A) :
    C(unitInterval × A, ReducedSuspension p) := (reducedSuspensionProjection p).comp suspensionCylinder

@[simp] theorem reducedSuspensionCylinder_zero {A : Type*} [TopologicalSpace A]
    (p a : A) : reducedSuspensionCylinder p (0,a) = reducedSuspensionPoint p :=
  congrArg (reducedSuspensionProjection p) (suspensionCylinder_zero a)

@[simp] theorem reducedSuspensionProjection_north {A : Type*} [TopologicalSpace A] (p : A) :
    reducedSuspensionProjection p (coneSuspensionNorth A) = reducedSuspensionPoint p :=
  (congrArg (reducedSuspensionProjection p) (suspensionCylinder_one p)).symm.trans
    (Quot.sound (ReducedSuspensionRel.meridian 1))

@[simp] theorem reducedSuspensionCylinder_one {A : Type*} [TopologicalSpace A]
    (p a : A) : reducedSuspensionCylinder p (1,a) = reducedSuspensionPoint p :=
  (congrArg (reducedSuspensionProjection p) (suspensionCylinder_one a)).trans
    (reducedSuspensionProjection_north p)

@[simp] theorem reducedSuspensionCylinder_point {A : Type*} [TopologicalSpace A]
    (p : A) (t : unitInterval) :
    reducedSuspensionCylinder p (t,p) = reducedSuspensionPoint p :=
  Quot.sound (ReducedSuspensionRel.meridian t)

/-- The continuous universal map for the meridian quotient. -/
noncomputable def reducedSuspensionDesc {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (p : A) (F : C(ConeSuspension A, Y))
    (h : ∀ t, F (suspensionCylinder (t,p)) = F (coneSuspensionSouth A)) :
    C(ReducedSuspension p, Y) where
  toFun := Quot.lift F (by intro x y hxy; cases hxy with | meridian t => exact h t)
  continuous_toFun := continuous_quot_lift _ F.continuous

/-- A continuous cylinder map constant on both ends and on the meridian
factors through the actual reduced suspension. -/
noncomputable def reducedSuspensionCylinderDesc {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] (p : A)
    (F : C(unitInterval × A, Y)) (y : Y)
    (h0 : ∀ a, F (0,a) = y) (h1 : ∀ a, F (1,a) = y) (hp : ∀ t, F (t,p) = y) :
    C(ReducedSuspension p, Y) :=
  reducedSuspensionDesc p
    (mappingConeExtension (ContinuousMap.const A ()) (ContinuousMap.const Unit y) y ⟨F,h0,h1⟩)
    hp

@[simp] theorem reducedSuspensionCylinderDesc_cylinder {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] (p : A)
    (F : C(unitInterval × A, Y)) (y : Y)
    (h0 : ∀ a, F (0,a) = y) (h1 : ∀ a, F (1,a) = y) (hp : ∀ t, F (t,p) = y)
    (t : unitInterval) (a : A) :
    reducedSuspensionCylinderDesc p F y h0 h1 hp (reducedSuspensionCylinder p (t,a)) = F (t,a) := rfl

@[simp] theorem reducedSuspensionCylinderDesc_point {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] (p : A)
    (F : C(unitInterval × A, Y)) (y : Y)
    (h0 : ∀ a, F (0,a) = y) (h1 : ∀ a, F (1,a) = y) (hp : ∀ t, F (t,p) = y) :
    reducedSuspensionCylinderDesc p F y h0 h1 hp (reducedSuspensionPoint p) = y := rfl

/-- Cylinder representatives cover the reduced suspension, including its
chosen point, because the base already supplies the point p. -/
theorem reducedSuspensionCylinder_surjective {A : Type*} [TopologicalSpace A] (p : A) :
    Function.Surjective (reducedSuspensionCylinder p) := by
  let : Nonempty A := ⟨p⟩
  intro q
  refine Quot.inductionOn q ?_
  intro z
  obtain ⟨w,rfl⟩ := suspensionCylinder_surjective z
  exact ⟨w,rfl⟩

theorem reducedSuspension_hom_ext {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (p : A) {f g : C(ReducedSuspension p,Y)}
    (h : ∀ t a, f (reducedSuspensionCylinder p (t,a)) = g (reducedSuspensionCylinder p (t,a))) :
    f = g := by
  apply ContinuousMap.ext
  intro q
  obtain ⟨⟨t,a⟩,rfl⟩ := reducedSuspensionCylinder_surjective p q
  exact h t a

/-- Pointed continuous maps induce actual continuous reduced-suspension maps. -/
noncomputable def reducedSuspensionMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {p : A} {q : B} (f : C(A,B)) (hf : f p = q) : C(ReducedSuspension p, ReducedSuspension q) :=
  reducedSuspensionCylinderDesc p
    ((reducedSuspensionCylinder q).comp
      ⟨fun z => (z.1,f z.2), continuous_fst.prodMk (f.continuous.comp continuous_snd)⟩)
    (reducedSuspensionPoint q) (fun a => reducedSuspensionCylinder_zero q (f a))
    (fun a => reducedSuspensionCylinder_one q (f a))
    (by intro t; change reducedSuspensionCylinder q (t,f p) = _; rw [hf]; exact reducedSuspensionCylinder_point q t)

@[simp] theorem reducedSuspensionMap_cylinder {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {p : A} {q : B} (f : C(A,B)) (hf : f p = q) (t : unitInterval) (a : A) :
    reducedSuspensionMap f hf (reducedSuspensionCylinder p (t,a)) =
      reducedSuspensionCylinder q (t,f a) := rfl

@[simp] theorem reducedSuspensionMap_point {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {p : A} {q : B} (f : C(A,B)) (hf : f p = q) :
    reducedSuspensionMap f hf (reducedSuspensionPoint p) = reducedSuspensionPoint q := rfl

/-- Actual pointed homeomorphisms induce chosen-point-preserving reduced
suspension homeomorphisms, without compactness or separation assumptions. -/
noncomputable def reducedSuspensionHomeomorphCongr {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {p : A} {q : B} (e : A ≃ₜ B) (hp : e p = q) :
    ReducedSuspension p ≃ₜ ReducedSuspension q := by
  let f : C(A,B) := ⟨e,e.continuous⟩
  let g : C(B,A) := ⟨e.symm,e.symm.continuous⟩
  have hq : g q = p := by change e.symm q = p; rw [← hp,e.symm_apply_apply]
  let u := reducedSuspensionMap f hp
  let v := reducedSuspensionMap g hq
  refine ⟨⟨u,v,?_,?_⟩,u.continuous,v.continuous⟩
  · intro z
    obtain ⟨⟨t,a⟩,rfl⟩ := reducedSuspensionCylinder_surjective p z
    change reducedSuspensionCylinder p (t,e.symm (e a)) = reducedSuspensionCylinder p (t,a)
    rw [e.symm_apply_apply]
  · intro z
    obtain ⟨⟨t,b⟩,rfl⟩ := reducedSuspensionCylinder_surjective q z
    change reducedSuspensionCylinder q (t,e (e.symm b)) = reducedSuspensionCylinder q (t,b)
    rw [e.apply_symm_apply]

@[simp] theorem reducedSuspensionHomeomorphCongr_point {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {p : A} {q : B} (e : A ≃ₜ B) (hp : e p = q) :
    reducedSuspensionHomeomorphCongr e hp (reducedSuspensionPoint p) = reducedSuspensionPoint q := rfl

end DaisyRips
