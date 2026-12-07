/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.ConeContractible

open ContinuousMap

namespace DaisyRips

/-- A continuous map acts on the standard interval cone by preserving height. -/
noncomputable def intervalConeMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : C(IntervalCone A, IntervalCone B) where
  toFun := Quot.lift (Sum.elim (fun z => intervalConeCylinder (z.1, f z.2))
    (fun _ => intervalConeApex B)) (by
      intro x y h
      cases h with
      | tip a => exact Quot.sound (IntervalConeRel.tip (f a)))
  continuous_toFun := continuous_quot_lift _
    ((intervalConeCylinder.continuous.comp
      (continuous_fst.prodMk (f.continuous.comp continuous_snd))).sumElim continuous_const)

@[simp] theorem intervalConeMap_cylinder {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (t : unitInterval) (a : A) :
    intervalConeMap f (intervalConeCylinder (t, a)) = intervalConeCylinder (t, f a) := rfl

@[simp] theorem intervalConeMap_apex {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : intervalConeMap f (intervalConeApex A) = intervalConeApex B := rfl

/-- Cylinder coordinates in the two-stage standard suspension quotient. -/
noncomputable def suspensionCylinder {A : Type*} [TopologicalSpace A] :
    C(unitInterval × A, ConeSuspension A) :=
  (standardMappingConeCone (ContinuousMap.const A ())).comp intervalConeCylinder

@[simp] theorem suspensionCylinder_zero {A : Type*} [TopologicalSpace A] (a : A) :
    suspensionCylinder (0, a) = coneSuspensionSouth A :=
  (Quot.sound (AttachmentGlue.glue a)).symm

@[simp] theorem suspensionCylinder_one {A : Type*} [TopologicalSpace A] (a : A) :
    suspensionCylinder (1, a) = coneSuspensionNorth A :=
  congrArg (standardMappingConeCone (ContinuousMap.const A ()))
    (Quot.sound (IntervalConeRel.tip a))

/-- Functorial map on the actual unreduced suspension, with both poles fixed. -/
noncomputable def coneSuspensionMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : C(ConeSuspension A, ConeSuspension B) :=
  attachmentPushoutMap (ContinuousMap.const A ()) intervalConeBase
    (ContinuousMap.const Unit (coneSuspensionSouth B))
    ((standardMappingConeCone (ContinuousMap.const B ())).comp (intervalConeMap f)) (by
      ext a
      exact Quot.sound (AttachmentGlue.glue (f a)))

@[simp] theorem coneSuspensionMap_south {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : coneSuspensionMap f (coneSuspensionSouth A) = coneSuspensionSouth B := rfl

@[simp] theorem coneSuspensionMap_north {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : coneSuspensionMap f (coneSuspensionNorth A) = coneSuspensionNorth B := rfl

/-- A homeomorphism of bases induces a pole-preserving homeomorphism of the
standard suspensions, including the empty-space convention. -/
noncomputable def coneSuspensionHomeomorphCongr {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) : ConeSuspension A ≃ₜ ConeSuspension B := by
  let f : C(A, B) := ⟨e, e.continuous⟩
  let g : C(B, A) := ⟨e.symm, e.symm.continuous⟩
  refine ⟨⟨coneSuspensionMap f, coneSuspensionMap g, ?_, ?_⟩,
    (coneSuspensionMap f).continuous, (coneSuspensionMap g).continuous⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl u => cases u; rfl
    | inr q =>
      refine Quot.inductionOn q ?_
      intro z
      cases z with
      | inl z =>
        change Quot.mk _ (Sum.inr (intervalConeCylinder (z.1, e.symm (e z.2)))) = _
        rw [e.symm_apply_apply]
        rfl
      | inr u => cases u; rfl
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl u => cases u; rfl
    | inr q =>
      refine Quot.inductionOn q ?_
      intro z
      cases z with
      | inl z =>
        change Quot.mk _ (Sum.inr (intervalConeCylinder (z.1, e (e.symm z.2)))) = _
        rw [e.apply_symm_apply]
        rfl
      | inr u => cases u; rfl

@[simp] theorem coneSuspensionHomeomorphCongr_south {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    coneSuspensionHomeomorphCongr e (coneSuspensionSouth A) = coneSuspensionSouth B := rfl

@[simp] theorem coneSuspensionHomeomorphCongr_north {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    coneSuspensionHomeomorphCongr e (coneSuspensionNorth A) = coneSuspensionNorth B := rfl

@[simp] theorem coneSuspensionMap_cylinder {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (t : unitInterval) (a : A) :
    coneSuspensionMap f (suspensionCylinder (t, a)) = suspensionCylinder (t, f a) := rfl

theorem coneSuspensionMap_id (A : Type*) [TopologicalSpace A] :
    coneSuspensionMap (ContinuousMap.id A) = ContinuousMap.id (ConeSuspension A) := by
  apply ContinuousMap.ext
  intro q
  refine Quot.inductionOn q ?_
  intro z
  cases z with
  | inl u => cases u; rfl
  | inr q =>
    refine Quot.inductionOn q ?_
    intro z
    cases z <;> rfl

theorem coneSuspensionMap_comp {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : C(A, B)) (g : C(B, C)) :
    coneSuspensionMap (g.comp f) = (coneSuspensionMap g).comp (coneSuspensionMap f) := by
  apply ContinuousMap.ext
  intro q
  refine Quot.inductionOn q ?_
  intro z
  cases z with
  | inl u => cases u; rfl
  | inr q =>
    refine Quot.inductionOn q ?_
    intro z
    cases z <;> rfl

/-- A homotopy on the bases suspends continuously while fixing both poles at
every time. Only the interval parameter requires local compactness, already
provided by its standard topology. -/
noncomputable def coneSuspensionMapHomotopy {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)} (H : Homotopy f g) :
    Homotopy (coneSuspensionMap f) (coneSuspensionMap g) := by
  let F : C(unitInterval × (unitInterval × A), ConeSuspension B) :=
    suspensionCylinder.comp ⟨fun z => (z.2.1, H (z.1, z.2.2)),
      (continuous_fst.comp continuous_snd).prodMk
        (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  let C := intervalConeFamilyDesc F (ContinuousMap.const _ (coneSuspensionNorth B)) (by
    intro t a
    exact suspensionCylinder_one (H (t,a)))
  let D := attachmentPushoutFamilyDesc (ContinuousMap.const A ()) intervalConeBase
    (ContinuousMap.const _ (coneSuspensionSouth B)) C (by
      intro t a
      exact (suspensionCylinder_zero (H (t,a))).symm)
  refine ⟨D, ?_, ?_⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl u => cases u; rfl
    | inr q =>
      refine Quot.inductionOn q ?_
      intro z
      cases z with
      | inl z =>
        change suspensionCylinder (z.1, H (0,z.2)) = suspensionCylinder (z.1, f z.2)
        exact congrArg (fun b => suspensionCylinder (z.1, b)) (H.map_zero_left z.2)
      | inr u => cases u; rfl
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl u => cases u; rfl
    | inr q =>
      refine Quot.inductionOn q ?_
      intro z
      cases z with
      | inl z =>
        change suspensionCylinder (z.1, H (1,z.2)) = suspensionCylinder (z.1, g z.2)
        exact congrArg (fun b => suspensionCylinder (z.1, b)) (H.map_one_left z.2)
      | inr u => cases u; rfl

@[simp] theorem coneSuspensionMapHomotopy_south {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)}
    (H : Homotopy f g) (t : unitInterval) :
    coneSuspensionMapHomotopy H (t, coneSuspensionSouth A) = coneSuspensionSouth B := rfl

@[simp] theorem coneSuspensionMapHomotopy_north {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)}
    (H : Homotopy f g) (t : unitInterval) :
    coneSuspensionMapHomotopy H (t, coneSuspensionNorth A) = coneSuspensionNorth B := rfl

/-- The actual left inverse homotopy after suspension. -/
noncomputable def coneSuspensionLeftInverseHomotopy {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) :
    Homotopy ((coneSuspensionMap e.invFun).comp (coneSuspensionMap e.toFun))
      (ContinuousMap.id (ConeSuspension A)) :=
  (coneSuspensionMapHomotopy (Classical.choice e.left_inv)).cast
    (coneSuspensionMap_comp _ _) (coneSuspensionMap_id A)

/-- The actual right inverse homotopy after suspension. -/
noncomputable def coneSuspensionRightInverseHomotopy {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) :
    Homotopy ((coneSuspensionMap e.toFun).comp (coneSuspensionMap e.invFun))
      (ContinuousMap.id (ConeSuspension B)) :=
  (coneSuspensionMapHomotopy (Classical.choice e.right_inv)).cast
    (coneSuspensionMap_comp _ _) (coneSuspensionMap_id B)

@[simp] theorem coneSuspensionLeftInverseHomotopy_south {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) (t : unitInterval) :
    coneSuspensionLeftInverseHomotopy e (t, coneSuspensionSouth A) = coneSuspensionSouth A := rfl

@[simp] theorem coneSuspensionLeftInverseHomotopy_north {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) (t : unitInterval) :
    coneSuspensionLeftInverseHomotopy e (t, coneSuspensionNorth A) = coneSuspensionNorth A := rfl

@[simp] theorem coneSuspensionRightInverseHomotopy_south {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) (t : unitInterval) :
    coneSuspensionRightInverseHomotopy e (t, coneSuspensionSouth B) = coneSuspensionSouth B := rfl

@[simp] theorem coneSuspensionRightInverseHomotopy_north {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) (t : unitInterval) :
    coneSuspensionRightInverseHomotopy e (t, coneSuspensionNorth B) = coneSuspensionNorth B := rfl

/-- Actual unbased homotopy equivalences of bases induce suspension homotopy
equivalences; the induced maps and inverse homotopies preserve both poles. -/
noncomputable def coneSuspensionHomotopyEquiv {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) : ConeSuspension A ≃ₕ ConeSuspension B where
  toFun := coneSuspensionMap e.toFun
  invFun := coneSuspensionMap e.invFun
  left_inv := ⟨coneSuspensionLeftInverseHomotopy e⟩
  right_inv := ⟨coneSuspensionRightInverseHomotopy e⟩

@[simp] theorem coneSuspensionHomotopyEquiv_south {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) :
    coneSuspensionHomotopyEquiv e (coneSuspensionSouth A) = coneSuspensionSouth B := rfl

@[simp] theorem coneSuspensionHomotopyEquiv_north {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) :
    coneSuspensionHomotopyEquiv e (coneSuspensionNorth A) = coneSuspensionNorth B := rfl

@[simp] theorem coneSuspensionHomotopyEquiv_inv_south {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) :
    (coneSuspensionHomotopyEquiv e).invFun (coneSuspensionSouth B) = coneSuspensionSouth A := rfl

@[simp] theorem coneSuspensionHomotopyEquiv_inv_north {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) :
    (coneSuspensionHomotopyEquiv e).invFun (coneSuspensionNorth B) = coneSuspensionNorth A := rfl

end DaisyRips
