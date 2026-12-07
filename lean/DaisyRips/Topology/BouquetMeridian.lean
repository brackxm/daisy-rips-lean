/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.MeridianQuotient

open ContinuousMap

namespace DaisyRips

/-- An actual joint family on a suspension, initially identity and with the
same explicit meridian evolution used for all bouquet summands. -/
structure MeridianHomotopyData {A : Type*} [TopologicalSpace A] (p : A) where
  map : C(unitInterval × ConeSuspension A,ConeSuspension A)
  initial : ∀ x,map (0,x)=x
  meridian : ∀ s t,map (s,suspensionCylinder (t,p))=
    suspensionCylinder (sphereMeridianHeight (s,t),p)

@[simp] theorem MeridianHomotopyData.south {A : Type*} [TopologicalSpace A] {p : A}
    (H : MeridianHomotopyData p) (s : unitInterval) :
    H.map (s,coneSuspensionSouth A)=coneSuspensionSouth A := by
  rw [← suspensionCylinder_zero p,H.meridian,sphereMeridianHeight_south,suspensionCylinder_zero]

@[simp] theorem MeridianHomotopyData.north {A : Type*} [TopologicalSpace A] {p : A}
    (H : MeridianHomotopyData p) (s : unitInterval) :
    H.map (s,coneSuspensionNorth A)=suspensionCylinder (sphereMeridianHeight (s,1),p) := by
  rw [← suspensionCylinder_one p,H.meridian]

/-- Descent for a suspension family whose north pole is allowed to move along
the explicitly specified meridian; the south pole stays fixed. -/
noncomputable def suspensionMeridianFamilyDesc {A : Type*} [TopologicalSpace A] (p : A)
    (F : C(unitInterval × (unitInterval × A),ConeSuspension A))
    (h0 : ∀ s a,F (s,(0,a))=coneSuspensionSouth A)
    (h1 : ∀ s a,F (s,(1,a))=suspensionCylinder (sphereMeridianHeight (s,1),p)) :
    C(unitInterval × ConeSuspension A,ConeSuspension A) := by
  let P : C(unitInterval,ConeSuspension A) := suspensionCylinder.comp
    ⟨fun s => (sphereMeridianHeight (s,1),p),
      ((sphereMeridianHeight.continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)⟩
  let C := intervalConeFamilyDesc F P h1
  exact attachmentPushoutFamilyDesc (ContinuousMap.const A ()) intervalConeBase
    (ContinuousMap.const _ (coneSuspensionSouth A)) C (fun s a => (h0 s a).symm)

@[simp] theorem suspensionMeridianFamilyDesc_cylinder {A : Type*} [TopologicalSpace A] (p : A)
    (F : C(unitInterval × (unitInterval × A),ConeSuspension A))
    (h0 : ∀ s a,F (s,(0,a))=coneSuspensionSouth A)
    (h1 : ∀ s a,F (s,(1,a))=suspensionCylinder (sphereMeridianHeight (s,1),p))
    (s t : unitInterval) (a : A) :
    suspensionMeridianFamilyDesc p F h0 h1 (s,suspensionCylinder (t,a))=F (s,(t,a)) := rfl

noncomputable def meridianHomotopyDataOfCylinder {A : Type*} [TopologicalSpace A] (p : A)
    (F : C(unitInterval × (unitInterval × A),ConeSuspension A))
    (h0 : ∀ s a,F (s,(0,a))=coneSuspensionSouth A)
    (h1 : ∀ s a,F (s,(1,a))=suspensionCylinder (sphereMeridianHeight (s,1),p))
    (hi : ∀ t a,F (0,(t,a))=suspensionCylinder (t,a))
    (hm : ∀ s t,F (s,(t,p))=suspensionCylinder (sphereMeridianHeight (s,t),p)) :
    MeridianHomotopyData p := by
  let D := suspensionMeridianFamilyDesc p F h0 h1
  refine ⟨D,?_,hm⟩
  intro x
  let : Nonempty A := ⟨p⟩
  obtain ⟨⟨t,a⟩,rfl⟩ := suspensionCylinder_surjective x
  exact hi t a

noncomputable def unitMeridianHomotopyData : MeridianHomotopyData () := by
  let F : C(unitInterval × (unitInterval × Unit),ConeSuspension Unit) :=
    suspensionCylinder.comp ⟨fun z => (sphereMeridianHeight (z.1,z.2.1),()),
      (sphereMeridianHeight.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk continuous_const⟩
  apply meridianHomotopyDataOfCylinder () F
  · intro s a
    change suspensionCylinder (sphereMeridianHeight (s,0),())=_
    rw [sphereMeridianHeight_south,suspensionCylinder_zero]
  · intro s a;rfl
  · intro t a
    cases a
    change suspensionCylinder (sphereMeridianHeight (0,t),())=_
    rw [sphereMeridianHeight_zero]
  · intro s t;rfl

noncomputable def twoSphereMeridianHomotopyData : MeridianHomotopyData (euclideanSphereBasepoint 2) :=
  ⟨sphereSuspensionMeridianHomotopy.toContinuousMap,sphereSuspensionMeridianHomotopy.map_zero_left,
    sphereSuspensionMeridianHomotopy_meridian⟩

/-- Summand suspension families glue over a pointed wedge because their full
meridian evolution agrees, including the moving north pole. -/
noncomputable def wedgeMeridianHomotopyCylinder {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {p : A} {q : B}
    (H : MeridianHomotopyData p) (K : MeridianHomotopyData q) :
    C(unitInterval × (unitInterval × PointedWedge p q),ConeSuspension (PointedWedge p q)) := by
  let U : C((unitInterval × unitInterval) × A,ConeSuspension (PointedWedge p q)) :=
    (coneSuspensionMap (pointedWedgeLeft p q)).comp (H.map.comp
      ⟨fun z => (z.1.1,suspensionCylinder (z.1.2,z.2)),
        (continuous_fst.comp continuous_fst).prodMk
          (suspensionCylinder.continuous.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩)
  let V : C((unitInterval × unitInterval) × B,ConeSuspension (PointedWedge p q)) :=
    (coneSuspensionMap (pointedWedgeRight p q)).comp (K.map.comp
      ⟨fun z => (z.1.1,suspensionCylinder (z.1.2,z.2)),
        (continuous_fst.comp continuous_fst).prodMk
          (suspensionCylinder.continuous.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩)
  let D := attachmentPushoutFamilyDesc (ContinuousMap.const Unit p) (ContinuousMap.const Unit q) U V (by
    intro z u
    cases u
    change coneSuspensionMap (pointedWedgeLeft p q) (H.map (z.1,suspensionCylinder (z.2,p)))=
      coneSuspensionMap (pointedWedgeRight p q) (K.map (z.1,suspensionCylinder (z.2,q)))
    rw [H.meridian,K.meridian,coneSuspensionMap_cylinder,coneSuspensionMap_cylinder]
    exact congrArg (fun w => suspensionCylinder (sphereMeridianHeight z,w)) (pointedWedge_glue p q))
  exact D.comp ⟨fun z => ((z.1,z.2.1),z.2.2),
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)⟩

@[simp] theorem wedgeMeridianHomotopyCylinder_left {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {p : A} {q : B}
    (H : MeridianHomotopyData p) (K : MeridianHomotopyData q) (s t : unitInterval) (a : A) :
    wedgeMeridianHomotopyCylinder H K (s,(t,pointedWedgeLeft p q a))=
      coneSuspensionMap (pointedWedgeLeft p q) (H.map (s,suspensionCylinder (t,a))) := rfl

@[simp] theorem wedgeMeridianHomotopyCylinder_right {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {p : A} {q : B}
    (H : MeridianHomotopyData p) (K : MeridianHomotopyData q) (s t : unitInterval) (b : B) :
    wedgeMeridianHomotopyCylinder H K (s,(t,pointedWedgeRight p q b))=
      coneSuspensionMap (pointedWedgeRight p q) (K.map (s,suspensionCylinder (t,b))) := rfl

noncomputable def wedgeMeridianHomotopyData {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {p : A} {q : B}
    (H : MeridianHomotopyData p) (K : MeridianHomotopyData q) : MeridianHomotopyData (pointedWedgePoint p q) := by
  apply meridianHomotopyDataOfCylinder (pointedWedgePoint p q) (wedgeMeridianHomotopyCylinder H K)
  · intro s w
    refine Quot.inductionOn w ?_
    intro z
    cases z with
    | inl a =>
      change coneSuspensionMap (pointedWedgeLeft p q) (H.map (s,suspensionCylinder (0,a)))=_
      rw [suspensionCylinder_zero,H.south,coneSuspensionMap_south]
    | inr b =>
      change coneSuspensionMap (pointedWedgeRight p q) (K.map (s,suspensionCylinder (0,b)))=_
      rw [suspensionCylinder_zero,K.south,coneSuspensionMap_south]
  · intro s w
    refine Quot.inductionOn w ?_
    intro z
    cases z with
    | inl a =>
      change coneSuspensionMap (pointedWedgeLeft p q) (H.map (s,suspensionCylinder (1,a)))=_
      rw [suspensionCylinder_one,H.north,coneSuspensionMap_cylinder]
      rfl
    | inr b =>
      change coneSuspensionMap (pointedWedgeRight p q) (K.map (s,suspensionCylinder (1,b)))=_
      rw [suspensionCylinder_one,K.north,coneSuspensionMap_cylinder]
      exact congrArg (fun w => suspensionCylinder (sphereMeridianHeight (s,1),w)) (pointedWedge_glue p q).symm
  · intro t w
    refine Quot.inductionOn w ?_
    intro z
    cases z with
    | inl a =>
      change coneSuspensionMap (pointedWedgeLeft p q) (H.map (0,suspensionCylinder (t,a)))=
        suspensionCylinder (t,pointedWedgeLeft p q a)
      rw [H.initial,coneSuspensionMap_cylinder]
    | inr b =>
      change coneSuspensionMap (pointedWedgeRight p q) (K.map (0,suspensionCylinder (t,b)))=
        suspensionCylinder (t,pointedWedgeRight p q b)
      rw [K.initial,coneSuspensionMap_cylinder]
  · intro s t
    change coneSuspensionMap (pointedWedgeLeft p q) (H.map (s,suspensionCylinder (t,p)))=_
    rw [H.meridian,coneSuspensionMap_cylinder]
    rfl

/-- Every actual finite two-sphere bouquet carries the explicitly assembled
common-meridian contraction, including the zero-copy point model. -/
noncomputable def twoBouquetMeridianHomotopyData :
    (n : ℕ) → MeridianHomotopyData (sphereBouquetBasepoint 2 n)
  | 0 => unitMeridianHomotopyData
  | n+1 => wedgeMeridianHomotopyData (twoBouquetMeridianHomotopyData n) twoSphereMeridianHomotopyData

noncomputable def MeridianHomotopyData.fold {A : Type*} [TopologicalSpace A] {p : A}
    (H : MeridianHomotopyData p) : C(ConeSuspension A,ConeSuspension A) :=
  H.map.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩

noncomputable def MeridianHomotopyData.toHomotopy {A : Type*} [TopologicalSpace A] {p : A}
    (H : MeridianHomotopyData p) : Homotopy (ContinuousMap.id (ConeSuspension A)) H.fold :=
  ⟨H.map,H.initial,fun _ => rfl⟩

/-- Meridian collapse on every actual finite two-sphere bouquet is a based
homotopy equivalence, with explicit stationary-point inverse homotopies. -/
noncomputable def twoBouquetMeridianCollapseBasedHomotopyEquiv (n : ℕ) :
    BasedHomotopyEquiv (coneSuspensionSouth (SphereBouquet 2 n))
      (reducedSuspensionPoint (sphereBouquetBasepoint 2 n)) :=
  meridianCollapseBasedHomotopyEquiv (sphereBouquetBasepoint 2 n)
    (twoBouquetMeridianHomotopyData n).fold (twoBouquetMeridianHomotopyData n).toHomotopy
    (twoBouquetMeridianHomotopyData n).south
    (fun s t => ⟨sphereMeridianHeight (s,t),(twoBouquetMeridianHomotopyData n).meridian s t⟩)
    (by
      intro t
      change (twoBouquetMeridianHomotopyData n).map
        (1,suspensionCylinder (t,sphereBouquetBasepoint 2 n))=_
      rw [(twoBouquetMeridianHomotopyData n).meridian,sphereMeridianHeight_one,suspensionCylinder_zero])

end DaisyRips
