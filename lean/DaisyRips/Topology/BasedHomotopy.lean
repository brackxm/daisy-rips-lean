/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SphereSuspensionMeridian

open ContinuousMap

namespace DaisyRips

/-- A pointed homotopy equivalence stores the actual inverse homotopies and
proofs that both stay fixed at their chosen point throughout time. -/
structure BasedHomotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : X) (q : Y) where
  toFun : C(X,Y)
  invFun : C(Y,X)
  map_point : toFun p=q
  inv_point : invFun q=p
  leftHomotopy : Homotopy (invFun.comp toFun) (ContinuousMap.id X)
  rightHomotopy : Homotopy (toFun.comp invFun) (ContinuousMap.id Y)
  left_point : ∀ t, leftHomotopy (t,p)=p
  right_point : ∀ t, rightHomotopy (t,q)=q

noncomputable def BasedHomotopyEquiv.toHomotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {p : X} {q : Y} (e : BasedHomotopyEquiv p q) : X ≃ₕ Y :=
  ⟨e.toFun,e.invFun,⟨e.leftHomotopy⟩,⟨e.rightHomotopy⟩⟩

noncomputable def BasedHomotopyEquiv.symm {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {p : X} {q : Y} (e : BasedHomotopyEquiv p q) :
    BasedHomotopyEquiv q p :=
  ⟨e.invFun,e.toFun,e.inv_point,e.map_point,e.rightHomotopy,e.leftHomotopy,e.right_point,e.left_point⟩

noncomputable def BasedHomotopyEquiv.ofHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {p : X} {q : Y} (e : BasedHomeomorph p q) :
    BasedHomotopyEquiv p q := by
  let f : C(X,Y) := ⟨e.toHomeomorph,e.toHomeomorph.continuous⟩
  let g : C(Y,X) := ⟨e.toHomeomorph.symm,e.toHomeomorph.symm.continuous⟩
  refine ⟨f,g,e.map_point,?_,?_,?_,?_,?_⟩
  · change e.toHomeomorph.symm q=p
    exact (congrArg e.toHomeomorph.symm e.map_point.symm).trans (e.toHomeomorph.symm_apply_apply p)
  · exact ⟨⟨fun z => z.2,continuous_snd⟩,
      fun x => (e.toHomeomorph.symm_apply_apply x).symm,fun _ => rfl⟩
  · exact ⟨⟨fun z => z.2,continuous_snd⟩,
      fun y => (e.toHomeomorph.apply_symm_apply y).symm,fun _ => rfl⟩
  · intro t;rfl
  · intro t;rfl

theorem homotopy_trans_fixed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g h : C(X,Y)} (F : Homotopy f g) (G : Homotopy g h) (p : X) (q : Y)
    (hF : ∀ t,F (t,p)=q) (hG : ∀ t,G (t,p)=q) (t : unitInterval) :
    F.trans G (t,p)=q := by
  rw [Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

noncomputable def BasedHomotopyEquiv.trans {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X} {q : Y} {r : Z} (e : BasedHomotopyEquiv p q) (f : BasedHomotopyEquiv q r) :
    BasedHomotopyEquiv p r := by
  let L := (Homotopy.refl e.invFun).comp (f.leftHomotopy.compContinuousMap e.toFun)
  let R := (Homotopy.refl f.toFun).comp (e.rightHomotopy.compContinuousMap f.invFun)
  have hL (t : unitInterval) : L (t,p)=p := by
    change e.invFun (f.leftHomotopy (t,e.toFun p))=p
    rw [e.map_point,f.left_point,e.inv_point]
  have hR (t : unitInterval) : R (t,r)=r := by
    change f.toFun (e.rightHomotopy (t,f.invFun r))=r
    rw [f.inv_point,e.right_point,f.map_point]
  refine ⟨f.toFun.comp e.toFun,e.invFun.comp f.invFun,?_,?_,L.trans e.leftHomotopy,
    R.trans f.rightHomotopy,?_,?_⟩
  · change f.toFun (e.toFun p)=r
    rw [e.map_point,f.map_point]
  · change e.invFun (f.invFun r)=p
    rw [f.inv_point,e.inv_point]
  · exact homotopy_trans_fixed L e.leftHomotopy p p hL e.left_point
  · exact homotopy_trans_fixed R f.rightHomotopy r r hR f.right_point

/-- Pointwise-fixed homotopies on two summands descend through the actual
pointed wedge as a jointly continuous homotopy. -/
noncomputable def pointedWedgeHomotopy {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (p : X) (q : Y) (p' : X') (q' : Y') {f0 f1 : C(X,X')} {g0 g1 : C(Y,Y')}
    (F : Homotopy f0 f1) (G : Homotopy g0 g1)
    (hF : ∀ t,F (t,p)=p') (hG : ∀ t,G (t,q)=q') :
    Homotopy
      (pointedWedgeMap p q p' q' f0 g0 ((F.map_zero_left p).symm.trans (hF 0))
        ((G.map_zero_left q).symm.trans (hG 0)))
      (pointedWedgeMap p q p' q' f1 g1 ((F.map_one_left p).symm.trans (hF 1))
        ((G.map_one_left q).symm.trans (hG 1))) := by
  let D := attachmentPushoutFamilyDesc (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)
    ((pointedWedgeLeft p' q').comp F.toContinuousMap)
    ((pointedWedgeRight p' q').comp G.toContinuousMap) (by
      intro t u
      cases u
      change pointedWedgeLeft p' q' (F (t,p))=pointedWedgeRight p' q' (G (t,q))
      rw [hF,hG]
      exact pointedWedge_glue p' q')
  refine ⟨D,?_,?_⟩
  · intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => exact congrArg (pointedWedgeLeft p' q') (F.map_zero_left x)
    | inr y => exact congrArg (pointedWedgeRight p' q') (G.map_zero_left y)
  · intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => exact congrArg (pointedWedgeLeft p' q') (F.map_one_left x)
    | inr y => exact congrArg (pointedWedgeRight p' q') (G.map_one_left y)

@[simp] theorem pointedWedgeHomotopy_point {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (p : X) (q : Y) (p' : X') (q' : Y') {f0 f1 : C(X,X')} {g0 g1 : C(Y,Y')}
    (F : Homotopy f0 f1) (G : Homotopy g0 g1)
    (hF : ∀ t,F (t,p)=p') (hG : ∀ t,G (t,q)=q') (t : unitInterval) :
    pointedWedgeHomotopy p q p' q' F G hF hG (t,pointedWedgePoint p q)=pointedWedgePoint p' q' :=
  congrArg (pointedWedgeLeft p' q') (hF t)

/-- Based homotopy equivalences transfer through the actual pointed wedge.
The stationarity fields provide the needed quotient descent at every time. -/
noncomputable def basedWedgeHomotopyEquiv {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {p : X} {q : Y} {p' : X'} {q' : Y'}
    (e : BasedHomotopyEquiv p p') (f : BasedHomotopyEquiv q q') :
    BasedHomotopyEquiv (pointedWedgePoint p q) (pointedWedgePoint p' q') := by
  let u := pointedWedgeMap p q p' q' e.toFun f.toFun e.map_point f.map_point
  let v := pointedWedgeMap p' q' p q e.invFun f.invFun e.inv_point f.inv_point
  let L := pointedWedgeHomotopy p q p q e.leftHomotopy f.leftHomotopy e.left_point f.left_point
  let R := pointedWedgeHomotopy p' q' p' q' e.rightHomotopy f.rightHomotopy e.right_point f.right_point
  have hL0 : L.toContinuousMap.curry 0 = v.comp u := by
    apply ContinuousMap.ext
    intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => exact congrArg (pointedWedgeLeft p q) (e.leftHomotopy.map_zero_left x)
    | inr y => exact congrArg (pointedWedgeRight p q) (f.leftHomotopy.map_zero_left y)
  have hR0 : R.toContinuousMap.curry 0 = u.comp v := by
    apply ContinuousMap.ext
    intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => exact congrArg (pointedWedgeLeft p' q') (e.rightHomotopy.map_zero_left x)
    | inr y => exact congrArg (pointedWedgeRight p' q') (f.rightHomotopy.map_zero_left y)
  let LH : Homotopy (v.comp u) (ContinuousMap.id _) :=
    ⟨L.toContinuousMap,fun z => congrArg (fun k => k z) hL0,by
      intro z
      refine Quot.inductionOn z ?_
      intro z
      cases z with
      | inl x => exact congrArg (pointedWedgeLeft p q) (e.leftHomotopy.map_one_left x)
      | inr y => exact congrArg (pointedWedgeRight p q) (f.leftHomotopy.map_one_left y)⟩
  let RH : Homotopy (u.comp v) (ContinuousMap.id _) :=
    ⟨R.toContinuousMap,fun z => congrArg (fun k => k z) hR0,by
      intro z
      refine Quot.inductionOn z ?_
      intro z
      cases z with
      | inl x => exact congrArg (pointedWedgeLeft p' q') (e.rightHomotopy.map_one_left x)
      | inr y => exact congrArg (pointedWedgeRight p' q') (f.rightHomotopy.map_one_left y)⟩
  refine ⟨u,v,congrArg (pointedWedgeLeft p' q') e.map_point,
    congrArg (pointedWedgeLeft p q) e.inv_point,LH,RH,?_,?_⟩
  · exact pointedWedgeHomotopy_point p q p q e.leftHomotopy f.leftHomotopy e.left_point f.left_point
  · exact pointedWedgeHomotopy_point p' q' p' q' e.rightHomotopy f.rightHomotopy e.right_point f.right_point

end DaisyRips
