/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.PuncturedSphere
import Mathlib.Tactic.FunProp

open ContinuousMap Set

namespace DaisyRips

/-- An actual open neighborhood with an actual contraction that fixes the
specified point throughout time. -/
structure PointedOpenContraction {X : Type*} [TopologicalSpace X] (p : X) where
  carrier : Set X
  isOpen : IsOpen carrier
  mem_point : p ∈ carrier
  contraction : Homotopy (ContinuousMap.id carrier)
    (ContinuousMap.const carrier (⟨p, mem_point⟩ : carrier))
  stationary : ∀ t, contraction (t, ⟨p, mem_point⟩) = ⟨p, mem_point⟩

section Wedge

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

@[simp] theorem pointedWedgeAxesHomeomorph_point (p : X) (q : Y) :
    pointedWedgeAxesHomeomorph p q (pointedWedgePoint p q) =
      (⟨(p,q), Or.inl rfl⟩ : {z : X × Y // z.1 = p ∨ z.2 = q}) := rfl

/-- The old summand together with the chosen open neighborhood in the new one. -/
noncomputable def wedgeOpenLeft (p : X) (q : Y) (CY : PointedOpenContraction q) :
    Set (PointedWedge p q) :=
  {z | (pointedWedgeAxesHomeomorph p q z).1.2 ∈ CY.carrier}

/-- The new summand together with the chosen open neighborhood in the old one. -/
noncomputable def wedgeOpenRight (p : X) (q : Y) (CX : PointedOpenContraction p) :
    Set (PointedWedge p q) :=
  {z | (pointedWedgeAxesHomeomorph p q z).1.1 ∈ CX.carrier}

theorem wedgeOpenLeft_isOpen (p : X) (q : Y) (CY : PointedOpenContraction q) :
    IsOpen (wedgeOpenLeft p q CY) :=
  CY.isOpen.preimage (continuous_snd.comp
    (continuous_subtype_val.comp (pointedWedgeAxesHomeomorph p q).continuous))

theorem wedgeOpenRight_isOpen (p : X) (q : Y) (CX : PointedOpenContraction p) :
    IsOpen (wedgeOpenRight p q CX) :=
  CX.isOpen.preimage (continuous_fst.comp
    (continuous_subtype_val.comp (pointedWedgeAxesHomeomorph p q).continuous))

theorem wedgeOpenCover (p : X) (q : Y)
    (CX : PointedOpenContraction p) (CY : PointedOpenContraction q) :
    wedgeOpenLeft p q CY ∪ wedgeOpenRight p q CX = univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro z
  rcases (pointedWedgeAxesHomeomorph p q z).2 with hx | hy
  · exact Or.inr (by change _ ∈ CX.carrier; rw [hx]; exact CX.mem_point)
  · exact Or.inl (by change _ ∈ CY.carrier; rw [hy]; exact CY.mem_point)

noncomputable def wedgeOpenLeftProjection (p : X) (q : Y)
    (CY : PointedOpenContraction q) : C(wedgeOpenLeft p q CY, X) :=
  ⟨fun z => (pointedWedgeAxesHomeomorph p q z.1).1.1,
    continuous_fst.comp (continuous_subtype_val.comp
      ((pointedWedgeAxesHomeomorph p q).continuous.comp continuous_subtype_val))⟩

noncomputable def wedgeOpenLeftSection (p : X) (q : Y)
    (CY : PointedOpenContraction q) : C(X, wedgeOpenLeft p q CY) := by
  let e := pointedWedgeAxesHomeomorph p q
  refine ⟨fun x => ⟨e.symm ⟨(x,q), Or.inr rfl⟩, ?_⟩, ?_⟩
  · change (e (e.symm _)).1.2 ∈ CY.carrier
    simpa only [e.apply_symm_apply] using CY.mem_point
  · exact (e.symm.continuous.comp
      ((continuous_id.prodMk continuous_const).subtype_mk _)).subtype_mk _

/-- Only the neighborhood coordinate moves. Stationarity preserves the other
axis even when it meets the glued point. -/
noncomputable def wedgeOpenLeftContraction (p : X) (q : Y)
    (CY : PointedOpenContraction q) :
    Homotopy (ContinuousMap.id (wedgeOpenLeft p q CY))
      ((wedgeOpenLeftSection p q CY).comp (wedgeOpenLeftProjection p q CY)) := by
  let e := pointedWedgeAxesHomeomorph p q
  let y : C(wedgeOpenLeft p q CY, CY.carrier) :=
    ⟨fun z => ⟨(e z.1).1.2,z.2⟩,
      (continuous_snd.comp (continuous_subtype_val.comp
        (e.continuous.comp continuous_subtype_val))).subtype_mk _⟩
  let H : C(unitInterval × wedgeOpenLeft p q CY, CY.carrier) :=
    CY.contraction.toContinuousMap.comp
      ⟨fun z => (z.1,y z.2),continuous_fst.prodMk (y.continuous.comp continuous_snd)⟩
  let F : C(unitInterval × wedgeOpenLeft p q CY,
      {z : X × Y // z.1 = p ∨ z.2 = q}) := by
    refine ⟨fun z => ⟨((e z.2.1).1.1,(H z).1), ?_⟩, ?_⟩
    · rcases (e z.2.1).2 with hx | hy
      · exact Or.inl hx
      · apply Or.inr
        have he : y z.2 = ⟨q,CY.mem_point⟩ := Subtype.ext hy
        change (CY.contraction (z.1,y z.2)).1 = q
        rw [he,CY.stationary]
    · exact ((continuous_fst.comp (continuous_subtype_val.comp
        (e.continuous.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        (continuous_subtype_val.comp H.continuous)).subtype_mk _
  let G : C(unitInterval × wedgeOpenLeft p q CY, wedgeOpenLeft p q CY) := by
    refine ⟨fun z => ⟨e.symm (F z), ?_⟩, ?_⟩
    · change (e (e.symm (F z))).1.2 ∈ CY.carrier
      rw [e.apply_symm_apply]
      exact (H z).2
    · exact (e.symm.continuous.comp F.continuous).subtype_mk _
  refine ⟨G, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change e.symm ⟨((e z.1).1.1,(CY.contraction (0,y z)).1), _⟩ = z.1
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Subtype.val (CY.contraction.map_zero_left (y z)))
  · intro z
    apply Subtype.ext
    change e.symm ⟨((e z.1).1.1,(CY.contraction (1,y z)).1), _⟩ =
      e.symm ⟨((e z.1).1.1,q), Or.inr rfl⟩
    apply congrArg e.symm
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Subtype.val (CY.contraction.map_one_left (y z)))

noncomputable def wedgeOpenLeftHomotopyEquiv (p : X) (q : Y)
    (CY : PointedOpenContraction q) : wedgeOpenLeft p q CY ≃ₕ X where
  toFun := wedgeOpenLeftProjection p q CY
  invFun := wedgeOpenLeftSection p q CY
  left_inv := ⟨(wedgeOpenLeftContraction p q CY).symm⟩
  right_inv := by
    have h : (wedgeOpenLeftProjection p q CY).comp (wedgeOpenLeftSection p q CY) =
        ContinuousMap.id X := by
      apply ContinuousMap.ext
      intro x
      change (pointedWedgeAxesHomeomorph p q
        ((pointedWedgeAxesHomeomorph p q).symm _)).1.1 = x
      rw [Homeomorph.apply_symm_apply]
    rw [h]

noncomputable def wedgeOpenRightProjection (p : X) (q : Y)
    (CX : PointedOpenContraction p) : C(wedgeOpenRight p q CX, Y) :=
  ⟨fun z => (pointedWedgeAxesHomeomorph p q z.1).1.2,
    continuous_snd.comp (continuous_subtype_val.comp
      ((pointedWedgeAxesHomeomorph p q).continuous.comp continuous_subtype_val))⟩

noncomputable def wedgeOpenRightSection (p : X) (q : Y)
    (CX : PointedOpenContraction p) : C(Y, wedgeOpenRight p q CX) := by
  let e := pointedWedgeAxesHomeomorph p q
  refine ⟨fun y => ⟨e.symm ⟨(p,y), Or.inl rfl⟩, ?_⟩, ?_⟩
  · change (e (e.symm _)).1.1 ∈ CX.carrier
    simpa only [e.apply_symm_apply] using CX.mem_point
  · exact (e.symm.continuous.comp
      ((continuous_const.prodMk continuous_id).subtype_mk _)).subtype_mk _

noncomputable def wedgeOpenRightContraction (p : X) (q : Y)
    (CX : PointedOpenContraction p) :
    Homotopy (ContinuousMap.id (wedgeOpenRight p q CX))
      ((wedgeOpenRightSection p q CX).comp (wedgeOpenRightProjection p q CX)) := by
  let e := pointedWedgeAxesHomeomorph p q
  let x : C(wedgeOpenRight p q CX, CX.carrier) :=
    ⟨fun z => ⟨(e z.1).1.1,z.2⟩,
      (continuous_fst.comp (continuous_subtype_val.comp
        (e.continuous.comp continuous_subtype_val))).subtype_mk _⟩
  let H : C(unitInterval × wedgeOpenRight p q CX, CX.carrier) :=
    CX.contraction.toContinuousMap.comp
      ⟨fun z => (z.1,x z.2),continuous_fst.prodMk (x.continuous.comp continuous_snd)⟩
  let F : C(unitInterval × wedgeOpenRight p q CX,
      {z : X × Y // z.1 = p ∨ z.2 = q}) := by
    refine ⟨fun z => ⟨((H z).1,(e z.2.1).1.2), ?_⟩, ?_⟩
    · rcases (e z.2.1).2 with hx | hy
      · apply Or.inl
        have he : x z.2 = ⟨p,CX.mem_point⟩ := Subtype.ext hx
        change (CX.contraction (z.1,x z.2)).1 = p
        rw [he,CX.stationary]
      · exact Or.inr hy
    · exact ((continuous_subtype_val.comp H.continuous).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp
          (e.continuous.comp (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
  let G : C(unitInterval × wedgeOpenRight p q CX, wedgeOpenRight p q CX) := by
    refine ⟨fun z => ⟨e.symm (F z), ?_⟩, ?_⟩
    · change (e (e.symm (F z))).1.1 ∈ CX.carrier
      rw [e.apply_symm_apply]
      exact (H z).2
    · exact (e.symm.continuous.comp F.continuous).subtype_mk _
  refine ⟨G, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change e.symm ⟨((CX.contraction (0,x z)).1,(e z.1).1.2), _⟩ = z.1
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (CX.contraction.map_zero_left (x z))) rfl
  · intro z
    apply Subtype.ext
    change e.symm ⟨((CX.contraction (1,x z)).1,(e z.1).1.2), _⟩ =
      e.symm ⟨(p,(e z.1).1.2), Or.inl rfl⟩
    apply congrArg e.symm
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (CX.contraction.map_one_left (x z))) rfl

noncomputable def wedgeOpenRightHomotopyEquiv (p : X) (q : Y)
    (CX : PointedOpenContraction p) : wedgeOpenRight p q CX ≃ₕ Y where
  toFun := wedgeOpenRightProjection p q CX
  invFun := wedgeOpenRightSection p q CX
  left_inv := ⟨(wedgeOpenRightContraction p q CX).symm⟩
  right_inv := by
    have h : (wedgeOpenRightProjection p q CX).comp (wedgeOpenRightSection p q CX) =
        ContinuousMap.id Y := by
      apply ContinuousMap.ext
      intro y
      change (pointedWedgeAxesHomeomorph p q
        ((pointedWedgeAxesHomeomorph p q).symm _)).1.2 = y
      rw [Homeomorph.apply_symm_apply]
    rw [h]

/-- The intersection contracts in both coordinates. The fixed-point conditions
are exactly what keep the homotopy in the actual union of axes. -/
noncomputable def wedgePointedOpenContraction (p : X) (q : Y)
    (CX : PointedOpenContraction p) (CY : PointedOpenContraction q) :
    PointedOpenContraction (pointedWedgePoint p q) := by
  let e := pointedWedgeAxesHomeomorph p q
  let W := wedgeOpenLeft p q CY ∩ wedgeOpenRight p q CX
  have hp : pointedWedgePoint p q ∈ W := by
    exact ⟨CY.mem_point,CX.mem_point⟩
  let x : C(W, CX.carrier) :=
    ⟨fun z => ⟨(e z.1).1.1,z.2.2⟩,
      (continuous_fst.comp (continuous_subtype_val.comp
        (e.continuous.comp continuous_subtype_val))).subtype_mk _⟩
  let y : C(W, CY.carrier) :=
    ⟨fun z => ⟨(e z.1).1.2,z.2.1⟩,
      (continuous_snd.comp (continuous_subtype_val.comp
        (e.continuous.comp continuous_subtype_val))).subtype_mk _⟩
  let HX : C(unitInterval × W, CX.carrier) :=
    CX.contraction.toContinuousMap.comp
      ⟨fun z => (z.1,x z.2),continuous_fst.prodMk (x.continuous.comp continuous_snd)⟩
  let HY : C(unitInterval × W, CY.carrier) :=
    CY.contraction.toContinuousMap.comp
      ⟨fun z => (z.1,y z.2),continuous_fst.prodMk (y.continuous.comp continuous_snd)⟩
  let F : C(unitInterval × W, {z : X × Y // z.1 = p ∨ z.2 = q}) := by
    refine ⟨fun z => ⟨((HX z).1,(HY z).1), ?_⟩, ?_⟩
    · rcases (e z.2.1).2 with hx | hy
      · apply Or.inl
        have he : x z.2 = ⟨p,CX.mem_point⟩ := Subtype.ext hx
        change (CX.contraction (z.1,x z.2)).1 = p
        rw [he,CX.stationary]
      · apply Or.inr
        have he : y z.2 = ⟨q,CY.mem_point⟩ := Subtype.ext hy
        change (CY.contraction (z.1,y z.2)).1 = q
        rw [he,CY.stationary]
    · exact ((continuous_subtype_val.comp HX.continuous).prodMk
        (continuous_subtype_val.comp HY.continuous)).subtype_mk _
  let G : C(unitInterval × W, W) := by
    refine ⟨fun z => ⟨e.symm (F z), ?_⟩, ?_⟩
    · change (e (e.symm (F z))).1.2 ∈ CY.carrier ∧
        (e (e.symm (F z))).1.1 ∈ CX.carrier
      rw [e.apply_symm_apply]
      exact ⟨(HY z).2,(HX z).2⟩
    · exact (e.symm.continuous.comp F.continuous).subtype_mk _
  let H : Homotopy (ContinuousMap.id W)
      (ContinuousMap.const W (⟨pointedWedgePoint p q,hp⟩ : W)) := by
    refine ⟨G, ?_, ?_⟩
    · intro z
      apply Subtype.ext
      change e.symm ⟨((CX.contraction (0,x z)).1,(CY.contraction (0,y z)).1), _⟩ = z.1
      apply e.injective
      rw [e.apply_symm_apply]
      apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val (CX.contraction.map_zero_left (x z)))
        (congrArg Subtype.val (CY.contraction.map_zero_left (y z)))
    · intro z
      apply Subtype.ext
      change e.symm ⟨((CX.contraction (1,x z)).1,(CY.contraction (1,y z)).1), _⟩ =
        pointedWedgePoint p q
      apply e.injective
      rw [e.apply_symm_apply]
      apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val (CX.contraction.map_one_left (x z)))
        (congrArg Subtype.val (CY.contraction.map_one_left (y z)))
  refine ⟨W,(wedgeOpenLeft_isOpen p q CY).inter (wedgeOpenRight_isOpen p q CX),hp,H,?_⟩
  intro t
  apply Subtype.ext
  change e.symm ⟨((CX.contraction (t,x ⟨pointedWedgePoint p q,hp⟩)).1,
    (CY.contraction (t,y ⟨pointedWedgePoint p q,hp⟩)).1), _⟩ = pointedWedgePoint p q
  have hx : x ⟨pointedWedgePoint p q,hp⟩ = ⟨p,CX.mem_point⟩ := rfl
  have hy : y ⟨pointedWedgePoint p q,hp⟩ = ⟨q,CY.mem_point⟩ := rfl
  have hxv : (CX.contraction (t,x ⟨pointedWedgePoint p q,hp⟩)).1 = p :=
    congrArg Subtype.val ((congrArg (fun u => CX.contraction (t,u)) hx).trans (CX.stationary t))
  have hyv : (CY.contraction (t,y ⟨pointedWedgePoint p q,hp⟩)).1 = q :=
    congrArg Subtype.val ((congrArg (fun u => CY.contraction (t,u)) hy).trans (CY.stationary t))
  apply e.injective
  rw [e.apply_symm_apply]
  apply Subtype.ext
  exact Prod.ext hxv hyv

theorem wedgePointedOpenContraction_carrier (p : X) (q : Y)
    (CX : PointedOpenContraction p) (CY : PointedOpenContraction q) :
    (wedgePointedOpenContraction p q CX CY).carrier =
      wedgeOpenLeft p q CY ∩ wedgeOpenRight p q CX := rfl

end Wedge

theorem PointedOpenContraction.contractibleSpace {X : Type*} [TopologicalSpace X]
    {p : X} (C : PointedOpenContraction p) : ContractibleSpace C.carrier := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  exact ⟨⟨p,C.mem_point⟩,⟨C.contraction⟩⟩

end DaisyRips
