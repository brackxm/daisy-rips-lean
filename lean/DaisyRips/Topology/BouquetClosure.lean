/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SpherePathConnected

open ContinuousMap

namespace DaisyRips

noncomputable def pointedWedgeLeft {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X) (q : Y) : C(X, PointedWedge p q) :=
  attachmentPushoutInl (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)

noncomputable def pointedWedgeRight {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X) (q : Y) : C(Y, PointedWedge p q) :=
  attachmentPushoutInr (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)

noncomputable def pointedWedgePoint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X) (q : Y) : PointedWedge p q := pointedWedgeLeft p q p

theorem pointedWedge_glue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X) (q : Y) : pointedWedgeLeft p q p = pointedWedgeRight p q q :=
  Quot.sound (AttachmentGlue.glue ())

/-- The continuous universal map with agreement stated at the chosen points. -/
noncomputable def pointedWedgeDesc {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X) (q : Y) (f : C(X, Z)) (g : C(Y, Z)) (h : f p = g q) : C(PointedWedge p q, Z) :=
  attachmentPushoutMap (ContinuousMap.const Unit p) (ContinuousMap.const Unit q) f g (by
    ext u
    cases u
    exact h)

/-- Continuous pointed maps induce a continuous map on wedges. -/
noncomputable def pointedWedgeMap {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (p : X) (q : Y) (p' : X') (q' : Y') (f : C(X, X')) (g : C(Y, Y'))
    (hp : f p = p') (hq : g q = q') : C(PointedWedge p q, PointedWedge p' q') :=
  pointedWedgeDesc p q ((pointedWedgeLeft p' q').comp f) ((pointedWedgeRight p' q').comp g)
    ((congrArg (pointedWedgeLeft p' q') hp).trans
      ((pointedWedge_glue p' q').trans (congrArg (pointedWedgeRight p' q') hq.symm)))

noncomputable def pointedWedgeHomeomorphCongr {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (p : X) (q : Y) (p' : X') (q' : Y') (e : X ≃ₜ X') (f : Y ≃ₜ Y')
    (hp : e p = p') (hq : f q = q') : PointedWedge p q ≃ₜ PointedWedge p' q' := by
  let u := pointedWedgeMap p q p' q' ⟨e, e.continuous⟩ ⟨f, f.continuous⟩ hp hq
  have hp' : e.symm p' = p := by simpa only [hp] using e.symm_apply_apply p
  have hq' : f.symm q' = q := by simpa only [hq] using f.symm_apply_apply q
  let v := pointedWedgeMap p' q' p q ⟨e.symm, e.symm.continuous⟩ ⟨f.symm, f.symm.continuous⟩ hp' hq'
  refine ⟨⟨u, v, ?_, ?_⟩, u.continuous, v.continuous⟩
  · intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => exact congrArg (pointedWedgeLeft p q) (e.symm_apply_apply x)
    | inr y => exact congrArg (pointedWedgeRight p q) (f.symm_apply_apply y)
  · intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => exact congrArg (pointedWedgeLeft p' q') (e.apply_symm_apply x)
    | inr y => exact congrArg (pointedWedgeRight p' q') (f.apply_symm_apply y)

theorem pointedWedgeHomeomorphCongr_point {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (p : X) (q : Y) (p' : X') (q' : Y') (e : X ≃ₜ X') (f : Y ≃ₜ Y')
    (hp : e p = p') (hq : f q = q') :
    pointedWedgeHomeomorphCongr p q p' q' e f hp hq (pointedWedgePoint p q) = pointedWedgePoint p' q' :=
  congrArg (pointedWedgeLeft p' q') hp

/-- The one-point space is also a right unit for the pointed wedge. -/
noncomputable def pointedWedgeRightUnitHomeomorph {X : Type*} [TopologicalSpace X]
    (p : X) : PointedWedge p () ≃ₜ X := by
  let f := pointedWedgeDesc p () (ContinuousMap.id X) (ContinuousMap.const Unit p) rfl
  refine ⟨⟨f, pointedWedgeLeft p (), ?_, ?_⟩, f.continuous, (pointedWedgeLeft p ()).continuous⟩
  · intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => rfl
    | inr u => cases u; exact pointedWedge_glue p ()
  · intro x
    rfl

noncomputable def pointedWedgeAssocForward {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X) (q : Y) (r : Z) :
    C(PointedWedge (pointedWedgePoint p q) r, PointedWedge p (pointedWedgePoint q r)) := by
  let l := pointedWedgeLeft p (pointedWedgePoint q r)
  let t := pointedWedgeRight p (pointedWedgePoint q r)
  let m := t.comp (pointedWedgeLeft q r)
  let n := t.comp (pointedWedgeRight q r)
  let h := pointedWedgeDesc p q l m (pointedWedge_glue p (pointedWedgePoint q r))
  exact pointedWedgeDesc (pointedWedgePoint p q) r h n
    ((pointedWedge_glue p (pointedWedgePoint q r)).trans (congrArg t (pointedWedge_glue q r)))

noncomputable def pointedWedgeAssocBackward {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X) (q : Y) (r : Z) :
    C(PointedWedge p (pointedWedgePoint q r), PointedWedge (pointedWedgePoint p q) r) := by
  let l := pointedWedgeLeft (pointedWedgePoint p q) r
  let t := pointedWedgeRight (pointedWedgePoint p q) r
  let m := l.comp (pointedWedgeLeft p q)
  let n := l.comp (pointedWedgeRight p q)
  let h := pointedWedgeDesc q r n t
    ((congrArg l (pointedWedge_glue p q).symm).trans (pointedWedge_glue (pointedWedgePoint p q) r))
  exact pointedWedgeDesc p (pointedWedgePoint q r) m h (congrArg l (pointedWedge_glue p q))

/-- Actual associativity homeomorphism, with no compactness assumptions. -/
noncomputable def pointedWedgeAssocHomeomorph {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X) (q : Y) (r : Z) :
    PointedWedge (pointedWedgePoint p q) r ≃ₜ PointedWedge p (pointedWedgePoint q r) := by
  let u := pointedWedgeAssocForward p q r
  let v := pointedWedgeAssocBackward p q r
  refine ⟨⟨u, v, ?_, ?_⟩, u.continuous, v.continuous⟩
  · intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl z =>
      refine Quot.inductionOn z ?_
      intro z
      cases z <;> rfl
    | inr z => rfl
  · intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl z => rfl
    | inr z =>
      refine Quot.inductionOn z ?_
      intro z
      cases z <;> rfl

theorem pointedWedgeAssocHomeomorph_point {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X) (q : Y) (r : Z) :
    pointedWedgeAssocHomeomorph p q r (pointedWedgePoint (pointedWedgePoint p q) r) =
      pointedWedgePoint p (pointedWedgePoint q r) := rfl

theorem pointedWedgeAssocHomeomorph_symm_point {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X) (q : Y) (r : Z) :
    (pointedWedgeAssocHomeomorph p q r).symm (pointedWedgePoint p (pointedWedgePoint q r)) =
      pointedWedgePoint (pointedWedgePoint p q) r := rfl

/-- A homeomorphism together with its proved effect on the specified point. -/
structure BasedHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : X) (q : Y) where
  toHomeomorph : X ≃ₜ Y
  map_point : toHomeomorph p = q

noncomputable def BasedHomeomorph.refl {X : Type*} [TopologicalSpace X] (p : X) : BasedHomeomorph p p :=
  ⟨Homeomorph.refl X, rfl⟩

noncomputable def BasedHomeomorph.symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X} {q : Y} (e : BasedHomeomorph p q) : BasedHomeomorph q p :=
  ⟨e.toHomeomorph.symm, by simpa only [e.map_point] using e.toHomeomorph.symm_apply_apply p⟩

noncomputable def BasedHomeomorph.trans {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X} {q : Y} {r : Z} (e : BasedHomeomorph p q) (f : BasedHomeomorph q r) : BasedHomeomorph p r :=
  ⟨e.toHomeomorph.trans f.toHomeomorph, (congrArg f.toHomeomorph e.map_point).trans f.map_point⟩

noncomputable def basedWedgeCongr {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {p : X} {q : Y} {p' : X'} {q' : Y'} (e : BasedHomeomorph p p') (f : BasedHomeomorph q q') :
    BasedHomeomorph (pointedWedgePoint p q) (pointedWedgePoint p' q') :=
  ⟨pointedWedgeHomeomorphCongr p q p' q' e.toHomeomorph f.toHomeomorph e.map_point f.map_point,
    pointedWedgeHomeomorphCongr_point p q p' q' e.toHomeomorph f.toHomeomorph e.map_point f.map_point⟩

/-- Finite bouquets add their sphere counts under pointed wedge, preserving
specified basepoints. The zero-copy cases use the actual one-point convention. -/
noncomputable def sphereBouquetAddBasedHomeomorph (d m : ℕ) : (n : ℕ) →
    BasedHomeomorph
      (pointedWedgePoint (sphereBouquetBasepoint d m) (sphereBouquetBasepoint d n))
      (sphereBouquetBasepoint d (m + n))
  | 0 => ⟨pointedWedgeRightUnitHomeomorph (sphereBouquetBasepoint d m), rfl⟩
  | n + 1 =>
    (BasedHomeomorph.symm ⟨pointedWedgeAssocHomeomorph (sphereBouquetBasepoint d m)
      (sphereBouquetBasepoint d n) (euclideanSphereBasepoint d), rfl⟩).trans
      (basedWedgeCongr (sphereBouquetAddBasedHomeomorph d m n)
        (BasedHomeomorph.refl (euclideanSphereBasepoint d)))

noncomputable def sphereBouquetAddHomeomorph (d m n : ℕ) :
    PointedWedge (sphereBouquetBasepoint d m) (sphereBouquetBasepoint d n) ≃ₜ SphereBouquet d (m + n) :=
  (sphereBouquetAddBasedHomeomorph d m n).toHomeomorph

theorem sphereBouquetAddHomeomorph_basepoint (d m n : ℕ) :
    sphereBouquetAddHomeomorph d m n
      (pointedWedgePoint (sphereBouquetBasepoint d m) (sphereBouquetBasepoint d n)) =
      sphereBouquetBasepoint d (m + n) :=
  (sphereBouquetAddBasedHomeomorph d m n).map_point

end DaisyRips
