/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.HomotopyAlgebra
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open ContinuousMap

namespace DaisyRips

/-- A strict old-target map acts on a mapping cone by its given map on the
old stage and by the identity on its standard cone coordinates. -/
noncomputable def mappingConeTargetMap {A X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A,X)) (u : C(X,Y)) : C(StandardMappingCone f,StandardMappingCone (u.comp f)) :=
  attachmentPushoutMap f intervalConeBase ((standardMappingConeOld (u.comp f)).comp u)
    (standardMappingConeCone (u.comp f)) (by
      apply ContinuousMap.ext
      intro a
      exact Quot.sound (AttachmentGlue.glue a))

@[simp] theorem mappingConeTargetMap_old {A X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A,X)) (u : C(X,Y)) (x : X) :
    mappingConeTargetMap f u (standardMappingConeOld f x)=standardMappingConeOld (u.comp f) (u x) := rfl

@[simp] theorem mappingConeTargetMap_apex {A X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A,X)) (u : C(X,Y)) :
    mappingConeTargetMap f u (standardMappingConeApex f)=standardMappingConeApex (u.comp f) := rfl

@[simp] theorem mappingConeTargetMap_cylinder {A X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A,X)) (u : C(X,Y)) (t : unitInterval) (a : A) :
    mappingConeTargetMap f u (standardMappingConeCone f (intervalConeCylinder (t,a)))=
      standardMappingConeCone (u.comp f) (intervalConeCylinder (t,a)) := rfl

theorem mappingConeTargetMap_comp {A X Y Z : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(A,X)) (u : C(X,Y)) (v : C(Y,Z)) :
    (mappingConeTargetMap (u.comp f) v).comp (mappingConeTargetMap f u)=
      mappingConeTargetMap f (v.comp u) := by
  apply ContinuousMap.ext
  intro q
  refine Quot.inductionOn q ?_
  intro z
  cases z <;> rfl

theorem mappingConeTargetMap_id {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A,X)) : mappingConeTargetMap f (ContinuousMap.id X)=ContinuousMap.id (StandardMappingCone f) := by
  apply ContinuousMap.ext
  intro q
  refine Quot.inductionOn q ?_
  intro z
  cases z <;> rfl

@[simp] theorem contractConeHeight_zero_right (t : unitInterval) : contractConeHeight t 0=t := by
  apply Subtype.ext
  simp [contractConeHeight]

/-- The old-target homotopy restricted to the attaching map, with its exact
endpoint maps exposed to subsequent quotient constructions. -/
noncomputable def mappingConeTargetAttachingHomotopy {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (u : C(X,X))
    (H : Homotopy u (ContinuousMap.id X)) : Homotopy (u.comp f) f where
  toFun z := H (z.1,f z.2)
  continuous_toFun := H.continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))
  map_zero_left a := H.map_zero_left (f a)
  map_one_left a := H.map_one_left (f a)

/-- The remaining part of an actual old-stage homotopy, beginning at s and
ending at its identity endpoint. Its base parameter is I×A. -/
noncomputable def mappingConeTargetTailHomotopy {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (u : C(X,X))
    (H : Homotopy u (ContinuousMap.id X)) :
    Homotopy
      (⟨fun z : unitInterval × A => standardMappingConeOld f (H (z.1,f z.2)),
        (standardMappingConeOld f).continuous.comp
          (H.continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd)))⟩ :
        C(unitInterval × A,StandardMappingCone f))
      (⟨fun z : unitInterval × A => standardMappingConeOld f (f z.2),
        (standardMappingConeOld f).continuous.comp (f.continuous.comp continuous_snd)⟩ :
        C(unitInterval × A,StandardMappingCone f)) where
  toFun z := standardMappingConeOld f (H (contractConeHeight z.1 z.2.1,f z.2.2))
  continuous_toFun := (standardMappingConeOld f).continuous.comp (H.continuous.comp
    ((continuous_contractConeHeight.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (f.continuous.comp (continuous_snd.comp continuous_snd))))
  map_zero_left z := by rw [contractConeHeight_zero];rfl
  map_one_left z := by
    change standardMappingConeOld f (H (contractConeHeight 1 z.1,f z.2))=standardMappingConeOld f (f z.2)
    rw [contractConeHeight_one]
    exact congrArg (standardMappingConeOld f) (H.map_one_left (f z.2))

noncomputable def mappingConeTargetTailNullhomotopy {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (u : C(X,X))
    (H : Homotopy u (ContinuousMap.id X)) :=
  (mappingConeTargetTailHomotopy f u H).trans
    ((standardMappingConeBoundaryHomotopy f).compContinuousMap
      (⟨Prod.snd,continuous_snd⟩ : C(unitInterval × A,A)))

/-- The old stage moves along H_s; its cone first traverses the remaining
homotopy H_[s,1], then the canonical cone boundary path. -/
noncomputable def mappingConeTargetTailFamily {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (u : C(X,X))
    (H : Homotopy u (ContinuousMap.id X)) :
    C(unitInterval × StandardMappingCone f,StandardMappingCone f) := by
  let T := mappingConeTargetTailNullhomotopy f u H
  let F : C(unitInterval × (unitInterval × A),StandardMappingCone f) :=
    T.toContinuousMap.comp ⟨fun z => (z.2.1,(z.1,z.2.2)),
      (continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩
  let C := intervalConeFamilyDesc F (ContinuousMap.const _ (standardMappingConeApex f))
    (fun s a => T.map_one_left (s,a))
  let U : C(unitInterval × X,StandardMappingCone f) :=
    (standardMappingConeOld f).comp H.toContinuousMap
  exact attachmentPushoutFamilyDesc f intervalConeBase U C (fun s a => (T.map_zero_left (s,a)).symm)

@[simp] theorem mappingConeTargetTailFamily_old {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (u : C(X,X))
    (H : Homotopy u (ContinuousMap.id X)) (s : unitInterval) (x : X) :
    mappingConeTargetTailFamily f u H (s,standardMappingConeOld f x)=standardMappingConeOld f (H (s,x)) := rfl

@[simp] theorem mappingConeTargetTailFamily_cylinder {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (u : C(X,X))
    (H : Homotopy u (ContinuousMap.id X)) (s t : unitInterval) (a : A) :
    mappingConeTargetTailFamily f u H (s,standardMappingConeCone f (intervalConeCylinder (t,a)))=
      mappingConeTargetTailNullhomotopy f u H (t,(s,a)) := rfl

@[simp] theorem mappingConeTargetTailFamily_apex {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (u : C(X,X))
    (H : Homotopy u (ContinuousMap.id X)) (s : unitInterval) :
    mappingConeTargetTailFamily f u H (s,standardMappingConeApex f)=standardMappingConeApex f := rfl

/-- At the initial parameter the cone path is exactly Hf followed by beta. -/
theorem mappingConeTargetTailNullhomotopy_zero {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (u : C(X,X))
    (H : Homotopy u (ContinuousMap.id X)) (t : unitInterval) (a : A) :
    mappingConeTargetTailNullhomotopy f u H (t,(0,a))=
      ((Homotopy.comp (.refl (standardMappingConeOld f)) (mappingConeTargetAttachingHomotopy f u H)).trans
        (standardMappingConeBoundaryHomotopy f)) (t,a) := by
  unfold mappingConeTargetTailNullhomotopy
  simp only [Homotopy.trans_apply]
  split_ifs
  · change standardMappingConeOld f (H (contractConeHeight _ 0,f a))=_
    rw [contractConeHeight_zero_right]
    rfl
  · rfl

/-- At the final parameter only the harmless constant-path prefix remains. -/
theorem mappingConeTargetTailNullhomotopy_one {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (u : C(X,X))
    (H : Homotopy u (ContinuousMap.id X)) (t : unitInterval) (a : A) :
    mappingConeTargetTailNullhomotopy f u H (t,(1,a))=
      ((Homotopy.refl ((standardMappingConeOld f).comp f)).trans
        (standardMappingConeBoundaryHomotopy f)) (t,a) := by
  unfold mappingConeTargetTailNullhomotopy
  simp only [Homotopy.trans_apply]
  split_ifs
  · change standardMappingConeOld f (H (contractConeHeight _ 1,f a))=standardMappingConeOld f (f a)
    rw [contractConeHeight_tip]
    exact congrArg (standardMappingConeOld f) (H.map_one_left (f a))
  · rfl

/-- The tail family supplies the first actual homotopy in the old-target
invariance proof; its endpoint has only a constant cone-path prefix. -/
noncomputable def mappingConeTargetTrianglePrefix {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (u : C(X,X))
    (H : Homotopy u (ContinuousMap.id X)) :
    Homotopy
      ((mappingConeMapOfHomotopy (u.comp f) f (mappingConeTargetAttachingHomotopy f u H)).comp (mappingConeTargetMap f u))
      (mappingConeExtension f (standardMappingConeOld f) (standardMappingConeApex f)
        ((Homotopy.refl ((standardMappingConeOld f).comp f)).trans (standardMappingConeBoundaryHomotopy f))) := by
  refine ⟨mappingConeTargetTailFamily f u H,?_,?_⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl x => exact congrArg (standardMappingConeOld f) (H.map_zero_left x)
    | inr q =>
      refine Quot.inductionOn q ?_
      intro z
      cases z with
      | inl z => exact mappingConeTargetTailNullhomotopy_zero f u H z.1 z.2
      | inr z => cases z;rfl
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl x => exact congrArg (standardMappingConeOld f) (H.map_one_left x)
    | inr q =>
      refine Quot.inductionOn q ?_
      intro z
      cases z with
      | inl z => exact mappingConeTargetTailNullhomotopy_one f u H z.1 z.2
      | inr z => cases z;rfl

/-- Removing the constant-path prefix is a relative path-unit homotopy,
using the already verified mapping-cone path-extension descent. -/
noncomputable def mappingConeTargetTriangleHomotopy {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f : C(A,X)) (u : C(X,X)) (H : Homotopy u (ContinuousMap.id X)) :
    Homotopy
      ((mappingConeMapOfHomotopy (u.comp f) f (mappingConeTargetAttachingHomotopy f u H)).comp (mappingConeTargetMap f u))
      (ContinuousMap.id (StandardMappingCone f)) := by
  let R := homotopyAsPath (standardMappingConeBoundaryHomotopy f)
  let K := mappingConePathExtensionHomotopy f (standardMappingConeOld f) (standardMappingConeApex f)
    (Path.Homotopy.reflTrans R)
  have hP : homotopyAsPath
      ((Homotopy.refl ((standardMappingConeOld f).comp f)).trans (standardMappingConeBoundaryHomotopy f))=
      (Path.refl _).trans R := by
    rw [homotopyAsPath_trans]
    rfl
  have hi : mappingConePathExtension f (standardMappingConeOld f) (standardMappingConeApex f)
      ((Path.refl _).trans R)=
      mappingConeExtension f (standardMappingConeOld f) (standardMappingConeApex f)
        ((Homotopy.refl ((standardMappingConeOld f).comp f)).trans (standardMappingConeBoundaryHomotopy f)) := by
    rw [← hP]
    rfl
  exact (mappingConeTargetTrianglePrefix f u H).trans (K.cast hi (mappingConeExtension_identity f))

/-- A strict cone map induced by an old-target map homotopic to identity is
an actual homotopy equivalence. Only one triangle homotopy is needed because
the attaching-map comparison is already an actual homotopy equivalence. -/
noncomputable def mappingConeTargetHomotopicIdEquiv {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f : C(A,X)) (u : C(X,X)) (H : Homotopy u (ContinuousMap.id X)) :
    StandardMappingCone f ≃ₕ StandardMappingCone (u.comp f) := by
  let c := mappingConeHomotopyEquiv (u.comp f) f (mappingConeTargetAttachingHomotopy f u H)
  let v := mappingConeTargetMap f u
  have hv : (c.toFun.comp v).Homotopic (ContinuousMap.id (StandardMappingCone f)) :=
    ⟨mappingConeTargetTriangleHomotopy f u H⟩
  have h1 : v.Homotopic (c.invFun.comp (c.toFun.comp v)) := by
    simpa only [ContinuousMap.comp_assoc,ContinuousMap.id_comp] using
      (Homotopic.comp c.left_inv (.refl v)).symm
  have h2 : (c.invFun.comp (c.toFun.comp v)).Homotopic c.invFun := by
    simpa only [ContinuousMap.comp_id] using Homotopic.comp (.refl c.invFun) hv
  exact homotopyEquivChangeForward c.symm v (h1.trans h2)

/-- An arbitrary unbased equivalence of old targets induces an actual
mapping-cone equivalence. The forward map is the strict target map. No point
cofibration, pointed rectification or coherence between e's inverse homotopies
is assumed; adjacent composites and two-out-of-six construct its inverse. -/
noncomputable def mappingConeTargetHomotopyEquiv {A X Y : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A,X)) (e : X ≃ₕ Y) : StandardMappingCone f ≃ₕ StandardMappingCone (e.toFun.comp f) := by
  let u := mappingConeTargetMap f e.toFun
  let v := mappingConeTargetMap (e.toFun.comp f) e.invFun
  let w := mappingConeTargetMap (e.invFun.comp (e.toFun.comp f)) e.toFun
  let E := mappingConeTargetHomotopicIdEquiv f (e.invFun.comp e.toFun) (Classical.choice e.left_inv)
  let K := mappingConeTargetHomotopicIdEquiv (e.toFun.comp f) (e.toFun.comp e.invFun) (Classical.choice e.right_inv)
  exact homotopyEquivOfAdjacentComposites u v w E (mappingConeTargetMap_comp f e.toFun e.invFun).symm
    K (mappingConeTargetMap_comp (e.toFun.comp f) e.invFun e.toFun).symm

@[simp] theorem mappingConeTargetHomotopyEquiv_old {A X Y : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A,X)) (e : X ≃ₕ Y) (x : X) :
    mappingConeTargetHomotopyEquiv f e (standardMappingConeOld f x)=
      standardMappingConeOld (e.toFun.comp f) (e x) := rfl

@[simp] theorem mappingConeTargetHomotopyEquiv_apex {A X Y : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A,X)) (e : X ≃ₕ Y) :
    mappingConeTargetHomotopyEquiv f e (standardMappingConeApex f)=
      standardMappingConeApex (e.toFun.comp f) := rfl

/-- If a map on a mapping cone is null on the old stage, it is homotopic to
a map that factors through the quotient suspension. -/
private theorem mappingCone_homotopic_through_suspension {A X Y : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A, X)) (F : C(StandardMappingCone f, Y))
    (hOld : (F.comp (standardMappingConeOld f)).Nullhomotopic) :
    ∃ G : C(StandardMappingCone ((ContinuousMap.const X ()).comp f), Y),
      (G.comp (mappingConeTargetMap f (ContinuousMap.const X ()))).Homotopic F := by
  obtain ⟨p, ⟨H'⟩⟩ := hOld
  let old := F.comp (standardMappingConeOld f)
  let H : Homotopy (ContinuousMap.const X p) old := H'.symm
  let q := F (standardMappingConeApex f)
  let R : Homotopy (old.comp f) (ContinuousMap.const A q) :=
    Homotopy.comp (.refl F) (standardMappingConeBoundaryHomotopy f)
  let Xf : C(unitInterval × A, X) := ⟨fun z => f z.2, f.continuous.comp continuous_snd⟩
  let Hf (t : unitInterval) (a : A) := H (t, f a)
  let jf : C(A, Y) := old.comp f
  let B : C(unitInterval × A, Y) := ⟨fun z => Hf z.1 z.2, H.continuous.comp
    (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩
  let T₀ : Homotopy B (old.comp Xf) :=
    { toFun := fun z => Hf (contractConeHeight z.1 z.2.1) z.2.2
      continuous_toFun := B.continuous.comp
        ((continuous_contractConeHeight.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
      map_zero_left := fun z => by change Hf (contractConeHeight 0 z.1) z.2 = Hf z.1 z.2; rw [contractConeHeight_zero]
      map_one_left := fun z => by
        change Hf (contractConeHeight 1 z.1) z.2 = old (f z.2)
        rw [contractConeHeight_one]
        exact H.map_one_left _ }
  let T := T₀.trans (R.compContinuousMap (⟨Prod.snd, continuous_snd⟩ : C(unitInterval × A, A)))
  let C₀ : C(unitInterval × (unitInterval × A), Y) := T.toContinuousMap.comp
    ⟨fun z => (z.2.1, (z.1, z.2.2)), (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩
  let C := intervalConeFamilyDesc C₀ (ContinuousMap.const _ q) (fun s a => T.map_one_left (s, a))
  let M := attachmentPushoutFamilyDesc f intervalConeBase H.toContinuousMap C
    (fun s a => (T.map_zero_left (s, a)).symm)
  let K : Homotopy (ContinuousMap.const A p) jf :=
    H.compContinuousMap f
  let c := ContinuousMap.const X ()
  let G := mappingConeExtension (c.comp f) (ContinuousMap.const Unit p) q (K.trans R)
  let G' := G.comp (mappingConeTargetMap f c)
  let F' := mappingConeExtension f old q ((Homotopy.refl jf).trans R)
  have hZero (t : unitInterval) (a : A) : T (t, (0, a)) = (K.trans R) (t, a) := by
    change (T₀.trans _) (t, (0, a)) = _
    simp only [Homotopy.trans_apply]
    split_ifs
    · change Hf (contractConeHeight _ 0) a = Hf _ a
      rw [contractConeHeight_zero_right]
    · rfl
  have hOne (t : unitInterval) (a : A) : T (t, (1, a)) = ((Homotopy.refl jf).trans R) (t, a) := by
    change (T₀.trans _) (t, (1, a)) = _
    simp only [Homotopy.trans_apply]
    split_ifs
    · change Hf (contractConeHeight _ 1) a = old (f a)
      rw [contractConeHeight_tip]
      exact H.map_one_left _
    · rfl
  have hG : G'.Homotopic F' := by
    refine ⟨⟨M, ?_, ?_⟩⟩
    · intro x
      refine Quot.inductionOn x ?_
      rintro (x | x)
      · exact H.map_zero_left x
      · refine Quot.inductionOn x ?_
        rintro (⟨s, a⟩ | x)
        · exact hZero s a
        · rfl
    · intro x
      refine Quot.inductionOn x ?_
      rintro (x | x)
      · exact H.map_one_left x
      · refine Quot.inductionOn x ?_
        rintro (⟨s, a⟩ | x)
        · exact hOne s a
        · rfl
  have hFR : mappingConeExtension f old q R = F := by
    rw [← mappingConeExtension_postcompose, mappingConeExtension_identity, ContinuousMap.comp_id]
  have hEnd : F'.Homotopic F := by
    let P := homotopyAsPath R
    let L := mappingConePathExtensionHomotopy f old q (Path.Homotopy.reflTrans P)
    have hL : mappingConePathExtension f old q ((Path.refl jf).trans P) = F' := by
      change mappingConePathExtension f old q ((Path.refl jf).trans (homotopyAsPath R)) = _
      rw [← show homotopyAsPath (Homotopy.refl jf) = Path.refl jf from rfl, ← homotopyAsPath_trans]
      rfl
    exact ⟨L.cast hL (by exact hFR)⟩
  exact ⟨G, hG.trans hEnd⟩

/-- A map on a mapping cone is null if it is null on the old stage and
on the cone together with a contractible subspace through which the
attaching map factors. -/
theorem mappingCone_nullhomotopic_of_old_and_subcone {A D X Y : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace D] [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace D] (b : C(A, D)) (u : C(D, X))
    (F : C(StandardMappingCone (u.comp b), Y))
    (hOld : (F.comp (standardMappingConeOld (u.comp b))).Nullhomotopic)
    (hCore : (F.comp (mappingConeTargetMap b u)).Nullhomotopic) : F.Nullhomotopic := by
  obtain ⟨G, H⟩ := mappingCone_homotopic_through_suspension (u.comp b) F hOld
  let c := ContinuousMap.const X ()
  let e := (ContractibleSpace.hequiv_unit D).some
  let eC := mappingConeTargetHomotopyEquiv b e
  have hCore' : (G.comp eC.toFun).Nullhomotopic := by
    obtain ⟨p, hp⟩ := hCore
    refine ⟨p, ?_⟩
    have H' := H.comp (Homotopic.refl (mappingConeTargetMap b u))
    have R := H'.trans hp
    rw [ContinuousMap.comp_assoc, mappingConeTargetMap_comp] at R
    -- The collapse of the contractible subcone uses the same cone coordinates.
    change (G.comp (mappingConeTargetMap b (c.comp u))).Homotopic (ContinuousMap.const _ p) at R
    exact R
  obtain ⟨p, hp⟩ := hCore'.comp_left eC.invFun
  have hg : G.Homotopic (ContinuousMap.const _ p) :=
    ((Homotopic.refl G).comp eC.right_inv).symm.trans hp
  exact ⟨p, H.symm.trans (hg.comp (Homotopic.refl (mappingConeTargetMap (u.comp b) c)))⟩

section ConeBaseHomotopy

variable {A Y : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace Y]

private noncomputable def coneOverPath {b : C(A, Y)} {y : Y}
    (P : Path b (ContinuousMap.const A y)) : C(IntervalCone A, Y) :=
  intervalConeDesc b y (pathAsHomotopy P)

private noncomputable def coneOverPathFamily {b : C(A, Y)} (c : C(unitInterval, Y))
    (P : ∀ t, Path b (ContinuousMap.const A (c t)))
    (hP : Continuous (fun z : unitInterval × unitInterval => P z.1 z.2)) :
    (coneOverPath (P 0)).HomotopyRel (coneOverPath (P 1)) (Set.range intervalConeBase) := by
  let F : C(unitInterval × (unitInterval × A), Y) :=
    ⟨fun z => P z.1 z.2.1 z.2.2, continuous_eval.comp
      ((hP.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))⟩
  let H := intervalConeFamilyDesc F c
    (fun t a => congrArg (fun f : C(A, Y) => f a) (P t).target)
  refine ⟨⟨H, ?_, ?_⟩, ?_⟩
  · intro q
    refine Quot.inductionOn q ?_
    rintro (⟨s, a⟩ | ⟨⟩) <;> rfl
  · intro q
    refine Quot.inductionOn q ?_
    rintro (⟨s, a⟩ | ⟨⟩) <;> rfl
  · intro t q hq
    obtain ⟨a, rfl⟩ := hq
    exact (congrArg (fun f : C(A, Y) => f a) (P t).source).trans
      (congrArg (fun f : C(A, Y) => f a) (P 0).source).symm

private noncomputable def coneOverPathHomotopy {b : C(A, Y)} {y : Y}
    {P Q : Path b (ContinuousMap.const A y)} (H : P.Homotopy Q) :
    (coneOverPath P).HomotopyRel (coneOverPath Q) (Set.range intervalConeBase) := by
  let K (t : unitInterval) : Path b (ContinuousMap.const A y) :=
    ⟨⟨fun s => H (t, s), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, H.source t, H.target t⟩
  have h0 : K 0 = P := by apply Path.ext; funext s; exact H.toHomotopy.map_zero_left s
  have h1 : K 1 = Q := by apply Path.ext; funext s; exact H.toHomotopy.map_one_left s
  exact (coneOverPathFamily (ContinuousMap.const _ y) K H.continuous).cast
    (congrArg coneOverPath h0) (congrArg coneOverPath h1)

private noncomputable def conePathOfMap (f : C(IntervalCone A, Y)) :
    Path (f.comp intervalConeBase) (ContinuousMap.const A (f (intervalConeApex A))) :=
  homotopyAsPath
    ⟨f.comp intervalConeCylinder, fun _ => rfl, fun a => congrArg f (Quot.sound (IntervalConeRel.tip a))⟩

private theorem coneOverPath_conePathOfMap (f : C(IntervalCone A, Y)) :
    coneOverPath (conePathOfMap f) = f := by
  ext q
  refine Quot.inductionOn q ?_
  rintro (⟨s, a⟩ | ⟨⟩) <;> rfl

private theorem coneOverPath_slideApex {b : C(A, Y)} {x y : Y}
    (P : Path b (ContinuousMap.const A x)) (R : Path x y) :
    (coneOverPath P).HomotopicRel
      (coneOverPath (P.trans (homotopyAsPath R.toHomotopyConst))) (Set.range intervalConeBase) := by
  let Q : Path (ContinuousMap.const A x) (ContinuousMap.const A y) :=
    homotopyAsPath R.toHomotopyConst
  let S (t : unitInterval) : Path (ContinuousMap.const A x) (ContinuousMap.const A (R t)) :=
    ⟨⟨fun s => Q.extend ((t : ℝ) * (s : ℝ)), Q.continuous_extend.comp (continuous_const.mul continuous_subtype_val)⟩,
      by simp, by
        change Q.extend ((t : ℝ) * (1 : ℝ)) = _
        rw [mul_one, Q.extend_extends']
        rfl⟩
  have hS : Continuous (fun z : unitInterval × unitInterval => S z.1 z.2) :=
    Q.continuous_extend.comp ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
  have h := coneOverPathFamily R.toContinuousMap (fun t => P.trans (S t))
    (Path.trans_continuous_family (fun _ : unitInterval => P) (P.continuous.comp continuous_snd) S hS)
  have h0 : coneOverPath (P.trans (S 0)) = coneOverPath (P.trans (Path.refl (ContinuousMap.const A x))) := by
    apply ContinuousMap.ext
    intro q
    refine Quot.inductionOn q ?_
    rintro (⟨s, a⟩ | ⟨⟩)
    · change (P.trans (S 0) s) a = (P.trans (Path.refl (ContinuousMap.const A x)) s) a
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rfl
      · have he : S 0 = (Path.refl (ContinuousMap.const A x)).cast rfl
              (congrArg (ContinuousMap.const A) R.source) := by
          apply Path.ext
          funext t
          change Q.extend ((0 : ℝ) * (t : ℝ)) = _
          simp
        rw [he]
        rfl
    · exact R.source
  have h1 : coneOverPath (P.trans (S 1)) = coneOverPath (P.trans Q) := by
    apply ContinuousMap.ext
    intro q
    refine Quot.inductionOn q ?_
    rintro (⟨s, a⟩ | ⟨⟩)
    · change (P.trans (S 1) s) a = (P.trans Q s) a
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rfl
      · have he : S 1 = Q.cast rfl (congrArg (ContinuousMap.const A) R.target) := by
          apply Path.ext
          funext t
          change Q.extend ((1 : ℝ) * (t : ℝ)) = _
          rw [one_mul, Q.extend_extends']
          rfl
        rw [he]
        rfl
    · exact R.target
  exact ⟨(coneOverPathHomotopy (Path.Homotopy.transRefl P)).symm.trans (h.cast h0 h1)⟩

/-- Two maps of a cone into a contractible space are homotopic relative to
the base whenever they agree on the base. -/
theorem intervalCone_homotopicRel_of_contractible [ContractibleSpace Y]
    (f g : C(IntervalCone A, Y)) (h : f.comp intervalConeBase = g.comp intervalConeBase) :
    f.HomotopicRel g (Set.range intervalConeBase) := by
  obtain ⟨p, ⟨H⟩⟩ := id_nullhomotopic Y
  let B : C(A, Y) := ContinuousMap.const A p
  let J : Homotopy (ContinuousMap.id C(A, Y)) (ContinuousMap.const _ B) :=
    ⟨⟨fun z => (H.curry z.1).comp z.2,
        continuous_of_continuous_uncurry _ (H.continuous.comp
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))⟩,
      by intro f; simp [H.curry_zero],
      by intro f; simp [B, H.curry_one]⟩
  let : ContractibleSpace C(A, Y) := (contractible_iff_id_nullhomotopic _).mpr ⟨B, ⟨J⟩⟩
  let R := H.evalAt (f (intervalConeApex A))
  let S := H.evalAt (g (intervalConeApex A))
  let P := conePathOfMap f
  let Q : Path (f.comp intervalConeBase) (ContinuousMap.const A (g (intervalConeApex A))) :=
    (conePathOfMap g).cast h rfl
  have hQ : coneOverPath Q = g := by
    apply ContinuousMap.ext
    intro q
    refine Quot.inductionOn q ?_
    rintro (⟨s, a⟩ | ⟨⟩) <;> rfl
  have hf := coneOverPath_slideApex P R
  have hg := coneOverPath_slideApex Q S
  rw [coneOverPath_conePathOfMap] at hf
  rw [hQ] at hg
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic
    (P.trans (homotopyAsPath R.toHomotopyConst)) (Q.trans (homotopyAsPath S.toHomotopyConst))
  exact hf.trans (ContinuousMap.HomotopicRel.trans ⟨coneOverPathHomotopy K⟩ hg.symm)

end ConeBaseHomotopy

section ConeExchange

variable {A B W X : Type*}
  [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace B] [LocallyCompactSpace B]
  [TopologicalSpace W] [TopologicalSpace X]

omit [LocallyCompactSpace A] in
private theorem coneExtension_exists {Y : Type*} [TopologicalSpace Y] [ContractibleSpace Y]
    (b : C(A, Y)) : ∃ f : C(IntervalCone A, Y), f.comp intervalConeBase = b := by
  obtain ⟨p, ⟨H⟩⟩ := (id_nullhomotopic Y).comp_left b
  refine ⟨intervalConeDesc b p H, ?_⟩
  ext x
  exact H.map_zero_left x

private noncomputable def mappingConePieceMap (a : C(A, W)) (b : C(B, W)) (u : C(W, X))
    (f : C(IntervalCone A, StandardMappingCone b))
    (hf : f.comp intervalConeBase = (standardMappingConeOld b).comp a) :
    C(StandardMappingCone (u.comp a), StandardMappingCone (u.comp b)) :=
  attachmentPushoutMap (u.comp a) intervalConeBase (standardMappingConeOld (u.comp b))
    ((mappingConeTargetMap b u).comp f) (by
      ext z
      exact congrArg (mappingConeTargetMap b u) (congrArg (fun m => m z) hf).symm)

omit [LocallyCompactSpace B] in
private theorem mappingConePieceMap_comp_homotopic (a : C(A, W)) (b : C(B, W)) (u : C(W, X))
    [ContractibleSpace (StandardMappingCone a)]
    (f : C(IntervalCone A, StandardMappingCone b))
    (hf : f.comp intervalConeBase = (standardMappingConeOld b).comp a)
    (g : C(IntervalCone B, StandardMappingCone a))
    (hg : g.comp intervalConeBase = (standardMappingConeOld a).comp b) :
    ((mappingConePieceMap b a u g hg).comp (mappingConePieceMap a b u f hf)).Homotopic
      (ContinuousMap.id (StandardMappingCone (u.comp a))) := by
  let k := attachmentPushoutMap b intervalConeBase (standardMappingConeOld a) g hg.symm
  have he : (k.comp f).comp intervalConeBase = (standardMappingConeCone a).comp intervalConeBase := by
    ext x
    change k (f (intervalConeBase x)) = standardMappingConeCone a (intervalConeBase x)
    rw [show f (intervalConeBase x) = standardMappingConeOld b (a x) from congrArg (fun m => m x) hf]
    exact Quot.sound (AttachmentGlue.glue x)
  obtain ⟨H⟩ := intervalCone_homotopicRel_of_contractible (k.comp f) (standardMappingConeCone a) he
  let j := mappingConeTargetMap a u
  let L : C(unitInterval × X, StandardMappingCone (u.comp a)) :=
    (standardMappingConeOld (u.comp a)).comp ContinuousMap.snd
  let R : C(unitInterval × IntervalCone A, StandardMappingCone (u.comp a)) :=
    j.comp H.toContinuousMap
  have hbase (t : unitInterval) (x : A) : L (t, (u.comp a) x) = R (t, intervalConeBase x) := by
    change j (standardMappingConeOld a (a x)) = j (H (t, intervalConeBase x))
    rw [H.eq_snd t (Set.mem_range_self x)]
    exact congrArg j (Quot.sound (AttachmentGlue.glue x))
  refine ⟨⟨attachmentPushoutFamilyDesc (u.comp a) intervalConeBase L R hbase, ?_, ?_⟩⟩
  · intro z
    refine Quot.inductionOn z ?_
    rintro (z | z)
    · rfl
    · change j (H (0, z)) = mappingConePieceMap b a u g hg ((mappingConeTargetMap b u) (f z))
      rw [show H (0, z) = k (f z) from H.toHomotopy.map_zero_left z]
      refine Quot.inductionOn (f z) ?_
      rintro (_ | _) <;> rfl
  · intro z
    refine Quot.inductionOn z ?_
    rintro (z | z)
    · rfl
    · change j (H (1, z)) = standardMappingConeCone (u.comp a) z
      rw [show H (1, z) = standardMappingConeCone a z from H.toHomotopy.map_one_left z]
      rfl

/-- Two attachments to the same space are homotopy equivalent if their
attaching maps factor through a common space where both cones are
contractible. The comparison fixes the original space. -/
theorem mappingCone_swap_of_contractible (a : C(A, W)) (b : C(B, W)) (u : C(W, X))
    [ContractibleSpace (StandardMappingCone a)] [ContractibleSpace (StandardMappingCone b)] :
    Nonempty (StandardMappingCone (u.comp a) ≃ₕ StandardMappingCone (u.comp b)) := by
  obtain ⟨f, hf⟩ := coneExtension_exists ((standardMappingConeOld b).comp a)
  obtain ⟨g, hg⟩ := coneExtension_exists ((standardMappingConeOld a).comp b)
  exact ⟨⟨mappingConePieceMap a b u f hf, mappingConePieceMap b a u g hg,
    mappingConePieceMap_comp_homotopic a b u f hf g hg,
    mappingConePieceMap_comp_homotopic b a u g hg f hf⟩⟩

end ConeExchange

end DaisyRips
