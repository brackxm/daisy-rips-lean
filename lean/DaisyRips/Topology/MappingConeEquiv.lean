/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.MappingConeHomotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

open ContinuousMap Topology

namespace DaisyRips

/-- Continuous families descend through a quotient when the parameter is locally compact. -/
noncomputable def quotientFamilyLift
    {T Z Y : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace Z] [TopologicalSpace Y] (r : Z → Z → Prop)
    (F : C(T × Z, Y)) (h : ∀ t z z', r z z' → F (t, z) = F (t, z')) :
    C(T × Quot r, Y) where
  toFun p := Quot.lift (fun z => F (p.1, z)) (h p.1) p.2
  continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_right F.continuous

/-- Assemble the two pieces of a continuous family on a disjoint sum. -/
noncomputable def sumFamily
    {T Z W Y : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    [TopologicalSpace W] [TopologicalSpace Y]
    (F : C(T × Z, Y)) (G : C(T × W, Y)) : C(T × (Z ⊕ W), Y) where
  toFun p := Sum.elim F G (Homeomorph.prodSumDistrib p)
  continuous_toFun := (F.continuous.sumElim G.continuous).comp Homeomorph.prodSumDistrib.continuous

/-- A parameterized cone map, with the apex condition proved uniformly. -/
noncomputable def intervalConeFamilyDesc
    {T A Y : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace A] [TopologicalSpace Y]
    (F : C(T × (unitInterval × A), Y)) (p : C(T, Y))
    (htip : ∀ t a, F (t, (1, a)) = p t) : C(T × IntervalCone A, Y) :=
  quotientFamilyLift (IntervalConeRel A)
    (sumFamily F ⟨fun z => p z.1, p.continuous.comp continuous_fst⟩) (by
      intro t z z' h
      cases h with
      | tip a => exact htip t a)

/-- A parameterized attachment map, with agreement proved on the whole boundary family. -/
noncomputable def attachmentPushoutFamilyDesc
    {T A X C Y : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace Y]
    (i : C(A, X)) (j : C(A, C)) (U : C(T × X, Y)) (V : C(T × C, Y))
    (hbase : ∀ t a, U (t, i a) = V (t, j a)) : C(T × AttachmentPushout i j, Y) :=
  quotientFamilyLift (AttachmentGlue i j) (sumFamily U V) (by
    intro t z z' h
    cases h with
    | glue a => exact hbase t a)

/-- Regard a homotopy as a path in the compact-open continuous-map space. -/
noncomputable def homotopyAsPath
    {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    {f g : C(A, Y)} (H : Homotopy f g) : Path f g where
  toContinuousMap := H.curry
  source' := H.curry_zero
  target' := H.curry_one

/-- Evaluate a path of maps as a homotopy; local compactness justifies joint continuity. -/
noncomputable def pathAsHomotopy
    {A Y : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace Y]
    {f g : C(A, Y)} (P : Path f g) : Homotopy f g where
  toFun p := P p.1 p.2
  continuous_toFun := continuous_eval.comp (P.continuous.prodMap continuous_id)
  map_zero_left a := congrArg (fun f => f a) P.source
  map_one_left a := congrArg (fun f => f a) P.target

/-- A nullhomotopy extends a map across its standard mapping cone. -/
noncomputable def mappingConeExtension
    {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A, X)) (u : C(X, Y)) (p : Y)
    (H : Homotopy (u.comp f) (ContinuousMap.const A p)) : C(StandardMappingCone f, Y) :=
  attachmentPushoutMap f intervalConeBase u (intervalConeDesc _ p H) (by
    ext a
    exact (H.map_zero_left a).symm)

/-- A path of maps gives the same cone extension after uncurrying. -/
noncomputable def mappingConePathExtension
    {A X Y : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A, X)) (u : C(X, Y)) (p : Y)
    (P : Path (u.comp f) (ContinuousMap.const A p)) : C(StandardMappingCone f, Y) :=
  mappingConeExtension f u p (pathAsHomotopy P)

/-- A relative path homotopy of nullhomotopies descends to an actual homotopy
of cone extensions, uniformly fixing both the old-stage map and the apex. -/
noncomputable def mappingConePathExtensionHomotopy
    {A X Y : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A, X)) (u : C(X, Y)) (p : Y)
    {P Q : Path (u.comp f) (ContinuousMap.const A p)} (K : P.Homotopy Q) :
    Homotopy (mappingConePathExtension f u p P) (mappingConePathExtension f u p Q) := by
  let F : C(unitInterval × (unitInterval × A), Y) :=
    ⟨fun z => K (z.1, z.2.1) z.2.2,
      continuous_eval.comp
        ((K.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))⟩
  let c : C(unitInterval × IntervalCone A, Y) :=
    intervalConeFamilyDesc F (ContinuousMap.const _ p) (by intro t a; exact congrArg (fun f => f a) (K.target t))
  let d : C(unitInterval × StandardMappingCone f, Y) :=
    attachmentPushoutFamilyDesc f intervalConeBase
      ⟨fun z => u z.2, u.continuous.comp continuous_snd⟩ c (by
        intro t a
        exact (congrArg (fun f => f a) (K.source t)).symm)
  refine ⟨d, ?_, ?_⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl x => rfl
    | inr q =>
      refine Quot.inductionOn q ?_
      intro z
      cases z with
      | inl z => exact congrArg (fun f => f z.2) (K.toHomotopy.map_zero_left z.1)
      | inr z => rfl
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl x => rfl
    | inr q =>
      refine Quot.inductionOn q ?_
      intro z
      cases z with
      | inl z => exact congrArg (fun f => f z.2) (K.toHomotopy.map_one_left z.1)
      | inr z => rfl

/-- The extension homotopy fixes the old-stage image at every parameter. -/
theorem mappingConePathExtensionHomotopy_old
    {A X Y : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A, X)) (u : C(X, Y)) (p : Y)
    {P Q : Path (u.comp f) (ContinuousMap.const A p)} (K : P.Homotopy Q)
    (t : unitInterval) (x : X) :
    mappingConePathExtensionHomotopy f u p K (t, standardMappingConeOld f x) = u x := rfl

theorem mappingConePathExtensionHomotopy_apex
    {A X Y : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A, X)) (u : C(X, Y)) (p : Y)
    {P Q : Path (u.comp f) (ContinuousMap.const A p)} (K : P.Homotopy Q)
    (t : unitInterval) :
    mappingConePathExtensionHomotopy f u p K (t, standardMappingConeApex f) = p := rfl

/-- Currying respects reversal of homotopies. -/
theorem homotopyAsPath_symm
    {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    {f g : C(A, Y)} (H : Homotopy f g) : homotopyAsPath H.symm = (homotopyAsPath H).symm := by
  ext t a
  rfl

/-- Currying respects concatenation of homotopies. -/
theorem homotopyAsPath_trans
    {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    {f g h : C(A, Y)} (H : Homotopy f g) (K : Homotopy g h) :
    homotopyAsPath (H.trans K) = (homotopyAsPath H).trans (homotopyAsPath K) := by
  ext t a
  change (H.trans K) (t, a) = ((homotopyAsPath H).trans (homotopyAsPath K) t) a
  rw [Homotopy.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- Postcomposition distributes over homotopy concatenation. -/
theorem homotopy_postcomp_trans
    {A Y Z : Type*} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace Z]
    {f g h : C(A, Y)} (H : Homotopy f g) (K : Homotopy g h) (v : C(Y, Z)) :
    Homotopy.comp (.refl v) (H.trans K) =
      (Homotopy.comp (.refl v) H).trans (Homotopy.comp (.refl v) K) := by
  ext z : 1
  rcases z with ⟨t, a⟩
  simp only [Homotopy.comp_apply, Homotopy.refl_apply, Homotopy.trans_apply]
  split_ifs <;> rfl

/-- Extension is natural under postcomposition. -/
theorem mappingConeExtension_postcompose
    {A X Y Z : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(A, X)) (u : C(X, Y)) (p : Y)
    (H : Homotopy (u.comp f) (ContinuousMap.const A p)) (v : C(Y, Z)) :
    v.comp (mappingConeExtension f u p H) =
      mappingConeExtension f (v.comp u) (v p) (Homotopy.comp (.refl v) H) := by
  ext q
  refine Quot.inductionOn q ?_
  intro z
  cases z with
  | inl x => rfl
  | inr q =>
    refine Quot.inductionOn q ?_
    intro z
    cases z <;> rfl

/-- Extending the canonical cone boundary homotopy is the identity. -/
theorem mappingConeExtension_identity
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] (f : C(A, X)) :
    mappingConeExtension f (standardMappingConeOld f) (standardMappingConeApex f)
      (standardMappingConeBoundaryHomotopy f) = ContinuousMap.id (StandardMappingCone f) := by
  ext q
  refine Quot.inductionOn q ?_
  intro z
  cases z with
  | inl x => rfl
  | inr q =>
    refine Quot.inductionOn q ?_
    intro z
    cases z <;> rfl

theorem mappingConeMapOfHomotopy_asExtension
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (f g : C(A, X)) (H : Homotopy f g) :
    mappingConeMapOfHomotopy f g H = mappingConeExtension f (standardMappingConeOld g)
      (standardMappingConeApex g)
      ((Homotopy.comp (.refl (standardMappingConeOld g)) H).trans (standardMappingConeBoundaryHomotopy g)) := rfl

/-- The composite comparison traverses H and its reverse before entering the original cone. -/
theorem mappingCone_reverse_boundary
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (f g : C(A, X)) (H : Homotopy f g) :
    Homotopy.comp (.refl (mappingConeMapOfHomotopy g f H.symm))
      ((Homotopy.comp (.refl (standardMappingConeOld g)) H).trans (standardMappingConeBoundaryHomotopy g)) =
      (Homotopy.comp (.refl (standardMappingConeOld f)) H).trans
        ((Homotopy.comp (.refl (standardMappingConeOld f)) H.symm).trans (standardMappingConeBoundaryHomotopy f)) := by
  rw [homotopy_postcomp_trans]
  rfl

/-- The standard relative cancellation in a path space. -/
noncomputable def pathCancelForwardReverse
    {Y : Type*} [TopologicalSpace Y] {a b c : Y} (P : Path a b) (R : Path a c) :
    (P.trans (P.symm.trans R)).Homotopy R :=
  ((Path.Homotopy.transAssoc P P.symm R).symm.trans
    ((Path.Homotopy.reflTransSymm P).symm.hcomp (Path.Homotopy.refl R))).trans
      (Path.Homotopy.reflTrans R)

/-- Exact path-space description of the composite of the existing comparisons. -/
theorem mappingCone_comparison_composite_extension
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f g : C(A, X)) (H : Homotopy f g) :
    let P := homotopyAsPath (Homotopy.comp (.refl (standardMappingConeOld f)) H)
    let R := homotopyAsPath (standardMappingConeBoundaryHomotopy f)
    (mappingConeMapOfHomotopy g f H.symm).comp (mappingConeMapOfHomotopy f g H) =
      mappingConePathExtension f (standardMappingConeOld f) (standardMappingConeApex f)
        (P.trans (P.symm.trans R)) := by
  dsimp only
  rw [mappingConeMapOfHomotopy_asExtension f g H, mappingConeExtension_postcompose,
    mappingCone_reverse_boundary]
  have hp :
      homotopyAsPath
        ((Homotopy.comp (.refl (standardMappingConeOld f)) H).trans
          ((Homotopy.comp (.refl (standardMappingConeOld f)) H.symm).trans (standardMappingConeBoundaryHomotopy f))) =
      (homotopyAsPath (Homotopy.comp (.refl (standardMappingConeOld f)) H)).trans
        ((homotopyAsPath (Homotopy.comp (.refl (standardMappingConeOld f)) H)).symm.trans
          (homotopyAsPath (standardMappingConeBoundaryHomotopy f))) := by
    rw [homotopyAsPath_trans, homotopyAsPath_trans]
    rfl
  rw [← hp]
  rfl

/-- The reverse comparison followed by the forward comparison is homotopic
to identity, with an actual uniformly descended cancellation homotopy. -/
noncomputable def mappingConeComparisonLeftHomotopy
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f g : C(A, X)) (H : Homotopy f g) :
    Homotopy ((mappingConeMapOfHomotopy g f H.symm).comp (mappingConeMapOfHomotopy f g H))
      (ContinuousMap.id (StandardMappingCone f)) := by
  let P := homotopyAsPath (Homotopy.comp (.refl (standardMappingConeOld f)) H)
  let R := homotopyAsPath (standardMappingConeBoundaryHomotopy f)
  let K := mappingConePathExtensionHomotopy f (standardMappingConeOld f) (standardMappingConeApex f)
    (pathCancelForwardReverse P R)
  exact K.cast (mappingCone_comparison_composite_extension f g H).symm
    (mappingConeExtension_identity f)

/-- The left inverse homotopy fixes the entire old stage at every parameter. -/
theorem mappingConeComparisonLeftHomotopy_old
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f g : C(A, X)) (H : Homotopy f g) (t : unitInterval) (x : X) :
    mappingConeComparisonLeftHomotopy f g H (t, standardMappingConeOld f x) = standardMappingConeOld f x := rfl

theorem mappingConeComparisonLeftHomotopy_apex
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f g : C(A, X)) (H : Homotopy f g) (t : unitInterval) :
    mappingConeComparisonLeftHomotopy f g H (t, standardMappingConeApex f) = standardMappingConeApex f := rfl

/-- The forward comparison followed by the reverse is homotopic to identity. -/
noncomputable def mappingConeComparisonRightHomotopy
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f g : C(A, X)) (H : Homotopy f g) :
    Homotopy ((mappingConeMapOfHomotopy f g H).comp (mappingConeMapOfHomotopy g f H.symm))
      (ContinuousMap.id (StandardMappingCone g)) :=
  (mappingConeComparisonLeftHomotopy g f H.symm).cast (by simp only [Homotopy.symm_symm]) rfl

theorem mappingConeComparisonRightHomotopy_old
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f g : C(A, X)) (H : Homotopy f g) (t : unitInterval) (x : X) :
    mappingConeComparisonRightHomotopy f g H (t, standardMappingConeOld g x) = standardMappingConeOld g x := rfl

theorem mappingConeComparisonRightHomotopy_apex
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f g : C(A, X)) (H : Homotopy f g) (t : unitInterval) :
    mappingConeComparisonRightHomotopy f g H (t, standardMappingConeApex g) = standardMappingConeApex g := rfl

/-- Both comparisons are actual homotopy inverses for locally compact boundary spaces. -/
noncomputable def mappingConeHomotopyEquiv
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f g : C(A, X)) (H : Homotopy f g) : StandardMappingCone f ≃ₕ StandardMappingCone g where
  toFun := mappingConeMapOfHomotopy f g H
  invFun := mappingConeMapOfHomotopy g f H.symm
  left_inv := ⟨mappingConeComparisonLeftHomotopy f g H⟩
  right_inv := ⟨mappingConeComparisonRightHomotopy f g H⟩

theorem mappingCone_homotopyInvariant
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f g : C(A, X)) (hfg : f.Homotopic g) : Nonempty (StandardMappingCone f ≃ₕ StandardMappingCone g) := by
  obtain ⟨H⟩ := hfg
  exact ⟨mappingConeHomotopyEquiv f g H⟩

end DaisyRips
