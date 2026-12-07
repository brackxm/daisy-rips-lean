/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.MappingConeEquiv

open ContinuousMap

namespace DaisyRips

/-- The unreduced suspension as a standard cone with its base collapsed to
one pole; the independent apex supplies the other pole even for an empty base. -/
abbrev ConeSuspension (A : Type*) [TopologicalSpace A] :=
  StandardMappingCone (ContinuousMap.const A ())

noncomputable def coneSuspensionSouth (A : Type*) [TopologicalSpace A] : ConeSuspension A :=
  standardMappingConeOld (ContinuousMap.const A ()) ()

noncomputable def coneSuspensionNorth (A : Type*) [TopologicalSpace A] : ConeSuspension A :=
  standardMappingConeApex (ContinuousMap.const A ())

/-- The pointed wedge identifies exactly the two specified points. -/
abbrev PointedWedge {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : X) (q : Y) :=
  AttachmentPushout (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)

/-- Forward quotient map from the mapping cone of a constant map to the pointed wedge. -/
noncomputable def constantConeToWedge (A X : Type*) [TopologicalSpace A] [TopologicalSpace X] (p : X) :
    C(StandardMappingCone (ContinuousMap.const A p), PointedWedge p (coneSuspensionSouth A)) := by
  let i := ContinuousMap.const Unit p
  let j := ContinuousMap.const Unit (coneSuspensionSouth A)
  let l := attachmentPushoutInl i j
  let r := attachmentPushoutInr i j
  exact attachmentPushoutMap (ContinuousMap.const A p) intervalConeBase l
    (r.comp (standardMappingConeCone (ContinuousMap.const A ()))) (by
      ext a
      have hw := congrArg (fun f => f ()) (attachmentPushout_boundary_commutes i j)
      have hs := congrArg (fun f => f a)
        (attachmentPushout_boundary_commutes (ContinuousMap.const A ()) intervalConeBase)
      exact hw.trans (congrArg r hs))

/-- The suspension maps into the constant mapping cone, sending its south pole
to the specified old-stage point and its north pole to the cone apex. -/
noncomputable def suspensionToConstantCone (A X : Type*) [TopologicalSpace A] [TopologicalSpace X] (p : X) :
    C(ConeSuspension A, StandardMappingCone (ContinuousMap.const A p)) :=
  attachmentPushoutMap (ContinuousMap.const A ()) intervalConeBase
    (ContinuousMap.const Unit (standardMappingConeOld (ContinuousMap.const A p) p))
    (standardMappingConeCone (ContinuousMap.const A p)) (by
      ext a
      exact Quot.sound (AttachmentGlue.glue a))

noncomputable def wedgeToConstantCone (A X : Type*) [TopologicalSpace A] [TopologicalSpace X] (p : X) :
    C(PointedWedge p (coneSuspensionSouth A), StandardMappingCone (ContinuousMap.const A p)) :=
  attachmentPushoutMap (ContinuousMap.const Unit p)
    (ContinuousMap.const Unit (coneSuspensionSouth A))
    (standardMappingConeOld (ContinuousMap.const A p)) (suspensionToConstantCone A X p) (by
      ext u
      cases u
      rfl)

theorem constantConeToWedge_leftInverse (A X : Type*) [TopologicalSpace A] [TopologicalSpace X] (p : X) :
    (wedgeToConstantCone A X p).comp (constantConeToWedge A X p) =
      ContinuousMap.id (StandardMappingCone (ContinuousMap.const A p)) := by
  apply attachmentPushout_hom_ext (ContinuousMap.const A p) intervalConeBase
  · rfl
  · rfl

theorem constantConeToWedge_rightInverse (A X : Type*) [TopologicalSpace A] [TopologicalSpace X] (p : X) :
    (constantConeToWedge A X p).comp (wedgeToConstantCone A X p) =
      ContinuousMap.id (PointedWedge p (coneSuspensionSouth A)) := by
  apply attachmentPushout_hom_ext (ContinuousMap.const Unit p)
    (ContinuousMap.const Unit (coneSuspensionSouth A))
  · rfl
  · ext q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl u =>
      cases u
      exact Quot.sound (AttachmentGlue.glue ())
    | inr q => rfl

/-- The constant mapping cone is actually homeomorphic to the pointed wedge
with the unreduced suspension, for arbitrary spaces and empty boundaries. -/
noncomputable def constantMappingConeWedgeHomeomorph
    (A X : Type*) [TopologicalSpace A] [TopologicalSpace X] (p : X) :
    StandardMappingCone (ContinuousMap.const A p) ≃ₜ PointedWedge p (coneSuspensionSouth A) where
  toFun := constantConeToWedge A X p
  invFun := wedgeToConstantCone A X p
  left_inv x := congrArg (fun f => f x) (constantConeToWedge_leftInverse A X p)
  right_inv x := congrArg (fun f => f x) (constantConeToWedge_rightInverse A X p)
  continuous_toFun := (constantConeToWedge A X p).continuous
  continuous_invFun := (wedgeToConstantCone A X p).continuous

/-- Null attaching maps split off the unreduced suspension, with a specified
old-stage basepoint and an explicit nullhomotopy. -/
noncomputable def mappingConeNullHomotopyEquiv
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f : C(A, X)) (p : X) (H : Homotopy f (ContinuousMap.const A p)) :
    StandardMappingCone f ≃ₕ PointedWedge p (coneSuspensionSouth A) :=
  (mappingConeHomotopyEquiv f (ContinuousMap.const A p) H).trans
    (constantMappingConeWedgeHomeomorph A X p).toHomotopyEquiv

/-- The splitting preserves the actual old-stage map pointwise. -/
theorem mappingConeNullHomotopyEquiv_old
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f : C(A, X)) (p : X) (H : Homotopy f (ContinuousMap.const A p)) (x : X) :
    mappingConeNullHomotopyEquiv f p H (standardMappingConeOld f x) =
      attachmentPushoutInl (ContinuousMap.const Unit p)
        (ContinuousMap.const Unit (coneSuspensionSouth A)) x := rfl

theorem mappingCone_splits_of_nullhomotopic
    {A X : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f : C(A, X)) (hf : f.Nullhomotopic) :
    ∃ p : X, Nonempty (StandardMappingCone f ≃ₕ PointedWedge p (coneSuspensionSouth A)) := by
  obtain ⟨p, ⟨H⟩⟩ := hf
  exact ⟨p, ⟨mappingConeNullHomotopyEquiv f p H⟩⟩

/-- The actual finite graph vertex attachment splits whenever its actual
neighborhood inclusion has the displayed nullhomotopy. -/
noncomputable def graphAttachmentNullHomotopyEquiv
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (p : geometricRealization (cliqueComplex G))
    (H : Homotopy (inducedCliqueRealizationInclusion G N) (ContinuousMap.const _ p)) :
    geometricRealization (cliqueComplex (attachVertexGraph G N)) ≃ₕ
      PointedWedge p (coneSuspensionSouth (geometricRealization (cliqueComplex (G.induce N)))) :=
  (graphStandardMappingConeHomeomorph G N).symm.toHomotopyEquiv.trans
    (mappingConeNullHomotopyEquiv (inducedCliqueRealizationInclusion G N) p H)

theorem graphAttachmentNullHomotopyEquiv_old
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (p : geometricRealization (cliqueComplex G))
    (H : Homotopy (inducedCliqueRealizationInclusion G N) (ContinuousMap.const _ p))
    (x : geometricRealization (cliqueComplex G)) :
    graphAttachmentNullHomotopyEquiv G N p H (attachOldRealizationInclusion G N x) =
      attachmentPushoutInl (ContinuousMap.const Unit p)
        (ContinuousMap.const Unit (coneSuspensionSouth (geometricRealization (cliqueComplex (G.induce N))))) x := by
  change mappingConeNullHomotopyEquiv (inducedCliqueRealizationInclusion G N) p H
    ((graphStandardMappingConeHomeomorph G N).symm (attachOldRealizationInclusion G N x)) = _
  rw [← graphStandardMappingConeHomeomorph_old G N x, Homeomorph.symm_apply_apply]
  exact mappingConeNullHomotopyEquiv_old _ _ _ _

theorem graphAttachment_splits_of_nullhomotopic
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (hf : (inducedCliqueRealizationInclusion G N).Nullhomotopic) :
    ∃ p : geometricRealization (cliqueComplex G),
      Nonempty (geometricRealization (cliqueComplex (attachVertexGraph G N)) ≃ₕ
        PointedWedge p (coneSuspensionSouth (geometricRealization (cliqueComplex (G.induce N))))) := by
  obtain ⟨p, ⟨H⟩⟩ := hf
  exact ⟨p, ⟨graphAttachmentNullHomotopyEquiv G N p H⟩⟩

/-- The unreduced suspension of an empty boundary consists of two poles. -/
noncomputable def coneSuspensionEmptyHomeomorph
    (A : Type*) [TopologicalSpace A] [IsEmpty A] : ConeSuspension A ≃ₜ Unit ⊕ Unit :=
  (attachmentPushoutEmptyBoundaryHomeomorph (ContinuousMap.const A ()) intervalConeBase).trans
    (Homeomorph.sumCongr (Homeomorph.refl Unit) (intervalConeEmptyHomeomorph A))

/-- The existing model-nullhomotopy reduction now feeds the fully proved
attachment splitting; the model assumptions remain explicit. -/
theorem graphAttachment_splits_of_models
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (eN : geometricRealization (cliqueComplex (G.induce N)) ≃ₕ A)
    (eG : geometricRealization (cliqueComplex G) ≃ₕ B)
    (hAB : ∀ g : C(A, B), g.Nullhomotopic) :
    ∃ p : geometricRealization (cliqueComplex G),
      Nonempty (geometricRealization (cliqueComplex (attachVertexGraph G N)) ≃ₕ
        PointedWedge p (coneSuspensionSouth (geometricRealization (cliqueComplex (G.induce N))))) :=
  graphAttachment_splits_of_nullhomotopic G N
    (inducedCliqueRealizationInclusion_nullhomotopic_of_models G N eN eG hAB)

end DaisyRips
