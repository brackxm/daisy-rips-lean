/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.IntervalCone

open ContinuousMap

namespace DaisyRips

/-- The actual old-stage inclusion in the standard mapping cone. -/
noncomputable def standardMappingConeOld {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A, X)) : C(X, StandardMappingCone f) :=
  attachmentPushoutInl f intervalConeBase

/-- The actual cone-piece inclusion in the standard mapping cone. -/
noncomputable def standardMappingConeCone {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A, X)) :
    C(IntervalCone A, StandardMappingCone f) :=
  attachmentPushoutInr f intervalConeBase

noncomputable def standardMappingConeApex {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A, X)) : StandardMappingCone f :=
  standardMappingConeCone f (intervalConeApex A)

/-- The attaching map becomes explicitly nullhomotopic in its own mapping cone. -/
noncomputable def standardMappingConeBoundaryHomotopy {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A, X)) :
    Homotopy ((standardMappingConeOld f).comp f)
      (ContinuousMap.const A (standardMappingConeApex f)) where
  toFun z := standardMappingConeCone f (intervalConeCylinder (z.1, z.2))
  continuous_toFun := (standardMappingConeCone f).continuous.comp intervalConeCylinder.continuous
  map_zero_left a := (Quot.sound (AttachmentGlue.glue a)).symm
  map_one_left a := congrArg (standardMappingConeCone f) (Quot.sound (IntervalConeRel.tip a))

/-- A specified homotopy of attaching maps induces an actual continuous
comparison of their mapping cones. No inverse-homotopy claim is built into this definition. -/
noncomputable def mappingConeMapOfHomotopy {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f g : C(A, X)) (H : Homotopy f g) :
    C(StandardMappingCone f, StandardMappingCone g) := by
  let h₀ := Homotopy.comp (.refl (standardMappingConeOld g)) H
  let h := h₀.trans (standardMappingConeBoundaryHomotopy g)
  let v := intervalConeDesc ((standardMappingConeOld g).comp f) (standardMappingConeApex g) h
  exact attachmentPushoutMap f intervalConeBase (standardMappingConeOld g) v (by
    ext a
    exact (h.map_zero_left a).symm)

/-- The induced comparison preserves the entire old stage pointwise. -/
theorem mappingConeMapOfHomotopy_old {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f g : C(A, X)) (H : Homotopy f g) (x : X) :
    mappingConeMapOfHomotopy f g H (standardMappingConeOld f x) = standardMappingConeOld g x := rfl

/-- The induced comparison preserves the specified apex. -/
theorem mappingConeMapOfHomotopy_apex {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f g : C(A, X)) (H : Homotopy f g) :
    mappingConeMapOfHomotopy f g H (standardMappingConeApex f) = standardMappingConeApex g := rfl

/-- A homotopy gives continuous comparisons in both directions, with explicit
old-stage and apex compatibility. Proving these are homotopy inverses is a separate step. -/
theorem mappingCone_comparisons_of_homotopic {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f g : C(A, X)) (hfg : f.Homotopic g) :
    ∃ u : C(StandardMappingCone f, StandardMappingCone g),
      ∃ v : C(StandardMappingCone g, StandardMappingCone f),
      (∀ x, u (standardMappingConeOld f x) = standardMappingConeOld g x) ∧
      (∀ x, v (standardMappingConeOld g x) = standardMappingConeOld f x) ∧
      u (standardMappingConeApex f) = standardMappingConeApex g ∧
      v (standardMappingConeApex g) = standardMappingConeApex f := by
  obtain ⟨H⟩ := hfg
  exact ⟨mappingConeMapOfHomotopy f g H, mappingConeMapOfHomotopy g f H.symm,
    mappingConeMapOfHomotopy_old f g H, mappingConeMapOfHomotopy_old g f H.symm,
    mappingConeMapOfHomotopy_apex f g H, mappingConeMapOfHomotopy_apex g f H.symm⟩

end DaisyRips
