/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.OneBouquetSuspension
import DaisyRips.Topology.AttachmentModels

open ContinuousMap

namespace DaisyRips

/-- An actual nullhomotopy of the attaching map transports to the canonical
point of an unbased two-sphere bouquet model. No all-maps-null premise is
needed: the nullhomotopy can come from a concrete clique-coning construction. -/
noncomputable def twoBouquetTargetNullhomotopy {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (m : ℕ)
    (eG : X ≃ₕ SphereBouquetTwo m) (hf : f.Nullhomotopic) :
    Homotopy (eG.toFun.comp f) (ContinuousMap.const A (sphereBouquetBasepoint 2 m)) :=
  nullhomotopyToPoint (eG.toFun.comp f) (hf.comp_right eG.toFun)
    (sphereBouquetBasepoint 2 m)

/-- Attaching a cone on an actual circle-bouquet model by an actual
nullhomotopic map adds its suspended two-sphere summands. Both input models
are unbased; the old-target transfer happens before canonical splitting. -/
noncomputable def mappingConeTwoBouquetModelEquiv {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f : C(A,X)) (m n : ℕ) (eG : X ≃ₕ SphereBouquetTwo m)
    (eN : A ≃ₕ SphereBouquet 1 n) (hf : f.Nullhomotopic) :
    StandardMappingCone f ≃ₕ SphereBouquetTwo (m+n) :=
  (mappingConeTargetNullHomotopyEquiv f eG (sphereBouquetBasepoint 2 m)
    (twoBouquetTargetNullhomotopy f m eG hf)).trans
      (((basedWedgeHomotopyEquiv
        (BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl (sphereBouquetBasepoint 2 m)))
        (oneBouquetSuspensionModelBasedHomotopyEquiv n eN)).toHomotopyEquiv).trans
          (sphereBouquetAddHomeomorph 2 m n).toHomotopyEquiv)

/-- Every old-stage point maps by its specified model followed by the actual
canonical summand injection and bouquet addition homeomorphism. -/
theorem mappingConeTwoBouquetModelEquiv_old {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f : C(A,X)) (m n : ℕ) (eG : X ≃ₕ SphereBouquetTwo m)
    (eN : A ≃ₕ SphereBouquet 1 n) (hf : f.Nullhomotopic) (x : X) :
    mappingConeTwoBouquetModelEquiv f m n eG eN hf (standardMappingConeOld f x)=
      sphereBouquetAddHomeomorph 2 m n
        (pointedWedgeLeft (sphereBouquetBasepoint 2 m) (sphereBouquetBasepoint 2 n) (eG x)) := rfl

end DaisyRips
