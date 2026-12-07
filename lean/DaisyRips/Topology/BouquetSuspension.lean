/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.BouquetMeridian

open ContinuousMap

namespace DaisyRips

/-- Based equivalences on the actual reduced sphere summands assemble to the
canonical finite bouquet of actual three-spheres. -/
noncomputable def reducedTwoBouquetToThreeBouquetBasedHomotopyEquiv :
    (n : ℕ) → BasedHomotopyEquiv (reducedSphereBouquetBasepoint 2 n) (sphereBouquetBasepoint 3 n)
  | 0 => BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl ())
  | n+1 => basedWedgeHomotopyEquiv (reducedTwoBouquetToThreeBouquetBasedHomotopyEquiv n)
      reducedTwoSphereToThreeSphereBasedHomotopyEquiv

/-- The actual unreduced suspension of every finite two-sphere bouquet is
based homotopy equivalent to the corresponding canonical three-sphere bouquet.
Every quotient inverse and both stationary-point inverse homotopies have been
constructed; no meridian-collapse, HEP or model-comparison premise is assumed. -/
noncomputable def twoBouquetSuspensionBasedHomotopyEquiv (n : ℕ) :
    BasedHomotopyEquiv (coneSuspensionSouth (SphereBouquetTwo n)) (sphereBouquetBasepoint 3 n) :=
  (twoBouquetMeridianCollapseBasedHomotopyEquiv n).trans
    ((BasedHomotopyEquiv.ofHomeomorph (reducedBouquetSuspensionBasedHomeomorph 2 n)).trans
      (reducedTwoBouquetToThreeBouquetBasedHomotopyEquiv n))

/-- The full positive-copy suspension comparison, also valid at zero. -/
noncomputable def sphereBouquetTwoSuspensionToThree (n : ℕ) :
    ConeSuspension (SphereBouquetTwo n) ≃ₕ SphereBouquetThree n :=
  (twoBouquetSuspensionBasedHomotopyEquiv n).toHomotopyEquiv

@[simp] theorem sphereBouquetTwoSuspensionToThree_south (n : ℕ) :
    sphereBouquetTwoSuspensionToThree n (coneSuspensionSouth (SphereBouquetTwo n))=
      sphereBouquetBasepoint 3 n := (twoBouquetSuspensionBasedHomotopyEquiv n).map_point

@[simp] theorem sphereBouquetTwoSuspensionToThree_inv_point (n : ℕ) :
    (sphereBouquetTwoSuspensionToThree n).invFun (sphereBouquetBasepoint 3 n)=
      coneSuspensionSouth (SphereBouquetTwo n) := (twoBouquetSuspensionBasedHomotopyEquiv n).inv_point

/-- The left inverse homotopy stays fixed at the suspension's south pole. -/
theorem twoBouquetSuspension_leftHomotopy_south (n : ℕ) (t : unitInterval) :
    (twoBouquetSuspensionBasedHomotopyEquiv n).leftHomotopy
      (t,coneSuspensionSouth (SphereBouquetTwo n))=coneSuspensionSouth (SphereBouquetTwo n) :=
  (twoBouquetSuspensionBasedHomotopyEquiv n).left_point t

/-- The right inverse homotopy stays fixed at the canonical bouquet point. -/
theorem twoBouquetSuspension_rightHomotopy_point (n : ℕ) (t : unitInterval) :
    (twoBouquetSuspensionBasedHomotopyEquiv n).rightHomotopy
      (t,sphereBouquetBasepoint 3 n)=sphereBouquetBasepoint 3 n :=
  (twoBouquetSuspensionBasedHomotopyEquiv n).right_point t

/-- Suspension turns an arbitrary unbased equivalence of bases into a based
equivalence at the canonical south poles, with explicit relative inverses. -/
noncomputable def basedConeSuspensionHomotopyEquiv {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) :
    BasedHomotopyEquiv (coneSuspensionSouth A) (coneSuspensionSouth B) :=
  ⟨coneSuspensionMap e.toFun,coneSuspensionMap e.invFun,rfl,rfl,
    coneSuspensionLeftInverseHomotopy e,coneSuspensionRightInverseHomotopy e,
    coneSuspensionLeftInverseHomotopy_south e,coneSuspensionRightInverseHomotopy_south e⟩

/-- Every actual unbased two-bouquet model transfers through suspension to
the matching three-bouquet, with canonical south-point compatibility. -/
noncomputable def twoBouquetSuspensionModelBasedHomotopyEquiv (n : ℕ)
    {A : Type*} [TopologicalSpace A] (e : A ≃ₕ SphereBouquetTwo n) :
    BasedHomotopyEquiv (coneSuspensionSouth A) (sphereBouquetBasepoint 3 n) :=
  (basedConeSuspensionHomotopyEquiv e).trans (twoBouquetSuspensionBasedHomotopyEquiv n)

noncomputable def twoBouquetSuspensionModelHomotopyEquiv (n : ℕ)
    {A : Type*} [TopologicalSpace A] (e : A ≃ₕ SphereBouquetTwo n) :
    ConeSuspension A ≃ₕ SphereBouquetThree n :=
  (twoBouquetSuspensionModelBasedHomotopyEquiv n e).toHomotopyEquiv

@[simp] theorem twoBouquetSuspensionModelHomotopyEquiv_south (n : ℕ)
    {A : Type*} [TopologicalSpace A] (e : A ≃ₕ SphereBouquetTwo n) :
    twoBouquetSuspensionModelHomotopyEquiv n e (coneSuspensionSouth A)=sphereBouquetBasepoint 3 n :=
  (twoBouquetSuspensionModelBasedHomotopyEquiv n e).map_point

end DaisyRips
