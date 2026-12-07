/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.MappingConeEquiv
import Mathlib.Topology.LocallyFinite

open ContinuousMap Set Topology

namespace DaisyRips

/-- Actual maps agreeing on a finite closed cover glue continuously.
The target needs no separation assumption, and the source need not be
locally compact. This is a map construction, not a nerve equivalence. -/
noncomputable def finiteClosedCoverMap {I X Y : Type*} [Finite I]
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : I → Set X) (F : ∀ i, C(S i,Y))
    (hF : ∀ i j x (hi : x∈S i) (hj : x∈S j), F i ⟨x,hi⟩=F j ⟨x,hj⟩)
    (hS : ⋃ i, S i=univ) (hclosed : ∀ i, IsClosed (S i)) : C(X,Y) where
  toFun := Set.liftCover S (fun i => F i) hF hS
  continuous_toFun := by
    apply (locallyFinite_of_finite S).continuous hS hclosed
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    simpa +unfoldPartialApp only [Set.domRestrict,Set.liftCover_coe] using (F i).continuous

@[simp] theorem finiteClosedCoverMap_coe {I X Y : Type*} [Finite I]
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : I → Set X) (F : ∀ i, C(S i,Y))
    (hF : ∀ i j x (hi : x∈S i) (hj : x∈S j), F i ⟨x,hi⟩=F j ⟨x,hj⟩)
    (hS : ⋃ i, S i=univ) (hclosed : ∀ i, IsClosed (S i)) {i : I} (x : S i) :
    finiteClosedCoverMap S F hF hS hclosed x=F i x := by
  change Set.liftCover S (fun j => F j) hF hS x=F i x
  exact Set.liftCover_coe x

/-- Equality on the actual cover pieces determines the glued continuous map. -/
theorem finiteClosedCover_hom_ext {I X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : I → Set X) (hS : ⋃ i, S i=univ) {F G : C(X,Y)}
    (h : ∀ i (x : S i), F x=G x) : F=G := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨i,hi⟩ := Set.iUnion_eq_univ_iff.mp hS x
  exact h i ⟨x,hi⟩

end DaisyRips
