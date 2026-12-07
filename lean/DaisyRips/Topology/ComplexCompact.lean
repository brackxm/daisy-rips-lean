/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.AttachmentPushout

open Set Convexity

namespace DaisyRips

/-- An arbitrary complex is cut out by the zero-coordinate conditions of
its nonempty nonfaces. This does not require the complex to be flag. -/
theorem realization_membership_iff_nonfaces {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (x : StdSimplex ℝ V) :
    x.weights.support∈K ↔
      ∀ S : Finset V, S.Nonempty → S∉K → ∃ v∈S, x.weights v=0 := by
  constructor
  · intro hx S hne hbad
    by_contra h
    push Not at h
    have hs : S⊆x.weights.support := by
      intro v hv
      exact Finsupp.mem_support_iff.mpr (h v hv)
    exact hbad ((K.isRelLowerSet_faces hx).2 hs hne)
  · intro h
    by_contra hx
    obtain ⟨v,hv,hzero⟩ := h x.weights.support x.support_weights_nonempty hx
    exact (Finsupp.mem_support_iff.mp hv) hzero

/-- Every abstract-complex realization is closed in its standard simplex,
including complexes that are not clique complexes. -/
theorem isClosed_complexRealization {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) :
    IsClosed {x : StdSimplex ℝ V | x.weights.support∈K} := by
  have heq : {x : StdSimplex ℝ V | x.weights.support∈K} =
      ⋂ (S : Finset V), ⋂ (_ : S.Nonempty), ⋂ (_ : S∉K),
        ⋃ v∈S, {x : StdSimplex ℝ V | x.weights v=0} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion,exists_prop]
    exact realization_membership_iff_nonfaces K x
  rw [heq]
  exact isClosed_iInter (fun S => isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
    isClosed_biUnion_finset (fun v _ =>
      isClosed_eq (StdSimplex.continuous_weights_apply ℝ v) continuous_const))))

/-- Finite-vertex abstract complexes have compact actual realizations. -/
instance finiteComplexRealization_compactSpace {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) : CompactSpace (geometricRealization K) :=
  isCompact_iff_compactSpace.mp (isClosed_complexRealization K).isCompact

end DaisyRips
