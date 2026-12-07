/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.Nullhomotopy
import Mathlib.Tactic

open ContinuousMap

universe u

namespace DaisyRips

/-- A complex has a model in the family `M` if its geometric realization is
homotopy equivalent to `M n` for some natural number `n`.

For the intended application, `M n` will be a bouquet of `n` copies of a
fixed sphere. -/
def HasHomotopyModel
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)]
    {V : Type*} (K : AbstractSimplicialComplex V) : Prop :=
  ∃ n : ℕ, Nonempty (geometricRealization K ≃ₕ M n)

/-- `HasHomotopyModel` is invariant under abstract-complex isomorphism. -/
theorem hasHomotopyModel_isoInvariant
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] :
    ComplexPropertyIsoInvariant (HasHomotopyModel M) := by
  intro V W K L e
  classical
  constructor
  · rintro ⟨n, ⟨hK⟩⟩
    refine ⟨n, ⟨?_⟩⟩
    exact (realizationHomotopyEquivOfIso e).symm.trans hK
  · rintro ⟨n, ⟨hL⟩⟩
    refine ⟨n, ⟨?_⟩⟩
    exact (realizationHomotopyEquivOfIso e).trans hL

/-- Every continuous map between every pair of members of two model families
is nullhomotopic. -/
def ModelMapsNull
    (M N : ℕ → Type*)
    [∀ m, TopologicalSpace (M m)] [∀ n, TopologicalSpace (N n)] : Prop :=
  ∀ m n (f : C(M m, N n)), f.Nullhomotopic

/-- If the source and target complexes have models in families `M` and `N`,
and all maps from `M`-models to `N`-models are nullhomotopic, then every map
between the two realizations is nullhomotopic. -/
theorem realizationMap_nullhomotopic_of_modelFamilies
    (M N : ℕ → Type*)
    [∀ m, TopologicalSpace (M m)] [∀ n, TopologicalSpace (N n)]
    {V W : Type*}
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (hK : HasHomotopyModel M K)
    (hL : HasHomotopyModel N L)
    (hMN : ModelMapsNull M N)
    (f : C(geometricRealization K, geometricRealization L)) :
    f.Nullhomotopic := by
  rcases hK with ⟨m, ⟨eK⟩⟩
  rcases hL with ⟨n, ⟨eL⟩⟩
  exact nullhomotopic_of_models eK eL (hMN m n) f

/-- Chordal-line-graph topology transfers directly to a homotopy-model family
for every nonempty earlier Rips link. -/
theorem earlierLink_hasHomotopyModel_of_chordalLineGraph
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)]
    (hline : ChordalLineGraphPrinciple.{u} (HasHomotopyModel M))
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) (hSnonempty : S.Nonempty) :
    HasHomotopyModel M (earlierLinkComplex D S) := by
  exact earlierLink_property_of_chordalLineGraph
    (hasHomotopyModel_isoInvariant M) hline hdown hS hSnonempty

/-- Same local transfer, consuming the packaged chordal-link certificate. -/
theorem ChordalEarlierLinkCertificate.hasHomotopyModel
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)]
    (hline : ChordalLineGraphPrinciple.{u} (HasHomotopyModel M))
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (c : ChordalEarlierLinkCertificate D S) :
    HasHomotopyModel M (earlierLinkComplex D S) := by
  exact c.transfer (hasHomotopyModel_isoInvariant M) hline

end DaisyRips
