/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.Models
import Mathlib.Tactic

open ContinuousMap

namespace DaisyRips

/-- The two external topological ingredients needed by the local part of the
Daisy/Rips proof, separated from all Boolean and graph combinatorics.

`M₂ n` is intended to model a wedge of `n` two-spheres and `M₃ n` a wedge of
`n` three-spheres. -/
structure LocalTopologyPackage.{u, v}
    (M₂ M₃ : ℕ → Type v)
    [∀ n, TopologicalSpace (M₂ n)] [∀ n, TopologicalSpace (M₃ n)] : Prop where
  /-- Clique complexes of line graphs of finite connected chordal graphs with an edge have
  an `M₂` model. -/
  chordalLine : ChordalLineGraphPrinciple.{u} (HasHomotopyModel M₂)
  /-- Every map from an `M₂` model to an `M₃` model is nullhomotopic. -/
  mapsTwoToThreeNull : ModelMapsNull M₂ M₃

universe u v

/-- Under the local topology package, every nonempty earlier Rips link in a
finite downset has an `M₂` model. -/
theorem LocalTopologyPackage.earlierLink_model
    {M₂ M₃ : ℕ → Type v}
    [∀ n, TopologicalSpace (M₂ n)] [∀ n, TopologicalSpace (M₃ n)]
    (pkg : LocalTopologyPackage.{u, v} M₂ M₃)
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) (hSnonempty : S.Nonempty) :
    HasHomotopyModel M₂ (earlierLinkComplex D S) :=
  earlierLink_hasHomotopyModel_of_chordalLineGraph
    M₂ pkg.chordalLine hdown hS hSnonempty

/-- Once the old filtration stage has an `M₃` model, *every* continuous map
from the earlier link realization into that stage is nullhomotopic.  In
particular this applies to the actual link inclusion when the global
filtration layer supplies it. -/
theorem LocalTopologyPackage.earlierLink_map_nullhomotopic
    {M₂ M₃ : ℕ → Type v}
    [∀ n, TopologicalSpace (M₂ n)] [∀ n, TopologicalSpace (M₃ n)]
    (pkg : LocalTopologyPackage.{u, v} M₂ M₃)
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) (hSnonempty : S.Nonempty)
    {W : Type*} {K : AbstractSimplicialComplex W}
    (hK : HasHomotopyModel M₃ K)
    (f : C(geometricRealization (earlierLinkComplex D S),
      geometricRealization K)) :
    f.Nullhomotopic := by
  apply realizationMap_nullhomotopic_of_modelFamilies M₂ M₃
  · exact pkg.earlierLink_model hdown hS hSnonempty
  · exact hK
  · exact pkg.mapsTwoToThreeNull

/-- Certificate-oriented version of the preceding theorem. -/
theorem LocalTopologyPackage.certifiedEarlierLink_map_nullhomotopic
    {M₂ M₃ : ℕ → Type v}
    [∀ n, TopologicalSpace (M₂ n)] [∀ n, TopologicalSpace (M₃ n)]
    (pkg : LocalTopologyPackage.{u, v} M₂ M₃)
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (c : ChordalEarlierLinkCertificate D S)
    {W : Type*} {K : AbstractSimplicialComplex W}
    (hK : HasHomotopyModel M₃ K)
    (f : C(geometricRealization (earlierLinkComplex D S),
      geometricRealization K)) :
    f.Nullhomotopic := by
  apply realizationMap_nullhomotopic_of_modelFamilies M₂ M₃
  · exact c.hasHomotopyModel M₂ pkg.chordalLine
  · exact hK
  · exact pkg.mapsTwoToThreeNull

end DaisyRips
