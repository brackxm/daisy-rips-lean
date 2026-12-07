/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.DaisyCubeMetric
import DaisyRips.Topology.PolynomialModels
import DaisyRips.Matroid.FlatBinomialMoments

open Finset SimpleGraph ContinuousMap Polynomial
open scoped symmDiff

namespace DaisyRips

/-- Distinct vertices are adjacent when their extended graph distance is within the radius. -/
noncomputable def graphDistanceGraph {V : Type*} (G : SimpleGraph V) (r : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ (r : ℕ∞)
  symm.symm u v h := ⟨h.1.symm, by simpa only [SimpleGraph.edist_comm] using h.2⟩
  loopless.irrefl u h := h.1 rfl

/-- The Vietoris–Rips complex of a graph's extended shortest-walk distance. -/
noncomputable def graphMetricRipsComplex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) : AbstractSimplicialComplex V :=
  cliqueComplex (graphDistanceGraph G r)

theorem mem_graphMetricRipsComplex_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    S ∈ graphMetricRipsComplex G r ↔
      S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, G.edist u v ≤ (r : ℕ∞) := by
  rw [graphMetricRipsComplex, mem_cliqueComplex_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h u hu v hv
    by_cases hne : u = v
    · simp [hne]
    · exact (h hu hv hne).2
  · intro h u hu v hv hne
    exact ⟨hne, h u hu v hv⟩

/-- The scale-two graph-metric Rips complex is the clique complex of the graph square. -/
theorem graphMetricRipsComplex_two_eq_clique_square {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) : graphMetricRipsComplex G 2 = cliqueComplex (graphDistanceGraph G 2) :=
  rfl

/-- The graph squares of isomorphic graphs are isomorphic, with the same vertex map. -/
noncomputable def graphDistanceGraphIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : graphDistanceGraph G r ≃g graphDistanceGraph H r :=
  ⟨e.toEquiv, by
    intro u v
    change (e u ≠ e v ∧ H.edist (e u) (e v) ≤ (r : ℕ∞)) ↔
      (u ≠ v ∧ G.edist u v ≤ (r : ℕ∞))
    rw [e.injective.ne_iff, graphIso_edist_eq e]⟩

theorem booleanDownsetGraph_square_eq {α : Type*} [DecidableEq α] {D : Set (Finset α)}
    (hD : DownClosed D) :
    graphDistanceGraph (booleanDownsetGraph D) 2 = scaleTwoRipsGraph D := by
  ext A B
  change (A ≠ B ∧ (booleanDownsetGraph D).edist A B ≤ (2 : ℕ∞)) ↔
    (A ≠ B ∧ (A.val ∆ B.val).card ≤ 2)
  rw [booleanDownsetGraph_edist_eq hD]
  norm_cast

theorem booleanDownsetGraph_rips_eq {α : Type*} [DecidableEq α] {D : Set (Finset α)}
    (hD : DownClosed D) :
    graphMetricRipsComplex (booleanDownsetGraph D) 2 = scaleTwoRipsComplex D := by
  rw [graphMetricRipsComplex, booleanDownsetGraph_square_eq hD, scaleTwoRipsComplex]

/-- An induced hypercube labeling by a nonempty downset gives the counted
sphere bouquet for the graph's shortest-walk Rips complex. -/
theorem daisyCube_graphMetricSphereModel {V α : Type*} [DecidableEq V] [LinearOrder α]
    [Fintype α] {D : Set (Finset α)} {G : SimpleGraph V}
    (e : G ≃g booleanDownsetGraph D) (hD : DownClosed D) (hne : D.Nonempty) :
    Nonempty (geometricRealization (graphMetricRipsComplex G 2) ≃ₕ
      SphereBouquetThree (explicitGlobalSphereCount D)) := by
  have eR := realizationHomotopyEquivOfIso (cliqueComplexIsoOfGraphIso (graphDistanceGraphIso e 2))
  change geometricRealization (graphMetricRipsComplex G 2) ≃ₕ
    geometricRealization (graphMetricRipsComplex (booleanDownsetGraph D) 2) at eR
  rw [booleanDownsetGraph_rips_eq hD] at eR
  obtain ⟨f⟩ := scaleTwoRips_countedSphereModel hD hne
  exact ⟨eR.trans f⟩

/-- A graph embedding with a nonempty downclosed image provides the required daisy labeling. -/
theorem daisyCube_of_embedding_graphMetricSphereModel {V α : Type*} [DecidableEq V]
    [LinearOrder α] [Fintype α] {G : SimpleGraph V} (e : G ↪g hypercubeGraph α)
    (hD : DownClosed (Set.range e)) (hne : Nonempty V) :
    Nonempty (geometricRealization (graphMetricRipsComplex G 2) ≃ₕ
      SphereBouquetThree (explicitGlobalSphereCount (Set.range e))) := by
  obtain ⟨v⟩ := hne
  exact daisyCube_graphMetricSphereModel e.isoInduceRange hD ⟨e v, v, rfl⟩

theorem fullBooleanFaceEnumerator {α : Type*} [DecidableEq α] [Fintype α] :
    faceEnumerator (Set.univ : Set (Finset α)) = (1 + X) ^ Fintype.card α := by
  have he : faceEnumerator (Set.univ : Set (Finset α)) =
      ∑ S : Finset α, (X : Polynomial ℚ) ^ S.card := by
    unfold faceEnumerator
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Set.mem_toFinset, Finset.mem_univ, Set.mem_univ]
  rw [he]
  have h := Fintype.prod_add (fun _ : α => (X : Polynomial ℚ)) (fun _ : α => (1 : Polynomial ℚ))
  simpa [Finset.prod_const, add_comm] using h.symm

/-- The hypercube's sphere multiplicity is a natural number given by a closed formula. -/
theorem hypercube_graphMetricSphereModel (n : ℕ) :
    ∃ c : ℕ,
      (c : ℚ) = 1 + (2 : ℚ)^n / 24 * ((n : ℚ)^3 - 6*(n : ℚ)^2 + 17*n - 24) ∧
        Nonempty (geometricRealization (graphMetricRipsComplex (hypercubeGraph (Fin n)) 2) ≃ₕ
          SphereBouquetThree c) := by
  let D : Set (Finset (Fin n)) := Set.univ
  have hD : DownClosed D := by intro S T _ _; exact Set.mem_univ T
  have hne : D.Nonempty := ⟨∅, Set.mem_univ _⟩
  have he : hypercubeGraph (Fin n) ≃g booleanDownsetGraph D :=
    (SimpleGraph.induceUnivIso (hypercubeGraph (Fin n))).symm
  refine ⟨explicitGlobalSphereCount D, ?_, daisyCube_graphMetricSphereModel he hD hne⟩
  rw [explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_three hD hne,
    show faceEnumerator D = (1 + X) ^ n from by
      simpa only [D, Fintype.card_fin] using (fullBooleanFaceEnumerator (α := Fin n)),
    faceSpherePolynomialValue_boolean]
  · rfl
  · intro S h
    exact (h.1 (Set.mem_univ S)).elim

/-- Mathlib's abstract complex stores nonempty faces. Its face-set
configuration for the Hamming metric also includes the empty face. -/
def simplicialFaceFamily {α : Type*} (K : AbstractSimplicialComplex α) : Set (Finset α) :=
  insert ∅ K.faces

theorem simplicialFaceFamily_downClosed {α : Type*} (K : AbstractSimplicialComplex α) :
    DownClosed (simplicialFaceFamily K) := by
  intro A B hA hBA
  by_cases hB : B = ∅
  · simp [simplicialFaceFamily, hB]
  rcases hA with he | hA
  · exact (hB (Finset.subset_empty.mp (he ▸ hBA))).elim
  · exact Or.inr ((K.isRelLowerSet_faces hA).2 hBA (Finset.nonempty_iff_ne_empty.mpr hB))

theorem simplicialFaceFamilySphereModel {α : Type*} [LinearOrder α] [Fintype α]
    (K : AbstractSimplicialComplex α) :
    Nonempty (geometricRealization (scaleTwoRipsComplex (simplicialFaceFamily K)) ≃ₕ
      SphereBouquetThree (explicitGlobalSphereCount (simplicialFaceFamily K))) :=
  scaleTwoRips_countedSphereModel (simplicialFaceFamily_downClosed K)
    ⟨∅, by simp [simplicialFaceFamily]⟩

end DaisyRips
