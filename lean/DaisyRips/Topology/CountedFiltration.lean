/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.CountedChordalModels
import DaisyRips.Topology.FiniteFiltration
import DaisyRips.Combinatorics.MinimalNonfaceCounts

open Finset Set SimpleGraph ContinuousMap Convexity
open scoped Classical symmDiff

universe u

namespace DaisyRips

/-- Strong induction carries an exact independently defined combinatorial
copy count. The local-model parameter is discharged by the actual counted
chordal-link theorem in the public result below. -/
private theorem downset_scaleTwo_counted_aux
    {α : Type u} [LinearOrder α] [Fintype α]
    (hlocal : ∀ (D : Set (Finset α)) (S : Finset α), DownClosed D → S ∈ D → S.Nonempty →
      Nonempty (geometricRealization (earlierLinkComplex D S) ≃ₕ
        SphereBouquetTwo (explicitLocalSphereCount D S)))
    (n : ℕ) : ∀ D : Set (Finset α), D.ncard = n → DownClosed D → D.Nonempty →
      Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ
        SphereBouquetThree (explicitGlobalSphereCount D)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hn hD hne
    classical
    let : Nonempty D := ⟨⟨Classical.choose hne, Classical.choose_spec hne⟩⟩
    obtain ⟨S, hSmax⟩ := Finite.exists_max (fun x : D => toColex x.val)
    have hmax : ∀ T ∈ D, toColex T ≤ toColex S.val := fun T hT => hSmax ⟨T, hT⟩
    by_cases hSn : S.val.Nonempty
    · let E : Set (Finset α) := {T | T ∈ D ∧ T ≠ S.val}
      have hE : DownClosed E := downClosed_delete_colex_greatest hD S.val hmax
      have hEn : E.Nonempty := by
        refine ⟨∅, hD S.property (Finset.empty_subset _), ?_⟩
        intro he
        exact hSn.ne_empty he.symm
      have hlt : E.ncard < n := by
        have hh := downset_delete_ncard_lt D S
        change E.ncard < D.ncard at hh
        omega
      obtain ⟨eOld⟩ := ih E.ncard hlt E rfl hE hEn
      let G := scaleTwoRipsGraph D
      let K := G.induce {x | x ≠ S}
      let N : Set {x : D // x ≠ S} := {x | G.Adj S x.val}
      let eK : geometricRealization (cliqueComplex K) ≃ₕ
          SphereBouquetThree (explicitGlobalSphereCount E) :=
        (realizationHomotopyEquivOfIso
          (cliqueComplexIsoOfGraphIso (scaleTwoRipsDeleteIso D S))).trans eOld
      obtain ⟨eLink⟩ := hlocal D S.val hD S.property hSn
      let eN : geometricRealization (cliqueComplex (K.induce N)) ≃ₕ
          SphereBouquetTwo (explicitLocalSphereCount D S.val) :=
        (realizationHomotopyEquivOfIso
          (cliqueComplexIsoOfGraphIso (scaleTwoEarlierNeighborIso D S hmax))).trans eLink
      let eAttach := graphAttachmentBouquetModelEquiv K N
        (explicitGlobalSphereCount E) (explicitLocalSphereCount D S.val) eK eN
        (concreteSphereBouquet_modelMapsNull
          (explicitLocalSphereCount D S.val) (explicitGlobalSphereCount E))
      let eFinal := (realizationHomotopyEquivOfIso
        (cliqueComplexIsoOfGraphIso (attachVertexGraphDeletionIso G S))).symm.trans eAttach
      have hcount := explicitGlobalSphereCount_delete_colex_greatest D S.val S.property hmax
      change explicitGlobalSphereCount D =
        explicitGlobalSphereCount E + explicitLocalSphereCount D S.val at hcount
      rw [hcount]
      exact ⟨eFinal⟩
    · have hS0 : S.val = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSn
      have hAll (T : D) : T.val = ∅ := by
        have hle := hmax T.val T.property
        rw [hS0] at hle
        have hrev : toColex (∅ : Finset α) ≤ toColex T.val :=
          Finset.Colex.toColex_le_toColex_of_subset (Finset.empty_subset _)
        exact toColex.injective (le_antisymm hle hrev)
      have hsingle : D = {∅} := by
        ext T
        constructor
        · intro hT
          exact hAll ⟨T, hT⟩
        · intro hT
          have hT0 : T = ∅ := hT
          rw [hT0]
          exact hD S.property (Finset.empty_subset _)
      have hzero : explicitGlobalSphereCount D = 0 := by
        rw [hsingle]
        simp [explicitGlobalSphereCount]
      have hClique : (scaleTwoRipsGraph D).IsClique Set.univ := by
        intro A _ B _ hAB
        exact False.elim (hAB (Subtype.ext ((hAll A).trans (hAll B).symm)))
      let : ContractibleSpace (geometricRealization (scaleTwoRipsComplex D)) :=
        cliqueRealization_contractible _ hClique S
      obtain ⟨e0⟩ := ContractibleSpace.hequiv_unit (geometricRealization (scaleTwoRipsComplex D))
      rw [hzero]
      exact ⟨e0.trans (sphereBouquetZeroHomeomorph 3).symm.toHomotopyEquiv⟩

/-- The actual Rips realization is equivalent to exactly the explicit local
replacement sum of ordinary Euclidean three-spheres. No local topology,
count, Euler-invariance or null-map assumption is supplied by the caller. -/
theorem scaleTwoRips_countedSphereModel
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty) :
    Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ
      SphereBouquetThree (explicitGlobalSphereCount D)) :=
  downset_scaleTwo_counted_aux
    (fun _D _S hd hs hn => earlierLink_countedSphereModel hd hs hn) D.ncard D rfl hD hne

/-- The global face-size plus obstruction formula gives the actual bouquet
multiplicity, with the obstruction histogram counting actual illegal pairs. -/
theorem scaleTwoRips_faceObstructionSphereModel
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty) :
    Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ
      SphereBouquetThree (faceSizeSphereCount D +
        ∑ a ∈ Finset.Icc 3 (Fintype.card α), (a-1).choose 2 * illegalInsertionObstructionCount D a)) := by
  rw [← explicitGlobalSphereCount_eq_faceSize_add_obstructions hD]
  exact scaleTwoRips_countedSphereModel hD hne

theorem scaleTwoRips_degreeThreeSphereModel
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty)
    (hw : SmallNonfaceWitnesses D 3) :
    Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ
      SphereBouquetThree (faceSizeSphereCount D)) := by
  rw [← explicitGlobalSphereCount_eq_faceSize_of_degree_three hD hw]
  exact scaleTwoRips_countedSphereModel hD hne

theorem scaleTwoRips_degreeFourSphereModel
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty)
    (hw : SmallNonfaceWitnesses D 4) :
    Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ
      SphereBouquetThree (faceSizeSphereCount D + illegalInsertionObstructionCount D 3)) := by
  rw [← explicitGlobalSphereCount_eq_degree_four_correction hD hw]
  exact scaleTwoRips_countedSphereModel hD hne

/-- When every minimal nonface has at most three elements, the face sizes
determine the bouquet multiplicity. -/
theorem scaleTwoRips_minimalNonfaces_degreeThreeSphereModel
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty)
    (hmin : MinimalNonfaceSizeBound D 3) :
    Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ
      SphereBouquetThree (faceSizeSphereCount D)) :=
  scaleTwoRips_degreeThreeSphereModel hD hne hmin.smallNonfaceWitnesses

/-- For degree-four minimal nonfaces, the actual extra summands are counted
by the illegal insertion pairs having exactly three replacement choices. -/
theorem scaleTwoRips_minimalNonfaces_degreeFourSphereModel
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty)
    (hmin : MinimalNonfaceSizeBound D 4) :
    Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ
      SphereBouquetThree (faceSizeSphereCount D + illegalInsertionObstructionCount D 3)) :=
  scaleTwoRips_degreeFourSphereModel hD hne hmin.smallNonfaceWitnesses

/-- The graph-independence formula supplies the ACTUAL number of spheres.
Downclosedness, nonemptiness and the small-witness condition follow from
the graph itself, so no flag-family or combinatorial-count premise remains. -/
theorem scaleTwoRips_graphIndependenceSphereModel
    {α : Type u} [LinearOrder α] [Fintype α] (G : SimpleGraph α) :
    Nonempty (geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily G)) ≃ₕ
      SphereBouquetThree (faceSizeSphereCount (graphIndependenceFamily G))) := by
  have hne : (graphIndependenceFamily G).Nonempty := by
    refine ⟨∅, ?_⟩
    intro x hx
    exact False.elim (by simp at hx)
  exact scaleTwoRips_degreeThreeSphereModel (graphIndependenceFamily_downClosed G) hne
    ((graphIndependenceFamily_small_nonfaces G).mono (by omega))

end DaisyRips
