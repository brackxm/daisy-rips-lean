/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.FiniteFiltration
import DaisyRips.Homology.IntegralHomologyModels
import DaisyRips.Matroid.ChainTutte
import DaisyRips.Matroid.GroundRipsModels
import DaisyRips.Matroid.RankThreeTutte
import DaisyRips.Matroid.SphereDeletionContraction
import DaisyRips.Combinatorics.InducedCubePolynomial
import DaisyRips.Homology.ScaleThreeCubeRank
import DaisyRips.Homology.HurewiczInjectivity
import DaisyRips.Homology.DeletionShellWhitehead
import DaisyRips.Homology.ScaleThreeEulerCharacteristic
import DaisyRips.Combinatorics.MedianDaisyCube
import DaisyRips.Matroid.ParallelPairCoreTutte
import DaisyRips.Matroid.GraphicSchubertTutte
import DaisyRips.Matroid.ExcludedMinorTutte
import DaisyRips.Combinatorics.NonfaceProduct
import DaisyRips.Homology.ScaleThreeNonflagExample
import DaisyRips.Matroid.ConnectedComponents
import DaisyRips.Matroid.CorankThree.ExampleMatroids
import DaisyRips.Matroid.CorankThree.UniformRealPrices

/-!
# Statements checked by Comparator

These statements are maintained independently of the solution wrappers.
Their intentional placeholders belong only to the nondefault Comparator library.
-/

open DaisyRips Finset ContinuousMap
open CategoryTheory CategoryTheory.Limits
open scoped Classical Matroid

-- Comparator compares these challenge statements against the checked solution.
set_option warn.sorry false

/-- A nonempty finite Boolean downset has a scale-two bouquet model. -/
theorem Comparator.DaisyRips.finiteDownset_scaleTwoRips_hasSphereBouquetModel.{u}
    {α : Type u} [Finite α] [DecidableEq α] {D : Set (Finset α)}
    (down : DownClosed D) (nonempty : D.Nonempty) :
    HasHomotopyModel SphereBouquetThree (scaleTwoRipsComplex D) := sorry

/-- The order-dependent counting formula gives the actual bouquet multiplicity.
The universe of `Nonempty` is explicit so Comparator sees the same elaborated type. -/
theorem Comparator.DaisyRips.scaleTwoRips_countedSphereModel.{u}
    {α : Type u} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (down : DownClosed D) (nonempty : D.Nonempty) :
    Nonempty.{u + 1} (geometricRealization (scaleTwoRipsComplex D) ≃ₕ
      SphereBouquetThree (explicitGlobalSphereCount D)) := sorry

/-- The third integral Betti number is the explicit sphere count. -/
theorem Comparator.DaisyRips.scaleTwoRipsIntegralH3_finrank
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (down : DownClosed D) (nonempty : D.Nonempty) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex D))) = explicitGlobalSphereCount D := sorry

/-- The matroid count is a sum over independent sets and circuit contractions. -/
theorem Comparator.DaisyRips.matroidSphereCountCircuitFormula.{u}
    {α : Type u} [LinearOrder α] [Fintype α] (M : Matroid α) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      (∑ S ∈ (matroidIndependenceFamily M).toFinset,
        (S.card.choose 3 + (S.card - 1).choose 3)) +
      ∑ C ∈ matroidCircuitFinsets M,
        (C.card - 1).choose 3 * matroidIndependentSetCount (M ／ M.closure (C : Set α)) := sorry

/-- Evaluating the ordinary Tutte polynomial at (2,1) counts independent sets. -/
theorem Comparator.DaisyRips.matroidTuttePolynomial_eval_two_one.{u}
    {α : Type u} [Fintype α] (M : Matroid α) :
    MvPolynomial.eval (fun b => cond b (1 : ℤ) 2) (matroidTuttePolynomial M) =
      (matroidIndependentSetCount M : ℤ) := sorry

/-- The ordinary Tutte polynomial gives the corrected count for simple rank-three matroids. -/
theorem Comparator.DaisyRips.matroidSphereCount_rank_three_tutte.{u}
    {α : Type u} [Fintype α] [LinearOrder α] (M : Matroid α)
    (rank : M.eRank.toNat = 3) (simple : matroidSmallSetsIndependent M 2) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℤ) =
      MvPolynomial.eval (fun _ => (1 : ℤ)) (matroidTuttePolynomial M) +
        (M.E.toFinset.card.choose 4 : ℤ) -
        (M.E.toFinset.card - 3 : ℕ) * matroidTutteShiftedCoeff M 1 1 +
        3 * matroidTutteShiftedCoeff M 1 2 := sorry

/-- The second chain Tutte polynomial determines the count across finite ground types. -/
theorem Comparator.DaisyRips.matroidSphereCount_eq_of_secondChainTutte_eq.{u, v}
    {α : Type u} {β : Type v} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (M : Matroid α) (N : Matroid β)
    (same : matroidSecondChainTutte M = matroidSecondChainTutte N) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      explicitGlobalSphereCount (matroidIndependenceFamily N) := sorry

/-- Two matroids can share their ordinary Tutte polynomial and have different counts. -/
theorem Comparator.DaisyRips.matroidSphereCount_not_determined_by_tutte :
    ∃ M N : Matroid (Fin 8), matroidTuttePolynomial M = matroidTuttePolynomial N ∧
      explicitGlobalSphereCount (matroidIndependenceFamily M) ≠
        explicitGlobalSphereCount (matroidIndependenceFamily N) := sorry

/-- A nonloop gives a positive deletion–contraction recurrence for the sphere count. -/
theorem Comparator.DaisyRips.matroidSphereCount_delete_contraction.{u}
    {α : Type u} [Fintype α] [LinearOrder α] (M : Matroid α)
    {e : α} (nonloop : M.IsNonloop e) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      explicitGlobalSphereCount (matroidIndependenceFamily (M ＼ {e})) +
      explicitGlobalSphereCount (matroidIndependenceFamily (M ／ {e})) +
      matroidDeletionContractionFaceIncrement (M ／ {e}) +
      matroidDeletionContractionCircuitIncrement M e := sorry

/-- The uniform/free candidate minimizes at every positive finite girth. -/
theorem Comparator.DaisyRips.finiteMatroidSphereCount_fixedGirth_minimum
    {α : Type} (M : Matroid α) [M.Finite]
    (g : ℕ) (positive : 0 < g) (girth : finiteMatroidGirth M = (g : ℕ∞)) :
    let candidate := matroidFixedGirthCandidate M✶.eRank.toNat (g - 1) (M.eRank.toNat - (g - 1))
    finiteMatroidSphereCount candidate ≤ finiteMatroidSphereCount M ∧
      (finiteMatroidSphereCount M = finiteMatroidSphereCount candidate ↔
        M.eRank.toNat < 3 ∨ Nonempty (MatroidGroundIso M candidate)) := sorry

/-- The induced cubes of the daisy graph are counted by the shifted face enumerator. -/
theorem Comparator.DaisyRips.inducedHypercubes_card_eq_faceEnumerator_comp_coeff.{u}
    {α : Type u} [DecidableEq α] [Fintype α] {D : Set (Finset α)}
    (down : DownClosed D) (k : ℕ) :
    ((inducedHypercubes D k).card : ℚ) = ((faceEnumerator D).comp (1 + Polynomial.X)).coeff k := sorry

/-- The first four induced cube counts give the scale-two third Betti number. -/
theorem Comparator.DaisyRips.scaleTwoRipsIntegralH3_finrank_inducedHypercubes
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (down : DownClosed D) (nonempty : D.Nonempty) (degree : MinimalNonfaceSizeBound D 3) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex D))) : ℚ) =
      1 - (inducedHypercubes D 0).card + (inducedHypercubes D 1).card -
        (inducedHypercubes D 2).card + 2 * (inducedHypercubes D 3).card := sorry

/-- Each coordinate four-cube contributes to the integral scale-three rank bound. -/
theorem Comparator.DaisyRips.scaleThreeRips_integralH7_rank_ge_chooseSum
    {α : Type} [DecidableEq α] [Fintype α] {D : Set (Finset α)} (down : DownClosed D) :
    ((∑ S ∈ D.toFinset, S.card.choose 4 : ℕ) : Cardinal) ≤
      Module.rank ℤ (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex D))) := sorry

/-- The integral scale-three seventh Betti rank counts the contained coordinate four-cubes. -/
theorem Comparator.DaisyRips.scaleThreeRips_integralH7_rank_eq_coordinateCubes
    {α : Type} [DecidableEq α] [Fintype α] {D : Set (Finset α)} :
    Module.rank ℤ (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex D))) =
      ((coordinateCubes D 4).card : Cardinal) := sorry

/-- The scale-three wedge of a nonempty downset has the replacement-layer
four-sphere count and the coordinate-four-cube seven-sphere count. -/
theorem Comparator.DaisyRips.scaleThreeRips_downset_wedge
    {n : ℕ} {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)]
    (down : DownClosed D) (nonempty : D.Nonempty) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      ScaleThreeSphereWedge (scaleThreeReplacementCount D) (coordinateCubes D 4).card) := sorry

/-- The fourth integral Betti number of a downset equals its order-free repair-triple sum. -/
theorem Comparator.DaisyRips.scaleThreeRips_downset_integralH4_finrank_orderFree
    {n : ℕ} {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)]
    (down : DownClosed D) (nonempty : D.Nonempty) :
    (Module.finrank ℤ (integralSingularHomology 4
      (geometricRealization (scaleThreeRipsComplex D))) : ℚ) = scaleThreeOrderFreeCount D := sorry

/-- The scale-three realization of a nonempty flag downset is a wedge of four- and seven-spheres. -/
theorem Comparator.DaisyRips.scaleThreeRips_flag_wedge
    {n : ℕ} {D : Set (Finset (Fin n))} (down : DownClosed D) (nonempty : D.Nonempty)
    (flag : MinimalNonfaceSizeBound D 2) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      ScaleThreeSphereWedge (scaleThreeFlagSphereCount D) (coordinateCubes D 4).card) := sorry

/-- Both multiplicities in the flag wedge are determined by the sizes of the faces. -/
theorem Comparator.DaisyRips.scaleThreeRips_flag_wedge_faceSizes
    {n : ℕ} {D : Set (Finset (Fin n))} (down : DownClosed D) (nonempty : D.Nonempty)
    (flag : MinimalNonfaceSizeBound D 2) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      ScaleThreeSphereWedge (∑ T ∈ D.toFinset, (T.card - 1).choose 4)
        (∑ T ∈ D.toFinset, T.card.choose 4)) := sorry

/-- The explicit flag wedge formula applies to any finite coordinate type. -/
theorem Comparator.DaisyRips.scaleThreeRips_flag_wedge_finite.{u}
    {α : Type u} [DecidableEq α] [Fintype α] {D : Set (Finset α)}
    (down : DownClosed D) (nonempty : D.Nonempty) (flag : MinimalNonfaceSizeBound D 2) :
    Nonempty.{u + 1} (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      ScaleThreeSphereWedge (∑ T ∈ D.toFinset, (T.card - 1).choose 4)
        (∑ T ∈ D.toFinset, T.card.choose 4)) := sorry

/-- The fourth integral Betti number of a nonempty scale-three flag downset. -/
theorem Comparator.DaisyRips.scaleThreeRips_flag_integralH4_finrank
    {α : Type} [DecidableEq α] [Fintype α] {D : Set (Finset α)}
    (down : DownClosed D) (nonempty : D.Nonempty) (flag : MinimalNonfaceSizeBound D 2) :
    Module.finrank ℤ (integralSingularHomology 4 (geometricRealization (scaleThreeRipsComplex D))) =
      ∑ T ∈ D.toFinset, (T.card - 1).choose 4 := sorry

/-- Every valid marking splits off the coordinate four-cubes as seven-spheres. -/
theorem Comparator.DaisyRips.scaleThreeCubeMarking_sphereSplitting
    {α : Type} [DecidableEq α] [Fintype α] {D : Set (Finset α)}
    (marking : ScaleThreeCubeMarking D) (down : DownClosed D) (nonempty : D.Nonempty)
    (p : marking.Complement) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      PointedWedge p (sphereBouquetBasepoint 7 (coordinateCubes D 4).card)) := sorry

/-- The three invariants depend on the ordinary Tutte polynomial for
the cyclic-flat antichain presentation of elementary split matroids. -/
theorem Comparator.DaisyRips.matroidCyclicFlatAntichain_invariants_eq_of_tutte_eq
    {α β : Type} [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (first : ProperCyclicFlatsAntichain M) (second : ProperCyclicFlatsAntichain N)
    (same : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := sorry

/-- The three invariants depend on the ordinary Tutte polynomial for
uniform matroids with additional loops and coloops. -/
theorem Comparator.DaisyRips.matroidUniformCore_invariants_eq_of_tutte_eq
    {α β : Type} [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (first : HasUniformCore M) (second : HasUniformCore N)
    (same : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := sorry

/-- The three invariants depend on the ordinary Tutte polynomial for
the minimal-core presentation of graphic Schubert matroids. -/
theorem Comparator.DaisyRips.matroidOneProperCyclicFlatCore_invariants_eq_of_tutte_eq
    {α β : Type} [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (first : HasAtMostOneProperCyclicFlat (matroidReducedCore M))
    (second : HasAtMostOneProperCyclicFlat (matroidReducedCore N))
    (same : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := sorry

/-- The three invariants depend on the ordinary Tutte polynomial for
the paving or parallel-pair core family. -/
theorem Comparator.DaisyRips.matroidPavingOrPairCore_invariants_eq_of_tutte_eq
    {α β : Type} [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (first : HasPavingOrPairCore M) (second : HasPavingOrPairCore N)
    (same : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := sorry

/-- In positive top Hamming degree, vertex inclusion induces a split injection. -/
theorem Comparator.DaisyRips.hammingRipsInclusion_topHomology_split
    {α : Type} [DecidableEq α] [Fintype α] {Y : Set (Finset α)} (r : ℕ) (positive : 0 < r)
    {X : Set (Finset α)} (incl : X ⊆ Y) :
    CategoryTheory.IsSplitMono
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (2 ^ r - 1)).obj
        (ModuleCat.of ℤ ℤ)).map (hammingRipsInclusion r incl)) := sorry

/-- All valid marked complements of a nonempty downset are four-sphere bouquets. -/
theorem Comparator.DaisyRips.scaleThreeCubeMarking_downset_bouquet
    {n : ℕ} {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)]
    (marking : ScaleThreeCubeMarking D) (down : DownClosed D) (nonempty : D.Nonempty) :
    Nonempty (marking.Complement ≃ₕ SphereBouquet 4 (scaleThreeReplacementCount D)) := sorry

/-- The four-sphere multiplicity is recovered from the Euler characteristic. -/
theorem Comparator.DaisyRips.scaleThreeReplacementCount_eq_eulerCharacteristic
    {n : ℕ} {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)]
    (down : DownClosed D) (nonempty : D.Nonempty) :
    (scaleThreeReplacementCount D : ℤ) =
      integralHomologicalEulerCharacteristic (geometricRealization (scaleThreeRipsComplex D)) -
        1 + (coordinateCubes D 4).card := sorry

/-- An induced daisy cube is median exactly when its support family is flag. -/
theorem Comparator.DaisyRips.booleanDownsetGraph_isMedianGraph_iff.{u}
    {α : Type u} [DecidableEq α] {D : Set (Finset α)} (down : DownClosed D) (nonempty : D.Nonempty) :
    IsMedianGraph (booleanDownsetGraph D) ↔ MinimalNonfaceSizeBound D 2 := sorry

/-- Ordinary Tutte sufficiency under the excluded-minor hypothesis for elementary split matroids. -/
theorem Comparator.DaisyRips.matroidElementarySplit_invariants_eq_of_tutte_eq
    {α β : Type} [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (first : ¬ HasLoopParallelPairColoopMinor M) (second : ¬ HasLoopParallelPairColoopMinor N)
    (same : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := sorry

/-- The reduced core of a graphic Schubert matroid has at most one proper cyclic flat. -/
theorem Comparator.DaisyRips.hasAtMostOneProperCyclicFlat_reducedCore_of_graphic_schubert.{u}
    {α : Type u} [Fintype α] (M : Matroid α) (graphic : IsGraphicMatroid M)
    (schubert : IsSchubertMatroid M) :
    HasAtMostOneProperCyclicFlat (matroidReducedCore M) := sorry

/-- Avoiding a loop plus a triangle and its dual gives a paving or rank-one-pair core. -/
theorem Comparator.DaisyRips.hasPavingOrPairCore_of_avoidsLoopTriangleAndDual.{u}
    {α : Type u} [Fintype α] (M : Matroid α) (avoids : AvoidsLoopTriangleAndDual M) :
    HasPavingOrPairCore M := sorry

/-- The ordinary Tutte polynomial determines the three invariants for graphic Schubert matroids. -/
theorem Comparator.DaisyRips.matroidGraphicSchubert_invariants_eq_of_tutte_eq
    {α β : Type} [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (graphicM : IsGraphicMatroid M) (schubertM : IsSchubertMatroid M)
    (graphicN : IsGraphicMatroid N) (schubertN : IsSchubertMatroid N)
    (same : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := sorry

/-- The ordinary Tutte polynomial determines the three invariants in the two-excluded-minor class. -/
theorem Comparator.DaisyRips.matroidAvoidsLoopTriangleAndDual_invariants_eq_of_tutte_eq
    {α β : Type} [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (avoidsM : AvoidsLoopTriangleAndDual M) (avoidsN : AvoidsLoopTriangleAndDual N)
    (same : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := sorry

/-- Rational valuative Tutte universality for graphic Schubert matroids of fixed rank. -/
theorem Comparator.DaisyRips.matroidGraphicSchubert_tutte_universal
    {α : Type*} [Fintype α] (r : ℕ)
    (f : Matroid α → ℚ) (hval : IsMatroidValuationOnRank r f)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M) :
    ∃ L : MvPolynomial Bool ℚ →ₗ[ℚ] ℚ, ∀ M : Matroid α,
      IsGraphicMatroid M → IsSchubertMatroid M → M.E = Set.univ → M.eRank.toNat = r →
      L (matroidTuttePolynomialRat M) = f M := sorry

/-- Rational valuative Tutte universality in the two-excluded-minor class at fixed rank. -/
theorem Comparator.DaisyRips.matroidAvoidsLoopTriangleAndDual_tutte_universal
    {α : Type*} [Fintype α] (r : ℕ)
    (f : Matroid α → ℚ) (hval : IsMatroidValuationOnRank r f)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M) :
    ∃ L : MvPolynomial Bool ℚ →ₗ[ℚ] ℚ, ∀ M : Matroid α,
      AvoidsLoopTriangleAndDual M → M.E = Set.univ → M.eRank.toNat = r →
      L (matroidTuttePolynomialRat M) = f M := sorry

/-- The nonface correction obeys a product rule on disjoint coordinates. -/
theorem Comparator.DaisyRips.nonfaceDeletionCorrection_disjointFaceProduct.{u, v}
    {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (D : Set (Finset α)) (E : Set (Finset β)) :
    nonfaceDeletionCorrection (disjointFaceProduct D E) =
      E.toFinset.card * nonfaceDeletionCorrection D +
      D.toFinset.card * nonfaceDeletionCorrection E := sorry

/-- The five-coordinate nonflag example has one four-sphere and four seven-spheres. -/
theorem Comparator.DaisyRips.scaleThreeNonflagFamily_wedge :
    Nonempty (geometricRealization (scaleThreeRipsComplex scaleThreeNonflagFamily) ≃ₕ
      ScaleThreeSphereWedge 1 4) := sorry

/-- Ordinary Tutte sufficiency from a class condition on intrinsic connected components. -/
theorem Comparator.DaisyRips.matroid_invariants_eq_of_rankComponents_tutte_eq
    {α β : Type} [Fintype α] [Fintype β]
    (C : TutteComponentClass) (M : Matroid α) (N : Matroid β)
    (first : ∀ (X : Set α) (K : FiniteMatroidComponent.{0}), X ⊆ M.E →
      (M.eRk X).toNat + (M.eRk (M.E \ X)).toNat = M.eRank.toNat →
      MatroidRankConnected K.matroid → K.matroid.E.Nonempty → MatroidGroundIso (M ↾ X) K.matroid →
      C.Holds K)
    (second : ∀ (Y : Set β) (K : FiniteMatroidComponent.{0}), Y ⊆ N.E →
      (N.eRk Y).toNat + (N.eRk (N.E \ Y)).toNat = N.eRank.toNat →
      MatroidRankConnected K.matroid → K.matroid.E.Nonempty → MatroidGroundIso (N ↾ Y) K.matroid →
      C.Holds K)
    (same : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := sorry

/-- A line geometry with positive weights is realized by parallel copies and loops. -/
theorem Comparator.DaisyRips.rankThreeMatroid_realizes_weighted_lines.{u}
    {α : Type u} [Fintype α]
    (lines : Finset (Finset α)) (a : α → ℕ) (ell : ℕ) (positive : ∀ i, 0 < a i)
    (unique : ∀ P : Finset α, P.card = 2 → ∀ H ∈ lines, ∀ K ∈ lines,
      P ⊆ H → P ⊆ K → H = K)
    (triple : ∃ B : Finset α, B.card = 3 ∧ ∀ H ∈ lines, ¬ B ⊆ H) :
    ∃ W : Matroid ((Σ i, Fin (a i)) ⊕ Fin ell), W.E = Set.univ ∧ W.eRank = 3 ∧
      ∀ B : Set ((Σ i, Fin (a i)) ⊕ Fin ell),
        let I := Sum.inl ⁻¹' B
        let P : Set α := Sigma.fst '' I
        W.IsBase B ↔ Sum.inr ⁻¹' B = ∅ ∧ Set.InjOn Sigma.fst I ∧ P.encard = 3 ∧
          ∀ H ∈ lines, ¬ P ⊆ (H : Set α) := sorry

/-- The weighted realization has exactly the rank-two flats over selected lines and unclaimed pairs. -/
theorem Comparator.DaisyRips.rankThreeMatroid_realizes_weighted_line_flats.{u}
    {α : Type u} [Fintype α]
    (lines : Finset (Finset α)) (a : α → ℕ) (ell : ℕ) (positive : ∀ i, 0 < a i)
    (unique : ∀ P : Finset α, P.card = 2 → ∀ H ∈ lines, ∀ K ∈ lines,
      P ⊆ H → P ⊆ K → H = K)
    (triple : ∃ B : Finset α, B.card = 3 ∧ ∀ H ∈ lines, ¬ B ⊆ H) :
    ∃ W : Matroid ((Σ i, Fin (a i)) ⊕ Fin ell), W.E = Set.univ ∧ W.eRank = 3 ∧
      (∀ B : Set ((Σ i, Fin (a i)) ⊕ Fin ell),
        let I := Sum.inl ⁻¹' B
        let P : Set α := Sigma.fst '' I
        W.IsBase B ↔ Sum.inr ⁻¹' B = ∅ ∧ Set.InjOn Sigma.fst I ∧ P.encard = 3 ∧
          ∀ H ∈ lines, ¬ P ⊆ (H : Set α)) ∧
      (∀ F : Set ((Σ i, Fin (a i)) ⊕ Fin ell), W.IsFlat F ∧ W.eRk F = 2 ↔
        ∃ H : Finset α,
          ((H ∈ lines ∧ 2 ≤ H.card) ∨ (H.card = 2 ∧ ∀ K ∈ lines, ¬ H ⊆ K)) ∧
          F = Sum.inl '' (Sigma.fst ⁻¹' (H : Set α)) ∪ Set.range Sum.inr) := sorry

/-- The price and cubic bounds hold over the real variables. -/
theorem Comparator.DaisyRips.corankThreeUniform_realPriceAndCubicBounds.{u}
    {ι : Type u} (ell A gMinusFour : ℕ) (large : 40 ≤ A) :
    let n := ell + A + gMinusFour + 4
    let anchor := corankThreeUniformSingletonAnchor n ell A
    (∀ theta : ℝ, theta ≤ (A : ℝ) - 1 →
      (∀ i j : ℕ, 0 < i → 0 < j → i + j < A →
        0 < corankThreeUniformRealDiscountedPrice n ell A anchor theta i j) ∧
      ∀ (S : Finset ι) (a : ι → ℕ),
        let required : ℝ := ↑(((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) *
          corankThreeUniformSingletonCost n ell A -
          (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a))
        let price := corankThreeUniformRealDiscountedPriceSum n ell A anchor theta S a
        ((∑ i ∈ S, a i = A) → (∀ i ∈ S, 0 < a i) → (∀ i ∈ S, a i < A) → required ≤ price) ∧
        (∀ s : ℕ, s < A → 3 ≤ S.card → (∑ i ∈ S, a i = s) →
          (∀ i ∈ S, 0 < a i) → required < price)) ∧
    (∀ x : ℝ, 0 ≤ x → 0 < corankThreeUniformRealQ ell A gMinusFour x) ∧
    StrictMonoOn (corankThreeUniformRealQ ell A gMinusFour) (Set.Ici 0) ∧
    AntitoneOn (fun x : ℝ => corankThreeUniformRealQ ell A gMinusFour x / ((A : ℝ) + 2 + x)^3)
      (Set.Ici 0) := sorry

/-- In the first possible positive degree at least two, the spherical Hurewicz map is injective. -/
theorem Comparator.DaisyRips.sphericalHurewicz_injective
    {X : Type} [TopologicalSpace X] (x : X) [PathConnectedSpace X] (d : ℕ)
    (e : ModuleCat.of ℤ ℤ ≅ integralSingularHomology (d + 2) (EuclideanSphereModel (d + 2)))
    (hπ : ∀ k : ℕ, 0 < k → k < d + 2 → Subsingleton (HomotopyGroup.Pi k X x)) :
    Function.Injective (sphericalHurewicz (Nat.zero_lt_succ (d + 1)) x (e.hom 1)) := sorry

/-- A simply connected finite realization with vanishing positive integral homology is contractible. -/
theorem Comparator.DaisyRips.finiteRealization_contractible_of_acyclic
    {V : Type} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) [SimplyConnectedSpace (geometricRealization K)]
    (hH : ∀ n : ℕ, 0 < n → IsZero (integralSingularHomology n (geometricRealization K))) :
    ContractibleSpace (geometricRealization K) := sorry

/-- For the marked complement, an isomorphism on integral fourth homology detects a homotopy equivalence. -/
theorem Comparator.DaisyRips.scaleThreeCubeMarking_complement_homotopyEquiv_of_homologyIso
    {n : ℕ} {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty)
    (F : C(SphereBouquet 4 (scaleThreeReplacementCount D), M.Complement))
    [IsIso (integralSingularHomologyMap 4 F)] :
    ∃ E : SphereBouquet 4 (scaleThreeReplacementCount D) ≃ₕ M.Complement, E.toFun = F := sorry

/-- Rooting at the empty face gives the face enumerator evaluated at the sum of the variables. -/
theorem Comparator.DaisyRips.rootedDistanceCubePolynomial_empty.{u}
    {α : Type u} [DecidableEq α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (h₀ : (∅ : Finset α) ∈ D) :
    rootedDistanceCubePolynomial (D := D) ⟨∅, h₀⟩ =
      ((faceEnumerator D).map (Polynomial.C : ℚ →+* Polynomial ℚ)).comp
        (Polynomial.X + Polynomial.C (Polynomial.X : Polynomial ℚ)) := sorry

/-- Deleting the interior of a cross-polytope facet gives a closed ball. -/
theorem Comparator.DaisyRips.crossPolytope_withoutFacet_isClosedBall
    (d : ℕ) {F : Finset (Fin (d + 1) × Bool)}
    (hF : F ∈ cliqueComplex (crossPolytopeGraph d)) (hcard : F.card = d + 1) :
    Nonempty (realizationOnFaces (cliqueComplex (crossPolytopeGraph d))
      (fun S => ¬ F ⊆ S) ≃ₜ EuclideanClosedBall d) := sorry

/-- The closed-ball result holds for an induced cross-polytope in an ambient complex. -/
theorem Comparator.DaisyRips.realizationOnFaces_crossPolytope_withoutFacet_isClosedBall.{u}
    {V : Type u} [DecidableEq V] [Finite V] (K : AbstractSimplicialComplex V)
    (d : ℕ) (e : Fin (d + 1) × Bool ↪ V)
    (hFaces : ∀ F, F.image e ∈ K ↔ F ∈ cliqueComplex (crossPolytopeGraph d))
    {U : Finset V} (hU : U ∈ K) (hCard : U.card = d + 1)
    (hRange : (U : Set V) ⊆ Set.range e) :
    Nonempty.{u + 1} (realizationOnFaces K (fun F => (F : Set V) ⊆ Set.range e ∧ ¬ U ⊆ F) ≃ₜ
      EuclideanClosedBall d) := sorry

/-- A marked coordinate cube with the mark interior removed is a closed seven-ball. -/
theorem Comparator.DaisyRips.scaleThreeCubeMarking_cubeComplement_isClosedBall
    {α : Type} [DecidableEq α] [Fintype α] {D : Set (Finset α)}
    (M : ScaleThreeCubeMarking D) (c : ↥(coordinateCubes D 4)) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex D)
      (fun F => (F : Set D) ⊆ Set.range (cubePairEmbedding c ∅) ∧ ¬ M.facet c ⊆ F) ≃ₜ
      EuclideanClosedBall 7) := sorry

/-- Reattaching the deletion-shell marks adds one six-sphere per four-subset. -/
theorem Comparator.DaisyRips.scaleThreeLinkDeletionShell_trim_reattach.{u}
    {α : Type u} [LinearOrder α] [Fintype α] (A : Finset α) (hA : A.Nonempty) :
    ∃ p : ScaleThreeTrimmedDeletionShell A,
      Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A)) ≃ₕ
        PointedWedge p (sphereBouquetBasepoint 6 (A.card.choose 4))) := sorry

/-- The trimmed deletion shell is simply connected. -/
theorem Comparator.DaisyRips.scaleThreeLinkDeletionShell_trim_simplyConnected
    {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    SimplyConnectedSpace (ScaleThreeTrimmedDeletionShell A) := sorry

/-- All positive integral homology of the trimmed deletion shell vanishes. -/
theorem Comparator.DaisyRips.scaleThreeLinkDeletionShell_trim_integralHomology_isZero
    {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) (k : ℕ) (hk : k ≠ 0) :
    IsZero (integralSingularHomology k (ScaleThreeTrimmedDeletionShell A)) := sorry

/-- The trimmed deletion shell is contractible by homology Whitehead. -/
theorem Comparator.DaisyRips.scaleThreeLinkDeletionShell_trim_contractible_of_whitehead
    {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    ContractibleSpace (ScaleThreeTrimmedDeletionShell A) := sorry
