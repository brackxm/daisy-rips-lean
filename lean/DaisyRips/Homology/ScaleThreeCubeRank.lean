/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.CubePolynomial
import DaisyRips.Combinatorics.ScaleThreeFlagCount
import DaisyRips.Combinatorics.ScaleThreeOrderFreeCount
import DaisyRips.Homology.BouquetHomologyVanishing
import DaisyRips.Homology.ScaleThreeCoordinateCube
import DaisyRips.Homology.OrderedCubeFacet
import DaisyRips.Homology.NormalizedComplexComparison
import DaisyRips.Homology.HammingRipsHomology
import DaisyRips.Homology.SphericalHurewicz
import DaisyRips.Homology.WhiteheadReduction
import DaisyRips.Homology.SingularStraightening
import DaisyRips.Homology.HurewiczInjectivity
import DaisyRips.Topology.SphereBouquetConnectivity
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.PID

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex Finset Convexity ContinuousMap
open scoped Classical Simplicial symmDiff

namespace DaisyRips

noncomputable section

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

private abbrev CubeIndex {α : Type} [DecidableEq α] [Fintype α] (D : Set (Finset α)) :=
  ↥(coordinateCubes D 4)

variable {α : Type} [DecidableEq α] [Fintype α] {D : Set (Finset α)}

/-- The realization map induced by inclusion of Hamming vertex subsets. -/
def scaleThreeRipsInclusion {E : Set (Finset α)} (h : E ⊆ D) :
    TopCat.of (geometricRealization (scaleThreeRipsComplex E)) ⟶
      TopCat.of (geometricRealization (scaleThreeRipsComplex D)) :=
  TopCat.ofHom (scaleThreeRipsInclusionMap h)

private abbrev scaleThreeH7Functor : TopCat ⥤ ModuleCat ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 7).obj ℤₘ

private theorem index_mem (c : CubeIndex D) :
    c.val.2 ⊆ c.val.1 ∧ c.val.2.card = 4 ∧ coordinateCubeVertices c.val.1 c.val.2 ⊆ D :=
  mem_coordinateCubes.mp c.prop

private def indexBottom (c : CubeIndex D) : Finset α := c.val.1 \ c.val.2

private def indexVarying (c : CubeIndex D) : Fin 4 ↪ α :=
  (c.val.2.equivFinOfCardEq (index_mem c).2.1).symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.coe_injective⟩

private theorem indexVarying_image (c : CubeIndex D) : univ.map (indexVarying c) = c.val.2 := by
  ext a
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ((c.val.2.equivFinOfCardEq (index_mem c).2.1).symm i).prop
  · intro ha
    let i := c.val.2.equivFinOfCardEq (index_mem c).2.1 ⟨a, ha⟩
    exact ⟨i, Finset.mem_univ _, congrArg Subtype.val ((c.val.2.equivFinOfCardEq
      (index_mem c).2.1).symm_apply_apply ⟨a, ha⟩)⟩

private theorem indexBottom_disjoint (c : CubeIndex D) :
    Disjoint (indexBottom c) (univ.map (indexVarying c)) := by
  rw [indexVarying_image]
  exact Finset.sdiff_disjoint

private theorem indexTop (c : CubeIndex D) :
    indexBottom c ∪ univ.map (indexVarying c) = c.val.1 := by
  rw [indexVarying_image, indexBottom, Finset.sdiff_union_of_subset (index_mem c).1]

private theorem indexVertex_mem (c : CubeIndex D) (p : Finset (Fin 4)) :
    coordinateFourCubeVertex (indexBottom c) (indexVarying c) p ∈ D := by
  apply (index_mem c).2.2
  refine ⟨Finset.subset_union_left, ?_⟩
  rw [← indexTop c]
  exact Finset.union_subset_union Finset.Subset.rfl (Finset.map_subset_map.mpr (subset_univ p))

private def indexEmbedding (c : CubeIndex D) : Finset (Fin 4) ↪ D :=
  scaleThreeCoordinateCubeEmbeddingOfContained (indexBottom_disjoint c) (indexVertex_mem c)

private theorem indexEmbedding_faces (c : CubeIndex D) :
    ∀ s : Finset (Finset (Fin 4)), s ∈ cliqueComplex fourCubeScaleThreeGraph →
      s.image (indexEmbedding c) ∈ scaleThreeRipsComplex D :=
  scaleThreeCoordinateCubeEmbeddingOfContained_faces (indexBottom_disjoint c) (indexVertex_mem c)

/-- Realization inclusion of the Rips sphere of a contained coordinate cube. -/
def scaleThreeRipsCubeInclusion (c : ↥(coordinateCubes D 4)) :
    TopCat.of FourCubeScaleThreeRealization ⟶
      TopCat.of (geometricRealization (scaleThreeRipsComplex D)) :=
  TopCat.ofHom (realizationMap (indexEmbedding c) (indexEmbedding_faces c))

private theorem index_eq_of_marker_contained {c d : CubeIndex D} (toggle : Finset (Fin 4))
    (h : ∀ x ∈ translatedCoordinateFourCubeMarker (indexBottom c) (indexVarying c) toggle,
      x ∈ Set.range (coordinateFourCubeVertex (indexBottom d) (indexVarying d))) : c = d := by
  obtain ⟨hb, ht⟩ := translatedCoordinateFourCubeMarker_separates_cubes (indexBottom_disjoint c)
    (indexBottom_disjoint d) toggle h
  have htop : c.val.1 = d.val.1 := by rw [← indexTop c, ← indexTop d, hb, ht]
  have hdirs := (indexVarying_image c).symm.trans (ht.trans (indexVarying_image d))
  exact Subtype.ext (Sigma.ext htop (heq_of_eq hdirs))


/-- The vertex embedding of a coordinate four-cube in cross-polytope coordinates. -/
def cubePairEmbedding (c : CubeIndex D) (toggle : Finset (Fin 4)) : Fin 8 × Bool ↪ D :=
  (fourCubeScaleThreeGraphIso.trans (fourCubeScaleThreeToggle toggle)).toEquiv.toEmbedding.trans
    (indexEmbedding c)

private def cubeVertices (toggle : Finset (Fin 4)) (b : Fin 8 → Bool) : Fin 8 → Finset (Fin 4) :=
  fun i => fourCubeScaleThreeToggle toggle (fourCubeScaleThreeGraphIso (i, b i))

private theorem cubeMarker_image (c : CubeIndex D) (toggle : Finset (Fin 4)) :
    ((univ : Finset (Fin 8)).image (fun i => (cubePairEmbedding c toggle (i, true)).val)) =
      translatedCoordinateFourCubeMarker (indexBottom c) (indexVarying c) toggle := by
  let v := coordinateFourCubeVertex (indexBottom c) (indexVarying c)
  change (univ : Finset (Fin 8)).image (fun i => v (fourCubeScaleThreeGraphIso (i, true) ∆ toggle)) = _
  unfold translatedCoordinateFourCubeMarker coordinateFourCubeMarker
  rw [Finset.image_image, ← fourCubeScaleThreeGraphIso_image_true, Finset.image_image]
  apply Finset.image_congr
  intro i _
  exact (coordinateFourCubeVertex_toggle (indexBottom_disjoint c) _ _).symm

private theorem cubeVertices_face (toggle : Finset (Fin 4)) (b : Fin 8 → Bool) :
    (univ : Finset (Fin 8)).image (cubeVertices toggle b) ∈ cliqueComplex fourCubeScaleThreeGraph := by
  let g := fourCubeScaleThreeToggle toggle
  change (univ : Finset (Fin 8)).image (g ∘ fun i => fourCubeScaleThreeGraphIso (i, b i)) ∈ _
  rw [← Finset.image_image]
  have h := fourCubeScaleThree_selected_face b
  refine ⟨h.1.image _, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact g.map_adj_iff.mpr (h.2 ha hb (fun he => hxy (congrArg g he)))

private theorem cubeAmbientFace (c : CubeIndex D) (toggle : Finset (Fin 4)) (b : Fin 8 → Bool) :
    (univ : Finset (Fin 8)).image (fun i => cubePairEmbedding c toggle (i, b i)) ∈
      scaleThreeRipsComplex D := by
  change (univ : Finset (Fin 8)).image (indexEmbedding c ∘ cubeVertices toggle b) ∈ _
  rw [← Finset.image_image]
  exact indexEmbedding_faces c _ (cubeVertices_face toggle b)

private theorem cubeAmbientMarker_maximal (c : CubeIndex D) (toggle : Finset (Fin 4))
    (F : Finset D) (hF : F ∈ scaleThreeRipsComplex D)
    (hFmarker : (univ : Finset (Fin 8)).image (fun i => cubePairEmbedding c toggle (i, true)) ⊆ F) :
    F = (univ : Finset (Fin 8)).image (fun i => cubePairEmbedding c toggle (i, true)) := by
  refine Finset.Subset.antisymm ?_ hFmarker
  intro x hx
  by_contra hnot
  have hout : x.val ∉ translatedCoordinateFourCubeMarker (indexBottom c) (indexVarying c) toggle := by
    rw [← cubeMarker_image c toggle]
    intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    exact hnot (Finset.mem_image.mpr ⟨i, hi, Subtype.ext he⟩)
  obtain ⟨y, hy, hd⟩ := translatedCoordinateFourCubeMarker_maximal (indexBottom_disjoint c) toggle hout
  rw [← cubeMarker_image c toggle] at hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  have hxi : x ≠ cubePairEmbedding c toggle (i, true) := fun he =>
    hnot (Finset.mem_image.mpr ⟨i, hi, he.symm⟩)
  exact (not_le_of_gt hd) (hF.2 hx (hFmarker (Finset.mem_image.mpr ⟨i, hi, rfl⟩)) hxi).2


private theorem indexDetector_exists (c : CubeIndex D) (toggle : Finset (Fin 4)) :
    ∃ (z : ℤₘ ⟶ integralSingularHomology 7 FourCubeScaleThreeRealization)
      (detector : integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex D)) ⟶ ℤₘ),
      z ≫ scaleThreeH7Functor.map (scaleThreeRipsCubeInclusion c) ≫ detector = 𝟙 _ ∧
      (∀ d : CubeIndex D, d ≠ c → scaleThreeH7Functor.map (scaleThreeRipsCubeInclusion d) ≫ detector = 0) ∧
      ∀ {E : Set (Finset α)} (h : E ⊆ D), coordinateFourCubeVertex (indexBottom c)
        (indexVarying c) toggle ∉ E → scaleThreeH7Functor.map (scaleThreeRipsInclusion h) ≫ detector = 0 := by
  obtain ⟨n, e, horder⟩ := exists_pair_order_embedding (cubePairEmbedding c toggle)
  let K := cliqueComplex fourCubeScaleThreeGraph
  let L := scaleThreeRipsComplex D
  let X (d : CubeIndex D) : SSet.{0} := abstractComplexSubcomplex K ((indexEmbedding d).trans e)
  let Y : SSet.{0} := abstractComplexSubcomplex L e
  let inclusion (d : CubeIndex D) : X d ⟶ Y := SSet.Subcomplex.homOfLE
      (abstractComplexSubcomplex_le_of_embedding (indexEmbedding d) (indexEmbedding_faces d) e)
  let ambientFacet (b : Fin 8 → Bool) : Y.nonDegenerate 7 :=
    abstractComplexOrderedSimplex L e (fun i => cubePairEmbedding c toggle (i, b i))
      (horder b) (cubeAmbientFace c toggle b)
  let localFacet (b : Fin 8 → Bool) : (X c).nonDegenerate 7 :=
    abstractComplexOrderedSimplex K ((indexEmbedding c).trans e) (cubeVertices toggle b)
      (horder b) (cubeVertices_face toggle b)
  have hmap (b : Fin 8 → Bool) : (inclusion c).app _ (localFacet b).val = (ambientFacet b).val := by
    apply Subtype.ext
    rfl
  have hmax := abstractComplexOrderedSimplex_maximal L e
    (fun i => cubePairEmbedding c toggle (i, true)) (horder (fun _ => true))
    (cubeAmbientFace c toggle (fun _ => true)) (cubeAmbientMarker_maximal c toggle)
  let test := normalizedHomologySimplexCoefficient (ambientFacet (fun _ => true)) hmax
  let norm (d : CubeIndex D) := abstractComplexNormalizedHomologyIso K ((indexEmbedding d).trans e) 7
  let normY := abstractComplexNormalizedHomologyIso L e 7
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 7).obj ℤₘ
  have hnat (d : CubeIndex D) :
      H.map (scaleThreeRipsCubeInclusion d) ≫ normY.inv =
        (norm d).inv ≫ homologyMap (SSet.normalizedChainComplexMap (inclusion d) ℤₘ) 7 := by
    let isoX := norm d
    have he := abstractComplexNormalizedHomologyIso_embedding_naturality
      (indexEmbedding d) (indexEmbedding_faces d) e 7
    change homologyMap (SSet.normalizedChainComplexMap (inclusion d) ℤₘ) 7 ≫ normY.hom =
      isoX.hom ≫ H.map (scaleThreeRipsCubeInclusion d) at he
    rw [← cancel_mono normY.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, he, Iso.inv_hom_id_assoc]
  have hface (b : Fin 8 → Bool) (i : Fin 8) :
      (X c).δ i (localFacet (flipFacetBit i b)).val = (X c).δ i (localFacet b).val := by
    apply Subtype.ext
    ext j : 2
    change (((indexEmbedding c).trans e) (cubeVertices toggle (flipFacetBit i b) (i.succAbove j))).val =
      (((indexEmbedding c).trans e) (cubeVertices toggle b (i.succAbove j))).val
    simp [cubeVertices, flipFacetBit]
  let z := oppositePairHomologyCycle (fun b => (localFacet b).val) hface
  refine ⟨z ≫ (norm c).hom, normY.inv ≫ test, ?_, ?_, ?_⟩
  · change (z ≫ (norm c).hom) ≫ H.map (scaleThreeRipsCubeInclusion c) ≫ normY.inv ≫ test = 𝟙 _
    simp only [Category.assoc]
    rw [← Category.assoc (H.map (scaleThreeRipsCubeInclusion c)), hnat c, Category.assoc,
      Iso.hom_inv_id_assoc]
    change ((X c).normalizedChainComplex ℤₘ).liftCycles _ _ _ _ ≫
      ((X c).normalizedChainComplex ℤₘ).homologyπ 7 ≫
        homologyMap (SSet.normalizedChainComplexMap (inclusion c) ℤₘ) 7 ≫
          normalizedHomologySimplexCoefficient (ambientFacet (fun _ => true)) hmax = 𝟙 _
    rw [← Category.assoc (((X c).normalizedChainComplex ℤₘ).liftCycles _ _ _ _),
      normalizedHomologySimplexCoefficient_map_cycle]
    have hinj : Function.Injective (fun b => (ambientFacet b).val) := by
      intro b b' he
      funext i
      have hx : e (cubePairEmbedding c toggle (i, b i)) = e (cubePairEmbedding c toggle (i, b' i)) :=
        congrArg (fun w : Y _⦋7⦌ => w.val i) he
      exact congrArg Prod.snd ((cubePairEmbedding c toggle).injective (e.injective hx))
    simpa only [oppositePairFacetChain, Preadditive.sum_comp, Preadditive.zsmul_comp,
      SSet.ι_normalizedChainComplexMap_f_assoc, hmap, facetSign_all_true, one_smul] using
        oppositePairFacetChain_coefficient (fun b => (ambientFacet b).val) hinj
          (fun _ => true) (ambientFacet (fun _ => true)).prop
  · intro d hd
    change H.map (scaleThreeRipsCubeInclusion d) ≫ normY.inv ≫ test = 0
    rw [← Category.assoc, hnat d, Category.assoc]
    change (norm d).inv ≫ homologyMap (SSet.normalizedChainComplexMap (inclusion d) ℤₘ) 7 ≫
      normalizedHomologySimplexCoefficient (ambientFacet (fun _ => true)) hmax = 0
    rw [normalizedHomologySimplexCoefficient_map_eq_zero (inclusion d) _ hmax, Limits.comp_zero]
    intro w he
    apply hd
    symm
    apply index_eq_of_marker_contained toggle
    intro x hx
    rw [← cubeMarker_image c toggle] at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨S, _, hS⟩ := (mem_abstractComplexSubcomplex_iff K ((indexEmbedding d).trans e)
      w.val).mp w.prop
    obtain ⟨v, _, hval⟩ := Finset.mem_map.mp (hS i)
    have he' : w.val i = e (cubePairEmbedding c toggle (i,true)) :=
      congrArg (fun u : Y _⦋7⦌ => u.val i) he
    exact ⟨v, congrArg Subtype.val (e.injective (hval.trans he'))⟩
  · intro E hE hmissing
    let j := scaleThreeVertexInclusion hE
    let jfaces := scaleThreeVertexInclusion_faces hE
    let L' := scaleThreeRipsComplex E
    let Y' : SSet.{0} := abstractComplexSubcomplex L' (j.trans e)
    let j' : Y' ⟶ Y := SSet.Subcomplex.homOfLE
      (abstractComplexSubcomplex_le_of_embedding j jfaces e)
    let normE := abstractComplexNormalizedHomologyIso L' (j.trans e) 7
    have hnatE : H.map (scaleThreeRipsInclusion hE) ≫ normY.inv =
        normE.inv ≫ homologyMap (SSet.normalizedChainComplexMap j' ℤₘ) 7 := by
      have he := abstractComplexNormalizedHomologyIso_embedding_naturality j jfaces e 7
      change homologyMap (SSet.normalizedChainComplexMap j' ℤₘ) 7 ≫ normY.hom =
        normE.hom ≫ H.map (scaleThreeRipsInclusion hE) at he
      rw [← cancel_mono normY.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.assoc, he, Iso.inv_hom_id_assoc]
    change H.map (scaleThreeRipsInclusion hE) ≫ normY.inv ≫ test = 0
    rw [← Category.assoc, hnatE, Category.assoc]
    change normE.inv ≫ homologyMap (SSet.normalizedChainComplexMap j' ℤₘ) 7 ≫
      normalizedHomologySimplexCoefficient (ambientFacet (fun _ => true)) hmax = 0
    rw [normalizedHomologySimplexCoefficient_map_eq_zero j' _ hmax, Limits.comp_zero]
    intro w he
    apply hmissing
    have hm := coordinateFourCubeVertex_mem_translatedMarker (indexBottom_disjoint c) toggle
    rw [← cubeMarker_image c toggle] at hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    obtain ⟨S, _, hS⟩ := (mem_abstractComplexSubcomplex_iff L' (j.trans e) w.val).mp w.prop
    obtain ⟨v, _, hval⟩ := Finset.mem_map.mp (hS i)
    have he' : w.val i = e (cubePairEmbedding c toggle (i, true)) :=
      congrArg (fun u : Y _⦋7⦌ => u.val i) he
    have hjv := congrArg Subtype.val (e.injective (hval.trans he'))
    exact (hjv.trans hi) ▸ v.prop

private theorem exists_indexVertex_eq (c : CubeIndex D) {x : Finset α}
    (hx : x ∈ coordinateCubeVertices c.val.1 c.val.2) :
    ∃ p, coordinateFourCubeVertex (indexBottom c) (indexVarying c) p = x := by
  let e := indexVarying c
  refine ⟨coordinateFourCubeProjection e x, ?_⟩
  ext a
  by_cases ha : a ∈ (univ : Finset (Fin 4)).map e
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    have hnot : e i ∉ indexBottom c := fun hb =>
      Finset.disjoint_left.mp (indexBottom_disjoint c) hb
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    change e i ∈ coordinateFourCubeVertex (indexBottom c) e (coordinateFourCubeProjection e x) ↔ _
    simp [coordinateFourCubeVertex, coordinateFourCubeProjection, hnot]
  · have hnot : a ∉ (coordinateFourCubeProjection e x).map e := fun hp =>
      ha (Finset.map_subset_map.mpr (Finset.subset_univ _) hp)
    change a ∈ coordinateFourCubeVertex (indexBottom c) e (coordinateFourCubeProjection e x) ↔ _
    simp only [coordinateFourCubeVertex, Finset.mem_union, hnot, or_false]
    exact ⟨fun ha' => hx.1 ha', fun h => Finset.mem_sdiff.mpr ⟨hx.2 h,
      fun hv => ha ((indexVarying_image c).symm ▸ hv)⟩⟩

/-- A missing vertex of a coordinate cube yields an ambient homology
coefficient which kills the image of the subset and all other cube classes. -/
theorem scaleThreeRips_missingCube_detector {E : Set (Finset α)} (h : E ⊆ D)
    (c : ↥(coordinateCubes D 4)) (hmissing : ¬ coordinateCubeVertices c.val.1 c.val.2 ⊆ E) :
    ∃ (z : ℤₘ ⟶ integralSingularHomology 7 FourCubeScaleThreeRealization)
      (detector : integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex D)) ⟶ ℤₘ),
      z ≫ scaleThreeH7Functor.map (scaleThreeRipsCubeInclusion c) ≫ detector = 𝟙 _ ∧
      (∀ d : ↥(coordinateCubes D 4), d ≠ c →
        scaleThreeH7Functor.map (scaleThreeRipsCubeInclusion d) ≫ detector = 0) ∧
      scaleThreeH7Functor.map (scaleThreeRipsInclusion h) ≫ detector = 0 := by
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hmissing
  obtain ⟨p, hp⟩ := exists_indexVertex_eq c hx
  obtain ⟨z, detector, hself, hother, hsubset⟩ := indexDetector_exists c p
  exact ⟨z, detector, hself, hother, hsubset h (hp.symm ▸ hx')⟩

local notation "H₇" => integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex D))

/-- The class of a contained coordinate cube, with orientation induced by
the chosen coordinates and the fixed orientation of the four-cube sphere. -/
def scaleThreeRipsCubeClass (c : ↥(coordinateCubes D 4)) : H₇ :=
  (fourCubeScaleThreeIntegralH7Iso.inv ≫ scaleThreeH7Functor.map (scaleThreeRipsCubeInclusion c)).hom 1

private theorem cubeClass_detector_ne_zero (c : CubeIndex D)
    {z : ℤₘ ⟶ integralSingularHomology 7 FourCubeScaleThreeRealization}
    {q : H₇ ⟶ ℤₘ}
    (h : z ≫ scaleThreeH7Functor.map (scaleThreeRipsCubeInclusion c) ≫ q = 𝟙 _) :
    q.hom (scaleThreeRipsCubeClass c) ≠ 0 := by
  intro hn
  let e := fourCubeScaleThreeIntegralH7Iso
  let i := scaleThreeH7Functor.map (scaleThreeRipsCubeInclusion c)
  have hz : e.inv ≫ i ≫ q = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (e.inv ≫ i ≫ q).hom 1 = 0
    simpa only [scaleThreeRipsCubeClass, ModuleCat.hom_comp, LinearMap.comp_apply, e, i] using hn
  have hi : z ≫ i ≫ q = 0 := by
    calc
      _ = (z ≫ e.hom) ≫ e.inv ≫ i ≫ q := by simp
      _ = _ := by rw [hz, Limits.comp_zero]
  have he := congrArg (fun f : ℤₘ ⟶ ℤₘ => f.hom 1) (h.symm.trans hi)
  simp at he

/-- The oriented classes of contained cubes are linearly independent. -/
theorem scaleThreeRipsCubeClass_linearIndependent :
    LinearIndependent ℤ (scaleThreeRipsCubeClass (D := D)) := by
  classical
  let q (c : CubeIndex D) := (indexDetector_exists c ∅).choose_spec.choose
  have hq (c : CubeIndex D) := (indexDetector_exists c ∅).choose_spec.choose_spec
  apply Fintype.linearIndependent_iff.mpr
  intro a ha c
  have he := congrArg (q c).hom ha
  simp only [map_sum, map_smul, map_zero] at he
  rw [Finset.sum_eq_single c] at he
  · exact (mul_eq_zero.mp he).resolve_right (cubeClass_detector_ne_zero c (hq c).1)
  · intro d _ hd
    have h := congrArg (fun f => f.hom (fourCubeScaleThreeIntegralH7Iso.inv.hom 1)) ((hq c).2.1 d hd)
    have hzero : (q c).hom (scaleThreeRipsCubeClass d) = 0 := by
      simpa only [scaleThreeRipsCubeClass, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] using h
    simp [hzero]
  · simp

/-- A coordinate cube contained in a Hamming subset is also contained in
any larger subset, with its top vertex and varying coordinates unchanged. -/
def scaleThreeCubeIndexInclusion {E : Set (Finset α)} (h : E ⊆ D)
    (c : ↥(coordinateCubes E 4)) : ↥(coordinateCubes D 4) :=
  ⟨c.val, mem_coordinateCubes.mpr ⟨(index_mem c).1, (index_mem c).2.1,
    (index_mem c).2.2.trans h⟩⟩

private theorem cubeInclusion_comp {E : Set (Finset α)} (h : E ⊆ D) (c : CubeIndex E) :
    scaleThreeRipsCubeInclusion c ≫ scaleThreeRipsInclusion h =
      scaleThreeRipsCubeInclusion (scaleThreeCubeIndexInclusion h c) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (x.1.map (indexEmbedding c)).map (scaleThreeVertexInclusion h) =
    x.1.map (indexEmbedding (scaleThreeCubeIndexInclusion h c))
  rw [← StdSimplex.map_comp]
  rfl

theorem scaleThreeRipsCubeClass_map {E : Set (Finset α)} (h : E ⊆ D)
    (c : ↥(coordinateCubes E 4)) :
    (scaleThreeH7Functor.map (scaleThreeRipsInclusion h)).hom (scaleThreeRipsCubeClass c) =
      scaleThreeRipsCubeClass (scaleThreeCubeIndexInclusion h c) := by
  simp only [scaleThreeRipsCubeClass, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (scaleThreeH7Functor.map (scaleThreeRipsCubeInclusion c) ≫ scaleThreeH7Functor.map (scaleThreeRipsInclusion h)).hom
    (fourCubeScaleThreeIntegralH7Iso.inv.hom 1) = _
  rw [← scaleThreeH7Functor.map_comp, cubeInclusion_comp]

/-- The ambient cube basis restricts to exactly the cubes contained in the
vertex subset, provided the inclusion is injective on H₇. -/
noncomputable def scaleThreeRipsCubeBasis_of_ambient {E : Set (Finset α)} (h : E ⊆ D)
    (hamb : Submodule.span ℤ (Set.range (scaleThreeRipsCubeClass (D := D))) = ⊤)
    (hinj : Function.Injective (scaleThreeH7Functor.map (scaleThreeRipsInclusion h)).hom) :
    Module.Basis (↥(coordinateCubes E 4)) ℤ
      (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex E))) := by
  classical
  apply Module.Basis.mk scaleThreeRipsCubeClass_linearIndependent
  intro x _
  let j := (scaleThreeH7Functor.map (scaleThreeRipsInclusion h)).hom
  have hx : j x ∈ Submodule.span ℤ (Set.range (scaleThreeRipsCubeClass (D := D))) := by
    rw [hamb]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have hsupport (c : CubeIndex D) (hc : c ∈ a.support) :
      coordinateCubeVertices c.val.1 c.val.2 ⊆ E := by
    by_contra hn
    obtain ⟨z, q, hdiag, hoff, him⟩ := scaleThreeRips_missingCube_detector h c hn
    have hs := congrArg q.hom ha
    have hzero : q.hom (j x) = 0 := by
      have he := congrArg (fun f => f.hom x) him
      simpa only [j, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] using he
    simp only [Finsupp.sum, map_sum, map_smul, hzero] at hs
    rw [Finset.sum_eq_single_of_mem c hc] at hs
    · have hcz := (mul_eq_zero.mp hs).resolve_right (cubeClass_detector_ne_zero c hdiag)
      exact (Finsupp.mem_support_iff.mp hc) hcz
    · intro d _ hd
      have hd' := congrArg (fun f => f.hom (fourCubeScaleThreeIntegralH7Iso.inv.hom 1)) (hoff d hd)
      have hd0 : q.hom (scaleThreeRipsCubeClass d) = 0 := by
        simpa only [scaleThreeRipsCubeClass, ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.hom_zero, LinearMap.zero_apply] using hd'
      simp [hd0]
  let W := Submodule.span ℤ (Set.range (scaleThreeRipsCubeClass (D := E)))
  have hmem : j x ∈ W.map j := by
    rw [← ha]
    apply Submodule.sum_mem
    intro c hc
    apply Submodule.smul_mem
    let c' : CubeIndex E := ⟨c.val, mem_coordinateCubes.mpr ⟨(index_mem c).1,
      (index_mem c).2.1, hsupport c hc⟩⟩
    have he : scaleThreeCubeIndexInclusion h c' = c := Subtype.ext rfl
    refine Submodule.mem_map.mpr ⟨scaleThreeRipsCubeClass c', Submodule.subset_span ⟨c', rfl⟩, ?_⟩
    exact (scaleThreeRipsCubeClass_map h c').trans (congrArg scaleThreeRipsCubeClass he)
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hmem
  exact hinj he ▸ hy

@[simp] theorem scaleThreeRipsCubeBasis_of_ambient_apply {E : Set (Finset α)} (h : E ⊆ D)
    (hamb : Submodule.span ℤ (Set.range (scaleThreeRipsCubeClass (D := D))) = ⊤)
    (hinj : Function.Injective (scaleThreeH7Functor.map (scaleThreeRipsInclusion h)).hom)
    (c : ↥(coordinateCubes E 4)) :
    scaleThreeRipsCubeBasis_of_ambient h hamb hinj c = scaleThreeRipsCubeClass c := by
  unfold scaleThreeRipsCubeBasis_of_ambient
  exact Module.Basis.mk_apply _ _ c

private theorem coordinateCubes_split_with_span :
    ∃ (j : (↥(coordinateCubes D 4) → ℤ) →ₗ[ℤ] H₇)
      (p : H₇ →ₗ[ℤ] (↥(coordinateCubes D 4) → ℤ)), Function.LeftInverse p j ∧
      LinearMap.range j ≤ Submodule.span ℤ (Set.range (scaleThreeRipsCubeClass (D := D))) := by
  classical
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 7).obj ℤₘ
  let z (c : CubeIndex D) := (indexDetector_exists c ∅).choose
  let q (c : CubeIndex D) := (indexDetector_exists c ∅).choose_spec.choose
  have hq (c : CubeIndex D) := (indexDetector_exists c ∅).choose_spec.choose_spec
  let x (c : CubeIndex D) := (z c ≫ H.map (scaleThreeRipsCubeInclusion c)).hom 1
  let b := Pi.basisFun ℤ (CubeIndex D)
  let j := (Finsupp.linearCombination ℤ x).comp b.repr.toLinearMap
  let p : H₇ →ₗ[ℤ] (CubeIndex D → ℤ) := LinearMap.pi (fun c => (q c).hom)
  refine ⟨j, p, ?_, ?_⟩
  · have hcomp : p.comp j = LinearMap.id := by
      apply b.ext
      intro d
      ext c
      change (q c).hom (j (b d)) = b d c
      have hj : j (b d) = x d := by
        change Finsupp.linearCombination ℤ x (b.repr (b d)) = x d
        rw [b.repr_self, Finsupp.linearCombination_single]
        exact @one_smul ℤ _ _ (H₇).isModule.toDistribMulAction.toMulAction (x d)
      rw [hj]
      by_cases hdc : d = c
      · subst d
        have h := congrArg (fun f => f.hom 1) (hq c).1
        change (q c).hom (x c) = 1 at h
        simpa [b, Pi.basisFun_apply] using h
      · have h := congrArg (fun f => f.hom ((z d).hom 1)) ((hq c).2.1 d hdc)
        have hzero : (q c).hom (x d) = 0 := by
          simpa only [x, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
            LinearMap.zero_apply] using h
        simpa [b, Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm hdc)] using hzero
    intro w
    exact DFunLike.congr_fun hcomp w
  · rintro _ ⟨w, rfl⟩
    change Finsupp.linearCombination ℤ x (b.repr w) ∈ _
    rw [Finsupp.linearCombination_apply]
    apply Submodule.sum_mem
    intro c _
    apply Submodule.smul_mem
    let e := fourCubeScaleThreeIntegralH7Iso
    let f : ℤ →ₗ[ℤ] H₇ := (e.inv ≫ H.map (scaleThreeRipsCubeInclusion c)).hom
    let a : ℤ := (z c ≫ e.hom).hom 1
    have hf : f a = x c := by
      change ((z c ≫ e.hom) ≫ e.inv ≫ H.map (scaleThreeRipsCubeInclusion c)).hom 1 = _
      simp [x]
    have hx := f.map_smul a (1 : ℤ)
    rw [smul_eq_mul, mul_one, hf] at hx
    have hc : f 1 ∈ Submodule.span ℤ (Set.range (scaleThreeRipsCubeClass (D := D))) :=
      Submodule.subset_span (Set.mem_range_self c)
    rw [hx]
    exact Submodule.smul_mem _ a hc

/-- In every Hamming subset, the contained cube classes span a free direct
summand of integral singular homology. The projection is given by the marked
facet coefficient maps. -/
theorem scaleThreeRips_integralH7_coordinateCubes_split :
    ∃ (j : (↥(coordinateCubes D 4) → ℤ) →ₗ[ℤ] H₇)
      (p : H₇ →ₗ[ℤ] (↥(coordinateCubes D 4) → ℤ)), Function.LeftInverse p j := by
  obtain ⟨j, p, h, _⟩ := coordinateCubes_split_with_span (D := D)
  exact ⟨j, p, h⟩

/-- The marked facet splitting makes the cube classes span whenever integral
H₇ is torsion-free and has rank equal to the cube count. -/
theorem scaleThreeRipsCubeClass_span_eq_top_of_rank [Module.IsTorsionFree ℤ H₇]
    (hrank : Module.rank ℤ H₇ = ((coordinateCubes D 4).card : Cardinal)) :
    Submodule.span ℤ (Set.range (scaleThreeRipsCubeClass (D := D))) = ⊤ := by
  obtain ⟨j, p, hpj, hle⟩ := coordinateCubes_split_with_span (D := D)
  have hsurj : Function.Surjective p := fun w => ⟨j w, hpj w⟩
  have hr := p.rank_range_add_rank_ker
  rw [rank_range_of_surjective p hsurj, rank_fun', Fintype.card_coe, hrank,
    add_comm] at hr
  let : Module ℤ p.ker := p.ker.module
  have hzero : Module.rank ℤ (LinearMap.ker p) = 0 := by
    apply (Cardinal.add_nat_inj (coordinateCubes D 4).card).mp
    simpa only [zero_add] using hr
  have hker : LinearMap.ker p = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨a, ha, he⟩ := rank_eq_zero_iff.mp hzero (⟨w, hw⟩ : p.ker)
    have hs : (H₇).isModule.smul a w = 0 := congrArg Subtype.val he
    exact (smul_eq_zero.mp hs).resolve_left ha
  have hinj := LinearMap.ker_eq_bot.mp hker
  apply top_unique
  intro w _
  exact (hinj (hpj (p w))) ▸ hle ⟨p w, rfl⟩

/-- A torsion-free ambient H₇ of the cube-count rank supplies the ambient
basis input for every subspace whose inclusion is injective on H₇. -/
def scaleThreeRipsCubeBasis_of_ambient_rank {E : Set (Finset α)} (h : E ⊆ D)
    [Module.IsTorsionFree ℤ H₇]
    (hrank : Module.rank ℤ H₇ = ((coordinateCubes D 4).card : Cardinal))
    (hinj : Function.Injective (scaleThreeH7Functor.map (scaleThreeRipsInclusion h)).hom) :
    Module.Basis (↥(coordinateCubes E 4)) ℤ
      (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex E))) :=
  scaleThreeRipsCubeBasis_of_ambient h (scaleThreeRipsCubeClass_span_eq_top_of_rank hrank) hinj

/-- For a flag downset the H₇ inclusion is split by the flag retraction,
so the torsion-free full-cube rank formula suffices to obtain its basis. -/
def scaleThreeRipsCubeBasis_flag_of_ambient_rank (hD : DownClosed D) (hne : D.Nonempty)
    (hflag : MinimalNonfaceSizeBound D 2)
    [Module.IsTorsionFree ℤ (integralSingularHomology 7
      (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α)))))]
    (hrank : Module.rank ℤ (integralSingularHomology 7
      (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α))))) =
        ((coordinateCubes (Set.univ : Set (Finset α)) 4).card : Cardinal)) :
    Module.Basis (↥(coordinateCubes D 4)) ℤ H₇ := by
  apply scaleThreeRipsCubeBasis_of_ambient_rank (Set.subset_univ D) hrank
  obtain ⟨p, hpj⟩ := scaleThreeRips_flag_integralHomology_inclusion_split hD hne hflag 7
  have hl : Function.LeftInverse p.hom
      (scaleThreeH7Functor.map (scaleThreeRipsInclusion (Set.subset_univ D))).hom :=
    fun x => congrArg (fun f => f.hom x) hpj
  exact hl.injective

/-- Each contained coordinate four-cube contributes an independent class in
actual integral singular H₇ of the scale-three Rips complex. -/
theorem scaleThreeRips_integralH7_rank_ge_coordinateCubes_of_subset :
    ((coordinateCubes D 4).card : Cardinal) ≤ Module.rank ℤ H₇ := by
  obtain ⟨j, p, hpj⟩ := scaleThreeRips_integralH7_coordinateCubes_split (D := D)
  simpa only [rank_fun', Fintype.card_coe] using LinearMap.rank_le_of_injective j hpj.injective


/-- The coordinate-cube lower bound for downsets. -/
theorem scaleThreeRips_integralH7_rank_ge_coordinateCubes :
    (hD : DownClosed D) → ((coordinateCubes D 4).card : Cardinal) ≤
      Module.rank ℤ (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex D))) :=
  fun _ => scaleThreeRips_integralH7_rank_ge_coordinateCubes_of_subset

/-- The scale-three bound expressed as a sum over faces of the downset. -/
theorem scaleThreeRips_integralH7_rank_ge_chooseSum (hD : DownClosed D) :
    ((∑ S ∈ D.toFinset, S.card.choose 4 : ℕ) : Cardinal) ≤
      Module.rank ℤ (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex D))) := by
  rw [← coordinateCubes_card hD]
  exact scaleThreeRips_integralH7_rank_ge_coordinateCubes (hD := hD)

/-- The scale-three wedge formula on at most four coordinates. There is no
four-sphere summand in this range. -/
theorem scaleThreeRips_smallDownset_sevenBouquet (hD : DownClosed D) (hne : D.Nonempty)
    (hα : Fintype.card α ≤ 4) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      SphereBouquet 7 (coordinateCubes D 4).card) := by
  rcases scaleThreeRips_smallDownset hD hne hα with ⟨hsmall, hcontract⟩ | ⟨hU, hc, ⟨e⟩⟩
  · have hzero : (coordinateCubes D 4).card = 0 := by
      rw [coordinateCubes_card hD]
      exact Finset.sum_eq_zero fun S hS =>
        Nat.choose_eq_zero_of_lt (by have := hsmall S (Set.mem_toFinset.mp hS); omega)
    rw [hzero]
    let : ContractibleSpace (geometricRealization (scaleThreeRipsComplex D)) := hcontract
    exact (ContractibleSpace.hequiv_unit _).map
      (fun f => f.trans (sphereBouquetZeroHomeomorph 7).symm.toHomotopyEquiv)
  · have hone : (coordinateCubes D 4).card = 1 := by
      rw [coordinateCubes_card hD, Finset.sum_eq_single (Finset.univ : Finset α)]
      · simp [hc]
      · intro S _ hs
        have hlt : S.card < Fintype.card α :=
          (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hs⟩)).trans_le
            (by simp)
        exact Nat.choose_eq_zero_of_lt (hc ▸ hlt)
      · simp [hU]
    rw [hone]
    exact ⟨e.toHomotopyEquiv.trans (sphereBouquetOneHomeomorph 7).symm.toHomotopyEquiv⟩

/-- The exact integral H₇ cube basis on at most four coordinates. -/
def scaleThreeRipsCubeBasis_smallDownset (hD : DownClosed D) (hne : D.Nonempty)
    (hα : Fintype.card α ≤ 4) : Module.Basis (↥(coordinateCubes D 4)) ℤ H₇ := by
  let e := (integralSingularHomologyIso 7 (scaleThreeRips_smallDownset_sevenBouquet hD hne hα).some
    ≪≫ sphereBouquetIntegralHomologyIsoOfSphere 7 7 (by decide)
      sevenSphereIntegralHomologySevenIso (coordinateCubes D 4).card).toLinearEquiv
  let : Module.IsTorsionFree ℤ H₇ :=
    Function.Injective.moduleIsTorsionFree e e.injective e.map_smul
  have hrank : Module.rank ℤ H₇ = ((coordinateCubes D 4).card : Cardinal) :=
    e.rank_eq.trans (by simp)
  exact Module.Basis.mk scaleThreeRipsCubeClass_linearIndependent
    (scaleThreeRipsCubeClass_span_eq_top_of_rank hrank).ge

/-- The first four-set stage has exactly one coordinate four-cube in every
ambient dimension where that stage exists. -/
theorem scaleThreeFirstFourSet_coordinateCubes_card {n : ℕ} (hn : 4 ≤ n) :
    (coordinateCubes (scaleThreePrefix (scaleThreeFirstFourSet hn)) 4).card = 1 := by
  let A := scaleThreeFirstFourSet hn
  let D := scaleThreePrefix A
  have hD : D = insert A (Set.ofPred fun F : Finset (Fin n) => F.card ≤ 3) := by
    change scaleThreePrefix (scaleThreeFirstFourSet hn) = _
    rw [scaleThreePrefix_eq_insert, scaleThreeEarlierFamily_firstFourSet]
  have hDdown : DownClosed D := by
    rw [hD]
    intro S F hS hFS
    rcases Set.mem_insert_iff.mp hS with rfl | hs
    · by_cases hf : F = A
      · exact Set.mem_insert_iff.mpr (Or.inl hf)
      · exact Set.mem_insert_iff.mpr (Or.inr (show F.card ≤ 3 by
          have hlt := Finset.card_lt_card (hFS.ssubset_of_ne hf)
          change F.card < (scaleThreeFirstFourSet hn).card at hlt
          rw [scaleThreeFirstFourSet_card] at hlt
          omega))
    · exact Set.mem_insert_iff.mpr (Or.inr ((Finset.card_le_card hFS).trans hs))
  change (coordinateCubes D 4).card = 1
  rw [coordinateCubes_card hDdown, Finset.sum_eq_single A]
  · simp [A]
  · intro F hF hf
    have hm : F ∈ D := Set.mem_toFinset.mp hF
    rw [hD] at hm
    exact Nat.choose_eq_zero_of_lt (by
      have h : F.card ≤ 3 := (Set.mem_insert_iff.mp hm).resolve_left hf
      omega)
  · simp [hD]

/-- The exact integral H₇ cube basis at the first four-set stage. -/
def scaleThreeRipsCubeBasis_firstFourSet {n : ℕ} (hn : 4 ≤ n) :
    let D := scaleThreePrefix (scaleThreeFirstFourSet hn)
    Module.Basis (↥(coordinateCubes D 4)) ℤ
      (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex D))) := by
  let D := scaleThreePrefix (scaleThreeFirstFourSet hn)
  let e := (integralSingularHomologyIso 7 (scaleThreeRips_firstFourSet_sevenSphere hn).some ≪≫
    sevenSphereIntegralHomologySevenIso).toLinearEquiv
  let : Module.IsTorsionFree ℤ _ := Function.Injective.moduleIsTorsionFree e e.injective e.map_smul
  have hrank : Module.rank ℤ (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex D))) =
      ((coordinateCubes D 4).card : Cardinal) := by
    change _ = ((coordinateCubes (scaleThreePrefix (scaleThreeFirstFourSet hn)) 4).card : Cardinal)
    rw [scaleThreeFirstFourSet_coordinateCubes_card]
    exact e.rank_eq.trans (by simp)
  exact Module.Basis.mk scaleThreeRipsCubeClass_linearIndependent
    (scaleThreeRipsCubeClass_span_eq_top_of_rank hrank).ge

/-- The wedge of four-spheres and seven-spheres at scale three. -/
abbrev ScaleThreeSphereWedge (b₄ b₇ : ℕ) :=
  PointedWedge (sphereBouquetBasepoint 4 b₄) (sphereBouquetBasepoint 7 b₇)

/-- The seven-sphere count from the full-cube filtration is exactly its
number of coordinate four-cubes. -/
theorem scaleThreeFullCube_wedge_of_null {n : ℕ}
    (hNull : ∀ (A : Finset (Fin n)) (a b : ℕ), 4 ≤ A.card →
      (geometricRealization (scaleThreeRipsComplex (scaleThreeEarlierFamily A)) ≃ₕ
        PointedWedge (sphereBouquetBasepoint 7 a) (sphereBouquetBasepoint 4 b)) →
      (vertexLinkInclusion (scaleThreeRipsComplex (scaleThreePrefix A))
        (scaleThreePrefixApex A)).Nullhomotopic) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset (Fin n)))) ≃ₕ
      ScaleThreeSphereWedge (∑ A : Finset (Fin n), scaleThreeTranslatedLinkSphereCount A)
        (coordinateCubes (Set.univ : Set (Finset (Fin n))) 4).card) := by
  have hcard : (coordinateCubes (Set.univ : Set (Finset (Fin n))) 4).card =
      ∑ A : Finset (Fin n), A.card.choose 4 := by
    rw [coordinateCubes_card (show DownClosed (Set.univ : Set (Finset (Fin n))) from fun _ _ _ _ => trivial)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext A
    simp
  rw [hcard]
  exact scaleThreeFullCube_mixedWedge_of_null hNull

/-- At scale three the full cube is the wedge of its counted four-sphere
bouquet and one seven-sphere for each coordinate four-cube. -/
theorem scaleThreeFullCube_wedge {n : ℕ} :
    Nonempty (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset (Fin n)))) ≃ₕ
      ScaleThreeSphereWedge (∑ A : Finset (Fin n), scaleThreeTranslatedLinkSphereCount A)
        (coordinateCubes (Set.univ : Set (Finset (Fin n))) 4).card) :=
  scaleThreeFullCube_wedge_of_null (fun A _ _ hA e =>
    scaleThreePrefix_attachment_nullhomotopic A (Finset.card_pos.mp (by omega)) e)

/-- Every nonempty downset has a scale-three wedge with four-spheres counted
by replacement layers and seven-spheres counted by coordinate four-cubes. -/
theorem scaleThreeRips_downset_wedge {n : ℕ} {D : Set (Finset (Fin n))}
    [DecidablePred (· ∈ D)] (hD : DownClosed D) (hne : D.Nonempty) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      ScaleThreeSphereWedge (scaleThreeReplacementCount D) (coordinateCubes D 4).card) :=
  scaleThreeRips_downset_mixedWedge hD hne

/-- Every nonempty flag downset has a scale-three wedge with one seven-sphere
for each contained coordinate four-cube. -/
theorem scaleThreeRips_flag_wedge {n : ℕ} {D : Set (Finset (Fin n))} (hD : DownClosed D)
    (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      ScaleThreeSphereWedge (scaleThreeFlagSphereCount D) (coordinateCubes D 4).card) := by
  rw [coordinateCubes_card hD]
  exact scaleThreeRips_flag_mixedWedge hD hne hflag

/-- The scale-three wedge multiplicities of a nonempty flag downset as sums over its faces. -/
theorem scaleThreeRips_flag_wedge_faceSizes {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : DownClosed D) (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      ScaleThreeSphereWedge (∑ T ∈ D.toFinset, (T.card - 1).choose 4)
        (∑ T ∈ D.toFinset, T.card.choose 4)) := by
  rw [← scaleThreeFlagSphereCount_eq_sum_choose hD hflag, ← coordinateCubes_card hD]
  exact scaleThreeRips_flag_wedge hD hne hflag

open SimpleGraph in
private def scaleThreeRipsRelabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (D : Set (Finset α)) :
    scaleThreeRipsGraph D ≃g scaleThreeRipsGraph (e.finsetCongr.symm ⁻¹' D) := by
  let f : D ≃ (e.finsetCongr.symm ⁻¹' D) :=
    e.finsetCongr.subtypeEquivOfSubtype' (p := fun S => S ∈ D)
  refine ⟨f, ?_⟩
  intro x y
  change (f x ≠ f y ∧ (x.val.map e.toEmbedding ∆ y.val.map e.toEmbedding).card ≤ 3) ↔
    (x ≠ y ∧ (x.val ∆ y.val).card ≤ 3)
  have hmap : (x.val ∆ y.val).map e.toEmbedding =
      x.val.map e.toEmbedding ∆ y.val.map e.toEmbedding := by
    rw [symmDiff, Finset.map_union, Finset.map_sdiff, Finset.map_sdiff, symmDiff]
  rw [← hmap, Finset.card_map]
  exact and_congr_left' (not_congr f.injective.eq_iff)

/-- The face-size wedge formula on an arbitrary finite coordinate type. -/
theorem scaleThreeRips_flag_wedge_finite.{u} {α : Type u} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty)
    (hflag : MinimalNonfaceSizeBound D 2) :
    Nonempty.{u + 1} (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      ScaleThreeSphereWedge (∑ T ∈ D.toFinset, (T.card - 1).choose 4)
        (∑ T ∈ D.toFinset, T.card.choose 4)) := by
  let e := Fintype.equivFin α
  let E := e.finsetCongr.symm ⁻¹' D
  have hmem (T : Finset α) : e.finsetCongr T ∈ E ↔ T ∈ D := by
    change e.finsetCongr.symm (e.finsetCongr T) ∈ D ↔ T ∈ D
    rw [Equiv.symm_apply_apply]
  have hDown : DownClosed E := by
    intro T S hT hST
    exact hD hT ((Finset.map_subset_map (f := e.symm.toEmbedding)).mpr hST)
  have hNonempty : E.Nonempty := by
    obtain ⟨T, hT⟩ := hne
    exact ⟨e.finsetCongr T, (hmem T).mpr hT⟩
  have hFlag : MinimalNonfaceSizeBound E 2 := by
    intro T hT
    have hmin : IsMinimalNonface D (e.finsetCongr.symm T) := by
      refine ⟨hT.1, fun S hS => (hmem S).mp (hT.2 _ ?_)⟩
      apply (Finset.map_ssubset_map (f := e.symm.toEmbedding)).mp
      change e.finsetCongr.symm (e.finsetCongr S) ⊂ e.finsetCongr.symm T
      rwa [Equiv.symm_apply_apply]
    simpa only [Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, Finset.card_map] using hflag _ hmin
  have hcount (w : ℕ → ℕ) : (∑ T ∈ E.toFinset, w T.card) = ∑ T ∈ D.toFinset, w T.card := by
    symm
    apply Finset.sum_bij (fun T _ => e.finsetCongr T)
    · intro T hT
      exact Set.mem_toFinset.mpr ((hmem T).mpr (Set.mem_toFinset.mp hT))
    · intro T _ S _ he
      exact e.finsetCongr.injective he
    · intro T hT
      have hTE : T ∈ E := Set.mem_toFinset.mp hT
      exact ⟨e.finsetCongr.symm T, Set.mem_toFinset.mpr (show e.finsetCongr.symm T ∈ D from hTE),
        e.finsetCongr.apply_symm_apply T⟩
    · intros
      simp
  obtain ⟨wedge⟩ := scaleThreeRips_flag_wedge_faceSizes hDown hNonempty hFlag
  rw [hcount (fun k => (k - 1).choose 4), hcount (fun k => k.choose 4)] at wedge
  exact ⟨(realizationHomotopyEquivOfIso (cliqueComplexIsoOfGraphIso (scaleThreeRipsRelabel e D))).trans wedge⟩

/-- Integral fourth homology of the Euclidean four-sphere with a chosen generator. -/
def fourSphereIntegralHomologyFourIso :
    integralSingularHomology 4 (EuclideanSphereModel 4) ≅ ModuleCat.of ℤ ℤ :=
  euclideanSphereIntegralHomologyShiftIso 3 4 3 rfl (by decide) (by decide) ≪≫
    threeSphereIntegralHomologyThreeIso

/-- In the scale-three mixed wedge, only the four-sphere summands contribute to H₄. -/
def scaleThreeSphereWedge_integralH4Iso (b₄ b₇ : ℕ) :
    integralSingularHomology 4 (ScaleThreeSphereWedge b₄ b₇) ≅
      ModuleCat.of ℤ (Fin b₄ → ℤ) := by
  have hz := sphereBouquetIntegralPositiveHomology_isZero 7 b₇ 4 (by decide) (by decide)
  let e : (integralSingularHomology 4 (SphereBouquet 4 b₄) ⊞
      integralSingularHomology 4 (SphereBouquet 7 b₇)) ≅
      integralSingularHomology 4 (SphereBouquet 4 b₄) :=
    ⟨biprod.fst, biprod.inl, by
      apply biprod.hom_ext
      · simp
      · exact hz.eq_of_tgt _ _, by simp⟩
  exact pointedWedgeIntegralPositiveHomologyAdditivityIso
      (sphereBouquetBasepoint 4 b₄) (sphereBouquetBasepoint 7 b₇)
      (sphereBouquetPointedOpenContraction 4 b₄) (sphereBouquetPointedOpenContraction 7 b₇)
      4 (by decide) ≪≫ e ≪≫ sphereBouquetIntegralHomologyIsoOfSphere 4 4 (by decide)
        fourSphereIntegralHomologyFourIso b₄

/-- Integral H₄ of a nonempty downset has rank equal to its ordered replacement count. -/
theorem scaleThreeRips_downset_integralH4_finrank {n : ℕ} {D : Set (Finset (Fin n))}
    [DecidablePred (· ∈ D)] (hD : DownClosed D) (hne : D.Nonempty) :
    Module.finrank ℤ (integralSingularHomology 4 (geometricRealization (scaleThreeRipsComplex D))) =
      scaleThreeReplacementCount D := by
  let e := integralSingularHomologyIso 4 (scaleThreeRips_downset_wedge hD hne).some ≪≫
    scaleThreeSphereWedge_integralH4Iso _ _
  exact e.toLinearEquiv.finrank_eq.trans (by simp)

private theorem replacementCount_relabel {n : ℕ} {D : Set (Finset (Fin n))}
    [DecidablePred (· ∈ D)] (hD : DownClosed D) (σ : Equiv.Perm (Fin n)) :
    scaleThreeReplacementCount (σ.finsetCongr.symm ⁻¹' D) = scaleThreeReplacementCount D := by
  by_cases hne : D.Nonempty
  · let E := σ.finsetCongr.symm ⁻¹' D
    have hDown : DownClosed E := by
      intro T S hT hST
      exact hD hT ((Finset.map_subset_map (f := σ.symm.toEmbedding)).mpr hST)
    have hEn : E.Nonempty := by
      obtain ⟨T, hT⟩ := hne
      refine ⟨σ.finsetCongr T, ?_⟩
      change σ.finsetCongr.symm (σ.finsetCongr T) ∈ D
      rwa [Equiv.symm_apply_apply]
    let e := realizationHomotopyEquivOfIso (cliqueComplexIsoOfGraphIso (scaleThreeRipsRelabel σ D))
    have h := (integralSingularHomologyIso 4 e).toLinearEquiv.finrank_eq
    exact (scaleThreeRips_downset_integralH4_finrank hDown hEn).symm.trans
      (h.symm.trans (scaleThreeRips_downset_integralH4_finrank hD hne))
  · have hEmpty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst D
    simp [scaleThreeReplacementCount]

/-- The ordered replacement count of any Boolean downset equals the sum of the
order-free rational contributions of its repair triples. -/
theorem scaleThreeReplacementCount_eq_orderFree {n : ℕ} {D : Set (Finset (Fin n))}
    [DecidablePred (· ∈ D)] (hD : DownClosed D) :
    (scaleThreeReplacementCount D : ℚ) = scaleThreeOrderFreeCount D := by
  have h := scaleThreeReplacementCount_sum_relabel D
  simp_rw [replacementCount_relabel hD] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hp : (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin n))).ne'
  exact mul_left_cancel₀ hp h

/-- The order-free rational count equals the fourth integral Betti number
of the scale-three complex of a nonempty Boolean downset. -/
theorem scaleThreeRips_downset_integralH4_finrank_orderFree {n : ℕ}
    {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] (hD : DownClosed D) (hne : D.Nonempty) :
    (Module.finrank ℤ (integralSingularHomology 4
      (geometricRealization (scaleThreeRipsComplex D))) : ℚ) = scaleThreeOrderFreeCount D := by
  rw [scaleThreeRips_downset_integralH4_finrank hD hne, scaleThreeReplacementCount_eq_orderFree hD]

/-- Integral H₄ of a nonempty flag downset is free on the explicit four-sphere count. -/
def scaleThreeRips_flag_integralH4Iso (hD : DownClosed D)
    (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    integralSingularHomology 4 (geometricRealization (scaleThreeRipsComplex D)) ≅
      ModuleCat.of ℤ (Fin (∑ T ∈ D.toFinset, (T.card - 1).choose 4) → ℤ) :=
  integralSingularHomologyIso 4 (scaleThreeRips_flag_wedge_finite hD hne hflag).some ≪≫
    scaleThreeSphereWedge_integralH4Iso _ _

/-- The fourth integral Betti number of a nonempty flag downset at scale three. -/
theorem scaleThreeRips_flag_integralH4_finrank (hD : DownClosed D)
    (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    Module.finrank ℤ (integralSingularHomology 4 (geometricRealization (scaleThreeRipsComplex D))) =
      ∑ T ∈ D.toFinset, (T.card - 1).choose 4 :=
  (scaleThreeRips_flag_integralH4Iso hD hne hflag).toLinearEquiv.finrank_eq.trans (by simp)

/-- In the actual mixed wedge, only the seven-sphere summands contribute to H₇. -/
def scaleThreeSphereWedge_integralH7Iso (b₄ b₇ : ℕ) :
    integralSingularHomology 7 (ScaleThreeSphereWedge b₄ b₇) ≅
      ModuleCat.of ℤ (Fin b₇ → ℤ) := by
  have hz := sphereBouquetIntegralPositiveHomology_isZero 4 b₄ 7 (by decide) (by decide)
  let e : (integralSingularHomology 7 (SphereBouquet 4 b₄) ⊞
      integralSingularHomology 7 (SphereBouquet 7 b₇)) ≅
      integralSingularHomology 7 (SphereBouquet 7 b₇) :=
    ⟨biprod.snd, biprod.inr, by
      apply biprod.hom_ext
      · exact hz.eq_of_tgt _ _
      · simp, by simp⟩
  exact pointedWedgeIntegralPositiveHomologyAdditivityIso
      (sphereBouquetBasepoint 4 b₄) (sphereBouquetBasepoint 7 b₇)
      (sphereBouquetPointedOpenContraction 4 b₄) (sphereBouquetPointedOpenContraction 7 b₇)
      7 (by decide) ≪≫ e ≪≫ sphereBouquetIntegralHomologyIsoOfSphere 7 7 (by decide)
        sevenSphereIntegralHomologySevenIso b₇

/-- The full-cube mixed wedge model supplies its integral H₇ rank and torsion
information. A subset with injective inclusion then has its exact cube basis. -/
def scaleThreeRipsCubeBasis_of_fullCubeWedge (b₄ : ℕ)
    (e : geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α))) ≃ₕ
      ScaleThreeSphereWedge b₄ (coordinateCubes (Set.univ : Set (Finset α)) 4).card)
    (hinj : Function.Injective
      (scaleThreeH7Functor.map (scaleThreeRipsInclusion (Set.subset_univ D))).hom) :
    Module.Basis (↥(coordinateCubes D 4)) ℤ H₇ := by
  let f := (integralSingularHomologyIso 7 e ≪≫ scaleThreeSphereWedge_integralH7Iso b₄ _).toLinearEquiv
  let : Module.IsTorsionFree ℤ _ := Function.Injective.moduleIsTorsionFree f f.injective f.map_smul
  exact scaleThreeRipsCubeBasis_of_ambient_rank (Set.subset_univ D) (f.rank_eq.trans (by simp)) hinj

/-- Model-based transfer of vanishing outside degrees four and seven to every
flag downset, using the actual homology retraction. -/
theorem scaleThreeRips_flag_integralHomology_isZero_of_fullCubeWedge (hD : DownClosed D)
    (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) {b₄ b₇ k : ℕ}
    (e : geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α))) ≃ₕ
      ScaleThreeSphereWedge b₄ b₇)
    (hk : k ≠ 0) (hk₄ : k ≠ 4) (hk₇ : k ≠ 7) :
    IsZero (integralSingularHomology k (geometricRealization (scaleThreeRipsComplex D))) := by
  obtain ⟨i, p, hip⟩ := scaleThreeRips_flag_integralHomology_split hD hne hflag k
  have h := (biprod_isZero_iff _ _).mpr
    ⟨sphereBouquetIntegralPositiveHomology_isZero 4 b₄ k hk hk₄,
      sphereBouquetIntegralPositiveHomology_isZero 7 b₇ k hk hk₇⟩
  have hz := h.of_iso (integralSingularHomologyIso k e ≪≫
    pointedWedgeIntegralPositiveHomologyAdditivityIso
      (sphereBouquetBasepoint 4 b₄) (sphereBouquetBasepoint 7 b₇)
      (sphereBouquetPointedOpenContraction 4 b₄) (sphereBouquetPointedOpenContraction 7 b₇) k hk)
  exact (IsZero.iff_id_eq_zero _).mpr (hip.symm.trans (by rw [hz.eq_of_tgt i 0, Limits.zero_comp]))

private def integralFinFunctionAddIso (a b : ℕ) :
    ModuleCat.of ℤ (Fin a → ℤ) ⊞ ModuleCat.of ℤ (Fin b → ℤ) ≅
      ModuleCat.of ℤ (Fin (a + b) → ℤ) :=
  ModuleCat.biprodIsoProd _ _ ≪≫
    ((LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) ℤ ℤ).symm.trans
      (LinearEquiv.piCongrLeft ℤ (fun _ : Fin (a + b) => ℤ) finSumFinEquiv)).toModuleIso

private def sixSphereIntegralHomologySixIso :
    integralSingularHomology 6 (EuclideanSphereModel 6) ≅ ModuleCat.of ℤ ℤ :=
  euclideanSphereIntegralHomologyShiftIso 5 6 5 rfl (by decide) (by decide) ≪≫
  euclideanSphereIntegralHomologyShiftIso 4 5 4 rfl (by decide) (by decide) ≪≫
  fourSphereIntegralHomologyFourIso

private def scaleThreePrefixLink_homologyIso {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty)
    (k : ℕ) (hk : k ≠ 0) :
    integralSingularHomology k (geometricRealization
      (vertexLink (scaleThreeRipsComplex (scaleThreePrefix A)) (scaleThreePrefixApex A))) ≅
      integralSingularHomology k (SphereBouquet 6 (A.card.choose 4)) ⊞
      integralSingularHomology k (SphereBouquet 3 (scaleThreeTranslatedLinkSphereCount A)) := by
  let e := (realizationHomotopyEquivOfIso (scaleThreePrefixLinkIso A)).trans
    (scaleThreeTranslatedLink_mixedWedge A hA).some
  exact integralSingularHomologyIso k e ≪≫
    pointedWedgeIntegralPositiveHomologyAdditivityIso
      (sphereBouquetBasepoint 6 (A.card.choose 4))
      (sphereBouquetBasepoint 3 (scaleThreeTranslatedLinkSphereCount A))
      (sphereBouquetPointedOpenContraction 6 (A.card.choose 4))
      (sphereBouquetPointedOpenContraction 3 (scaleThreeTranslatedLinkSphereCount A)) k hk

private theorem scaleThreePrefixLink_homology_isZero {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty)
    {k : ℕ} (hk : k ≠ 0) (h6 : k ≠ 6) (h3 : k ≠ 3) :
    IsZero (integralSingularHomology k (geometricRealization
      (vertexLink (scaleThreeRipsComplex (scaleThreePrefix A)) (scaleThreePrefixApex A)))) :=
  ((biprod_isZero_iff _ _).mpr
    ⟨sphereBouquetIntegralPositiveHomology_isZero 6 _ k hk h6,
      sphereBouquetIntegralPositiveHomology_isZero 3 _ k hk h3⟩).of_iso
    (scaleThreePrefixLink_homologyIso A hA k hk)

private theorem scaleThreePrefix_predecessor_strict {n : ℕ} {A : Finset (Fin n)} (hA : 4 ≤ A.card) :
    ∃ B, (scaleThreePrefix B).toFinset.card < (scaleThreePrefix A).toFinset.card ∧
      scaleThreePrefix B = scaleThreeEarlierFamily A := by
  obtain ⟨B, _, hEq⟩ := scaleThreeEarlierFamily_prefix_predecessor hA
  have hnot : A ∉ (scaleThreeEarlierFamily A).toFinset := by
    intro h
    exact (lt_irrefl (scaleThreeFiltrationKey A)) (Set.mem_toFinset.mp h)
  refine ⟨B, ?_, hEq⟩
  rw [hEq, scaleThreePrefix_toFinset_eq_insert, Finset.card_insert_of_notMem hnot]
  omega

private theorem scaleThreePrefix_integralHomology_zero_and_free {n : ℕ}
    (A : Finset (Fin n)) {k : ℕ} (hk : 3 ≤ k) (b : Finset (Fin n) → ℕ)
    (hSmall : ∀ B, B.card ≤ 3 → b B = 0)
    (hLink : ∀ B : Finset (Fin n), 4 ≤ B.card →
      let L := geometricRealization (vertexLink (scaleThreeRipsComplex (scaleThreePrefix B))
        (scaleThreePrefixApex B))
      IsZero (integralSingularHomology k L) ∧ IsZero (integralSingularHomology (k - 2) L) ∧
        Nonempty (integralSingularHomology (k - 1) L ≅ ModuleCat.of ℤ (Fin (b B) → ℤ))) :
    IsZero (integralSingularHomology (k - 1) (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A)))) ∧
      Nonempty (integralSingularHomology k (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A))) ≅
        ModuleCat.of ℤ (Fin (∑ B ∈ (scaleThreePrefix A).toFinset, b B) → ℤ)) := by
  induction A using (measure (fun A : Finset (Fin n) => (scaleThreePrefix A).toFinset.card)).wf.induction with
  | h A ih =>
    by_cases hA : 4 ≤ A.card
    · obtain ⟨B, hlt, hEq⟩ := scaleThreePrefix_predecessor_strict hA
      have hnot : A ∉ (scaleThreeEarlierFamily A).toFinset := by
        intro h
        exact (lt_irrefl (scaleThreeFiltrationKey A)) (Set.mem_toFinset.mp h)
      obtain ⟨hz, ⟨eOld⟩⟩ := ih B hlt
      rw [hEq] at hz eOld
      let K := scaleThreeRipsComplex (scaleThreePrefix A)
      let v := scaleThreePrefixApex A
      let del := realizationHomotopyEquivOfIso (scaleThreePrefixDeletionIso A)
      have hd : IsZero (integralSingularHomology (k - 1) (geometricRealization (vertexDeletion K v))) :=
        hz.of_iso (integralSingularHomologyIso (k - 1) del)
      obtain ⟨hAbove, hBelow, ⟨eLink⟩⟩ := hLink A hA
      obtain ⟨hPrev, ⟨eNew⟩⟩ := vertexDeletion_integralHomology_step K v hk _ hd hAbove hBelow eLink
      refine ⟨hPrev, ?_⟩
      rw [scaleThreePrefix_toFinset_eq_insert, Finset.sum_insert hnot, Nat.add_comm (b A)]
      exact ⟨eNew ≪≫ biprod.mapIso (integralSingularHomologyIso k del ≪≫ eOld) (Iso.refl _) ≪≫
        integralFinFunctionAddIso _ _⟩
    · let : ContractibleSpace (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A))) :=
        scaleThreePrefix_small_contractible A (by omega)
      have hsum : (∑ B ∈ (scaleThreePrefix A).toFinset, b B) = 0 := by
        apply Finset.sum_eq_zero
        intro B hb
        have hle : B.card ≤ A.card := scaleThreeFiltrationKey_card_le
          (show B ∈ scaleThreePrefix A from Set.mem_toFinset.mp hb)
        exact hSmall B (by omega)
      rw [hsum]
      exact ⟨isZero_integralSingularHomology_of_contractible _ _ (by omega),
        ⟨(isZero_integralSingularHomology_of_contractible _ _ (by omega)).iso
          (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (Fin 0 → ℤ)))⟩⟩

/-- The filtration gives free integral H₇ with a contribution from each
coordinate four-cube and zero integral H₆. -/
theorem scaleThreePrefix_integralH6_zero_and_H7_free {n : ℕ} (A : Finset (Fin n)) :
    IsZero (integralSingularHomology 6 (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A)))) ∧
      Nonempty (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A))) ≅
        ModuleCat.of ℤ (Fin (∑ B ∈ (scaleThreePrefix A).toFinset, B.card.choose 4) → ℤ)) := by
  apply scaleThreePrefix_integralHomology_zero_and_free A (k := 7) (by decide) (fun B => B.card.choose 4)
    (fun B hB => Nat.choose_eq_zero_of_lt (by omega))
  intro B hB
  have hBn := Finset.card_pos.mp (by omega : 0 < B.card)
  refine ⟨scaleThreePrefixLink_homology_isZero B hBn (by decide) (by decide) (by decide),
    scaleThreePrefixLink_homology_isZero B hBn (by decide) (by decide) (by decide), ⟨?_⟩⟩
  exact scaleThreePrefixLink_homologyIso B hBn 6 (by decide) ≪≫
    (⟨biprod.fst, biprod.inl, by
      apply biprod.hom_ext
      · simp
      · exact (sphereBouquetIntegralPositiveHomology_isZero 3 _ 6 (by decide) (by decide)).eq_of_tgt _ _,
      by simp⟩ :
        (integralSingularHomology 6 (SphereBouquet 6 (B.card.choose 4)) ⊞
          integralSingularHomology 6 (SphereBouquet 3 (scaleThreeTranslatedLinkSphereCount B))) ≅ _) ≪≫
    sphereBouquetIntegralHomologyIsoOfSphere 6 6 (by decide) sixSphereIntegralHomologySixIso _

/-- The three-sphere contributions of the links give the exact free
integral H₄ of every full-cube prefix, and H₃ remains zero. -/
theorem scaleThreePrefix_integralH3_zero_and_H4_free {n : ℕ} (A : Finset (Fin n)) :
    IsZero (integralSingularHomology 3 (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A)))) ∧
      Nonempty (integralSingularHomology 4 (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A))) ≅
        ModuleCat.of ℤ (Fin (∑ B ∈ (scaleThreePrefix A).toFinset, scaleThreeTranslatedLinkSphereCount B) → ℤ)) := by
  apply scaleThreePrefix_integralHomology_zero_and_free A (k := 4) (by decide) scaleThreeTranslatedLinkSphereCount
    scaleThreeTranslatedLinkSphereCount_eq_zero_of_card_le_three
  intro B hB
  have hBn := Finset.card_pos.mp (by omega : 0 < B.card)
  refine ⟨scaleThreePrefixLink_homology_isZero B hBn (by decide) (by decide) (by decide),
    scaleThreePrefixLink_homology_isZero B hBn (by decide) (by decide) (by decide), ⟨?_⟩⟩
  exact scaleThreePrefixLink_homologyIso B hBn 3 (by decide) ≪≫
    (⟨biprod.snd, biprod.inr, by
      apply biprod.hom_ext
      · exact (sphereBouquetIntegralPositiveHomology_isZero 6 _ 3 (by decide) (by decide)).eq_of_tgt _ _
      · simp, by simp⟩ :
        (integralSingularHomology 3 (SphereBouquet 6 (B.card.choose 4)) ⊞
          integralSingularHomology 3 (SphereBouquet 3 (scaleThreeTranslatedLinkSphereCount B))) ≅ _) ≪≫
    sphereBouquetIntegralHomologyIsoOfSphere 3 3 (by decide) threeSphereIntegralHomologyThreeIso _

/-- The positive integral homology of every full-cube prefix is concentrated
in degrees four and seven, regardless of the attaching maps. -/
theorem scaleThreePrefix_integralHomology_isZero {n : ℕ} (A : Finset (Fin n)) {k : ℕ}
    (hk : k ≠ 0) (h4 : k ≠ 4) (h7 : k ≠ 7) :
    IsZero (integralSingularHomology k (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A)))) := by
  induction A using (measure (fun A : Finset (Fin n) => (scaleThreePrefix A).toFinset.card)).wf.induction with
  | h A ih =>
    by_cases hA : 4 ≤ A.card
    · obtain ⟨B, hlt, hEq⟩ := scaleThreePrefix_predecessor_strict hA
      have hz := ih B hlt
      rw [hEq] at hz
      have hAn := Finset.card_pos.mp (by omega : 0 < A.card)
      let K := scaleThreeRipsComplex (scaleThreePrefix A)
      let v := scaleThreePrefixApex A
      have hd := hz.of_iso (integralSingularHomologyIso k
        (realizationHomotopyEquivOfIso (scaleThreePrefixDeletionIso A)))
      apply vertexDeletion_integralHomology_isZero K v hk hd
      by_cases h1 : k = 1
      · have : PathConnectedSpace (geometricRealization (vertexLink K v)) := by
          let e := (realizationHomotopyEquivOfIso (scaleThreePrefixLinkIso A)).trans
            (scaleThreeTranslatedLink_mixedWedge A hAn).some
          let : PathConnectedSpace (SphereBouquet 6 (A.card.choose 4)) :=
            sphereBouquet_pathConnectedSpace _ (by decide) _
          let : PathConnectedSpace (SphereBouquet 3 (scaleThreeTranslatedLinkSphereCount A)) :=
            sphereBouquet_pathConnectedSpace _ (by decide) _
          let : PathConnectedSpace (PointedWedge (sphereBouquetBasepoint 6 (A.card.choose 4))
              (sphereBouquetBasepoint 3 (scaleThreeTranslatedLinkSphereCount A))) :=
            pointedWedge_pathConnectedSpace _ _
          obtain ⟨p⟩ := (inferInstance : Nonempty (PointedWedge (sphereBouquetBasepoint 6 (A.card.choose 4))
              (sphereBouquetBasepoint 3 (scaleThreeTranslatedLinkSphereCount A))))
          refine ⟨⟨e.symm p⟩, ?_⟩
          intro x y
          let hx : Joined (e.symm (e x)) x := ⟨e.left_inv.some.evalAt x⟩
          let hy : Joined (e.symm (e y)) y := ⟨e.left_inv.some.evalAt y⟩
          exact hx.symm.trans (((PathConnectedSpace.joined (e x) (e y)).map e.symm.continuous).trans hy)
        exact Or.inr ⟨h1, this⟩
      · exact Or.inl (scaleThreePrefixLink_homology_isZero A hAn (by omega) (by omega) (by omega))
    · let : ContractibleSpace (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A))) :=
        scaleThreePrefix_small_contractible A (by omega)
      exact isZero_integralSingularHomology_of_contractible _ _ hk

private def scaleThreeFullCube_integralH7Iso_fin (n : ℕ) :
    integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset (Fin n))))) ≅
      ModuleCat.of ℤ (Fin (coordinateCubes (Set.univ : Set (Finset (Fin n))) 4).card → ℤ) := by
  have he := (scaleThreePrefix_integralH6_zero_and_H7_free (Finset.univ : Finset (Fin n))).2
  have hFin : (scaleThreePrefix (Finset.univ : Finset (Fin n))).toFinset = Finset.univ := by
    ext B
    simp only [Set.mem_toFinset, scaleThreePrefix_univ, Set.mem_univ, Finset.mem_univ]
  rw [hFin, scaleThreePrefix_univ] at he
  have hcard : (coordinateCubes (Set.univ : Set (Finset (Fin n))) 4).card =
      ∑ B : Finset (Fin n), B.card.choose 4 := by
    rw [coordinateCubes_card (show DownClosed (Set.univ : Set (Finset (Fin n))) from fun _ _ _ _ => trivial)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext B
    simp
  rw [hcard]
  exact he.some

private def scaleThreeFullCubeCoordinateHomotopyEquiv (α : Type) [DecidableEq α] [Fintype α] :
    geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α))) ≃ₕ
      geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset (Fin (Fintype.card α))))) := by
  have g := scaleThreeRipsRelabel (Fintype.equivFin α) Set.univ
  rw [Set.preimage_univ] at g
  exact realizationHomotopyEquivOfIso (cliqueComplexIsoOfGraphIso g)

/-- The integral H₄ of the full cube is free of rank given by the sum of
the three-sphere link counts in its filtration. -/
def scaleThreeFullCube_integralH4Iso (α : Type) [DecidableEq α] [Fintype α] :
    integralSingularHomology 4 (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α)))) ≅
      ModuleCat.of ℤ (Fin (∑ A : Finset (Fin (Fintype.card α)), scaleThreeTranslatedLinkSphereCount A) → ℤ) := by
  let n := Fintype.card α
  have he := (scaleThreePrefix_integralH3_zero_and_H4_free (Finset.univ : Finset (Fin n))).2
  have hFin : (scaleThreePrefix (Finset.univ : Finset (Fin n))).toFinset = Finset.univ := by
    ext B
    simp only [Set.mem_toFinset, scaleThreePrefix_univ, Set.mem_univ, Finset.mem_univ]
  rw [hFin, scaleThreePrefix_univ] at he
  exact integralSingularHomologyIso 4 (scaleThreeFullCubeCoordinateHomotopyEquiv α) ≪≫ he.some

/-- All other positive integral homology of the full cube vanishes. -/
theorem scaleThreeFullCube_integralHomology_isZero (α : Type) [DecidableEq α] [Fintype α] {k : ℕ}
    (hk : k ≠ 0) (h4 : k ≠ 4) (h7 : k ≠ 7) :
    IsZero (integralSingularHomology k (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α))))) := by
  have hz := scaleThreePrefix_integralHomology_isZero (Finset.univ : Finset (Fin (Fintype.card α))) hk h4 h7
  rw [scaleThreePrefix_univ] at hz
  exact hz.of_iso (integralSingularHomologyIso k (scaleThreeFullCubeCoordinateHomotopyEquiv α))

/-- The full Boolean cube has free integral H₇ of rank equal to its number
of coordinate four-cubes. -/
def scaleThreeFullCube_integralH7Iso (α : Type) [DecidableEq α] [Fintype α] :
    integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α)))) ≅
      ModuleCat.of ℤ (Fin (coordinateCubes (Set.univ : Set (Finset α)) 4).card → ℤ) := by
  let n := Fintype.card α
  have hc : (coordinateCubes (Set.univ : Set (Finset α)) 4).card =
      (coordinateCubes (Set.univ : Set (Finset (Fin n))) 4).card := by
    rw [coordinateCubes_card_univ, coordinateCubes_card_univ, Fintype.card_fin]
  rw [hc]
  exact integralSingularHomologyIso 7 (scaleThreeFullCubeCoordinateHomotopyEquiv α) ≪≫
    scaleThreeFullCube_integralH7Iso_fin n

/-- The complete integral basis of the full cube, given by its oriented
coordinate four-cube classes. -/
def scaleThreeFullCube_integralH7CubeBasis (α : Type) [DecidableEq α] [Fintype α] :
    let Q := (Set.univ : Set (Finset α))
    Module.Basis (↥(coordinateCubes Q 4)) ℤ
      (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex Q))) := by
  let e := (scaleThreeFullCube_integralH7Iso α).toLinearEquiv
  let : Module.IsTorsionFree ℤ _ := Function.Injective.moduleIsTorsionFree e e.injective e.map_smul
  exact Module.Basis.mk scaleThreeRipsCubeClass_linearIndependent
    (scaleThreeRipsCubeClass_span_eq_top_of_rank (e.rank_eq.trans (by simp))).ge

/-- Every Hamming subset whose inclusion is injective on H₇ has the exact
basis of its contained coordinate four-cubes. -/
def scaleThreeRipsCubeBasis_of_H7_injective
    (hinj : Function.Injective
      (scaleThreeH7Functor.map (scaleThreeRipsInclusion (Set.subset_univ D))).hom) :
    Module.Basis (↥(coordinateCubes D 4)) ℤ H₇ := by
  let e := (scaleThreeFullCube_integralH7Iso α).toLinearEquiv
  let : Module.IsTorsionFree ℤ _ := Function.Injective.moduleIsTorsionFree e e.injective e.map_smul
  exact scaleThreeRipsCubeBasis_of_ambient_rank (Set.subset_univ D) (e.rank_eq.trans (by simp)) hinj

/-- The exact coordinate-cube basis for every flag downset. -/
def scaleThreeRipsCubeBasis_flag (hD : DownClosed D) (hne : D.Nonempty)
    (hflag : MinimalNonfaceSizeBound D 2) : Module.Basis (↥(coordinateCubes D 4)) ℤ H₇ := by
  let e := (scaleThreeFullCube_integralH7Iso α).toLinearEquiv
  let : Module.IsTorsionFree ℤ _ := Function.Injective.moduleIsTorsionFree e e.injective e.map_smul
  exact scaleThreeRipsCubeBasis_flag_of_ambient_rank hD hne hflag (e.rank_eq.trans (by simp))

/-- The positive integral homology of a flag downset vanishes outside
degrees four and seven by retraction from the full cube. -/
theorem scaleThreeRips_flag_integralHomology_isZero (hD : DownClosed D)
    (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) {k : ℕ}
    (hk : k ≠ 0) (h4 : k ≠ 4) (h7 : k ≠ 7) :
    IsZero (integralSingularHomology k (geometricRealization (scaleThreeRipsComplex D))) := by
  obtain ⟨i, p, hip⟩ := scaleThreeRips_flag_integralHomology_split hD hne hflag k
  have hz := scaleThreeFullCube_integralHomology_isZero α hk h4 h7
  exact (IsZero.iff_id_eq_zero _).mpr (hip.symm.trans (by rw [hz.eq_of_tgt i 0, Limits.zero_comp]))

/-- The fourth integral homology of a flag downset is finitely generated and free. -/
theorem scaleThreeRips_flag_integralH4_finite_free (hD : DownClosed D)
    (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    let M := integralSingularHomology 4 (geometricRealization (scaleThreeRipsComplex D))
    Module.Finite ℤ M ∧ Module.Free ℤ M := by
  let e := (scaleThreeRips_flag_integralH4Iso hD hne hflag).toLinearEquiv.symm
  exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩

/-- The selected ambient-maximal simplex in a contained coordinate cube. -/
def scaleThreeMarkedCubeFacet (c : CubeIndex D) : Finset D :=
  (Finset.univ : Finset (Fin 8)).image fun i => cubePairEmbedding c ∅ (i, true)

/-- The realization with the interiors of the marked seven-simplices removed. -/
abbrev scaleThreeMarkedCubeComplement (D : Set (Finset α)) :=
  realizationOnFaces (scaleThreeRipsComplex D) (fun F => ∀ c : CubeIndex D, ¬ scaleThreeMarkedCubeFacet c ⊆ F)

private def positiveAxisEmbedding : Fin 8 ↪ Fin 8 × Bool :=
  ⟨fun i => (i, true), fun _ _ h => congrArg Prod.fst h⟩

private def markedCubeFacetEmbedding (c : CubeIndex D) : Fin 8 ↪ D :=
  positiveAxisEmbedding.trans (cubePairEmbedding c ∅)

private theorem markedCubeFacetEmbedding_face (c : CubeIndex D) :
    Finset.univ.map (markedCubeFacetEmbedding c) ∈ scaleThreeRipsComplex D := by
  rw [Finset.map_eq_image]
  exact cubeAmbientFace c ∅ fun _ => true

private theorem markedCubeFacet_separates {c d : CubeIndex D} {F : Finset (Fin 8 × Bool)}
    (h : scaleThreeMarkedCubeFacet d ⊆ F.image (cubePairEmbedding c ∅)) : d = c := by
  apply index_eq_of_marker_contained ∅
  intro x hx
  rw [← cubeMarker_image d ∅] at hx
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp hx
  have hm : cubePairEmbedding d ∅ (i, true) ∈ scaleThreeMarkedCubeFacet d :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (h hm)
  exact ⟨_, (congrArg Subtype.val hp).trans he⟩

private theorem markedCubeFacetEmbedding_boundary (c : CubeIndex D)
    (F : Finset D) (hF : F ⊂ Finset.univ.map (markedCubeFacetEmbedding c)) (_ : F.Nonempty) :
    ∀ d : CubeIndex D, ¬ scaleThreeMarkedCubeFacet d ⊆ F := by
  intro d hd
  have he : Finset.univ.map (markedCubeFacetEmbedding c) = scaleThreeMarkedCubeFacet c :=
    Finset.map_eq_image _ _
  have hsub : scaleThreeMarkedCubeFacet c ⊆ (Finset.univ : Finset (Fin 8 × Bool)).image (cubePairEmbedding c ∅) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have heq : d = c := markedCubeFacet_separates (hd.trans (hF.le.trans (he.symm ▸ hsub)))
  exact hF.not_ge (he ▸ (heq ▸ hd))

open SimpleGraph in
private theorem cubePairEmbedding_face_iff (c : CubeIndex D) (F : Finset (Fin 8 × Bool)) :
    F.image (cubePairEmbedding c ∅) ∈ scaleThreeRipsComplex D ↔ F ∈ cliqueComplex (crossPolytopeGraph 7) := by
  let g : crossPolytopeGraph 7 ≃g fourCubeScaleThreeGraph :=
    fourCubeScaleThreeGraphIso.trans (fourCubeScaleThreeToggle ∅)
  let e := cubePairEmbedding c ∅
  have hAdj (a b : Fin 8 × Bool) : (scaleThreeRipsGraph D).Adj (e a) (e b) ↔ (crossPolytopeGraph 7).Adj a b := by
    refine Iff.trans ?_ g.map_adj_iff
    change (e a ≠ e b ∧ (coordinateFourCubeVertex (indexBottom c) (indexVarying c) (g a) ∆
      coordinateFourCubeVertex (indexBottom c) (indexVarying c) (g b)).card ≤ 3) ↔
      (g a ≠ g b ∧ (g a ∆ g b).card ≤ 3)
    rw [coordinateFourCubeVertex_symmDiff_card (indexBottom_disjoint c), e.injective.ne_iff, g.injective.ne_iff]
  constructor
  · intro h
    refine ⟨Finset.image_nonempty.mp h.1, ?_⟩
    intro a ha b hb hn
    exact (hAdj a b).mp (h.2 (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
      (e.injective.ne_iff.mpr hn))
  · intro h
    refine ⟨h.1.image _, ?_⟩
    intro a ha b hb hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    exact (hAdj p q).mpr (h.2 hp hq (fun he => hn (congrArg e he)))

/-- Each marked boundary contracts inside the complex with all marked
seven-simplex interiors removed. The contraction uses only its own
coordinate cube. -/
theorem scaleThreeMarkedCubeFacet_boundary_nullhomotopic (c : CubeIndex D) :
    (realizationFacetBoundaryInclusion (scaleThreeRipsComplex D)
      (fun F => ∀ d : CubeIndex D, ¬ scaleThreeMarkedCubeFacet d ⊆ F) (markedCubeFacetEmbedding c)
      (markedCubeFacetEmbedding_face c) (markedCubeFacetEmbedding_boundary c)).Nullhomotopic := by
  let G := crossPolytopeGraph 7
  let F : Finset (Fin 8 × Bool) := Finset.univ.map positiveAxisEmbedding
  let I := realizationOnFaces (cliqueComplex G) (fun S => ¬ F ⊆ S)
  let Y := scaleThreeMarkedCubeComplement D
  let f := cubePairEmbedding c ∅
  have hh (S : Finset (Fin 8 × Bool)) : S ∈ cliqueComplex G → S.image f ∈ scaleThreeRipsComplex D :=
    (cubePairEmbedding_face_iff c S).mpr
  let inclusion := realizationMap f hh
  have hOutside (x : I) (d : CubeIndex D) : ¬ scaleThreeMarkedCubeFacet d ⊆
      (inclusion x.val).val.weights.support := by
    intro h
    change scaleThreeMarkedCubeFacet d ⊆ (StdSimplex.map f x.val.val).weights.support at h
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg x.val.val.nonneg] at h
    have hdc : d = c := markedCubeFacet_separates h
    subst d
    have he : F.image f = scaleThreeMarkedCubeFacet c := by
      change ((Finset.univ : Finset (Fin 8)).map positiveAxisEmbedding).image f = _
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    exact x.prop ((Finset.image_subset_image_iff f.injective).mp (he.symm ▸ h))
  let inc : C(I, Y) :=
    ⟨fun x => ⟨inclusion x.val, hOutside x⟩,
      (inclusion.continuous.comp continuous_subtype_val).subtype_mk hOutside⟩
  have hF : F ∈ cliqueComplex G := by
    apply (crossPolytope_face_iff 7 F).mpr
    refine ⟨Finset.univ_nonempty.map, ?_⟩
    rintro i ⟨_, hi⟩
    obtain ⟨j, _, he⟩ := Finset.mem_map.mp hi
    exact Bool.noConfusion (congrArg Prod.snd he)
  let b := realizationFacetBoundaryInclusion (cliqueComplex G) (fun S => ¬ F ⊆ S)
    positiveAxisEmbedding hF (fun S h _ => h.not_ge)
  let : ContractibleSpace I := by
    change ContractibleSpace (realizationOnFaces (cliqueComplex (crossPolytopeGraph 7))
      (fun S => ¬ Finset.univ.map positiveAxisEmbedding ⊆ S))
    rw [Finset.map_eq_image]
    exact crossPolytope_withoutPositiveFacet_contractible 7
  have he : inc.comp b = realizationFacetBoundaryInclusion (scaleThreeRipsComplex D)
      (fun F => ∀ d : CubeIndex D, ¬ scaleThreeMarkedCubeFacet d ⊆ F) (markedCubeFacetEmbedding c)
      (markedCubeFacetEmbedding_face c) (markedCubeFacetEmbedding_boundary c) := by
    apply ContinuousMap.ext
    intro i
    apply Subtype.ext
    apply Subtype.ext
    change (i.val.map positiveAxisEmbedding).map f = i.val.map (positiveAxisEmbedding.trans f)
    rw [StdSimplex.map_map]
    rfl
  rw [← he]
  exact ((id_nullhomotopic I).comp_left b).comp_right inc

private theorem scaleThreeMarkedCubeFacet_card (c : CubeIndex D) :
    (scaleThreeMarkedCubeFacet c).card = 8 := by
  rw [scaleThreeMarkedCubeFacet, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  exact (cubePairEmbedding c ∅).injective.comp (fun i j h => congrArg Prod.fst h)

private def markedComplementVertex (v : D) : scaleThreeMarkedCubeComplement D := by
  refine ⟨realizationVertex (scaleThreeRipsComplex D) v, fun c hc => ?_⟩
  have he : (realizationVertex (scaleThreeRipsComplex D) v).val.weights.support = {v} := by
    change (Finsupp.single v (1 : ℝ)).support = _
    simp
  have h := Finset.card_le_card (he ▸ hc)
  rw [scaleThreeMarkedCubeFacet_card, Finset.card_singleton] at h
  omega

private theorem markedComplement_joined {x y : scaleThreeMarkedCubeComplement D}
    (hK : x.val.val.weights.support ∪ y.val.val.weights.support ∈ scaleThreeRipsComplex D)
    (h : ∀ c : CubeIndex D, ¬ scaleThreeMarkedCubeFacet c ⊆
      x.val.val.weights.support ∪ y.val.val.weights.support) : Joined x y :=
  realizationOnFaces_joined_of_support_union (scaleThreeRipsComplex D)
    (fun F => ∀ c : CubeIndex D, ¬ scaleThreeMarkedCubeFacet c ⊆ F)
    (fun {_ _} hp hsub c hc => hp c (hc.trans hsub)) hK h

private theorem markedComplementVertex_support (v : D) :
    (markedComplementVertex v).val.val.weights.support = {v} := by
  change (Finsupp.single v (1 : ℝ)).support = _
  simp

private theorem markedComplement_edge (u v : D) (h : (u.val ∆ v.val).card ≤ 3) :
    Joined (markedComplementVertex u) (markedComplementVertex v) := by
  apply markedComplement_joined
  · rw [markedComplementVertex_support, markedComplementVertex_support, Finset.singleton_union]
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]
    exact fun hn => ⟨hn, h⟩
  · intro c hc
    have hh := Finset.card_le_card hc
    rw [markedComplementVertex_support, markedComplementVertex_support,
      Finset.singleton_union, scaleThreeMarkedCubeFacet_card] at hh
    have hh' := Finset.card_insert_le u ({v} : Finset D)
    rw [Finset.card_singleton] at hh'
    omega

/-- Removing the marked seven-simplex interiors preserves path connectedness
for a nonempty downset. -/
theorem scaleThreeMarkedCubeComplement_pathConnected (hD : DownClosed D) (hne : D.Nonempty) :
    PathConnectedSpace (scaleThreeMarkedCubeComplement D) := by
  have h0 : (∅ : Finset α) ∈ D := by
    obtain ⟨A, hA⟩ := hne
    exact hD hA (Finset.empty_subset _)
  let zero : D := ⟨∅, h0⟩
  have hV (v : D) : Joined (markedComplementVertex zero) (markedComplementVertex v) := by
    induction v using (measure (fun v : D => v.val.card)).wf.induction with
    | h v ih =>
      rcases v.val.eq_empty_or_nonempty with hv | hv
      · exact (Subtype.ext hv : v = zero) ▸ Joined.refl _
      · obtain ⟨i, hi⟩ := hv
        let u : D := ⟨v.val.erase i, hD v.prop (Finset.erase_subset _ _)⟩
        have hcard : u.val.card < v.val.card := Finset.card_lt_card (Finset.erase_ssubset hi)
        apply (ih u hcard).trans
        apply markedComplement_edge
        change ((v.val.erase i) ∆ v.val).card ≤ 3
        rw [symmDiff_of_le (Finset.erase_subset _ _)]
        have he : v.val \ v.val.erase i = {i} := by
          ext x
          by_cases h : x = i
          · subst x
            simp [hi]
          · simp [Finset.mem_sdiff, Finset.mem_erase, h]
        rw [he, Finset.card_singleton]
        decide
  have hAll (x : scaleThreeMarkedCubeComplement D) :
      Joined (markedComplementVertex zero) x := by
    obtain ⟨v, hv⟩ := x.val.val.support_weights_nonempty
    apply (hV v).trans
    apply markedComplement_joined
    · rw [markedComplementVertex_support, Finset.singleton_union, Finset.insert_eq_of_mem hv]
      exact x.val.prop
    · rw [markedComplementVertex_support, Finset.singleton_union, Finset.insert_eq_of_mem hv]
      exact x.prop
  exact ⟨⟨markedComplementVertex zero⟩, fun x y => (hAll x).symm.trans (hAll y)⟩

/-- Each contained coordinate four-cube splits off a seven-sphere from the
scale-three realization of a nonempty downset. -/
theorem scaleThreeRips_markedCubeSphereSplitting (hD : DownClosed D) (hne : D.Nonempty) :
    ∃ p : scaleThreeMarkedCubeComplement D,
      Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
        PointedWedge p (sphereBouquetBasepoint 7 (coordinateCubes D 4).card)) := by
  let K := scaleThreeRipsComplex D
  let P (F : Finset D) := ∀ c : CubeIndex D, ¬ scaleThreeMarkedCubeFacet c ⊆ F
  let : PathConnectedSpace (realizationOnFaces K P) := scaleThreeMarkedCubeComplement_pathConnected hD hne
  obtain ⟨p⟩ := (inferInstance : Nonempty (realizationOnFaces K P))
  have hDisting (c d : CubeIndex D) (he : scaleThreeMarkedCubeFacet c = scaleThreeMarkedCubeFacet d) :
      c = d := by
    apply markedCubeFacet_separates
    rw [he]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have he (c : CubeIndex D) : Finset.univ.map (markedCubeFacetEmbedding c) = scaleThreeMarkedCubeFacet c :=
    Finset.map_eq_image _ _
  obtain ⟨e⟩ := realizationFacetFamilyAttachmentSplit K P
    (fun {_ _} _ hp ht _ c hc => hp c (hc.trans ht)) p 6 (Finset.univ : Finset (CubeIndex D))
    markedCubeFacetEmbedding markedCubeFacetEmbedding_face markedCubeFacetEmbedding_boundary
    (fun c _ h => h c (he c).symm.le)
    (fun c _ d _ h => hDisting c d ((he c).symm.trans (h.trans (he d))))
    (fun c _ => scaleThreeMarkedCubeFacet_boundary_nullhomotopic c)
  have hAll (x : geometricRealization K) : P x.val.weights.support ∨
      ∃ c ∈ (Finset.univ : Finset (CubeIndex D)), x.val.weights.support ⊆ Finset.univ.map (markedCubeFacetEmbedding c) := by
    by_cases h : P x.val.weights.support
    · exact Or.inl h
    · have h' : ∃ c : CubeIndex D, scaleThreeMarkedCubeFacet c ⊆ x.val.weights.support := by
        simpa only [P, not_forall, not_not] using h
      obtain ⟨c, hc⟩ := h'
      exact Or.inr ⟨c, Finset.mem_univ _, (cubeAmbientMarker_maximal c ∅ _ x.prop hc).le.trans (he c).symm.le⟩
  let u : geometricRealization K ≃ₜ realizationOnFaces K
      (fun F => P F ∨ ∃ c ∈ (Finset.univ : Finset (CubeIndex D)), F ⊆ Finset.univ.map (markedCubeFacetEmbedding c)) :=
    ⟨⟨fun x => ⟨x, hAll x⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
      continuous_id.subtype_mk _, continuous_subtype_val⟩
  rw [Finset.card_univ, Fintype.card_coe] at e
  exact ⟨p, ⟨u.toHomotopyEquiv.trans e⟩⟩

/-- The scale-three Rips complex of a vertex subset in a radius-three ball
has zero integral homology in degrees at least seven. -/
theorem scaleThreeRips_ball_integralHomology_isZero (D : Set (Finset α)) {y z : Finset α}
    (hyz : 3 < (y ∆ z).card) (hD : ∀ x ∈ D, (y ∆ x).card ≤ 3) {n : ℕ} (hn : 7 ≤ n) :
    IsZero (integralSingularHomology n (geometricRealization (scaleThreeRipsComplex D))) :=
  hammingRips_ball_integralHomology_isZero 3 D (by decide) hyz hD hn

/-- Inclusion of arbitrary Hamming vertex subsets is injective on
integral homology in degree seven at scale three. -/
theorem scaleThreeRipsInclusion_integralH7_mono {E : Set (Finset α)} (h : E ⊆ D) :
    Mono (scaleThreeH7Functor.map (scaleThreeRipsInclusion h)) :=
  hammingRipsInclusion_topHomology_mono 3 (by decide) h

/-- The basis of integral scale-three H₇ for any Hamming vertex subset,
indexed by its contained coordinate four-cubes. -/
def scaleThreeRipsCubeBasis : Module.Basis (↥(coordinateCubes D 4)) ℤ H₇ := by
  have hmono := scaleThreeRipsInclusion_integralH7_mono (Set.subset_univ D)
  exact scaleThreeRipsCubeBasis_of_H7_injective ((ModuleCat.mono_iff_injective _).1 hmono)

/-- The integral scale-three H₇ rank is the number of contained coordinate four-cubes. -/
theorem scaleThreeRips_integralH7_rank_eq_coordinateCubes :
    Module.rank ℤ (integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex D))) =
      ((coordinateCubes D 4).card : Cardinal) := by
  simpa only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_coe] using
    (scaleThreeRipsCubeBasis (D := D)).mk_eq_rank.symm

@[simp] theorem scaleThreeRipsCubeBasis_apply (c : CubeIndex D) :
    (scaleThreeRipsCubeBasis (D := D)) c = scaleThreeRipsCubeClass c := by
  unfold scaleThreeRipsCubeBasis scaleThreeRipsCubeBasis_of_H7_injective
    scaleThreeRipsCubeBasis_of_ambient_rank
  apply scaleThreeRipsCubeBasis_of_ambient_apply

/-- The integral H₇ inclusion takes each cube basis vector to the vector
indexed by the same cube in the larger subset. -/
theorem scaleThreeRipsCubeBasis_map {E : Set (Finset α)} (h : E ⊆ D)
    (c : ↥(coordinateCubes E 4)) :
    (scaleThreeH7Functor.map (scaleThreeRipsInclusion h)).hom (scaleThreeRipsCubeBasis c) =
      scaleThreeRipsCubeBasis (scaleThreeCubeIndexInclusion h c) := by
  simpa only [scaleThreeRipsCubeBasis_apply] using scaleThreeRipsCubeClass_map h c

/-- In degree seven, the inclusion of Hamming subsets splits by retaining
the basis coefficients of the cubes in the smaller subset. -/
theorem scaleThreeRipsInclusion_integralH7_split {E : Set (Finset α)} (h : E ⊆ D) :
    ∃ p : H₇ ⟶ integralSingularHomology 7 (geometricRealization (scaleThreeRipsComplex E)),
      scaleThreeH7Functor.map (scaleThreeRipsInclusion h) ≫ p = 𝟙 _ := by
  let bE := scaleThreeRipsCubeBasis (D := E)
  let bD := scaleThreeRipsCubeBasis (D := D)
  let f := scaleThreeCubeIndexInclusion h
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun c : ↥(coordinateCubes D 4) => c.val) he)
  let restrictCoefficients := Finsupp.lcomapDomain (R := ℤ) (M := ℤ) f hf
  let p := bE.repr.symm.toLinearMap.comp (restrictCoefficients.comp bD.repr.toLinearMap)
  refine ⟨ModuleCat.ofHom p, ?_⟩
  apply ModuleCat.hom_ext
  apply bE.ext
  intro c
  change p ((scaleThreeH7Functor.map (scaleThreeRipsInclusion h)).hom (bE c)) = bE c
  rw [scaleThreeRipsCubeBasis_map h c]
  change bE.repr.symm (restrictCoefficients (bD.repr (bD (f c)))) = bE c
  rw [bD.repr_self, ← Finsupp.mapDomain_single, Finsupp.leftInverse_lcomapDomain_mapDomain]
  exact bE.repr_symm_single_one c


private def scaleThreeMarkedCubeComplement_homologyBiprodIso (hD : DownClosed D) (hne : D.Nonempty)
    (k : ℕ) (hk : k ≠ 0) :
    integralSingularHomology k (geometricRealization (scaleThreeRipsComplex D)) ≅
      integralSingularHomology k (scaleThreeMarkedCubeComplement D) ⊞
        integralSingularHomology k (SphereBouquet 7 (coordinateCubes D 4).card) := by
  let K := scaleThreeRipsComplex D
  let P (F : Finset D) := ∀ c : CubeIndex D, ¬ scaleThreeMarkedCubeFacet c ⊆ F
  have hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T :=
    fun {_ _} _ hp ht _ c hc => hp c (hc.trans ht)
  let : CompactSpace (scaleThreeMarkedCubeComplement D) := realizationOnFaces_compactSpace K P hP
  let s := scaleThreeRips_markedCubeSphereSplitting hD hne
  let p := s.choose
  exact integralSingularHomologyIso k s.choose_spec.some ≪≫
    pointedWedgeIntegralPositiveHomologyAdditivityIso p _
      (realizationOnFaces_pointedOpenContraction K P hP p)
      (sphereBouquetPointedOpenContraction 7 (coordinateCubes D 4).card) k hk

/-- All integral H₇ of a nonempty downset occurs in the marked cube
summands, so the complement has zero integral H₇. -/
theorem scaleThreeMarkedCubeComplement_integralH7_isZero (hD : DownClosed D) (hne : D.Nonempty) :
    IsZero (integralSingularHomology 7 (scaleThreeMarkedCubeComplement D)) := by
  let M := integralSingularHomology 7 (scaleThreeMarkedCubeComplement D)
  let c := (coordinateCubes D 4).card
  let eB : H₇ ≅ M ⊞ ModuleCat.of ℤ (Fin c → ℤ) :=
    scaleThreeMarkedCubeComplement_homologyBiprodIso hD hne 7 (by decide) ≪≫
      biprod.mapIso (Iso.refl _) (sphereBouquetIntegralHomologyIsoOfSphere 7 7 (by decide)
        sevenSphereIntegralHomologySevenIso c)
  let b := scaleThreeRipsCubeBasis (D := D)
  let : Module.Finite ℤ H₇ := Module.Finite.of_basis b
  let : Module.Free ℤ H₇ := Module.Free.of_basis b
  let j : M ⟶ H₇ := biprod.inl ≫ eB.inv
  have hj : Function.Injective j.hom :=
    (ModuleCat.mono_iff_injective j).mp (inferInstanceAs (Mono (biprod.inl ≫ eB.inv)))
  let : Module.Finite ℤ M := Module.Finite.of_injective j.hom hj
  let : Module.IsTorsionFree ℤ M := hj.moduleIsTorsionFree j.hom j.hom.map_smul
  have hD' : Module.finrank ℤ H₇ = c := (Module.finrank_eq_card_basis b).trans (Fintype.card_coe _)
  let : Module ℤ ((↑M : Type) × (Fin c → ℤ)) := Prod.instModule
  let eProd : (↑H₇ : Type) ≃ₗ[ℤ] (↑M : Type) × (Fin c → ℤ) :=
    (eB ≪≫ ModuleCat.biprodIsoProd M (ModuleCat.of ℤ (Fin c → ℤ))).toLinearEquiv.toAddEquiv.toIntLinearEquiv
  have he := eProd.finrank_eq
  rw [hD', Module.finrank_prod, Module.finrank_fin_fun] at he
  have h0 : Module.finrank ℤ M = 0 := by omega
  let : Subsingleton M := (Module.finrank_zero_iff (R := ℤ)).mp h0
  exact ModuleCat.isZero_of_subsingleton M

/-- The marked complement of a nonempty flag downset has no positive
integral homology outside degree four. -/
theorem scaleThreeMarkedCubeComplement_flag_integralHomology_isZero (hD : DownClosed D)
    (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) {k : ℕ} (hk : k ≠ 0) (h4 : k ≠ 4) :
    IsZero (integralSingularHomology k (scaleThreeMarkedCubeComplement D)) := by
  by_cases h7 : k = 7
  · subst k
    exact scaleThreeMarkedCubeComplement_integralH7_isZero hD hne
  · exact ((biprod_isZero_iff _ _).mp
      ((scaleThreeRips_flag_integralHomology_isZero hD hne hflag hk h4 h7).of_iso
        (scaleThreeMarkedCubeComplement_homologyBiprodIso hD hne k hk).symm)).1

/-- The marked complement and the original realization have the same
integral H₄, since the seven-sphere summands contribute only in degree seven. -/
def scaleThreeMarkedCubeComplement_integralH4Iso (hD : DownClosed D) (hne : D.Nonempty) :
    integralSingularHomology 4 (scaleThreeMarkedCubeComplement D) ≅
      integralSingularHomology 4 (geometricRealization (scaleThreeRipsComplex D)) := by
  let e := scaleThreeMarkedCubeComplement_homologyBiprodIso hD hne 4 (by decide)
  have hz := sphereBouquetIntegralPositiveHomology_isZero 7 (coordinateCubes D 4).card 4 (by decide) (by decide)
  exact (⟨biprod.inl, biprod.fst, by simp, by
    apply biprod.hom_ext
    · simp
    · exact hz.eq_of_tgt _ _⟩ : _ ≅ _) ≪≫ e.symm

/-- The marked complement of a nonempty flag downset has the same explicit free H₄. -/
def scaleThreeMarkedCubeComplement_flag_integralH4Iso (hD : DownClosed D)
    (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    integralSingularHomology 4 (scaleThreeMarkedCubeComplement D) ≅
      ModuleCat.of ℤ (Fin (∑ T ∈ D.toFinset, (T.card - 1).choose 4) → ℤ) :=
  scaleThreeMarkedCubeComplement_integralH4Iso hD hne ≪≫ scaleThreeRips_flag_integralH4Iso hD hne hflag

/-- In a nonempty flag downset the marked complement's fourth integral
homology is finitely generated and free. -/
theorem scaleThreeMarkedCubeComplement_flag_integralH4_finite_free (hD : DownClosed D)
    (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    let M := integralSingularHomology 4 (scaleThreeMarkedCubeComplement D)
    Module.Finite ℤ M ∧ Module.Free ℤ M := by
  let e := (scaleThreeMarkedCubeComplement_flag_integralH4Iso hD hne hflag).toLinearEquiv.symm
  exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩

section MarkingChoice

open SimpleGraph

private theorem cubePairEmbedding_range (c : CubeIndex D) (v : D) :
    v ∈ Set.range (cubePairEmbedding c ∅) ↔ v.val ∈ coordinateCubeVertices c.val.1 c.val.2 := by
  let g : crossPolytopeGraph 7 ≃g fourCubeScaleThreeGraph :=
    fourCubeScaleThreeGraphIso.trans (fourCubeScaleThreeToggle ∅)
  constructor
  · rintro ⟨p, rfl⟩
    change coordinateFourCubeVertex (indexBottom c) (indexVarying c) (g p) ∈ _
    refine ⟨Finset.subset_union_left, ?_⟩
    rw [← indexTop c]
    exact Finset.union_subset_union Finset.Subset.rfl (Finset.map_subset_map.mpr (subset_univ _))
  · intro h
    obtain ⟨p, hp⟩ := exists_indexVertex_eq c h
    obtain ⟨z, hz⟩ := g.surjective p
    refine ⟨z, Subtype.ext ?_⟩
    change coordinateFourCubeVertex (indexBottom c) (indexVarying c) (g z) = v.val
    rw [hz, hp]

private def ScaleThreeCubeMarking.avoids (M : ScaleThreeCubeMarking D) (F : Finset D) : Prop :=
  ∀ c, ¬ M.facet c ⊆ F

private theorem ScaleThreeCubeMarking.facet_subset_range (M : ScaleThreeCubeMarking D) (c : CubeIndex D) :
    (M.facet c : Set D) ⊆ Set.range (cubePairEmbedding c ∅) := by
  intro v hv
  exact (cubePairEmbedding_range c v).mpr (M.contained c (Finset.mem_image_of_mem _ hv))

private theorem ScaleThreeCubeMarking.index_eq_of_subset_range (M : ScaleThreeCubeMarking D) {i c : CubeIndex D}
    (h : (M.facet i : Set D) ⊆ Set.range (cubePairEmbedding c ∅)) : i = c := by
  apply M.separates i c
  intro X hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  exact (cubePairEmbedding_range c v).mp (h hv)

/-- The marking used to define the original scale-three marked complement. -/
def scaleThreeParityCubeMarking (D : Set (Finset α)) : ScaleThreeCubeMarking D where
  facet := scaleThreeMarkedCubeFacet
  face c := cubeAmbientFace c ∅ fun _ => true
  card c := by
    unfold scaleThreeMarkedCubeFacet
    have h : Function.Injective (fun i => (cubePairEmbedding c ∅) (i, true)) :=
      fun i j he => congrArg Prod.fst ((cubePairEmbedding c ∅).injective he)
    rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]
  maximal c {F} := cubeAmbientMarker_maximal c ∅ F
  contained c := by
    intro X hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (cubePairEmbedding_range c _).mp ⟨(i, true), rfl⟩
  separates i c h := by
    apply index_eq_of_marker_contained ∅
    intro X hx
    have hMem : X ∈ coordinateCubeVertices c.val.1 c.val.2 := by
      apply h
      rw [← cubeMarker_image i ∅] at hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact exists_indexVertex_eq c hMem

/-- The part of a marked coordinate cube outside the interior of its mark
is homeomorphic to the closed seven-ball. -/
def scaleThreeCubeMarking_cubeComplement_homeomorphClosedBall
    (M : ScaleThreeCubeMarking D) (c : ↥(coordinateCubes D 4)) :
    realizationOnFaces (scaleThreeRipsComplex D)
      (fun F => (F : Set D) ⊆ Set.range (cubePairEmbedding c ∅) ∧ ¬ M.facet c ⊆ F) ≃ₜ
      EuclideanClosedBall 7 :=
  realizationOnFaces_crossPolytope_withoutFacet_homeomorphClosedBall
    (scaleThreeRipsComplex D) 7 (cubePairEmbedding c ∅) (cubePairEmbedding_face_iff c)
    (M.face c) (M.card c) (M.facet_subset_range c)

/-- A marked cube complement admits a homeomorphism to the closed seven-ball. -/
theorem scaleThreeCubeMarking_cubeComplement_isClosedBall
    (M : ScaleThreeCubeMarking D) (c : ↥(coordinateCubes D 4)) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex D)
      (fun F => (F : Set D) ⊆ Set.range (cubePairEmbedding c ∅) ∧ ¬ M.facet c ⊆ F) ≃ₜ
      EuclideanClosedBall 7) :=
  ⟨scaleThreeCubeMarking_cubeComplement_homeomorphClosedBall M c⟩

private theorem scaleThreeCubeMarking_reattach_iff {M N : ScaleThreeCubeMarking D} (c : CubeIndex D)
    (hSame : ∀ i, i ≠ c → M.facet i = N.facet i) (hDifferent : M.facet c ≠ N.facet c)
    {F : Finset D} (hF : F ∈ scaleThreeRipsComplex D) :
    (M.avoids F ∧ N.avoids F) ∨ F ⊆ M.facet c ↔ N.avoids F := by
  constructor
  · rintro (h | h) i hi
    · exact h.2 i hi
    · have hComp := hi.trans h
      have hic : i = c := N.index_eq_of_subset_range (fun _ hx => M.facet_subset_range c (hComp hx))
      subst i
      exact hDifferent ((Finset.eq_of_subset_of_card_le hComp (by rw [M.card, N.card])).symm)
  · intro hN
    by_cases h : M.avoids F
    · exact Or.inl ⟨h, hN⟩
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have hci : i = c := by
        by_contra hn
        exact hi (fun hs => hN i (hSame i hn ▸ hs))
      subst i
      exact Or.inr (M.maximal c hF (not_not.mp hi)).le

private theorem scaleThreeCubeMarking_core_avoids_iff (M : ScaleThreeCubeMarking D) (c : CubeIndex D)
    {F : Finset D} (hF : (F : Set D) ⊆ Set.range (cubePairEmbedding c ∅)) :
    M.avoids F ↔ ¬ M.facet c ⊆ F := by
  refine ⟨fun h => h c, fun h i hi => ?_⟩
  have he : i = c := M.index_eq_of_subset_range (fun _ hx => hF (hi hx))
  exact h (he ▸ hi)

private def scaleThreeCubeMarking_complementHomeomorph {M N : ScaleThreeCubeMarking D}
    (h : ∀ i, M.facet i = N.facet i) : M.Complement ≃ₜ N.Complement := by
  have hSet : Set.ofPred (fun x : geometricRealization (scaleThreeRipsComplex D) => M.avoids x.val.weights.support) =
      Set.ofPred (fun x : geometricRealization (scaleThreeRipsComplex D) => N.avoids x.val.weights.support) := by
    ext x
    change (∀ i, ¬ M.facet i ⊆ x.val.weights.support) ↔ (∀ i, ¬ N.facet i ⊆ x.val.weights.support)
    exact forall_congr' (fun i => by rw [h i])
  exact Homeomorph.setCongr hSet

private theorem scaleThreeCubeMarking_exchange (M N : ScaleThreeCubeMarking D) (c : CubeIndex D)
    (hSame : ∀ i, i ≠ c → M.facet i = N.facet i) : Nonempty (M.Complement ≃ₕ N.Complement) := by
  let K := scaleThreeRipsComplex D
  by_cases he : M.facet c = N.facet c
  · have hEq : ∀ i, M.facet i = N.facet i := fun i =>
      if h : i = c then h.symm ▸ he else hSame i h
    exact ⟨(scaleThreeCubeMarking_complementHomeomorph hEq).toHomotopyEquiv⟩
  let P (F : Finset D) := M.avoids F ∧ N.avoids F
  let b := cubePairEmbedding c ∅
  let Q (F : Finset D) := (F : Set D) ⊆ Set.range b
  let U : Bool → Finset D := fun i => if i then N.facet c else M.facet c
  have hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T :=
    fun {_ _} _ hp ht _ => ⟨fun i hi => hp.1 i (hi.trans ht), fun i hi => hp.2 i (hi.trans ht)⟩
  have hQ : ∀ ⦃F T⦄, F ∈ K → Q F → T ⊆ F → T.Nonempty → Q T :=
    fun {_ _} _ h ht _ _ hv => h (ht hv)
  have hCard (i : Bool) : (U i).card = 8 := by cases i <;> simp [U, M.card, N.card]
  let e (i : Bool) : Fin 8 ↪ D :=
    ((U i).equivFinOfCardEq (hCard i)).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hMap (i : Bool) : Finset.univ.map (e i) = U i := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      exact (((U i).equivFinOfCardEq (hCard i)).symm j).prop
    · intro hx
      refine Finset.mem_map.mpr ⟨(U i).equivFinOfCardEq (hCard i) ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (((U i).equivFinOfCardEq (hCard i)).symm_apply_apply ⟨x, hx⟩)
  have hFace (i : Bool) : U i ∈ K := by cases i; exact M.face c; exact N.face c
  have hCore (i : Bool) : Q (U i) := by
    cases i
    · exact M.facet_subset_range c
    · exact N.facet_subset_range c
  have hBound (i : Bool) (F : Finset D) (h : F ⊂ U i) : P F := by
    have hc := Finset.card_lt_card h
    rw [hCard] at hc
    exact ⟨fun j hj => by have hh := Finset.card_le_card hj; rw [M.card] at hh; omega,
      fun j hj => by have hh := Finset.card_le_card hj; rw [N.card] at hh; omega⟩
  have hMiss (i : Bool) : ¬ P (U i) := by
    cases i
    · exact fun h => h.1 c Finset.Subset.rfl
    · exact fun h => h.2 c Finset.Subset.rfl
  have hRestoreM (x : geometricRealization K) :
      P x.val.weights.support ∨ x.val.weights.support ⊆ U false ↔ N.avoids x.val.weights.support :=
    scaleThreeCubeMarking_reattach_iff c hSame he x.prop
  have hRestoreN (x : geometricRealization K) :
      P x.val.weights.support ∨ x.val.weights.support ⊆ U true ↔ M.avoids x.val.weights.support := by
    change (M.avoids x.val.weights.support ∧ N.avoids x.val.weights.support) ∨ _ ↔ _
    rw [and_comm]
    exact scaleThreeCubeMarking_reattach_iff c (fun i hi => (hSame i hi).symm)
      (fun h => he h.symm) x.prop
  have hAnd (i : Bool) (F : Finset D) :
      (P F ∧ Q F) ∨ F ⊆ U i ↔ Q F ∧ (P F ∨ F ⊆ U i) := by
    have hContain (h : F ⊆ U i) : Q F := fun _ hx => hCore i (h hx)
    tauto
  have hEq (i : Bool) :
      Set.ofPred (fun x : geometricRealization K => (P x.val.weights.support ∧ Q x.val.weights.support) ∨
        x.val.weights.support ⊆ U i) =
      Set.ofPred (fun x : geometricRealization K => Q x.val.weights.support ∧ ¬ U (!i) ⊆ x.val.weights.support) := by
    ext x
    change ((P x.val.weights.support ∧ Q x.val.weights.support) ∨ x.val.weights.support ⊆ U i) ↔
      Q x.val.weights.support ∧ ¬ U (!i) ⊆ x.val.weights.support
    rw [hAnd]
    refine and_congr_right (fun h => ?_)
    cases i
    · exact (hRestoreM x).trans (scaleThreeCubeMarking_core_avoids_iff N c h)
    · exact (hRestoreN x).trans (scaleThreeCubeMarking_core_avoids_iff M c h)
  have hContr (i : Bool) : ContractibleSpace
      (realizationOnFaces K (fun F => (P F ∧ Q F) ∨ F ⊆ U i)) := by
    let : ContractibleSpace (EuclideanClosedBall 7) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    let ball : realizationOnFaces K (fun F => Q F ∧ ¬ U (!i) ⊆ F) ≃ₜ EuclideanClosedBall 7 := by
      cases i
      · exact scaleThreeCubeMarking_cubeComplement_homeomorphClosedBall N c
      · exact scaleThreeCubeMarking_cubeComplement_homeomorphClosedBall M c
    exact ((Homeomorph.setCongr (hEq i)).trans ball).contractibleSpace
  obtain ⟨s⟩ := realizationFacetSwap_equiv K P Q hP hQ (d := 6) e
    (fun i => hMap i ▸ hFace i) (fun i => hMap i ▸ hCore i)
    (fun i F h _ => hBound i F (hMap i ▸ h))
    (fun i => hMap i ▸ hMiss i)
    (fun i => hMap i ▸ hContr i)
  have hSetN : Set.ofPred (fun x : geometricRealization K => P x.val.weights.support ∨
      x.val.weights.support ⊆ Finset.univ.map (e false)) =
      Set.ofPred (fun x : geometricRealization K => N.avoids x.val.weights.support) := by
    ext x
    exact (hMap false).symm ▸ hRestoreM x
  have hSetM : Set.ofPred (fun x : geometricRealization K => P x.val.weights.support ∨
      x.val.weights.support ⊆ Finset.univ.map (e true)) =
      Set.ofPred (fun x : geometricRealization K => M.avoids x.val.weights.support) := by
    ext x
    exact (hMap true).symm ▸ hRestoreN x
  let f := Homeomorph.setCongr hSetN
  let g := Homeomorph.setCongr hSetM
  exact ⟨g.symm.toHomotopyEquiv.trans (s.symm.trans f.toHomotopyEquiv)⟩

private def scaleThreeCubeMarking_replaceOn (M N : ScaleThreeCubeMarking D)
    (S : Finset (CubeIndex D)) : ScaleThreeCubeMarking D where
  facet c := if c ∈ S then N.facet c else M.facet c
  face c := by split_ifs; exact N.face c; exact M.face c
  card c := by split_ifs; exact N.card c; exact M.card c
  maximal c {F} := by split_ifs; exact N.maximal c (F := F); exact M.maximal c (F := F)
  contained c := by split_ifs; exact N.contained c; exact M.contained c
  separates i c := by split_ifs; exact N.separates i c; exact M.separates i c

/-- The marked complement has the same homotopy type for all choices of
maximal facets confined to their assigned coordinate four-cubes. -/
theorem scaleThreeCubeMarking_complementEquiv (M N : ScaleThreeCubeMarking D) :
    Nonempty (M.Complement ≃ₕ N.Complement) := by
  let R := scaleThreeCubeMarking_replaceOn M N
  have h (S : Finset (CubeIndex D)) : Nonempty (M.Complement ≃ₕ (R S).Complement) := by
    induction S using Finset.induction_on with
    | empty =>
        exact ⟨(scaleThreeCubeMarking_complementHomeomorph (fun i => by
          change M.facet i = (if i ∈ (∅ : Finset (CubeIndex D)) then N.facet i else M.facet i)
          simp)).toHomotopyEquiv⟩
    | insert c S hc ih =>
        obtain ⟨e⟩ := ih
        obtain ⟨f⟩ := scaleThreeCubeMarking_exchange (R S) (R (insert c S)) c (fun i hi => by
          change (if i ∈ S then N.facet i else M.facet i) =
            (if i ∈ insert c S then N.facet i else M.facet i)
          simp only [Finset.mem_insert, or_iff_right hi])
        exact ⟨e.trans f⟩
  obtain ⟨e⟩ := h Finset.univ
  exact ⟨e.trans (scaleThreeCubeMarking_complementHomeomorph (fun i => by
    change (if i ∈ (Finset.univ : Finset (CubeIndex D)) then N.facet i else M.facet i) = N.facet i
    simp)).toHomotopyEquiv⟩

/-- Every marked complement of a nonempty downset is path connected. -/
theorem scaleThreeCubeMarking_complement_pathConnected (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty) : PathConnectedSpace M.Complement := by
  let P := scaleThreeParityCubeMarking D
  let : PathConnectedSpace P.Complement := scaleThreeMarkedCubeComplement_pathConnected hD hne
  obtain ⟨e⟩ := scaleThreeCubeMarking_complementEquiv M P
  obtain ⟨p⟩ := (inferInstance : Nonempty P.Complement)
  refine ⟨⟨e.symm p⟩, fun x y => ?_⟩
  let hx : Joined (e.symm (e x)) x := ⟨e.left_inv.some.evalAt x⟩
  let hy : Joined (e.symm (e y)) y := ⟨e.left_inv.some.evalAt y⟩
  exact hx.symm.trans (((PathConnectedSpace.joined (e x) (e y)).map e.symm.continuous).trans hy)

/-- Every valid marking splits off one seven-sphere per coordinate four-cube,
with any chosen basepoint in the marked complement. -/
theorem scaleThreeCubeMarking_sphereSplitting (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty) (p : M.Complement) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      PointedWedge p (sphereBouquetBasepoint 7 (coordinateCubes D 4).card)) := by
  let P := scaleThreeParityCubeMarking D
  let : PathConnectedSpace P.Complement := scaleThreeMarkedCubeComplement_pathConnected hD hne
  obtain ⟨e⟩ := scaleThreeCubeMarking_complementEquiv M P
  obtain ⟨q, ⟨split⟩⟩ := scaleThreeRips_markedCubeSphereSplitting hD hne
  let b := (coordinateCubes D 4).card
  let suspended := sphereBouquetSuspensionBasedHomotopyEquiv 6 b
  let toSuspension := (basedWedgeHomotopyEquiv
    (BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl p)) suspended.symm).toHomotopyEquiv
  let changeComplement := pointedWedgeSuspensionOldTargetEquiv (A := SphereBouquet 6 b) p q e
    (PathConnectedSpace.joined (e p) q).some
  let fromSuspension := (basedWedgeHomotopyEquiv
    (BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl q)) suspended).toHomotopyEquiv
  exact ⟨split.trans (toSuspension.trans (changeComplement.trans fromSuspension)).symm⟩

/-- Every valid marked complement has vanishing integral H₇. -/
theorem scaleThreeCubeMarking_complement_integralH7_isZero (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty) : IsZero (integralSingularHomology 7 M.Complement) :=
  (scaleThreeMarkedCubeComplement_integralH7_isZero hD hne).of_iso
    (integralSingularHomologyIso 7 (scaleThreeCubeMarking_complementEquiv M (scaleThreeParityCubeMarking D)).some)

/-- The explicit free H₄ of a flag downset's marked complement holds for every valid marking. -/
def scaleThreeCubeMarking_flag_integralH4Iso (M : ScaleThreeCubeMarking D) (hD : DownClosed D)
    (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    integralSingularHomology 4 M.Complement ≅
      ModuleCat.of ℤ (Fin (∑ T ∈ D.toFinset, (T.card - 1).choose 4) → ℤ) :=
  integralSingularHomologyIso 4 (scaleThreeCubeMarking_complementEquiv M (scaleThreeParityCubeMarking D)).some ≪≫
    scaleThreeMarkedCubeComplement_flag_integralH4Iso hD hne hflag

/-- Every valid marking of a nonempty Boolean downset leaves a bouquet of
four-spheres counted by the ordered replacement layers. -/
theorem scaleThreeCubeMarking_downset_bouquet {n : ℕ} {D : Set (Finset (Fin n))}
    [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty) :
    Nonempty (M.Complement ≃ₕ SphereBouquet 4 (scaleThreeReplacementCount D)) := by
  obtain ⟨e⟩ := scaleThreeCubeMarking_complementEquiv M (scaleThreeOrderCubeMarking hD)
  obtain ⟨f⟩ := scaleThreeOrderMarkedCubeComplement_downset_bouquet hD hne
  exact ⟨e.trans ((scaleThreeOrderCubeMarking_complementHomeomorph hD).symm.toHomotopyEquiv.trans f)⟩

/-- Every valid marked complement of a nonempty downset is simply connected. -/
theorem scaleThreeCubeMarking_complement_simplyConnected {n : ℕ} {D : Set (Finset (Fin n))}
    [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty) : SimplyConnectedSpace M.Complement := by
  obtain ⟨e⟩ := scaleThreeCubeMarking_downset_bouquet M hD hne
  let : SimplyConnectedSpace (SphereBouquet 4 (scaleThreeReplacementCount D)) :=
    sphereBouquet_simplyConnected 4 _ (by decide)
  exact e.simplyConnectedSpace

/-- The marked complement has free integral fourth homology with one
generator per four-sphere in the replacement count. -/
def scaleThreeCubeMarking_complement_integralH4Iso {n : ℕ} {D : Set (Finset (Fin n))}
    [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty) :
    integralSingularHomology 4 M.Complement ≅
      ModuleCat.of ℤ (Fin (scaleThreeReplacementCount D) → ℤ) :=
  integralSingularHomologyIso 4 (scaleThreeCubeMarking_downset_bouquet M hD hne).some ≪≫
    sphereBouquetIntegralHomologyIsoOfSphere 4 4 (by decide)
      fourSphereIntegralHomologyFourIso _

/-- The subcomplex of singular simplices of a marked complement whose
faces of dimension below four are constant is a simplicial retract,
at any chosen basepoint. -/
theorem scaleThreeCubeMarking_complement_reducedSingular_retraction {n : ℕ}
    {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty) (x : M.Complement) :
    let Y := TopCat.toSSet.obj (TopCat.of M.Complement)
    let p : Y _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x
    let R := reducedSimplicialSubcomplex (SSet.Subcomplex.ofSimplex p) 4
    ∃ r : Y ⟶ (R : SSet), R.ι ≫ r = 𝟙 _ := by
  let : SimplyConnectedSpace M.Complement := scaleThreeCubeMarking_complement_simplyConnected M hD hne
  let E := (scaleThreeCubeMarking_downset_bouquet M hD hne).some
  apply reducedSingularSSet_exists_retraction 4 x
  intro d hd hlt
  exact homotopyGroup_subsingleton_of_homotopyEquiv hd E
    (sphereBouquet_subsingleton_homotopyGroup d 4 _ hlt) x

/-- Every fourth integral homology class of a marked complement is
represented by a based four-sphere map, at the basepoint transported from
the explicit bouquet. -/
theorem scaleThreeCubeMarking_complement_hurewicz_surjective {n : ℕ}
    {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty) :
    ∃ x : M.Complement, Function.Surjective (sphericalHurewicz (by decide : 0 < 4) x
      (fourSphereIntegralHomologyFourIso.inv (1 : ℤ))) := by
  let e := (scaleThreeCubeMarking_downset_bouquet M hD hne).some.symm
  exact ⟨e (sphereBouquetBasepoint 4 (scaleThreeReplacementCount D)),
    sphericalHurewicz_surjective_of_bouquet (by decide) fourSphereIntegralHomologyFourIso _ e⟩

/-- In every other positive degree the marked complement has zero integral
homology. -/
theorem scaleThreeCubeMarking_complement_integralHomology_isZero
    {n : ℕ} {D : Set (Finset (Fin n))}
    [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty) (k : ℕ) (hk : k ≠ 0) (hk4 : k ≠ 4) :
    IsZero (integralSingularHomology k M.Complement) :=
  (sphereBouquetIntegralPositiveHomology_isZero 4 (scaleThreeReplacementCount D) k hk hk4).of_iso
    (integralSingularHomologyIso k (scaleThreeCubeMarking_downset_bouquet M hD hne).some)

/-- The basis of fourth homology can be realized by based four-sphere
maps whose wedge induces isomorphisms in every integral homology degree. -/
theorem scaleThreeCubeMarking_complement_homologyEquivalence_of_basis {n : ℕ}
    {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty)
    (B : Module.Basis (Fin (scaleThreeReplacementCount D)) ℤ
      (integralSingularHomology 4 M.Complement)) :
    ∃ F : C(SphereBouquet 4 (scaleThreeReplacementCount D), M.Complement),
      (∀ i, integralSingularHomologyMap 4 (F.comp (sphereBouquetSummand 4 _ i))
        (fourSphereIntegralHomologyFourIso.inv (1 : ℤ)) = B i) ∧
        ∀ k : ℕ, IsIso (integralSingularHomologyMap k F) := by
  obtain ⟨x, hx⟩ := scaleThreeCubeMarking_complement_hurewicz_surjective M hD hne
  obtain ⟨F, _, hF, h₄⟩ :=
    sphereBouquet_exists_map_of_homologyBasis (by decide) fourSphereIntegralHomologyFourIso _ B hx
  refine ⟨F, hF, ?_⟩
  intro k
  rcases eq_or_ne k 4 with rfl | hk₄
  · exact h₄
  rcases eq_or_ne k 0 with rfl | hk₀
  · let : PathConnectedSpace (SphereBouquet 4 (scaleThreeReplacementCount D)) :=
      sphereBouquet_pathConnectedSpace 4 (by decide) _
    let : SimplyConnectedSpace M.Complement := scaleThreeCubeMarking_complement_simplyConnected M hD hne
    exact integralSingularHomologyMap_zero_isIso F
  exact (sphereBouquetIntegralPositiveHomology_isZero 4 _ k hk₀ hk₄).isIso
    (scaleThreeCubeMarking_complement_integralHomology_isZero M hD hne k hk₀ hk₄) _

/-- The basis-map Whitehead inference for a marked complement reduces to
injectivity of the degree-four Hurewicz map on its concrete bouquet model. -/
theorem scaleThreeCubeMarking_complement_homotopyEquiv_of_homologyIso_of_hurewiczInjective
    {n : ℕ} {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty)
    (hinj : Function.Injective (sphericalHurewicz (by decide : 0 < 4)
      (sphereBouquetBasepoint 4 (scaleThreeReplacementCount D))
      (fourSphereIntegralHomologyFourIso.inv (1 : ℤ))))
    (F : C(SphereBouquet 4 (scaleThreeReplacementCount D), M.Complement))
    [IsIso (integralSingularHomologyMap 4 F)] :
    ∃ E : SphereBouquet 4 (scaleThreeReplacementCount D) ≃ₕ M.Complement, E.toFun = F :=
  sphereBouquet_homotopyEquiv_of_homologyIso_of_hurewiczInjective (by decide)
    fourSphereIntegralHomologyFourIso (scaleThreeCubeMarking_downset_bouquet M hD hne).some.symm
    hinj hinj F

/-- The degree-four Hurewicz map is injective at every basepoint of a
marked complement of a nonempty downset. -/
theorem scaleThreeCubeMarking_complement_hurewicz_injective {n : ℕ}
    {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty) (x : M.Complement) :
    Function.Injective (sphericalHurewicz (by decide : 0 < 4) x
      (fourSphereIntegralHomologyFourIso.inv (1 : ℤ))) := by
  let : SimplyConnectedSpace M.Complement := scaleThreeCubeMarking_complement_simplyConnected M hD hne
  let E := (scaleThreeCubeMarking_downset_bouquet M hD hne).some
  apply sphericalHurewicz_injective (x := x) 2 fourSphereIntegralHomologyFourIso.symm
  intro d hd hlt
  exact homotopyGroup_subsingleton_of_homotopyEquiv hd E
    (sphereBouquet_subsingleton_homotopyGroup d 4 _ hlt) x

/-- A map from the four-sphere bouquet to the marked complement that is
an isomorphism on integral fourth homology has a homotopy inverse. -/
theorem scaleThreeCubeMarking_complement_homotopyEquiv_of_homologyIso
    {n : ℕ} {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty)
    (F : C(SphereBouquet 4 (scaleThreeReplacementCount D), M.Complement))
    [IsIso (integralSingularHomologyMap 4 F)] :
    ∃ E : SphereBouquet 4 (scaleThreeReplacementCount D) ≃ₕ M.Complement, E.toFun = F := by
  let : PathConnectedSpace (SphereBouquet 4 (scaleThreeReplacementCount D)) :=
    sphereBouquet_pathConnectedSpace 4 (by decide) _
  apply scaleThreeCubeMarking_complement_homotopyEquiv_of_homologyIso_of_hurewiczInjective M hD hne _ F
  apply sphericalHurewicz_injective
    (x := sphereBouquetBasepoint 4 (scaleThreeReplacementCount D)) 2 fourSphereIntegralHomologyFourIso.symm
  intro d _ hd
  exact sphereBouquet_subsingleton_homotopyGroup d 4 _ hd _

/-- Every basis of integral fourth homology is represented by the sphere
summands of a homotopy equivalence. -/
theorem scaleThreeCubeMarking_complement_homotopyEquiv_of_basis {n : ℕ}
    {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] (M : ScaleThreeCubeMarking D)
    (hD : DownClosed D) (hne : D.Nonempty)
    (B : Module.Basis (Fin (scaleThreeReplacementCount D)) ℤ (integralSingularHomology 4 M.Complement)) :
    ∃ E : SphereBouquet 4 (scaleThreeReplacementCount D) ≃ₕ M.Complement,
      ∀ i, integralSingularHomologyMap 4 (E.toFun.comp (sphereBouquetSummand 4 _ i))
        (fourSphereIntegralHomologyFourIso.inv (1 : ℤ)) = B i := by
  obtain ⟨F, hF, hH⟩ := scaleThreeCubeMarking_complement_homologyEquivalence_of_basis M hD hne B
  let : IsIso (integralSingularHomologyMap 4 F) := hH 4
  obtain ⟨E, hE⟩ := scaleThreeCubeMarking_complement_homotopyEquiv_of_homologyIso M hD hne F
  exact ⟨E, hE ▸ hF⟩

/-- For a nonempty flag downset, every such marking leaves a four-sphere
bouquet with the same count from the vertex filtration. -/
theorem scaleThreeCubeMarking_flag_bouquet {n : ℕ} {D : Set (Finset (Fin n))}
    (M : ScaleThreeCubeMarking D) (hD : DownClosed D)
    (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    Nonempty (M.Complement ≃ₕ SphereBouquet 4 (scaleThreeFlagSphereCount D)) := by
  obtain ⟨e⟩ := scaleThreeCubeMarking_complementEquiv M (scaleThreeOrderCubeMarking hD)
  obtain ⟨f⟩ := scaleThreeOrderMarkedCubeComplement_flag_bouquet hD hne hflag
  exact ⟨e.trans ((scaleThreeOrderCubeMarking_complementHomeomorph hD).symm.toHomotopyEquiv.trans f)⟩

/-- The original parity marking gives the same flag complement bouquet. -/
theorem scaleThreeMarkedCubeComplement_flag_bouquet {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : DownClosed D) (hne : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    Nonempty (scaleThreeMarkedCubeComplement D ≃ₕ SphereBouquet 4 (scaleThreeFlagSphereCount D)) :=
  scaleThreeCubeMarking_flag_bouquet (scaleThreeParityCubeMarking D) hD hne hflag

end MarkingChoice

end
end DaisyRips
