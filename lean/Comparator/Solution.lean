/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import AxiomAudit
import DaisyRips.Topology.CountedFiltration
import DaisyRips.Homology.BouquetHomologyModels
import DaisyRips.Matroid.TutteCounterexample
import DaisyRips.Matroid.ChainTutte
import DaisyRips.Matroid.GroundRipsModels
import DaisyRips.Matroid.RankThreeTutte
import DaisyRips.Matroid.SphereDeletionContraction
import DaisyRips.Combinatorics.InducedCubePolynomial
import DaisyRips.Homology.ScaleThreeCubeRank
import DaisyRips.Homology.HurewiczInjectivity
import DaisyRips.Matroid.ParallelPairCoreTutte

/-! Each solution wrapper takes its type and proof from the library declaration. -/

theorem Comparator.DaisyRips.finiteDownset_scaleTwoRips_hasSphereBouquetModel.{u} :
    type_of% @_root_.DaisyRips.finiteDownset_scaleTwoRips_hasSphereBouquetModel.{u} :=
  @_root_.DaisyRips.finiteDownset_scaleTwoRips_hasSphereBouquetModel.{u}

theorem Comparator.DaisyRips.scaleTwoRips_countedSphereModel.{u} :
    type_of% @_root_.DaisyRips.scaleTwoRips_countedSphereModel.{u} :=
  @_root_.DaisyRips.scaleTwoRips_countedSphereModel.{u}

theorem Comparator.DaisyRips.scaleTwoRipsIntegralH3_finrank :
    type_of% @_root_.DaisyRips.scaleTwoRipsIntegralH3_finrank :=
  @_root_.DaisyRips.scaleTwoRipsIntegralH3_finrank

theorem Comparator.DaisyRips.matroidSphereCountCircuitFormula.{u} :
    type_of% @_root_.DaisyRips.matroidSphereCountCircuitFormula.{u} :=
  @_root_.DaisyRips.matroidSphereCountCircuitFormula.{u}

theorem Comparator.DaisyRips.matroidTuttePolynomial_eval_two_one.{u} :
    type_of% @_root_.DaisyRips.matroidTuttePolynomial_eval_two_one.{u} :=
  @_root_.DaisyRips.matroidTuttePolynomial_eval_two_one.{u}

theorem Comparator.DaisyRips.matroidSphereCount_rank_three_tutte.{u} :
    type_of% @_root_.DaisyRips.matroidSphereCount_rank_three_tutte.{u} :=
  @_root_.DaisyRips.matroidSphereCount_rank_three_tutte.{u}

theorem Comparator.DaisyRips.matroidSphereCount_eq_of_secondChainTutte_eq.{u, v} :
    type_of% @_root_.DaisyRips.matroidSphereCount_eq_of_secondChainTutte_eq.{u, v} :=
  @_root_.DaisyRips.matroidSphereCount_eq_of_secondChainTutte_eq.{u, v}

theorem Comparator.DaisyRips.matroidSphereCount_not_determined_by_tutte :
    type_of% @_root_.DaisyRips.matroidSphereCount_not_determined_by_tutte :=
  @_root_.DaisyRips.matroidSphereCount_not_determined_by_tutte

theorem Comparator.DaisyRips.matroidSphereCount_delete_contraction.{u} :
    type_of% @_root_.DaisyRips.matroidSphereCount_delete_contraction.{u} :=
  @_root_.DaisyRips.matroidSphereCount_delete_contraction.{u}

theorem Comparator.DaisyRips.finiteMatroidSphereCount_fixedGirth_minimum :
    type_of% @_root_.DaisyRips.finiteMatroidSphereCount_fixedGirth_minimum :=
  @_root_.DaisyRips.finiteMatroidSphereCount_fixedGirth_minimum

theorem Comparator.DaisyRips.inducedHypercubes_card_eq_faceEnumerator_comp_coeff.{u} :
    type_of% @_root_.DaisyRips.inducedHypercubes_card_eq_faceEnumerator_comp_coeff.{u} :=
  @_root_.DaisyRips.inducedHypercubes_card_eq_faceEnumerator_comp_coeff.{u}

theorem Comparator.DaisyRips.scaleTwoRipsIntegralH3_finrank_inducedHypercubes :
    type_of% @_root_.DaisyRips.scaleTwoRipsIntegralH3_finrank_inducedHypercubes :=
  @_root_.DaisyRips.scaleTwoRipsIntegralH3_finrank_inducedHypercubes

theorem Comparator.DaisyRips.scaleThreeRips_integralH7_rank_ge_chooseSum :
    type_of% @_root_.DaisyRips.scaleThreeRips_integralH7_rank_ge_chooseSum :=
  @_root_.DaisyRips.scaleThreeRips_integralH7_rank_ge_chooseSum

theorem Comparator.DaisyRips.scaleThreeRips_integralH7_rank_eq_coordinateCubes :
    type_of% @_root_.DaisyRips.scaleThreeRips_integralH7_rank_eq_coordinateCubes :=
  @_root_.DaisyRips.scaleThreeRips_integralH7_rank_eq_coordinateCubes

theorem Comparator.DaisyRips.scaleThreeRips_downset_wedge :
    type_of% @_root_.DaisyRips.scaleThreeRips_downset_wedge :=
  @_root_.DaisyRips.scaleThreeRips_downset_wedge

theorem Comparator.DaisyRips.scaleThreeRips_downset_integralH4_finrank_orderFree :
    type_of% @_root_.DaisyRips.scaleThreeRips_downset_integralH4_finrank_orderFree :=
  @_root_.DaisyRips.scaleThreeRips_downset_integralH4_finrank_orderFree

theorem Comparator.DaisyRips.scaleThreeRips_flag_wedge :
    type_of% @_root_.DaisyRips.scaleThreeRips_flag_wedge :=
  @_root_.DaisyRips.scaleThreeRips_flag_wedge

theorem Comparator.DaisyRips.scaleThreeRips_flag_wedge_faceSizes :
    type_of% @_root_.DaisyRips.scaleThreeRips_flag_wedge_faceSizes :=
  @_root_.DaisyRips.scaleThreeRips_flag_wedge_faceSizes

theorem Comparator.DaisyRips.scaleThreeRips_flag_wedge_finite.{u} :
    type_of% @_root_.DaisyRips.scaleThreeRips_flag_wedge_finite.{u} :=
  @_root_.DaisyRips.scaleThreeRips_flag_wedge_finite.{u}

theorem Comparator.DaisyRips.scaleThreeRips_flag_integralH4_finrank :
    type_of% @_root_.DaisyRips.scaleThreeRips_flag_integralH4_finrank :=
  @_root_.DaisyRips.scaleThreeRips_flag_integralH4_finrank

theorem Comparator.DaisyRips.scaleThreeCubeMarking_sphereSplitting :
    type_of% @_root_.DaisyRips.scaleThreeCubeMarking_sphereSplitting :=
  @_root_.DaisyRips.scaleThreeCubeMarking_sphereSplitting

theorem Comparator.DaisyRips.matroidCyclicFlatAntichain_invariants_eq_of_tutte_eq :
    type_of% @_root_.DaisyRips.matroidCyclicFlatAntichain_invariants_eq_of_tutte_eq :=
  @_root_.DaisyRips.matroidCyclicFlatAntichain_invariants_eq_of_tutte_eq

theorem Comparator.DaisyRips.matroidUniformCore_invariants_eq_of_tutte_eq :
    type_of% @_root_.DaisyRips.matroidUniformCore_invariants_eq_of_tutte_eq :=
  @_root_.DaisyRips.matroidUniformCore_invariants_eq_of_tutte_eq

theorem Comparator.DaisyRips.matroidOneProperCyclicFlatCore_invariants_eq_of_tutte_eq :
    type_of% @_root_.DaisyRips.matroidOneProperCyclicFlatCore_invariants_eq_of_tutte_eq :=
  @_root_.DaisyRips.matroidOneProperCyclicFlatCore_invariants_eq_of_tutte_eq

theorem Comparator.DaisyRips.matroidPavingOrPairCore_invariants_eq_of_tutte_eq :
    type_of% @_root_.DaisyRips.matroidPavingOrPairCore_invariants_eq_of_tutte_eq :=
  @_root_.DaisyRips.matroidPavingOrPairCore_invariants_eq_of_tutte_eq

theorem Comparator.DaisyRips.hammingRipsInclusion_topHomology_split :
    type_of% @_root_.DaisyRips.hammingRipsInclusion_topHomology_split :=
  @_root_.DaisyRips.hammingRipsInclusion_topHomology_split

theorem Comparator.DaisyRips.scaleThreeCubeMarking_downset_bouquet :
    type_of% @_root_.DaisyRips.scaleThreeCubeMarking_downset_bouquet :=
  @_root_.DaisyRips.scaleThreeCubeMarking_downset_bouquet

theorem Comparator.DaisyRips.scaleThreeReplacementCount_eq_eulerCharacteristic :
    type_of% @_root_.DaisyRips.scaleThreeReplacementCount_eq_eulerCharacteristic :=
  @_root_.DaisyRips.scaleThreeReplacementCount_eq_eulerCharacteristic

theorem Comparator.DaisyRips.booleanDownsetGraph_isMedianGraph_iff.{u} :
    type_of% @_root_.DaisyRips.booleanDownsetGraph_isMedianGraph_iff.{u} :=
  @_root_.DaisyRips.booleanDownsetGraph_isMedianGraph_iff.{u}

theorem Comparator.DaisyRips.matroidElementarySplit_invariants_eq_of_tutte_eq :
    type_of% @_root_.DaisyRips.matroidElementarySplit_invariants_eq_of_tutte_eq :=
  @_root_.DaisyRips.matroidElementarySplit_invariants_eq_of_tutte_eq

theorem Comparator.DaisyRips.hasAtMostOneProperCyclicFlat_reducedCore_of_graphic_schubert.{u} :
    type_of% @_root_.DaisyRips.hasAtMostOneProperCyclicFlat_reducedCore_of_graphic_schubert.{u} :=
  @_root_.DaisyRips.hasAtMostOneProperCyclicFlat_reducedCore_of_graphic_schubert.{u}

theorem Comparator.DaisyRips.hasPavingOrPairCore_of_avoidsLoopTriangleAndDual.{u} :
    type_of% @_root_.DaisyRips.hasPavingOrPairCore_of_avoidsLoopTriangleAndDual.{u} :=
  @_root_.DaisyRips.hasPavingOrPairCore_of_avoidsLoopTriangleAndDual.{u}

theorem Comparator.DaisyRips.matroidGraphicSchubert_invariants_eq_of_tutte_eq :
    type_of% @_root_.DaisyRips.matroidGraphicSchubert_invariants_eq_of_tutte_eq :=
  @_root_.DaisyRips.matroidGraphicSchubert_invariants_eq_of_tutte_eq

theorem Comparator.DaisyRips.matroidAvoidsLoopTriangleAndDual_invariants_eq_of_tutte_eq :
    type_of% @_root_.DaisyRips.matroidAvoidsLoopTriangleAndDual_invariants_eq_of_tutte_eq :=
  @_root_.DaisyRips.matroidAvoidsLoopTriangleAndDual_invariants_eq_of_tutte_eq

theorem Comparator.DaisyRips.matroidGraphicSchubert_tutte_universal :
    type_of% @_root_.DaisyRips.matroidGraphicSchubert_tutte_universal :=
  @_root_.DaisyRips.matroidGraphicSchubert_tutte_universal

theorem Comparator.DaisyRips.matroidAvoidsLoopTriangleAndDual_tutte_universal :
    type_of% @_root_.DaisyRips.matroidAvoidsLoopTriangleAndDual_tutte_universal :=
  @_root_.DaisyRips.matroidAvoidsLoopTriangleAndDual_tutte_universal

theorem Comparator.DaisyRips.nonfaceDeletionCorrection_disjointFaceProduct.{u, v} :
    type_of% @_root_.DaisyRips.nonfaceDeletionCorrection_disjointFaceProduct.{u, v} :=
  @_root_.DaisyRips.nonfaceDeletionCorrection_disjointFaceProduct.{u, v}

theorem Comparator.DaisyRips.scaleThreeNonflagFamily_wedge :
    type_of% @_root_.DaisyRips.scaleThreeNonflagFamily_wedge :=
  @_root_.DaisyRips.scaleThreeNonflagFamily_wedge

theorem Comparator.DaisyRips.matroid_invariants_eq_of_rankComponents_tutte_eq :
    type_of% @_root_.DaisyRips.matroid_invariants_eq_of_rankComponents_tutte_eq :=
  @_root_.DaisyRips.matroid_invariants_eq_of_rankComponents_tutte_eq

theorem Comparator.DaisyRips.rankThreeMatroid_realizes_weighted_lines.{u} :
    type_of% @_root_.DaisyRips.rankThreeMatroid_realizes_weighted_lines.{u} :=
  @_root_.DaisyRips.rankThreeMatroid_realizes_weighted_lines.{u}

theorem Comparator.DaisyRips.rankThreeMatroid_realizes_weighted_line_flats.{u} :
    type_of% @_root_.DaisyRips.rankThreeMatroid_realizes_weighted_line_flats.{u} :=
  @_root_.DaisyRips.rankThreeMatroid_realizes_weighted_line_flats.{u}

theorem Comparator.DaisyRips.corankThreeUniform_realPriceAndCubicBounds.{u} :
    type_of% @_root_.DaisyRips.corankThreeUniform_realPriceAndCubicBounds.{u} :=
  @_root_.DaisyRips.corankThreeUniform_realPriceAndCubicBounds.{u}

theorem Comparator.DaisyRips.sphericalHurewicz_injective :
    type_of% @_root_.DaisyRips.sphericalHurewicz_injective :=
  @_root_.DaisyRips.sphericalHurewicz_injective

theorem Comparator.DaisyRips.finiteRealization_contractible_of_acyclic :
    type_of% @_root_.DaisyRips.finiteRealization_contractible_of_acyclic :=
  @_root_.DaisyRips.finiteRealization_contractible_of_acyclic

theorem Comparator.DaisyRips.scaleThreeCubeMarking_complement_homotopyEquiv_of_homologyIso :
    type_of% @_root_.DaisyRips.scaleThreeCubeMarking_complement_homotopyEquiv_of_homologyIso :=
  @_root_.DaisyRips.scaleThreeCubeMarking_complement_homotopyEquiv_of_homologyIso

theorem Comparator.DaisyRips.rootedDistanceCubePolynomial_empty.{u} :
    type_of% @_root_.DaisyRips.rootedDistanceCubePolynomial_empty.{u} :=
  @_root_.DaisyRips.rootedDistanceCubePolynomial_empty.{u}

theorem Comparator.DaisyRips.crossPolytope_withoutFacet_isClosedBall :
    type_of% @_root_.DaisyRips.crossPolytope_withoutFacet_isClosedBall :=
  @_root_.DaisyRips.crossPolytope_withoutFacet_isClosedBall

theorem Comparator.DaisyRips.realizationOnFaces_crossPolytope_withoutFacet_isClosedBall.{u} :
    type_of% @_root_.DaisyRips.realizationOnFaces_crossPolytope_withoutFacet_isClosedBall.{u} :=
  @_root_.DaisyRips.realizationOnFaces_crossPolytope_withoutFacet_isClosedBall.{u}

theorem Comparator.DaisyRips.scaleThreeCubeMarking_cubeComplement_isClosedBall :
    type_of% @_root_.DaisyRips.scaleThreeCubeMarking_cubeComplement_isClosedBall :=
  @_root_.DaisyRips.scaleThreeCubeMarking_cubeComplement_isClosedBall

theorem Comparator.DaisyRips.scaleThreeLinkDeletionShell_trim_reattach.{u} :
    type_of% @_root_.DaisyRips.scaleThreeLinkDeletionShell_trim_reattach.{u} :=
  @_root_.DaisyRips.scaleThreeLinkDeletionShell_trim_reattach.{u}

theorem Comparator.DaisyRips.scaleThreeLinkDeletionShell_trim_simplyConnected :
    type_of% @_root_.DaisyRips.scaleThreeLinkDeletionShell_trim_simplyConnected :=
  @_root_.DaisyRips.scaleThreeLinkDeletionShell_trim_simplyConnected

theorem Comparator.DaisyRips.scaleThreeLinkDeletionShell_trim_integralHomology_isZero :
    type_of% @_root_.DaisyRips.scaleThreeLinkDeletionShell_trim_integralHomology_isZero :=
  @_root_.DaisyRips.scaleThreeLinkDeletionShell_trim_integralHomology_isZero

theorem Comparator.DaisyRips.scaleThreeLinkDeletionShell_trim_contractible_of_whitehead :
    type_of% @_root_.DaisyRips.scaleThreeLinkDeletionShell_trim_contractible_of_whitehead :=
  @_root_.DaisyRips.scaleThreeLinkDeletionShell_trim_contractible_of_whitehead
