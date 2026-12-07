/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import DaisyRips
import DaisyRips.Matroid.CorankTwo.PartitionEnumeration
import DaisyRips.Matroid.CorankTwo.OneParameterReduction
import DaisyRips.Matroid.CorankThree.GeometricExamples
import DaisyRips.Matroid.CorankThree.ReplacementFormula
import DaisyRips.Matroid.CorankThree.UniformProperFeasibility
import DaisyRips.Matroid.CorankThree.UniformOddCap
import DaisyRips.Matroid.GInvariantFlatCounts
import DaisyRips.Matroid.FixedGirthEquality
import DaisyRips.Matroid.GroundValuations
import DaisyRips.Topology.WordCubeRipsModels
import DaisyRips.Homology.RipsHomologyVanishing
import DaisyRips.Topology.SphereBouquetConnectivity
import DaisyRips.Homology.FiniteRealizationComparison
import DaisyRips.Matroid.UniformSphereCounts
import DaisyRips.Matroid.GInvariantUniversality
import DaisyRips.Matroid.NullityOneEuler
import DaisyRips.Matroid.NullityOneLaurent
import DaisyRips.Topology.ZeckendorfSphereModel
import DaisyRips.Combinatorics.RegularDownsetSphereCounts
import DaisyRips.Combinatorics.GraphIndependenceConsequences
import DaisyRips.Matroid.TutteCircuitSpecializations
import DaisyRips.Matroid.ChainTutteDeletionContraction
import DaisyRips.Matroid.ChainTutteHierarchy
import DaisyRips.Certificates.CorankThree.WeightedProfileNodup
import DaisyRips.Matroid.CorankThree.WeightedCertificate
import DaisyRips.Matroid.CorankThree.QuantitativeGap
import DaisyRips.Matroid.CorankThree.AnchoredCertificate
import DaisyRips.Matroid.CorankThirteen.Minimum
import DaisyRips.Matroid.RankClassCharge
import DaisyRips.Matroid.RankIncidenceChord
import DaisyRips.Matroid.CorankTwelve.Minimum
import DaisyRips.Matroid.CorankEleven.Minimum
import DaisyRips.Matroid.CorankTen.Minimum
import DaisyRips.Matroid.CorankNine.Minimum
import DaisyRips.Matroid.CorankNine.SmallGeometry
import DaisyRips.Matroid.CorankEight.Minimum
import DaisyRips.Matroid.CorankEight.SmallGeometry
import DaisyRips.Matroid.IndependentLayerBounds
import DaisyRips.Matroid.CorankSeven.Minimum
import DaisyRips.Matroid.CorankSeven.SmallGeometry
import DaisyRips.Matroid.CorankSix.Minimum
import DaisyRips.Matroid.RealRankRemainder
import DaisyRips.Matroid.CorankFive.Minimum
import DaisyRips.Matroid.CorankFour.Minimum
import DaisyRips.Matroid.CorankFour.Remainder
import DaisyRips.Matroid.UniformFreeClassification
import DaisyRips.Homology.IntegralMayerVietorisNaturality
import DaisyRips.Topology.StarConeSmall
import DaisyRips.Combinatorics.InducedCubePolynomial
import DaisyRips.Matroid.ParallelPairCoreTutte
import DaisyRips.Matroid.GraphicSchubertTutte
import DaisyRips.Matroid.ExcludedMinorTutte
import DaisyRips.Homology.ScaleThreeCubeRank
import DaisyRips.Homology.DeletionShellWhitehead
import DaisyRips.Homology.ScaleThreeEulerCharacteristic
import DaisyRips.Combinatorics.MedianDaisyCube

-- Check the production modules themselves, including declarations outside the list below.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (decl, _) in env.constants do
    if let some idx := env.getModuleIdxFor? decl then
      if (`DaisyRips).isPrefixOf modules[idx.toNat]! then
        checked := checked + 1
        let unexpected := (← collectAxioms decl).filter (fun axiomName => !permitted.contains axiomName)
        unless unexpected.isEmpty do
          logError m!"'{decl}' uses unapproved axioms: {unexpected.toList}"
  logInfo m!"Checked axioms for {checked} DaisyRips declarations"

-- Every public declaration, named instance and source constructor in the preserved 83 modules.
#print axioms DaisyRips.supportGraph
#print axioms DaisyRips.activeAuxGraph
#print axioms DaisyRips.support_nonempty_of_edgeSet_nonempty
#print axioms DaisyRips.none_mem_auxSupport_of_nonempty
#print axioms DaisyRips.activeAuxGraph_reachable_none
#print axioms DaisyRips.activeAuxGraph_connected_of_support_nonempty
#print axioms DaisyRips.activeAuxGraph_connected_of_edgeSet_nonempty
#print axioms DaisyRips.IsSplit.induce
#print axioms DaisyRips.activeAuxGraph_isSplit
#print axioms DaisyRips.activeAuxGraph_hasPerfectEliminationRank
#print axioms DaisyRips.attachVertexGraph
#print axioms DaisyRips.attachVertexGraph_adj_some_some
#print axioms DaisyRips.attachVertexGraph_adj_none_some
#print axioms DaisyRips.attachVertexGraph_adj_some_none
#print axioms DaisyRips.attachVertexGraph_neighborSet
#print axioms DaisyRips.attachNeighborEquiv
#print axioms DaisyRips.attachNeighborGraphIso
#print axioms DaisyRips.attachNeighborCliqueComplexIso
#print axioms DaisyRips.attachNeighborRealizationHomeomorph
#print axioms DaisyRips.attachVertexGraph_isClique_image
#print axioms DaisyRips.attachVertexGraph_face_iff
#print axioms DaisyRips.attachVertexGraph_old_face_iff
#print axioms DaisyRips.attachVertexGraph_cone_face
#print axioms DaisyRips.attachOldRealizationInclusion
#print axioms DaisyRips.attachNeighborRealizationInclusion
#print axioms DaisyRips.attachRealization_square_commutes
#print axioms DaisyRips.attachEmptyNeighborhood_isEmpty
#print axioms DaisyRips.attachNeighborRealizationInclusion_val
#print axioms DaisyRips.nullhomotopyToPoint
#print axioms DaisyRips.mappingConeTargetNullHomotopyEquiv
#print axioms DaisyRips.mappingConeTargetNullHomotopyEquiv_old
#print axioms DaisyRips.pointedWedgeSuspensionOldTargetEquiv
#print axioms DaisyRips.pointedWedgeSuspensionOldTargetEquiv_old
#print axioms DaisyRips.bouquetTargetNullhomotopy
#print axioms DaisyRips.mappingConeBouquetModelEquiv
#print axioms DaisyRips.mappingConeBouquetModelEquiv_old
#print axioms DaisyRips.graphAttachmentBouquetModelEquiv
#print axioms DaisyRips.graphAttachmentBouquetModelEquiv_old
#print axioms DaisyRips.graphAttachment_hasSphereBouquetModel
#print axioms DaisyRips.simplexMap_exists_of_support_subset_range
#print axioms DaisyRips.realizationMap_range_iff
#print axioms DaisyRips.cliqueRealization_membership_iff
#print axioms DaisyRips.isClosed_cliqueRealization
#print axioms DaisyRips.cliqueRealization_compactSpace
#print axioms DaisyRips.finiteSimplex_t2Space
#print axioms DaisyRips.cliqueComplex_image_face_iff
#print axioms DaisyRips.attachmentCone
#print axioms DaisyRips.attachmentConeVertexMap
#print axioms DaisyRips.attachmentConeVertexMap_injective
#print axioms DaisyRips.attachmentConeVertexMap_adj_iff
#print axioms DaisyRips.attachmentCone_image_face_iff
#print axioms DaisyRips.attachmentConeInclusion
#print axioms DaisyRips.isEmbedding_attachmentConeInclusion
#print axioms DaisyRips.attachOldRealizationInclusion_range
#print axioms DaisyRips.attachmentConeInclusion_range
#print axioms DaisyRips.attachment_realization_cover
#print axioms DaisyRips.attachmentCone_square
#print axioms DaisyRips.attachment_realization_overlap
#print axioms DaisyRips.AttachmentGlue
#print axioms DaisyRips.AttachmentPushout
#print axioms DaisyRips.attachmentPushoutInl
#print axioms DaisyRips.attachmentPushoutInr
#print axioms DaisyRips.attachmentPushout_boundary_commutes
#print axioms DaisyRips.attachmentPushout_hom_ext
#print axioms DaisyRips.attachmentPushoutEmptyBoundaryHomeomorph
#print axioms DaisyRips.attachmentPushoutMap
#print axioms DaisyRips.attachmentPushout_existsUnique
#print axioms DaisyRips.attachmentPushoutMap_bijective
#print axioms DaisyRips.attachmentPushoutHomeomorph
#print axioms DaisyRips.graphAttachmentPushout
#print axioms DaisyRips.graphAttachmentPushoutHomeomorph
#print axioms DaisyRips.graphAttachmentPushoutHomeomorph_inl
#print axioms DaisyRips.graphAttachmentPushoutHomeomorph_inr
#print axioms DaisyRips.graphAttachmentEmptyNeighborhoodHomeomorph
#print axioms DaisyRips.simplexCone
#print axioms DaisyRips.simplexCone_zero
#print axioms DaisyRips.simplexCone_one
#print axioms DaisyRips.simplexCone_support_subset
#print axioms DaisyRips.continuous_simplexCone
#print axioms DaisyRips.realizationVertex
#print axioms DaisyRips.isEmbedding_realizationMap
#print axioms DaisyRips.isEmbedding_attachOldRealizationInclusion
#print axioms DaisyRips.isEmbedding_inducedCliqueRealizationInclusion
#print axioms DaisyRips.isEmbedding_attachNeighborRealizationInclusion
#print axioms DaisyRips.realizationConeHomotopy
#print axioms DaisyRips.attachNeighborConeHomotopy
#print axioms DaisyRips.attachNeighborRealizationInclusion_nullhomotopic
#print axioms DaisyRips.attachVertexGraph_univ_cone_face
#print axioms DaisyRips.attachUniversalConeHomotopy
#print axioms DaisyRips.attachUniversalCone_contractible
#print axioms DaisyRips.simplexBarycentricMap
#print axioms DaisyRips.simplexBarycentricMap_weights
#print axioms DaisyRips.continuous_simplexBarycentricMap
#print axioms DaisyRips.simplexBarycentricContinuousMap
#print axioms DaisyRips.simplexBarycentricMap_single
#print axioms DaisyRips.simplexBarycentricMap_support
#print axioms DaisyRips.realizationBarycentricMap
#print axioms DaisyRips.simplexBarycentricMap_map
#print axioms DaisyRips.simplexBarycentricMap_comp
#print axioms DaisyRips.simplexBarycentricMap_segment
#print axioms DaisyRips.BasedHomotopyEquiv
#print axioms DaisyRips.BasedHomotopyEquiv.mk
#print axioms DaisyRips.BasedHomotopyEquiv.toHomotopyEquiv
#print axioms DaisyRips.BasedHomotopyEquiv.symm
#print axioms DaisyRips.BasedHomotopyEquiv.ofHomeomorph
#print axioms DaisyRips.homotopy_trans_fixed
#print axioms DaisyRips.BasedHomotopyEquiv.trans
#print axioms DaisyRips.pointedWedgeHomotopy
#print axioms DaisyRips.pointedWedgeHomotopy_point
#print axioms DaisyRips.basedWedgeHomotopyEquiv
#print axioms DaisyRips.pointedWedgeLeft
#print axioms DaisyRips.pointedWedgeRight
#print axioms DaisyRips.pointedWedgePoint
#print axioms DaisyRips.pointedWedge_glue
#print axioms DaisyRips.pointedWedgeDesc
#print axioms DaisyRips.pointedWedgeMap
#print axioms DaisyRips.pointedWedgeHomeomorphCongr
#print axioms DaisyRips.pointedWedgeHomeomorphCongr_point
#print axioms DaisyRips.pointedWedgeRightUnitHomeomorph
#print axioms DaisyRips.pointedWedgeAssocForward
#print axioms DaisyRips.pointedWedgeAssocBackward
#print axioms DaisyRips.pointedWedgeAssocHomeomorph
#print axioms DaisyRips.pointedWedgeAssocHomeomorph_point
#print axioms DaisyRips.pointedWedgeAssocHomeomorph_symm_point
#print axioms DaisyRips.BasedHomeomorph
#print axioms DaisyRips.BasedHomeomorph.mk
#print axioms DaisyRips.BasedHomeomorph.refl
#print axioms DaisyRips.BasedHomeomorph.symm
#print axioms DaisyRips.BasedHomeomorph.trans
#print axioms DaisyRips.basedWedgeCongr
#print axioms DaisyRips.sphereBouquetAddBasedHomeomorph
#print axioms DaisyRips.sphereBouquetAddHomeomorph
#print axioms DaisyRips.sphereBouquetAddHomeomorph_basepoint
#print axioms DaisyRips.MeridianHomotopyData
#print axioms DaisyRips.MeridianHomotopyData.mk
#print axioms DaisyRips.MeridianHomotopyData.south
#print axioms DaisyRips.MeridianHomotopyData.north
#print axioms DaisyRips.suspensionMeridianFamilyDesc
#print axioms DaisyRips.suspensionMeridianFamilyDesc_cylinder
#print axioms DaisyRips.meridianHomotopyDataOfCylinder
#print axioms DaisyRips.unitMeridianHomotopyData
#print axioms DaisyRips.twoSphereMeridianHomotopyData
#print axioms DaisyRips.wedgeMeridianHomotopyCylinder
#print axioms DaisyRips.wedgeMeridianHomotopyCylinder_left
#print axioms DaisyRips.wedgeMeridianHomotopyCylinder_right
#print axioms DaisyRips.wedgeMeridianHomotopyData
#print axioms DaisyRips.twoBouquetMeridianHomotopyData
#print axioms DaisyRips.MeridianHomotopyData.fold
#print axioms DaisyRips.MeridianHomotopyData.toHomotopy
#print axioms DaisyRips.twoBouquetMeridianCollapseBasedHomotopyEquiv
#print axioms DaisyRips.reducedTwoBouquetToThreeBouquetBasedHomotopyEquiv
#print axioms DaisyRips.twoBouquetSuspensionBasedHomotopyEquiv
#print axioms DaisyRips.sphereBouquetTwoSuspensionToThree
#print axioms DaisyRips.sphereBouquetTwoSuspensionToThree_south
#print axioms DaisyRips.sphereBouquetTwoSuspensionToThree_inv_point
#print axioms DaisyRips.twoBouquetSuspension_leftHomotopy_south
#print axioms DaisyRips.twoBouquetSuspension_rightHomotopy_point
#print axioms DaisyRips.basedConeSuspensionHomotopyEquiv
#print axioms DaisyRips.twoBouquetSuspensionModelBasedHomotopyEquiv
#print axioms DaisyRips.twoBouquetSuspensionModelHomotopyEquiv
#print axioms DaisyRips.twoBouquetSuspensionModelHomotopyEquiv_south
#print axioms DaisyRips.IsChordal
#print axioms DaisyRips.cycleGraph_sub_one_ne_add_one
#print axioms DaisyRips.cycleGraph_sub_one_not_adj_add_one
#print axioms DaisyRips.cycleGraph_adj_sub_one_and_add_one
#print axioms DaisyRips.HasPerfectEliminationRank.isChordal
#print axioms DaisyRips.IsSplit.isChordal
#print axioms DaisyRips.auxGraph_isChordal
#print axioms DaisyRips.activeAuxGraph_connected_and_chordal
#print axioms DaisyRips.ChordalEarlierLinkCertificate
#print axioms DaisyRips.ChordalEarlierLinkCertificate.mk
#print axioms DaisyRips.chordalEarlierLinkCertificate
#print axioms DaisyRips.chordlessCycleEmbedding
#print axioms DaisyRips.chordlessCycle_isIndContained
#print axioms DaisyRips.IsChordal.of_embedding
#print axioms DaisyRips.IsChordal.induce
#print axioms DaisyRips.IsSimplicialVertex
#print axioms DaisyRips.isSimplicialVertex_of_complete
#print axioms DaisyRips.exists_nonadjacent_of_ne_complete
#print axioms DaisyRips.exists_vertexSeparator
#print axioms DaisyRips.exists_minimalVertexSeparator
#print axioms DaisyRips.isSimplicialVertex_of_neighbor_subset
#print axioms DaisyRips.IsChordal.complete_or_two_nonadjacent_simplicial
#print axioms DaisyRips.IsChordal.exists_simplicialVertex
#print axioms DaisyRips.hasPerfectEliminationRank_of_simplicial_delete
#print axioms DaisyRips.IsChordal.hasPerfectEliminationRank
#print axioms DaisyRips.isChordal_iff_hasPerfectEliminationRank
#print axioms DaisyRips.shortestWalk_isChordless
#print axioms DaisyRips.exists_chordlessPath_of_reachable
#print axioms DaisyRips.chordlessWalk_map_embedding
#print axioms DaisyRips.chordlessWalk_induce_to_ambient
#print axioms DaisyRips.ReachableAvoiding
#print axioms DaisyRips.IsVertexSeparator
#print axioms DaisyRips.ReachableAvoiding.source_notMem
#print axioms DaisyRips.ReachableAvoiding.target_notMem
#print axioms DaisyRips.ReachableAvoiding.refl
#print axioms DaisyRips.ReachableAvoiding.symm
#print axioms DaisyRips.ReachableAvoiding.trans
#print axioms DaisyRips.ReachableAvoiding.mono
#print axioms DaisyRips.ReachableAvoiding.extend
#print axioms DaisyRips.walk_end_mem_of_adj_closed_on
#print axioms DaisyRips.reachable_mem_of_adj_closed
#print axioms DaisyRips.avoidingRegions_disjoint
#print axioms DaisyRips.avoidingRegions_not_adj
#print axioms DaisyRips.restoredVertex_has_region_neighbor
#print axioms DaisyRips.minimalSeparator_restores_vertex
#print axioms DaisyRips.minimalSeparator_endpoint_neighbors
#print axioms DaisyRips.walk_support_mem_of_adj_closed_on
#print axioms DaisyRips.exists_chordlessPath_in_avoidingRegion
#print axioms DaisyRips.IsChordal.minimalSeparator_isClique
#print axioms DaisyRips.cliqueTwoSkeleton_contractible_of_subsingleton
#print axioms DaisyRips.cliqueTwoSkeleton_hasModel_of_subsingleton
#print axioms DaisyRips.connectedChordalTwoSkeleton_hasSphereBouquetModel
#print axioms DaisyRips.chordalLineGraphSphereBouquetTwo
#print axioms DaisyRips.earlierLink_hasSphereBouquetTwo
#print axioms DaisyRips.cliqueComplex
#print axioms DaisyRips.mem_cliqueComplex_iff
#print axioms DaisyRips.AbstractComplexIso
#print axioms DaisyRips.AbstractComplexIso.mk
#print axioms DaisyRips.graphIso_isClique_map_iff
#print axioms DaisyRips.cliqueComplexIsoOfGraphIso
#print axioms DaisyRips.earlierLinkComplex
#print axioms DaisyRips.auxLineCliqueComplex
#print axioms DaisyRips.lineGraphCliqueComplexIsoEarlierLink
#print axioms DaisyRips.earlierLink_face_iff_lineGraph_face
#print axioms DaisyRips.cliqueRealizationSimplexHomeomorph
#print axioms DaisyRips.cliqueRealizationContraction
#print axioms DaisyRips.cliqueRealization_contractible
#print axioms DaisyRips.induce_clique_univ
#print axioms DaisyRips.inducedCliqueRealizationInclusion_range_iff
#print axioms DaisyRips.inducedCliqueRealizationRangeHomeomorph
#print axioms DaisyRips.inducedCliqueRealization_contractible
#print axioms DaisyRips.cliqueCoverIntersectionHomeomorph
#print axioms DaisyRips.cliqueCoverIntersection_contractible
#print axioms DaisyRips.lineClique_realization_star_or_triangle
#print axioms DaisyRips.lineClique_has_zero_model_of_common_vertex
#print axioms DaisyRips.graphCliqueSimplexMap
#print axioms DaisyRips.graphCliqueSimplexMap_injective
#print axioms DaisyRips.graphCliqueSimplexMap_range
#print axioms DaisyRips.graphCliqueSimplexHomeomorph
#print axioms DaisyRips.finiteClosedCoverMap
#print axioms DaisyRips.finiteClosedCoverMap_coe
#print axioms DaisyRips.finiteClosedCover_hom_ext
#print axioms DaisyRips.realization_membership_iff_nonfaces
#print axioms DaisyRips.isClosed_complexRealization
#print axioms DaisyRips.finiteComplexRealization_compactSpace
#print axioms DaisyRips.complexConeBaseInclusion
#print axioms DaisyRips.complexConeBaseHomotopy
#print axioms DaisyRips.complexIntervalConeComparison
#print axioms DaisyRips.complexIntervalConeComparison_cylinder_val
#print axioms DaisyRips.complexConeNormalize
#print axioms DaisyRips.complexIntervalConeComparison_bijective
#print axioms DaisyRips.complexIntervalConeHomeomorph
#print axioms DaisyRips.complexIntervalConeHomeomorph_base
#print axioms DaisyRips.complexIntervalConeHomeomorph_apex
#print axioms DaisyRips.complexConeBaseInclusion_range
#print axioms DaisyRips.contractConeHeight
#print axioms DaisyRips.contractConeHeight_zero
#print axioms DaisyRips.contractConeHeight_one
#print axioms DaisyRips.contractConeHeight_tip
#print axioms DaisyRips.continuous_contractConeHeight
#print axioms DaisyRips.intervalConeContraction
#print axioms DaisyRips.intervalConeContraction_apex
#print axioms DaisyRips.intervalCone_contractible
#print axioms DaisyRips.mappingConeIdentityHomeomorph
#print axioms DaisyRips.coneSuspensionUnitHomeomorph
#print axioms DaisyRips.coneSuspensionUnit_contractible
#print axioms DaisyRips.sphereBouquetZeroSuspensionHomotopyEquiv
#print axioms DaisyRips.sphereBouquetZeroSuspensionHomotopyEquiv_south
#print axioms DaisyRips.sphereBouquetTwoZeroSuspensionToThreeZero
#print axioms DaisyRips.EuclideanUnitDisk
#print axioms DaisyRips.diskOrigin
#print axioms DaisyRips.sphereDiskBase
#print axioms DaisyRips.sphereDiskConeHomotopy
#print axioms DaisyRips.coneDiskComparison
#print axioms DaisyRips.coneDiskComparison_cylinder
#print axioms DaisyRips.coneDiskComparison_apex
#print axioms DaisyRips.coneDiskComparison_cylinder_norm
#print axioms DaisyRips.coneDiskComparison_bijective
#print axioms DaisyRips.sphereConeDiskHomeomorph
#print axioms DaisyRips.sphereConeDiskHomeomorph_apex
#print axioms DaisyRips.intervalConeMapHomotopy
#print axioms DaisyRips.intervalConeMapHomotopy_apex
#print axioms DaisyRips.sphereConeDiskHomeomorph_base
#print axioms DaisyRips.intervalConeMap_id
#print axioms DaisyRips.coneDiskComparison_homotopy_norm
#print axioms DaisyRips.circleDiskFold
#print axioms DaisyRips.circleDiskHomotopy
#print axioms DaisyRips.circleDiskHomotopy_norm
#print axioms DaisyRips.circleDiskHomotopy_sphere
#print axioms DaisyRips.circleDiskHomotopy_origin
#print axioms DaisyRips.circleDiskHomotopy_point
#print axioms DaisyRips.DownClosed
#print axioms DaisyRips.auxAdj
#print axioms DaisyRips.auxGraph
#print axioms DaisyRips.coreSet
#print axioms DaisyRips.IsSplit
#print axioms DaisyRips.auxGraph_isSplit
#print axioms DaisyRips.crossPolytopeGraph
#print axioms DaisyRips.CrossPolytopeRealization
#print axioms DaisyRips.crossPolytope_face_iff
#print axioms DaisyRips.crossPolytope_opposite_weights
#print axioms DaisyRips.crossPolytopeSigned
#print axioms DaisyRips.crossPolytopeSigned_apply
#print axioms DaisyRips.crossPolytopeSigned_pos
#print axioms DaisyRips.crossPolytopeSigned_neg
#print axioms DaisyRips.crossPolytopeSigned_abs
#print axioms DaisyRips.crossPolytopeSigned_l1
#print axioms DaisyRips.crossPolytopeSigned_ne_zero
#print axioms DaisyRips.continuous_crossPolytopeSigned
#print axioms DaisyRips.crossPolytopeSphereMap
#print axioms DaisyRips.crossPolytopeSphereMap_l1
#print axioms DaisyRips.crossPolytopeSphereMap_injective
#print axioms DaisyRips.positiveParts_add_abs
#print axioms DaisyRips.positiveParts_sub_self
#print axioms DaisyRips.sphereL1
#print axioms DaisyRips.sphereL1_pos
#print axioms DaisyRips.sphereCrossSimplex
#print axioms DaisyRips.sphereCrossSimplex_weights
#print axioms DaisyRips.crossPolytopeSourceOfSphere
#print axioms DaisyRips.crossPolytopeSigned_sourceOfSphere
#print axioms DaisyRips.crossPolytopeSphereMap_surjective
#print axioms DaisyRips.crossPolytopeSphereHomeomorph
#print axioms DaisyRips.edgelessClique_support_card_one
#print axioms DaisyRips.edgelessClique_eq_vertex
#print axioms DaisyRips.edgelessCliqueVertex_bijective
#print axioms DaisyRips.edgelessCliqueHomeomorph
#print axioms DaisyRips.edgelessCliqueHomeomorph_symm_apply
#print axioms DaisyRips.edgelessCliqueHomeomorph_vertex
#print axioms DaisyRips.discreteCliqueHomeomorph
#print axioms DaisyRips.boolZeroSphere
#print axioms DaisyRips.boolZeroSphere_bijective
#print axioms DaisyRips.boolZeroSphereHomeomorph
#print axioms DaisyRips.boolZeroSphereHomeomorph_false
#print axioms DaisyRips.boolZeroSphereHomeomorph_true
#print axioms DaisyRips.edgelessBoolCliqueSphereHomeomorph
#print axioms DaisyRips.edgelessBoolCliqueSphereHomeomorph_false
#print axioms DaisyRips.edgelessBoolCliqueSuspensionHomeomorph
#print axioms DaisyRips.edgelessBoolCliqueSuspensionHomeomorph_south
#print axioms DaisyRips.edgeMidpoint
#print axioms DaisyRips.edgeMidpoint_mk
#print axioms DaisyRips.lineEdgeMidpointMap
#print axioms DaisyRips.rootStarConeMap_base_midpoint
#print axioms DaisyRips.lineStarReplacement_simplex
#print axioms DaisyRips.lineStarReplacement_base_midpoint
#print axioms DaisyRips.IsPerfectEliminationRank
#print axioms DaisyRips.HasPerfectEliminationRank
#print axioms DaisyRips.splitRank
#print axioms DaisyRips.splitRank_lt_cut
#print axioms DaisyRips.cut_le_splitRank
#print axioms DaisyRips.splitRank_injective
#print axioms DaisyRips.later_neighbor_mem_split_clique
#print axioms DaisyRips.IsSplit.hasPerfectEliminationRank
#print axioms DaisyRips.auxGraph_hasPerfectEliminationRank
#print axioms DaisyRips.attachVertexGraphDeletionIso
#print axioms DaisyRips.attachVertexGraphDeletionIso_none
#print axioms DaisyRips.attachVertexGraphDeletionIso_some
#print axioms DaisyRips.cliqueSkeletonIsoOfGraphIso
#print axioms DaisyRips.cliqueSkeletonRealizationHomeomorphOfGraphIso
#print axioms DaisyRips.attachVertexDeletionSkeletonHomeomorph
#print axioms DaisyRips.connected_exists_neighbor_of_other
#print axioms DaisyRips.IsSimplicialVertex.preconnected_delete
#print axioms DaisyRips.IsSimplicialVertex.connected_delete
#print axioms DaisyRips.edgeSubdivisionGraph
#print axioms DaisyRips.edgeSubdivisionGraph_adj_left_right
#print axioms DaisyRips.edgeSubdivisionGraph_not_adj_left
#print axioms DaisyRips.edgeSubdivisionGraph_not_adj_right
#print axioms DaisyRips.edgeSubdivision_face_cases
#print axioms DaisyRips.edgeSubdivisionMatrix
#print axioms DaisyRips.edgeMidpoint_support
#print axioms DaisyRips.edgeSubdivisionRealizationMap
#print axioms DaisyRips.simplex_pair_coordinates
#print axioms DaisyRips.simplex_pair_total
#print axioms DaisyRips.simplexBarycentricMap_pair_weights
#print axioms DaisyRips.subdivisionEdgeCoordinate
#print axioms DaisyRips.subdivisionEdgeCoordinate_mk
#print axioms DaisyRips.edgeSubdivision_pair_image
#print axioms DaisyRips.edgeSubdivision_pair_recovery
#print axioms DaisyRips.simplex_eq_single_of_support_eq_singleton
#print axioms DaisyRips.edgeSubdivision_recovery
#print axioms DaisyRips.edgeSubdivisionRealizationMap_injective
#print axioms DaisyRips.edgeSubdivision_half_edge_preimage
#print axioms DaisyRips.edgeSubdivisionRealizationMap_surjective
#print axioms DaisyRips.edgeSubdivisionHomeomorph
#print axioms DaisyRips.homotopyEquivChangeForward
#print axioms DaisyRips.homotopyEquivOfAdjacentComposites
#print axioms DaisyRips.IntervalConeRel
#print axioms DaisyRips.IntervalCone
#print axioms DaisyRips.intervalConeApex
#print axioms DaisyRips.intervalConeCylinder
#print axioms DaisyRips.intervalConeBase
#print axioms DaisyRips.intervalConeDesc
#print axioms DaisyRips.graphConeBaseHomotopy
#print axioms DaisyRips.graphIntervalConeComparison
#print axioms DaisyRips.simplexCone_map_some_none
#print axioms DaisyRips.simplexCone_map_some_some
#print axioms DaisyRips.graphIntervalConeComparison_cylinder_val
#print axioms DaisyRips.graphIntervalConeComparison_apex
#print axioms DaisyRips.simplexOption_sum_some
#print axioms DaisyRips.simplexOptionNormalize
#print axioms DaisyRips.simplexOptionNormalize_weights
#print axioms DaisyRips.graphConeNormalize
#print axioms DaisyRips.simplexOption_eq_apex_of_weight_one
#print axioms DaisyRips.simplexOption_reconstruct
#print axioms DaisyRips.graphIntervalConeComparison_bijective
#print axioms DaisyRips.graphIntervalConeHomeomorph
#print axioms DaisyRips.graphIntervalConeHomeomorph_base
#print axioms DaisyRips.graphIntervalConeHomeomorph_apex
#print axioms DaisyRips.attachmentIntervalConeHomeomorph
#print axioms DaisyRips.attachmentIntervalConeHomeomorph_base
#print axioms DaisyRips.StandardMappingCone
#print axioms DaisyRips.graphStandardConeInclusion
#print axioms DaisyRips.graphStandardCone_square
#print axioms DaisyRips.graphStandardMappingConeHomeomorph
#print axioms DaisyRips.graphStandardMappingConeHomeomorph_old
#print axioms DaisyRips.graphStandardMappingConeHomeomorph_cone
#print axioms DaisyRips.intervalConeEmptyHomeomorph
#print axioms DaisyRips.intervalConeBaseHomotopy
#print axioms DaisyRips.k4EdgeFromAxis
#print axioms DaisyRips.k4EdgeFromAxis_bijective
#print axioms DaisyRips.k4EdgeFromAxis_adj
#print axioms DaisyRips.crossPolytopeTwoIsoK4LineGraph
#print axioms DaisyRips.k4LineCliqueSphereHomeomorph
#print axioms DaisyRips.k4LineCliqueOneBouquetHomeomorph
#print axioms DaisyRips.k4LineClique_hasSphereBouquetModel
#print axioms DaisyRips.lineClique_pair_intersects
#print axioms DaisyRips.sym2_meets_triangle_edges
#print axioms DaisyRips.lineClique_star_or_triangle
#print axioms DaisyRips.lineGraphStar
#print axioms DaisyRips.lineGraphStar_isClique
#print axioms DaisyRips.lineGraphTriangle
#print axioms DaisyRips.lineGraphTriangle_isClique
#print axioms DaisyRips.lineClique_face_star_or_triangle
#print axioms DaisyRips.isClosed_realizedSupportSubset
#print axioms DaisyRips.RootTriangleIndex
#print axioms DaisyRips.LineClosedCoverIndex
#print axioms DaisyRips.lineClosedCoverSet
#print axioms DaisyRips.lineClosedCoverSet_closed
#print axioms DaisyRips.lineClosedCoverSet_cover
#print axioms DaisyRips.lineStar_intersection_card_le_one
#print axioms DaisyRips.rootStarNeighbors_triangle_at_root
#print axioms DaisyRips.rootStarNeighbors_of_triangle
#print axioms DaisyRips.skeletonToLinePiece
#print axioms DaisyRips.skeletonToLinePiece_coordinate
#print axioms DaisyRips.skeletonToLinePiece_agree
#print axioms DaisyRips.twoSkeletonToLineMap
#print axioms DaisyRips.lineToTwoSkeletonMap_star
#print axioms DaisyRips.lineToTwoSkeletonMap_triangle
#print axioms DaisyRips.twoSkeletonToLineMap_corner
#print axioms DaisyRips.twoSkeletonToLineMap_triangle
#print axioms DaisyRips.lineToTwoSkeletonMap_star_simplex
#print axioms DaisyRips.lineToTwoSkeletonMap_triangle_simplex
#print axioms DaisyRips.twoSkeletonToLineMap_cone
#print axioms DaisyRips.twoSkeletonToLineMap_triangle_simplex
#print axioms DaisyRips.cliqueRealization_segment_face
#print axioms DaisyRips.lineSkeletonSource_segment_face
#print axioms DaisyRips.lineSkeletonTarget_segment_face
#print axioms DaisyRips.lineSkeletonSourceHomotopy
#print axioms DaisyRips.lineSkeletonTargetHomotopy
#print axioms DaisyRips.lineCliqueTwoSkeletonHomotopyEquiv
#print axioms DaisyRips.graphHasNoIsolatedVertices_of_connected_edge
#print axioms DaisyRips.connectedLineCliqueTwoSkeletonHomotopyEquiv
#print axioms DaisyRips.rootStarEdge
#print axioms DaisyRips.rootStarEdge_injective
#print axioms DaisyRips.rootStarEdge_range
#print axioms DaisyRips.lineStarSimplexMap
#print axioms DaisyRips.lineStarSimplexMap_injective
#print axioms DaisyRips.lineStarSimplexMap_range
#print axioms DaisyRips.lineStarSimplexHomeomorph
#print axioms DaisyRips.lineStarReplacement
#print axioms DaisyRips.lineStarReplacement_eq_midpoint_of_face
#print axioms DaisyRips.lineStar_inverse_support_image
#print axioms DaisyRips.lineStarReplacement_triangle_overlap
#print axioms DaisyRips.lineStarReplacement_star_overlap
#print axioms DaisyRips.lineToSkeletonPiece
#print axioms DaisyRips.lineToSkeletonPiece_agree
#print axioms DaisyRips.lineToTwoSkeletonMap
#print axioms DaisyRips.rootTriangleEdge
#print axioms DaisyRips.rootTriangleEdge_injective
#print axioms DaisyRips.rootTriangleEdge_range
#print axioms DaisyRips.lineTriangleSimplexMap
#print axioms DaisyRips.lineTriangleSimplexHomeomorph
#print axioms DaisyRips.lineTriangleReplacement
#print axioms DaisyRips.rootTriangleMatrix_edgeMidpoint
#print axioms DaisyRips.rootTriangleMap_midpoint
#print axioms DaisyRips.lineTriangleReplacement_midpoint
#print axioms DaisyRips.optionBits
#print axioms DaisyRips.edgeBits
#print axioms DaisyRips.edgeBits_mk
#print axioms DaisyRips.decode
#print axioms DaisyRips.decode_symmDiff_base
#print axioms DaisyRips.base_symmDiff_decode
#print axioms DaisyRips.decode_symmDiff_decode
#print axioms DaisyRips.HasTopIn
#print axioms DaisyRips.symmDiff_subset_left_of_subset
#print axioms DaisyRips.edgeBits_card_one_or_two
#print axioms DaisyRips.edgeBits_nonempty
#print axioms DaisyRips.auxEdge_hasTopIn
#print axioms DaisyRips.decode_auxEdge_mem
#print axioms DaisyRips.decode_ne_base_of_nonempty
#print axioms DaisyRips.decode_auxEdge_ne
#print axioms DaisyRips.decode_auxEdge_dist_le_two
#print axioms DaisyRips.IsEarlierLinkVertex
#print axioms DaisyRips.EarlierLinkVertex
#print axioms DaisyRips.decodeAuxEdge
#print axioms DaisyRips.decodeAuxEdge_val
#print axioms DaisyRips.decodeAuxEdge_symmDiff
#print axioms DaisyRips.earlierLink_flip_nonempty
#print axioms DaisyRips.earlierLink_flip_card_one_or_two
#print axioms DaisyRips.decode_flipSet
#print axioms DaisyRips.decodeAuxEdge_surjective
#print axioms DaisyRips.some_mem_edge_iff_mem_edgeBits
#print axioms DaisyRips.none_mem_auxEdge_iff_card_edgeBits_eq_one
#print axioms DaisyRips.edgeBits_injective_aux
#print axioms DaisyRips.decodeAuxEdge_injective
#print axioms DaisyRips.auxEdgeEquivEarlierLink
#print axioms DaisyRips.card_symmDiff_add_two_mul_card_inter
#print axioms DaisyRips.small_symmDiff_card_le_two_iff
#print axioms DaisyRips.flipEndpoints
#print axioms DaisyRips.none_mem_flipEndpoints
#print axioms DaisyRips.some_mem_flipEndpoints
#print axioms DaisyRips.small_symmDiff_card_le_two_iff_flipEndpoints
#print axioms DaisyRips.mem_flipEndpoints_edgeBits_iff
#print axioms DaisyRips.auxEdges_common_endpoint_iff
#print axioms DaisyRips.lineGraph_adj_iff_edgeBits_dist_le_two
#print axioms DaisyRips.earlierLinkGraph
#print axioms DaisyRips.decodeAuxEdge_adj_iff
#print axioms DaisyRips.lineGraphIsoEarlierLink
#print axioms DaisyRips.quotientFamilyLift
#print axioms DaisyRips.sumFamily
#print axioms DaisyRips.intervalConeFamilyDesc
#print axioms DaisyRips.attachmentPushoutFamilyDesc
#print axioms DaisyRips.homotopyAsPath
#print axioms DaisyRips.pathAsHomotopy
#print axioms DaisyRips.mappingConeExtension
#print axioms DaisyRips.mappingConePathExtension
#print axioms DaisyRips.mappingConePathExtensionHomotopy
#print axioms DaisyRips.mappingConePathExtensionHomotopy_old
#print axioms DaisyRips.mappingConePathExtensionHomotopy_apex
#print axioms DaisyRips.homotopyAsPath_symm
#print axioms DaisyRips.homotopyAsPath_trans
#print axioms DaisyRips.homotopy_postcomp_trans
#print axioms DaisyRips.mappingConeExtension_postcompose
#print axioms DaisyRips.mappingConeExtension_identity
#print axioms DaisyRips.mappingConeMapOfHomotopy_asExtension
#print axioms DaisyRips.mappingCone_reverse_boundary
#print axioms DaisyRips.pathCancelForwardReverse
#print axioms DaisyRips.mappingCone_comparison_composite_extension
#print axioms DaisyRips.mappingConeComparisonLeftHomotopy
#print axioms DaisyRips.mappingConeComparisonLeftHomotopy_old
#print axioms DaisyRips.mappingConeComparisonLeftHomotopy_apex
#print axioms DaisyRips.mappingConeComparisonRightHomotopy
#print axioms DaisyRips.mappingConeComparisonRightHomotopy_old
#print axioms DaisyRips.mappingConeComparisonRightHomotopy_apex
#print axioms DaisyRips.mappingConeHomotopyEquiv
#print axioms DaisyRips.mappingCone_homotopyInvariant
#print axioms DaisyRips.standardMappingConeOld
#print axioms DaisyRips.standardMappingConeCone
#print axioms DaisyRips.standardMappingConeApex
#print axioms DaisyRips.standardMappingConeBoundaryHomotopy
#print axioms DaisyRips.mappingConeMapOfHomotopy
#print axioms DaisyRips.mappingConeMapOfHomotopy_old
#print axioms DaisyRips.mappingConeMapOfHomotopy_apex
#print axioms DaisyRips.mappingCone_comparisons_of_homotopic
#print axioms DaisyRips.mappingConeTargetMap
#print axioms DaisyRips.mappingConeTargetMap_old
#print axioms DaisyRips.mappingConeTargetMap_apex
#print axioms DaisyRips.mappingConeTargetMap_cylinder
#print axioms DaisyRips.mappingConeTargetMap_comp
#print axioms DaisyRips.mappingConeTargetMap_id
#print axioms DaisyRips.contractConeHeight_zero_right
#print axioms DaisyRips.mappingConeTargetAttachingHomotopy
#print axioms DaisyRips.mappingConeTargetTailHomotopy
#print axioms DaisyRips.mappingConeTargetTailNullhomotopy
#print axioms DaisyRips.mappingConeTargetTailFamily
#print axioms DaisyRips.mappingConeTargetTailFamily_old
#print axioms DaisyRips.mappingConeTargetTailFamily_cylinder
#print axioms DaisyRips.mappingConeTargetTailFamily_apex
#print axioms DaisyRips.mappingConeTargetTailNullhomotopy_zero
#print axioms DaisyRips.mappingConeTargetTailNullhomotopy_one
#print axioms DaisyRips.mappingConeTargetTrianglePrefix
#print axioms DaisyRips.mappingConeTargetTriangleHomotopy
#print axioms DaisyRips.mappingConeTargetHomotopicIdEquiv
#print axioms DaisyRips.mappingConeTargetHomotopyEquiv
#print axioms DaisyRips.mappingConeTargetHomotopyEquiv_old
#print axioms DaisyRips.mappingConeTargetHomotopyEquiv_apex
#print axioms DaisyRips.ConeSuspension
#print axioms DaisyRips.coneSuspensionSouth
#print axioms DaisyRips.coneSuspensionNorth
#print axioms DaisyRips.PointedWedge
#print axioms DaisyRips.constantConeToWedge
#print axioms DaisyRips.suspensionToConstantCone
#print axioms DaisyRips.wedgeToConstantCone
#print axioms DaisyRips.constantConeToWedge_leftInverse
#print axioms DaisyRips.constantConeToWedge_rightInverse
#print axioms DaisyRips.constantMappingConeWedgeHomeomorph
#print axioms DaisyRips.mappingConeNullHomotopyEquiv
#print axioms DaisyRips.mappingConeNullHomotopyEquiv_old
#print axioms DaisyRips.mappingCone_splits_of_nullhomotopic
#print axioms DaisyRips.graphAttachmentNullHomotopyEquiv
#print axioms DaisyRips.graphAttachmentNullHomotopyEquiv_old
#print axioms DaisyRips.graphAttachment_splits_of_nullhomotopic
#print axioms DaisyRips.coneSuspensionEmptyHomeomorph
#print axioms DaisyRips.graphAttachment_splits_of_models
#print axioms DaisyRips.meridianFoldX
#print axioms DaisyRips.meridianFoldY
#print axioms DaisyRips.meridianFold_unit
#print axioms DaisyRips.meridianRawX
#print axioms DaisyRips.meridianRawY
#print axioms DaisyRips.meridianRaw_ne_zero
#print axioms DaisyRips.euclideanCircle_coords
#print axioms DaisyRips.continuous_meridianFoldX
#print axioms DaisyRips.continuous_meridianFoldY
#print axioms DaisyRips.meridianCircleFold
#print axioms DaisyRips.meridianCircleRaw
#print axioms DaisyRips.meridianCircleRaw_ne_zero
#print axioms DaisyRips.meridianCircleHomotopyMap
#print axioms DaisyRips.meridianCircleRaw_zero
#print axioms DaisyRips.meridianCircleRaw_one
#print axioms DaisyRips.meridianCircleHomotopy
#print axioms DaisyRips.meridianCircleFold_upper
#print axioms DaisyRips.meridianCircleRaw_point
#print axioms DaisyRips.meridianCircleHomotopy_point
#print axioms DaisyRips.meridianCircleHomotopy_upper
#print axioms DaisyRips.meridianCollapseBasedHomotopyEquiv
#print axioms DaisyRips.sphereMeridianCollapseBasedHomotopyEquiv
#print axioms DaisyRips.reducedTwoSphereToThreeSphereBasedHomotopyEquiv
#print axioms DaisyRips.euclideanTwo_norm_sq
#print axioms DaisyRips.euclideanThreeSphere_coords
#print axioms DaisyRips.threeSphereDiskProjection
#print axioms DaisyRips.meridianThreeSphereHomotopyMap
#print axioms DaisyRips.meridianThreeSphereFold
#print axioms DaisyRips.meridianThreeSphereHomotopy
#print axioms DaisyRips.ThreeSphereMeridian
#print axioms DaisyRips.threeSphereMeridianCircle
#print axioms DaisyRips.threeSphereMeridian_disk
#print axioms DaisyRips.meridianThreeSphereHomotopy_preserves
#print axioms DaisyRips.meridianThreeSphereFold_meridian
#print axioms DaisyRips.meridianThreeSphereHomotopy_point
#print axioms DaisyRips.twoSphereEquatorialInclusion
#print axioms DaisyRips.twoSphereEquatorialInclusion_zero
#print axioms DaisyRips.twoSphereEquatorialInclusion_one
#print axioms DaisyRips.twoSphereEquatorialInclusion_two
#print axioms DaisyRips.twoSphereEquatorialInclusion_three
#print axioms DaisyRips.twoSphereEquatorialInclusion_injective
#print axioms DaisyRips.twoSphereEquatorialInclusion_point
#print axioms DaisyRips.meridianThreeSphereHomotopy_equatorial
#print axioms DaisyRips.meridianTwoSphereHomotopyMap
#print axioms DaisyRips.meridianTwoSphereHomotopyMap_equatorial
#print axioms DaisyRips.meridianTwoSphereFold
#print axioms DaisyRips.meridianTwoSphereHomotopy
#print axioms DaisyRips.TwoSphereMeridian
#print axioms DaisyRips.twoSphereEquatorialInclusion_meridian
#print axioms DaisyRips.meridianTwoSphereHomotopy_preserves
#print axioms DaisyRips.meridianTwoSphereHomotopy_point
#print axioms DaisyRips.meridianTwoSphereFold_meridian
#print axioms DaisyRips.twoSphereEquatorialInclusion_latitude
#print axioms DaisyRips.meridianTwoSphereHomotopy_latitude
#print axioms DaisyRips.oneSphereSuspensionMeridianFold
#print axioms DaisyRips.oneSphereSuspensionMeridianHomotopy
#print axioms DaisyRips.oneSphereSuspensionMeridianHomotopy_meridian
#print axioms DaisyRips.oneSphereSuspensionMeridianHomotopy_south
#print axioms DaisyRips.oneSphereMeridianHomotopyData
#print axioms DaisyRips.midpointHub
#print axioms DaisyRips.midpointEdge
#print axioms DaisyRips.midpointHub_nonneg
#print axioms DaisyRips.midpointEdge_nonneg
#print axioms DaisyRips.midpointEdge_comm
#print axioms DaisyRips.continuous_midpointHub
#print axioms DaisyRips.continuous_midpointEdge
#print axioms DaisyRips.midpoint_corner
#print axioms DaisyRips.midpoint_central
#print axioms DaisyRips.midpoint_decomposition
#print axioms DaisyRips.midpoint_weights_total
#print axioms DaisyRips.midpoint_reconstruct_left
#print axioms DaisyRips.midpoint_corner_inverse
#print axioms DaisyRips.midpoint_central_inverse
#print axioms DaisyRips.auxGraph_edgeSet_nonempty_of_base_nonempty
#print axioms DaisyRips.activeAuxGraph_edgeSet_nonempty_of_base_nonempty
#print axioms DaisyRips.activeAuxGraph_connected_of_base_nonempty
#print axioms DaisyRips.EarlierLinkCertificate
#print axioms DaisyRips.EarlierLinkCertificate.mk
#print axioms DaisyRips.earlierLinkCertificate
#print axioms DaisyRips.earlierLink_ready_for_chordal_lineGraph_theorem
#print axioms DaisyRips.HasHomotopyModel
#print axioms DaisyRips.hasHomotopyModel_isoInvariant
#print axioms DaisyRips.ModelMapsNull
#print axioms DaisyRips.realizationMap_nullhomotopic_of_modelFamilies
#print axioms DaisyRips.earlierLink_hasHomotopyModel_of_chordalLineGraph
#print axioms DaisyRips.ChordalEarlierLinkCertificate.hasHomotopyModel
#print axioms DaisyRips.ContinuousMap.Nullhomotopic.of_homotopic
#print axioms DaisyRips.nullhomotopic_of_models
#print axioms DaisyRips.realizationMap
#print axioms DaisyRips.inducedCliqueRealizationInclusion
#print axioms DaisyRips.inducedCliqueRealizationInclusion_nullhomotopic_of_models
#print axioms DaisyRips.MeridianHomotopyData.collapseBasedHomotopyEquiv
#print axioms DaisyRips.oneSphereMeridianCollapseBasedHomotopyEquiv
#print axioms DaisyRips.reducedOneSphereToTwoSphereBasedHomotopyEquiv
#print axioms DaisyRips.oneBouquetMeridianHomotopyData
#print axioms DaisyRips.oneBouquetMeridianCollapseBasedHomotopyEquiv
#print axioms DaisyRips.reducedOneBouquetToTwoBouquetBasedHomotopyEquiv
#print axioms DaisyRips.oneBouquetSuspensionBasedHomotopyEquiv
#print axioms DaisyRips.sphereBouquetOneSuspensionToTwo
#print axioms DaisyRips.sphereBouquetOneSuspensionToTwo_south
#print axioms DaisyRips.sphereBouquetOneSuspensionToTwo_inv_point
#print axioms DaisyRips.oneBouquetSuspension_leftHomotopy_south
#print axioms DaisyRips.oneBouquetSuspension_rightHomotopy_point
#print axioms DaisyRips.oneBouquetSuspensionModelBasedHomotopyEquiv
#print axioms DaisyRips.oneBouquetSuspensionModelHomotopyEquiv
#print axioms DaisyRips.oneBouquetSuspensionModelHomotopyEquiv_south
#print axioms DaisyRips.geometricRealization
#print axioms DaisyRips.AbstractComplexIso.symm
#print axioms DaisyRips.realizationMapOfIso
#print axioms DaisyRips.realizationMapOfIso_val
#print axioms DaisyRips.realizationHomeomorphOfIso
#print axioms DaisyRips.realizationHomotopyEquivOfIso
#print axioms DaisyRips.realization_property_isoInvariant
#print axioms DaisyRips.reducedSuspensionUnitHomeomorph
#print axioms DaisyRips.reducedSphereSuspensionModel
#print axioms DaisyRips.reducedSphereBouquetModel
#print axioms DaisyRips.ReducedSphereBouquet
#print axioms DaisyRips.reducedSphereBouquetBasepoint
#print axioms DaisyRips.reducedBouquetSuspensionBasedHomeomorph
#print axioms DaisyRips.reducedBouquetSuspensionHomeomorph
#print axioms DaisyRips.reducedBouquetSuspensionHomeomorph_point
#print axioms DaisyRips.bouquetSuspensionToReducedBouquet
#print axioms DaisyRips.bouquetSuspensionToReducedBouquet_south
#print axioms DaisyRips.bouquetSuspensionToReducedBouquet_north
#print axioms DaisyRips.ReducedSuspensionRel
#print axioms DaisyRips.ReducedSuspension
#print axioms DaisyRips.reducedSuspensionProjection
#print axioms DaisyRips.reducedSuspensionPoint
#print axioms DaisyRips.reducedSuspensionCylinder
#print axioms DaisyRips.reducedSuspensionCylinder_zero
#print axioms DaisyRips.reducedSuspensionProjection_north
#print axioms DaisyRips.reducedSuspensionCylinder_one
#print axioms DaisyRips.reducedSuspensionCylinder_point
#print axioms DaisyRips.reducedSuspensionDesc
#print axioms DaisyRips.reducedSuspensionCylinderDesc
#print axioms DaisyRips.reducedSuspensionCylinderDesc_cylinder
#print axioms DaisyRips.reducedSuspensionCylinderDesc_point
#print axioms DaisyRips.reducedSuspensionCylinder_surjective
#print axioms DaisyRips.reducedSuspension_hom_ext
#print axioms DaisyRips.reducedSuspensionMap
#print axioms DaisyRips.reducedSuspensionMap_cylinder
#print axioms DaisyRips.reducedSuspensionMap_point
#print axioms DaisyRips.reducedSuspensionHomeomorphCongr
#print axioms DaisyRips.reducedSuspensionHomeomorphCongr_point
#print axioms DaisyRips.reducedSuspensionWedgeCylinder
#print axioms DaisyRips.reducedSuspensionWedgeCylinder_left
#print axioms DaisyRips.reducedSuspensionWedgeCylinder_right
#print axioms DaisyRips.reducedSuspensionWedgeCylinder_zero
#print axioms DaisyRips.reducedSuspensionWedgeCylinder_one
#print axioms DaisyRips.reducedSuspensionWedgeCylinder_point
#print axioms DaisyRips.reducedSuspensionWedgeForward
#print axioms DaisyRips.reducedSuspensionWedgeBackward
#print axioms DaisyRips.reducedSuspensionWedgeHomeomorph
#print axioms DaisyRips.reducedSuspensionWedgeHomeomorph_point
#print axioms DaisyRips.reducedSuspensionWedgeBasedHomeomorph
#print axioms DaisyRips.simplex_finset_mass_le_one
#print axioms DaisyRips.simplex_pair_mass_le_one
#print axioms DaisyRips.simplex_triple_mass_le_one
#print axioms DaisyRips.midpointHub_simplex_corner
#print axioms DaisyRips.midpointEdge_simplex_corner
#print axioms DaisyRips.rootClosedCoverSet
#print axioms DaisyRips.rootClosedCoverSet_closed
#print axioms DaisyRips.rootSkeleton_small_weights_card_three
#print axioms DaisyRips.rootClosedCoverSet_cover
#print axioms DaisyRips.rootStarNeighborGraph
#print axioms DaisyRips.rootStarVertexDistribution
#print axioms DaisyRips.rootStarVertexDistribution_support
#print axioms DaisyRips.rootStarCone_face
#print axioms DaisyRips.rootStarConeMap
#print axioms DaisyRips.rootStarVertexDistribution_root
#print axioms DaisyRips.rootStarVertexDistribution_neighbor
#print axioms DaisyRips.rootStarConeMap_root
#print axioms DaisyRips.rootStarConeMap_neighbor
#print axioms DaisyRips.rootStarConeMap_injective
#print axioms DaisyRips.isEmbedding_rootStarConeMap
#print axioms DaisyRips.rootSkeleton_nonadj_zero
#print axioms DaisyRips.rootSkeleton_neighbor_sum
#print axioms DaisyRips.rootCornerToConeSimplex
#print axioms DaisyRips.rootCornerToConeSimplex_none
#print axioms DaisyRips.rootCornerToConeSimplex_some
#print axioms DaisyRips.rootCornerToConeSimplex_face
#print axioms DaisyRips.rootStarConeMap_nonadj_zero
#print axioms DaisyRips.rootStarConeMap_range
#print axioms DaisyRips.rootStarCornerHomeomorph
#print axioms DaisyRips.rootTriangleMidpoint
#print axioms DaisyRips.rootTriangleMatrix
#print axioms DaisyRips.rootTriangleSimplex
#print axioms DaisyRips.rootTriangleSimplex_weights
#print axioms DaisyRips.rootTriangleSimplex_weights_a
#print axioms DaisyRips.rootTriangleSimplex_weights_b
#print axioms DaisyRips.rootTriangleSimplex_weights_c
#print axioms DaisyRips.rootTriangleSimplex_support
#print axioms DaisyRips.rootTriangle_face
#print axioms DaisyRips.rootTriangleMap
#print axioms DaisyRips.rootCentralTriangle
#print axioms DaisyRips.rootTriangle_total_on_support
#print axioms DaisyRips.rootTriangleMap_mem_central
#print axioms DaisyRips.rootTriangle_injective
#print axioms DaisyRips.rootTriangleSource
#print axioms DaisyRips.rootTriangleSource_zero
#print axioms DaisyRips.rootTriangleSource_one
#print axioms DaisyRips.rootTriangleSource_two
#print axioms DaisyRips.rootTriangleSource_midpoint
#print axioms DaisyRips.rootTriangleSimplex_source
#print axioms DaisyRips.rootTriangle_range
#print axioms DaisyRips.isClosed_rootCentralTriangle
#print axioms DaisyRips.rootTriangleCentralMap
#print axioms DaisyRips.rootTriangleCentralMap_bijective
#print axioms DaisyRips.rootTriangleHomeomorph
#print axioms DaisyRips.cliqueSkeleton
#print axioms DaisyRips.mem_cliqueSkeleton
#print axioms DaisyRips.coneDrop
#print axioms DaisyRips.mem_coneDrop
#print axioms DaisyRips.coneDrop_mono
#print axioms DaisyRips.coneDrop_singleton_none
#print axioms DaisyRips.coneDrop_singleton_some
#print axioms DaisyRips.coneDrop_insert_none
#print axioms DaisyRips.coneDrop_image_some
#print axioms DaisyRips.abstractConeComplex
#print axioms DaisyRips.mem_abstractConeComplex
#print axioms DaisyRips.abstractConeComplex_insert_apex
#print axioms DaisyRips.abstractConeComplex_some_face_iff
#print axioms DaisyRips.coneOneSkeleton_face_iff
#print axioms DaisyRips.abstractConeRealizationContraction
#print axioms DaisyRips.abstractConeRealization_contractible
#print axioms DaisyRips.skeletonReverseWeight
#print axioms DaisyRips.skeletonReverseWeight_mk
#print axioms DaisyRips.continuous_skeletonReverseWeight
#print axioms DaisyRips.rootCornerLineMap_reverseWeight
#print axioms DaisyRips.midpointEdge_zero_left
#print axioms DaisyRips.midpointEdge_zero_right
#print axioms DaisyRips.rootTriangleLineMap_reverseWeight
#print axioms DaisyRips.GraphHasNoIsolatedVertices
#print axioms DaisyRips.rootCornerLineMap
#print axioms DaisyRips.rootTriangleLineMap
#print axioms DaisyRips.rootCornerInverse_none
#print axioms DaisyRips.rootCornerInverse_some
#print axioms DaisyRips.rootCornerLineMap_incident
#print axioms DaisyRips.rootCornerLineMap_nonincident
#print axioms DaisyRips.rootTriangleInverse_eq
#print axioms DaisyRips.rootTriangleLineMap_coordinates
#print axioms DaisyRips.EuclideanSphereModel
#print axioms DaisyRips.euclideanSphereBasepoint
#print axioms DaisyRips.euclideanSphereTopCatHomeomorph
#print axioms DaisyRips.pointedWedgeAxesHomeomorph
#print axioms DaisyRips.pointedWedge_t2Space
#print axioms DaisyRips.pointedWedgeUnitHomeomorph
#print axioms DaisyRips.PointedSpaceModel
#print axioms DaisyRips.PointedSpaceModel.mk
#print axioms DaisyRips.pointedUnitModel
#print axioms DaisyRips.pointedSphereModel
#print axioms DaisyRips.pointedWedgeModel
#print axioms DaisyRips.sphereBouquetModel
#print axioms DaisyRips.SphereBouquet
#print axioms DaisyRips.sphereBouquetBasepoint
#print axioms DaisyRips.sphereBouquet_nonempty
#print axioms DaisyRips.sphereBouquet_compactSpace
#print axioms DaisyRips.sphereBouquet_t2Space
#print axioms DaisyRips.sphereBouquetZeroHomeomorph
#print axioms DaisyRips.sphereBouquetOneHomeomorph
#print axioms DaisyRips.sphereBouquetOneHomeomorph_basepoint
#print axioms DaisyRips.SphereBouquetTwo
#print axioms DaisyRips.SphereBouquetThree
#print axioms DaisyRips.sphereBouquetZero_subsingleton
#print axioms DaisyRips.sphereBouquetZero_contractible
#print axioms DaisyRips.sphereBouquet_map_from_zero_nullhomotopic
#print axioms DaisyRips.sphereBouquet_map_to_zero_nullhomotopic
#print axioms DaisyRips.sphereBouquetOneTopCatHomeomorph
#print axioms DaisyRips.hasSphereBouquetModel_of_contractible
#print axioms DaisyRips.hasSphereBouquetModel_of_sphereHomeomorph
#print axioms DaisyRips.noSphereBouquetModel_of_empty
#print axioms DaisyRips.emptyNeighborhood_noSphereBouquetModel
#print axioms DaisyRips.concreteSphereBouquet_attachment_bridge
#print axioms DaisyRips.pointedWedge_joined_from_base
#print axioms DaisyRips.pointedWedge_pathConnectedSpace
#print axioms DaisyRips.euclideanSphereModel_pathConnectedSpace
#print axioms DaisyRips.sphereBouquet_pathConnectedSpace
#print axioms DaisyRips.sphereBouquetTwo_pathConnectedSpace
#print axioms DaisyRips.sphereBouquetThree_pathConnectedSpace
#print axioms DaisyRips.unit_sphere_real_fin3_pathConnectedSpace
#print axioms DaisyRips.unit_sphere_real_fin4_pathConnectedSpace
#print axioms DaisyRips.sphereLatitudeHeight
#print axioms DaisyRips.sphereLatitudeRadius
#print axioms DaisyRips.sphereLatitudeHeight_bounds
#print axioms DaisyRips.sphereLatitudeRadius_sq
#print axioms DaisyRips.sphereLatitudeVector
#print axioms DaisyRips.sphereLatitudeVector_norm
#print axioms DaisyRips.sphereLatitude
#print axioms DaisyRips.sphereLatitude_first
#print axioms DaisyRips.sphereLatitude_tail
#print axioms DaisyRips.sphereLatitude_zero
#print axioms DaisyRips.euclideanSphereAntipode
#print axioms DaisyRips.sphereLatitude_one
#print axioms DaisyRips.sphereLatitudeHomotopy
#print axioms DaisyRips.sphereSuspensionComparison
#print axioms DaisyRips.sphereSuspensionComparison_south
#print axioms DaisyRips.sphereSuspensionComparison_north
#print axioms DaisyRips.suspensionCylinder_surjective
#print axioms DaisyRips.sphereSuspensionComparison_cylinder
#print axioms DaisyRips.sphereLatitudeRadius_pos
#print axioms DaisyRips.sphereLatitude_fibers
#print axioms DaisyRips.sphereSuspensionComparison_injective
#print axioms DaisyRips.euclideanSphere_tail_sq
#print axioms DaisyRips.euclideanSphere_first_bounds
#print axioms DaisyRips.spherePointHeight
#print axioms DaisyRips.spherePointHeight_latitude
#print axioms DaisyRips.spherePointNormalize
#print axioms DaisyRips.spherePointNormalize_apply
#print axioms DaisyRips.sphereLatitude_surjective
#print axioms DaisyRips.sphereSuspensionComparison_surjective
#print axioms DaisyRips.euclideanSphereSuspensionHomeomorph
#print axioms DaisyRips.euclideanSphereSuspensionHomeomorph_south
#print axioms DaisyRips.euclideanSphereSuspensionHomeomorph_north
#print axioms DaisyRips.sphereBouquetOneSuspensionHomeomorph
#print axioms DaisyRips.sphereBouquetOneSuspensionHomeomorph_south
#print axioms DaisyRips.sphereBouquetTwoOneSuspensionToThreeOne
#print axioms DaisyRips.sphereBouquetOneSuspensionModelEquiv
#print axioms DaisyRips.sphereBouquetOneSuspensionModelEquiv_south
#print axioms DaisyRips.sphereBouquetOneSuspensionBasedHomeomorph
#print axioms DaisyRips.sphereBouquetOneSuspensionHomeomorph_north
#print axioms DaisyRips.continuous_spherePointHeight
#print axioms DaisyRips.euclideanSphereSuspensionHomeomorph_cylinder
#print axioms DaisyRips.spherePointHeight_sphereLatitude
#print axioms DaisyRips.spherePointHeight_basepoint
#print axioms DaisyRips.sphereLatitude_two_meridian
#print axioms DaisyRips.sphereLatitude_two_meridian_reconstruct
#print axioms DaisyRips.sphereMeridianHeight
#print axioms DaisyRips.sphereMeridianHeight_zero
#print axioms DaisyRips.sphereMeridianHeight_one
#print axioms DaisyRips.sphereMeridianHeight_south
#print axioms DaisyRips.sphereSuspensionMeridianFold
#print axioms DaisyRips.sphereSuspensionMeridianHomotopy
#print axioms DaisyRips.sphereSuspensionMeridianHomotopy_meridian
#print axioms DaisyRips.sphereSuspensionMeridianHomotopy_south
#print axioms DaisyRips.starConeThreshold
#print axioms DaisyRips.starConeLeaf
#print axioms DaisyRips.starConeLeafSupport
#print axioms DaisyRips.starConeThreshold_nonneg
#print axioms DaisyRips.starConeThreshold_nonadj
#print axioms DaisyRips.starConeThreshold_pair
#print axioms DaisyRips.starConeThreshold_le
#print axioms DaisyRips.starConeLeaf_nonneg
#print axioms DaisyRips.starConeLeaf_le
#print axioms DaisyRips.starConeLeaf_pos_iff
#print axioms DaisyRips.starConeLeaf_eq_zero
#print axioms DaisyRips.mem_starConeLeafSupport
#print axioms DaisyRips.starConeLeafSupport_clique
#print axioms DaisyRips.starConeLeaf_no_three
#print axioms DaisyRips.starConeLeafSupport_card_le_two
#print axioms DaisyRips.starCone_pair_outside
#print axioms DaisyRips.starConeLeaf_eq_self
#print axioms DaisyRips.starCone_two_others
#print axioms DaisyRips.starConeLeaf_shift_eq
#print axioms DaisyRips.continuous_starConeThreshold
#print axioms DaisyRips.continuous_starConeLeaf
#print axioms DaisyRips.starConeLeaf_sum_nonneg
#print axioms DaisyRips.starConeLeaf_sum_le
#print axioms DaisyRips.starConeLeaf_shift_eq_of_nonadj
#print axioms DaisyRips.starCone_nonadj_of_card_le_two_not_clique
#print axioms DaisyRips.starConeLeaf_shift_eq_of_card_le_two_not_clique
#print axioms DaisyRips.starConeProjectionSimplex
#print axioms DaisyRips.starConeProjectionSimplex_some
#print axioms DaisyRips.starConeProjectionSimplex_none
#print axioms DaisyRips.starConeProjectionSimplex_drop_support
#print axioms DaisyRips.starConeProjectionSimplex_face
#print axioms DaisyRips.continuous_simplexWeights
#print axioms DaisyRips.continuous_starConeProjectionSimplex
#print axioms DaisyRips.starConeProjection
#print axioms DaisyRips.starConeBaseInclusion
#print axioms DaisyRips.starConeBaseInclusion_some
#print axioms DaisyRips.starConeBaseInclusion_none
#print axioms DaisyRips.starConeProjection_base
#print axioms DaisyRips.starConeSpreadSimplex
#print axioms DaisyRips.starConeSpreadSimplex_weights
#print axioms DaisyRips.continuous_starConeSpreadSimplex
#print axioms DaisyRips.starConeSpread
#print axioms DaisyRips.starConeSpread_base
#print axioms DaisyRips.starConeProjection_spread
#print axioms DaisyRips.simplexSegment
#print axioms DaisyRips.continuous_simplexSegment
#print axioms DaisyRips.simplexSegmentHomotopy
#print axioms DaisyRips.starConeLeftHomotopy
#print axioms DaisyRips.starConeLeftHomotopy_base
#print axioms DaisyRips.starConeRelativeHomotopyEquiv
#print axioms DaisyRips.simplexSegment_support_subset
#print axioms DaisyRips.starConeSpread_cross_clique
#print axioms DaisyRips.starConeSpread_union_face
#print axioms DaisyRips.starConeRightSegment_face
#print axioms DaisyRips.starConeRightHomotopy
#print axioms DaisyRips.starConeRightHomotopy_base
#print axioms DaisyRips.starConeRelativeHomotopyEquiv_nonempty
#print axioms DaisyRips.finiteDiscreteNullHomotopyToPoint
#print axioms DaisyRips.nullHomotopyToPointOfDiscreteHomeomorph
#print axioms DaisyRips.twoPointSuspensionCircleHomeomorph
#print axioms DaisyRips.twoPointSuspensionCircleHomeomorph_south
#print axioms DaisyRips.twoPointAttachmentCircleModelEquiv
#print axioms DaisyRips.SubdivisionStageVertex
#print axioms DaisyRips.subdivisionStageGraph
#print axioms DaisyRips.subdivisionStageInclusion
#print axioms DaisyRips.subdivisionStageInclusion_injective
#print axioms DaisyRips.subdivisionStageNewVertex
#print axioms DaisyRips.subdivisionNonstarEdges
#print axioms DaisyRips.mem_subdivisionNonstarEdges
#print axioms DaisyRips.subdivisionStageFullIso
#print axioms DaisyRips.edgelessCliqueBoolHomeomorph
#print axioms DaisyRips.subdivisionStageDeleteMap
#print axioms DaisyRips.subdivisionStageDeleteMap_bijective
#print axioms DaisyRips.subdivisionStageDeleteIso
#print axioms DaisyRips.SubdivisionNewLink
#print axioms DaisyRips.subdivisionNewLinkVertex
#print axioms DaisyRips.subdivisionNewLinkBoolMap
#print axioms DaisyRips.subdivisionNewLinkBoolMap_bijective
#print axioms DaisyRips.subdivisionNewLinkHomeomorph
#print axioms DaisyRips.subdivisionStageEmptyIso
#print axioms DaisyRips.subdivisionStage_hasCircleBouquetModel
#print axioms DaisyRips.completeRootOneSkeleton_hasCircleBouquetModel
#print axioms DaisyRips.completeGraphOneSkeleton_hasCircleBouquetModel
#print axioms DaisyRips.SubdivisionStarEdge
#print axioms DaisyRips.subdivisionStarGraph
#print axioms DaisyRips.subdivisionStar_face_cases
#print axioms DaisyRips.subdivisionStar_pair_face
#print axioms DaisyRips.subdivisionStarPivotEdge
#print axioms DaisyRips.subdivisionStarFoldVertex
#print axioms DaisyRips.subdivisionStarFoldVertex_pivot
#print axioms DaisyRips.subdivisionStarFoldVertex_midpoint
#print axioms DaisyRips.subdivisionStarPivotEdge_eq_of_incident
#print axioms DaisyRips.subdivisionStarFold_outer_mem
#print axioms DaisyRips.subdivisionStarFold_inner_mem
#print axioms DaisyRips.subdivisionStarFold_face_data
#print axioms DaisyRips.subdivisionStarFoldMap
#print axioms DaisyRips.subdivisionStarFoldHomotopy
#print axioms DaisyRips.subdivisionStarInnerHomotopy
#print axioms DaisyRips.subdivisionStarContraction
#print axioms DaisyRips.subdivisionStar_contractible
#print axioms DaisyRips.supportLineGraphIso
#print axioms DaisyRips.activeLineGraphIsoAuxLineGraph
#print axioms DaisyRips.activeLineGraphIsoEarlierLink
#print axioms DaisyRips.activeLineCliqueComplexIsoEarlierLink
#print axioms DaisyRips.earlierLink_face_iff_activeLineGraph_face
#print axioms DaisyRips.intervalConeMap
#print axioms DaisyRips.intervalConeMap_cylinder
#print axioms DaisyRips.intervalConeMap_apex
#print axioms DaisyRips.suspensionCylinder
#print axioms DaisyRips.suspensionCylinder_zero
#print axioms DaisyRips.suspensionCylinder_one
#print axioms DaisyRips.coneSuspensionMap
#print axioms DaisyRips.coneSuspensionMap_south
#print axioms DaisyRips.coneSuspensionMap_north
#print axioms DaisyRips.coneSuspensionHomeomorphCongr
#print axioms DaisyRips.coneSuspensionHomeomorphCongr_south
#print axioms DaisyRips.coneSuspensionHomeomorphCongr_north
#print axioms DaisyRips.coneSuspensionMap_cylinder
#print axioms DaisyRips.coneSuspensionMap_id
#print axioms DaisyRips.coneSuspensionMap_comp
#print axioms DaisyRips.coneSuspensionMapHomotopy
#print axioms DaisyRips.coneSuspensionMapHomotopy_south
#print axioms DaisyRips.coneSuspensionMapHomotopy_north
#print axioms DaisyRips.coneSuspensionLeftInverseHomotopy
#print axioms DaisyRips.coneSuspensionRightInverseHomotopy
#print axioms DaisyRips.coneSuspensionLeftInverseHomotopy_south
#print axioms DaisyRips.coneSuspensionLeftInverseHomotopy_north
#print axioms DaisyRips.coneSuspensionRightInverseHomotopy_south
#print axioms DaisyRips.coneSuspensionRightInverseHomotopy_north
#print axioms DaisyRips.coneSuspensionHomotopyEquiv
#print axioms DaisyRips.coneSuspensionHomotopyEquiv_south
#print axioms DaisyRips.coneSuspensionHomotopyEquiv_north
#print axioms DaisyRips.coneSuspensionHomotopyEquiv_inv_south
#print axioms DaisyRips.coneSuspensionHomotopyEquiv_inv_north
#print axioms DaisyRips.LocalTopologyPackage
#print axioms DaisyRips.LocalTopologyPackage.mk
#print axioms DaisyRips.LocalTopologyPackage.earlierLink_model
#print axioms DaisyRips.LocalTopologyPackage.earlierLink_map_nullhomotopic
#print axioms DaisyRips.LocalTopologyPackage.certifiedEarlierLink_map_nullhomotopic
#print axioms DaisyRips.ComplexPropertyIsoInvariant
#print axioms DaisyRips.ChordalLineGraphPrinciple
#print axioms DaisyRips.transfer_complex_property
#print axioms DaisyRips.earlierLink_property_of_chordalLineGraph
#print axioms DaisyRips.ChordalEarlierLinkCertificate.transfer
#print axioms DaisyRips.twoBouquetTargetNullhomotopy
#print axioms DaisyRips.mappingConeTwoBouquetModelEquiv
#print axioms DaisyRips.mappingConeTwoBouquetModelEquiv_old
#print axioms DaisyRips.finsetOption_card_le_coneDrop_add_one
#print axioms DaisyRips.coneDrop_image_some_eq_erase
#print axioms DaisyRips.coneDrop_card_of_none_mem
#print axioms DaisyRips.twoSkeletonOld_face_iff
#print axioms DaisyRips.twoSkeletonOldInclusion
#print axioms DaisyRips.twoSkeletonNeighbor_face
#print axioms DaisyRips.twoSkeletonNeighborInclusion
#print axioms DaisyRips.twoSkeletonCone_image_face
#print axioms DaisyRips.twoSkeletonConeInclusion
#print axioms DaisyRips.twoSkeletonAttachment_square
#print axioms DaisyRips.isEmbedding_twoSkeletonOldInclusion
#print axioms DaisyRips.isEmbedding_twoSkeletonConeInclusion
#print axioms DaisyRips.twoSkeletonOldInclusion_none
#print axioms DaisyRips.twoSkeletonConeInclusion_none
#print axioms DaisyRips.twoSkeletonOldInclusion_range
#print axioms DaisyRips.twoSkeletonAttachment_cover
#print axioms DaisyRips.twoSkeletonAttachment_overlap
#print axioms DaisyRips.twoSkeletonAttachmentPushoutHomeomorph
#print axioms DaisyRips.twoSkeletonStandardConeInclusion
#print axioms DaisyRips.twoSkeletonStandardCone_square
#print axioms DaisyRips.twoSkeletonAttachmentMappingConeHomeomorph
#print axioms DaisyRips.twoSkeletonNeighborConeHomotopy
#print axioms DaisyRips.twoSkeletonNeighborInclusion_nullhomotopic_of_clique
#print axioms DaisyRips.twoSkeletonAttachmentMappingConeHomeomorph_old
#print axioms DaisyRips.AttachmentGlue.glue
#print axioms DaisyRips.IntervalConeRel.tip
#print axioms DaisyRips.ReducedSuspensionRel.meridian

-- Explicit logical boundary and representative final theorem types.
#print DaisyRips.ChordalLineGraphPrinciple
#print DaisyRips.ModelMapsNull
#print DaisyRips.LocalTopologyPackage
#check DaisyRips.LocalTopologyPackage.earlierLink_map_nullhomotopic
#check DaisyRips.inducedCliqueRealizationInclusion_nullhomotopic_of_models
#check DaisyRips.attachVertexGraph_face_iff
#check DaisyRips.isEmbedding_attachOldRealizationInclusion
#check DaisyRips.isEmbedding_attachNeighborRealizationInclusion
#check DaisyRips.attachNeighborConeHomotopy
#check DaisyRips.attachUniversalCone_contractible
#check DaisyRips.attachEmptyNeighborhood_isEmpty

#check DaisyRips.realizationMap_range_iff
#check DaisyRips.attachment_realization_overlap
#check DaisyRips.attachmentPushout_existsUnique
#check DaisyRips.graphAttachmentPushoutHomeomorph
#check DaisyRips.graphAttachmentPushoutHomeomorph_inl
#check DaisyRips.graphAttachmentPushoutHomeomorph_inr
#check DaisyRips.graphAttachmentEmptyNeighborhoodHomeomorph

#check DaisyRips.intervalConeEmptyHomeomorph
#check DaisyRips.simplexOption_reconstruct
#check DaisyRips.graphIntervalConeHomeomorph
#check DaisyRips.graphIntervalConeHomeomorph_base
#check DaisyRips.graphIntervalConeHomeomorph_apex
#check DaisyRips.graphStandardMappingConeHomeomorph
#check DaisyRips.graphStandardMappingConeHomeomorph_old
#check DaisyRips.graphStandardMappingConeHomeomorph_cone
#check DaisyRips.standardMappingConeBoundaryHomotopy
#check DaisyRips.mappingCone_comparisons_of_homotopic

#check DaisyRips.quotientFamilyLift
#check DaisyRips.mappingConePathExtensionHomotopy
#check DaisyRips.mappingConeComparisonLeftHomotopy
#check DaisyRips.mappingConeComparisonLeftHomotopy_old
#check DaisyRips.mappingConeComparisonLeftHomotopy_apex
#check DaisyRips.mappingConeComparisonRightHomotopy
#check DaisyRips.mappingConeComparisonRightHomotopy_old
#check DaisyRips.mappingConeComparisonRightHomotopy_apex
#check DaisyRips.mappingConeHomotopyEquiv
#check DaisyRips.mappingCone_homotopyInvariant
#check DaisyRips.constantMappingConeWedgeHomeomorph
#check DaisyRips.mappingConeNullHomotopyEquiv
#check DaisyRips.mappingCone_splits_of_nullhomotopic
#check DaisyRips.graphAttachmentNullHomotopyEquiv
#check DaisyRips.graphAttachmentNullHomotopyEquiv_old
#check DaisyRips.graphAttachment_splits_of_nullhomotopic
#check DaisyRips.graphAttachment_splits_of_models
#check DaisyRips.coneSuspensionEmptyHomeomorph

#print DaisyRips.EuclideanSphereModel
#print DaisyRips.SphereBouquetTwo
#print DaisyRips.SphereBouquetThree
#check DaisyRips.euclideanSphereTopCatHomeomorph
#check DaisyRips.sphereBouquetZeroHomeomorph
#check DaisyRips.sphereBouquetOneTopCatHomeomorph
#check DaisyRips.sphereBouquet_compactSpace
#check DaisyRips.sphereBouquet_t2Space
#check DaisyRips.sphereBouquetTwo_pathConnectedSpace
#check DaisyRips.sphereBouquetThree_pathConnectedSpace
#check DaisyRips.hasSphereBouquetModel_of_contractible
#check DaisyRips.hasSphereBouquetModel_of_sphereHomeomorph
#check DaisyRips.emptyNeighborhood_noSphereBouquetModel
#check DaisyRips.sphereBouquet_map_from_zero_nullhomotopic
#check DaisyRips.sphereBouquet_map_to_zero_nullhomotopic
#check DaisyRips.concreteSphereBouquet_attachment_bridge
#check (DaisyRips.LocalTopologyPackage.{0, 0} DaisyRips.SphereBouquetTwo DaisyRips.SphereBouquetThree)

-- Compact Hausdorff concrete bouquets are locally compact for all dimensions/counts.
example (d n : ℕ) : LocallyCompactSpace (DaisyRips.SphereBouquet d n) := by infer_instance

#check DaisyRips.activeAuxGraph_edgeSet_nonempty_of_base_nonempty
#check DaisyRips.EarlierLinkCertificate.rootEdgeNonempty

#check DaisyRips.pointedWedgeAssocHomeomorph
#check DaisyRips.pointedWedgeHomeomorphCongr
#check DaisyRips.sphereBouquetAddHomeomorph
#check DaisyRips.sphereBouquetAddHomeomorph_basepoint
#check (DaisyRips.sphereBouquetAddHomeomorph 3)
#check DaisyRips.intervalConeContraction
#check DaisyRips.intervalConeContraction_apex
#check DaisyRips.mappingConeIdentityHomeomorph
#check DaisyRips.sphereBouquetZeroSuspensionHomotopyEquiv
#check DaisyRips.sphereBouquetZeroSuspensionHomotopyEquiv_south
#check DaisyRips.sphereBouquetTwoZeroSuspensionToThreeZero

-- Actual sphere suspension and pole-preserving model transport.
#check DaisyRips.euclideanSphereSuspensionHomeomorph
#check DaisyRips.euclideanSphereSuspensionHomeomorph_south
#check DaisyRips.euclideanSphereSuspensionHomeomorph_north
#check DaisyRips.sphereBouquetOneSuspensionHomeomorph
#check DaisyRips.sphereBouquetOneSuspensionBasedHomeomorph
#check DaisyRips.sphereBouquetTwoOneSuspensionToThreeOne
#check DaisyRips.coneSuspensionHomotopyEquiv
#check DaisyRips.coneSuspensionLeftInverseHomotopy
#check DaisyRips.coneSuspensionLeftInverseHomotopy_south
#check DaisyRips.coneSuspensionLeftInverseHomotopy_north
#check DaisyRips.coneSuspensionRightInverseHomotopy_south
#check DaisyRips.coneSuspensionRightInverseHomotopy_north
#check DaisyRips.sphereBouquetOneSuspensionModelEquiv
#check DaisyRips.sphereBouquetOneSuspensionModelEquiv_south
noncomputable example : DaisyRips.ConeSuspension (DaisyRips.SphereBouquetTwo 1) ≃ₜ DaisyRips.SphereBouquetThree 1 :=
  DaisyRips.sphereBouquetTwoOneSuspensionToThreeOne
noncomputable example {A : Type*} [TopologicalSpace A]
    (e : ContinuousMap.HomotopyEquiv A (DaisyRips.SphereBouquetTwo 1)) :
    ContinuousMap.HomotopyEquiv (DaisyRips.ConeSuspension A) (DaisyRips.SphereBouquetThree 1) :=
  DaisyRips.sphereBouquetOneSuspensionModelEquiv 2 e

-- Full multi-copy suspension comparison, with no collapse/HEP premise.
#check DaisyRips.reducedSuspensionWedgeHomeomorph
#check DaisyRips.reducedBouquetSuspensionHomeomorph
#check DaisyRips.meridianCircleHomotopy
#check DaisyRips.meridianCircleHomotopy_point
#check DaisyRips.meridianCircleHomotopy_upper
#check DaisyRips.sphereConeDiskHomeomorph
#check DaisyRips.circleDiskHomotopy_norm
#check DaisyRips.meridianThreeSphereHomotopy_preserves
#check DaisyRips.meridianThreeSphereFold_meridian
#check DaisyRips.sphereSuspensionMeridianHomotopy_meridian
#check DaisyRips.BasedHomotopyEquiv
#check DaisyRips.basedWedgeHomotopyEquiv
#check DaisyRips.sphereMeridianCollapseBasedHomotopyEquiv
#check DaisyRips.twoBouquetMeridianHomotopyData
#check DaisyRips.twoBouquetMeridianCollapseBasedHomotopyEquiv
#check DaisyRips.twoBouquetSuspensionBasedHomotopyEquiv
#check DaisyRips.sphereBouquetTwoSuspensionToThree
#check DaisyRips.sphereBouquetTwoSuspensionToThree_south
#check DaisyRips.sphereBouquetTwoSuspensionToThree_inv_point
#check DaisyRips.twoBouquetSuspension_leftHomotopy_south
#check DaisyRips.twoBouquetSuspension_rightHomotopy_point
#check DaisyRips.twoBouquetSuspensionModelHomotopyEquiv
#check DaisyRips.twoBouquetSuspensionModelHomotopyEquiv_south
noncomputable example (n : ℕ) :
    ContinuousMap.HomotopyEquiv (DaisyRips.ConeSuspension (DaisyRips.SphereBouquetTwo n))
      (DaisyRips.SphereBouquetThree n) := DaisyRips.sphereBouquetTwoSuspensionToThree n
noncomputable example (n : ℕ) {A : Type*} [TopologicalSpace A]
    (e : ContinuousMap.HomotopyEquiv A (DaisyRips.SphereBouquetTwo n)) :
    ContinuousMap.HomotopyEquiv (DaisyRips.ConeSuspension A) (DaisyRips.SphereBouquetThree n) :=
  DaisyRips.twoBouquetSuspensionModelHomotopyEquiv n e
noncomputable example :
    ContinuousMap.HomotopyEquiv (DaisyRips.ConeSuspension (DaisyRips.SphereBouquetTwo 2))
      (DaisyRips.SphereBouquetThree 2) := DaisyRips.sphereBouquetTwoSuspensionToThree 2

-- Old-target transport and actual model closure, with original premises exposed.
#check DaisyRips.homotopyEquivOfAdjacentComposites
#check DaisyRips.mappingConeTargetMap
#check DaisyRips.mappingConeTargetTriangleHomotopy
#check DaisyRips.mappingConeTargetHomotopyEquiv
#check DaisyRips.mappingConeTargetHomotopyEquiv_old
#check DaisyRips.nullhomotopyToPoint
#check DaisyRips.pointedWedgeSuspensionOldTargetEquiv
#check DaisyRips.pointedWedgeSuspensionOldTargetEquiv_old
#check DaisyRips.mappingConeBouquetModelEquiv
#check DaisyRips.mappingConeBouquetModelEquiv_old
#check DaisyRips.graphAttachmentBouquetModelEquiv
#check DaisyRips.graphAttachmentBouquetModelEquiv_old
#check DaisyRips.graphAttachment_hasSphereBouquetModel
example {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (hG : DaisyRips.HasHomotopyModel DaisyRips.SphereBouquetThree (DaisyRips.cliqueComplex G))
    (hN : DaisyRips.HasHomotopyModel DaisyRips.SphereBouquetTwo (DaisyRips.cliqueComplex (G.induce N)))
    (h : DaisyRips.ModelMapsNull DaisyRips.SphereBouquetTwo DaisyRips.SphereBouquetThree) :
    DaisyRips.HasHomotopyModel DaisyRips.SphereBouquetThree
      (DaisyRips.cliqueComplex (DaisyRips.attachVertexGraph G N)) :=
  DaisyRips.graphAttachment_hasSphereBouquetModel G N hG hN h

-- Constructive geometry and actual positive model benchmarks.
#check DaisyRips.crossPolytopeSphereHomeomorph
#check DaisyRips.k4LineCliqueOneBouquetHomeomorph
#check DaisyRips.starConeRelativeHomotopyEquiv_nonempty
#check DaisyRips.rootStarCornerHomeomorph
#check DaisyRips.rootTriangleHomeomorph
#check DaisyRips.lineToTwoSkeletonMap
#check DaisyRips.twoSkeletonToLineMap
#check DaisyRips.lineSkeletonSourceHomotopy
#check DaisyRips.lineSkeletonTargetHomotopy
#check DaisyRips.lineCliqueTwoSkeletonHomotopyEquiv
#check DaisyRips.connectedLineCliqueTwoSkeletonHomotopyEquiv
#check DaisyRips.chordlessCycleEmbedding
#check DaisyRips.IsChordal.minimalSeparator_isClique
#check DaisyRips.oneSphereMeridianHomotopyData
noncomputable example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) (he : G.edgeSet.Nonempty) :
    ContinuousMap.HomotopyEquiv
      (DaisyRips.geometricRealization (DaisyRips.cliqueComplex G.lineGraph))
      (DaisyRips.geometricRealization (DaisyRips.cliqueSkeleton G 2)) :=
  DaisyRips.connectedLineCliqueTwoSkeletonHomotopyEquiv G hc he

-- Final concrete chordal theorem: actual graph premises only.
#check DaisyRips.IsChordal.hasPerfectEliminationRank
#check DaisyRips.isChordal_iff_hasPerfectEliminationRank
#check DaisyRips.edgeSubdivisionHomeomorph
#check DaisyRips.subdivisionStarContraction
#check DaisyRips.completeRootOneSkeleton_hasCircleBouquetModel
#check DaisyRips.completeGraphOneSkeleton_hasCircleBouquetModel
#check DaisyRips.complexIntervalConeHomeomorph
#check DaisyRips.twoSkeletonAttachmentMappingConeHomeomorph
#check DaisyRips.twoSkeletonNeighborConeHomotopy
#check DaisyRips.twoSkeletonNeighborInclusion_nullhomotopic_of_clique
#check DaisyRips.mappingConeTwoBouquetModelEquiv
#check DaisyRips.sphereBouquetOneSuspensionToTwo
#check DaisyRips.connectedChordalTwoSkeleton_hasSphereBouquetModel
#check DaisyRips.chordalLineGraphSphereBouquetTwo
#check DaisyRips.earlierLink_hasSphereBouquetTwo
open scoped Classical in
example {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (hch : DaisyRips.IsChordal G) (he : G.edgeSet.Nonempty) :
    DaisyRips.HasHomotopyModel DaisyRips.SphereBouquetTwo (DaisyRips.cliqueComplex G.lineGraph) := by
  classical
  exact DaisyRips.chordalLineGraphSphereBouquetTwo G hc hch he
example {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)} {S : Finset α}
    (hd : DaisyRips.DownClosed D) (hS : S∈D) (hne : S.Nonempty) :
    DaisyRips.HasHomotopyModel DaisyRips.SphereBouquetTwo (DaisyRips.earlierLinkComplex D S) :=
  DaisyRips.earlierLink_hasSphereBouquetTwo hd hS hne

-- Every public named declaration and constructor in the seven new modules.
#print axioms DaisyRips.scaleTwoRipsGraph
#print axioms DaisyRips.scaleTwoRipsComplex
#print axioms DaisyRips.hasTopIn_symmDiff_iff_colex_lt
#print axioms DaisyRips.downClosed_delete_colex_greatest
#print axioms DaisyRips.colex_lt_of_greatest_of_ne
#print axioms DaisyRips.scaleTwoRipsDeleteIso
#print axioms DaisyRips.scaleTwoEarlierNeighborVertex
#print axioms DaisyRips.scaleTwoEarlierNeighborIso
#print axioms DaisyRips.downset_delete_ncard_lt
#print axioms DaisyRips.scaleTwoRips_hasSphereBouquetModel_of_modelMapsNull
#print axioms DaisyRips.scaleTwoRips_hasSphereBouquetModel
#print axioms DaisyRips.finiteDownset_scaleTwoRips_hasSphereBouquetModel
#print axioms DaisyRips.twoSphere_threeSphere_fixedNullhomotopy
#print axioms DaisyRips.twoSphere_threeBouquet_fixedNullhomotopy
#print axioms DaisyRips.twoBouquet_threeBouquet_based_fixedNullhomotopy
#print axioms DaisyRips.twoBouquet_threeBouquet_nullhomotopic
#print axioms DaisyRips.concreteSphereBouquet_modelMapsNull
#print axioms DaisyRips.concreteSphereBouquet_localTopologyPackage
#print axioms DaisyRips.FixedPointNullhomotopy
#print axioms DaisyRips.FixedPointNullhomotopy.mk
#print axioms DaisyRips.FixedPointNullhomotopy.toNullhomotopic
#print axioms DaisyRips.fixedPointNullhomotopy_prepend
#print axioms DaisyRips.sphereMap_fixedNullhomotopy_of_omitted
#print axioms DaisyRips.pointedWedgeProjectionLeft
#print axioms DaisyRips.pointedWedgeProjectionRight
#print axioms DaisyRips.pointedWedgeProjectionLeft_point
#print axioms DaisyRips.pointedWedgeProjectionRight_point
#print axioms DaisyRips.fixedPointNullhomotopy_targetWedge
#print axioms DaisyRips.fixedPointNullhomotopy_sourceWedge
#print axioms DaisyRips.sphereBouquet_target_fixedNullhomotopy
#print axioms DaisyRips.sphereBouquet_source_fixedNullhomotopy
#print axioms DaisyRips.PuncturedSphere
#print axioms DaisyRips.puncturedSphereHomeomorph
#print axioms DaisyRips.puncturedSphereContraction
#print axioms DaisyRips.puncturedSphereContraction_point
#print axioms DaisyRips.sphereMap_nullhomotopic_of_omitted_point
#print axioms DaisyRips.TwoSphereStereoPlane
#print axioms DaisyRips.twoSphereStereoInverse
#print axioms DaisyRips.twoSphereStereoInverse_contMDiff
#print axioms DaisyRips.twoSphereStereoInverse_preimage
#print axioms DaisyRips.twoSphereStereoPlane_finrank
#print axioms DaisyRips.smoothTwoSphere_range_dimH_le_two
#print axioms DaisyRips.smoothTwoSphere_family_dimH_le_two
#print axioms DaisyRips.smoothTwoSphere_family_dense_compl_range
#print axioms DaisyRips.sphereThreeTailLinear
#print axioms DaisyRips.sphereThreeTailLinear_apply
#print axioms DaisyRips.sphereThreeTail
#print axioms DaisyRips.sphereThreeTail_contMDiff
#print axioms DaisyRips.sphereThreeTail_basepoint
#print axioms DaisyRips.sphereThreePointFromTail
#print axioms DaisyRips.sphereThreePointFromTail_tail
#print axioms DaisyRips.smoothThreeSphere_family_exists_avoided_point
#print axioms DaisyRips.sphere_norm
#print axioms DaisyRips.sphereNormalize
#print axioms DaisyRips.sphereNormalize_sphere
#print axioms DaisyRips.sphereInterpolation_ne_zero
#print axioms DaisyRips.contMDiff_sphereNormalize
#print axioms DaisyRips.contMDiff_sphereNormalize_fromSphere
#print axioms DaisyRips.continuousSphereNormalize
#print axioms DaisyRips.sphereApproximationHomotopy
#print axioms DaisyRips.sphereApproximationHomotopy_fixed
#print axioms DaisyRips.sphereTranslated_smoothApprox
#print axioms DaisyRips.sphereTranslated_smoothApprox_fromSphere
#print axioms DaisyRips.sphere_exists_smoothApproximation
#print axioms DaisyRips.sphere_exists_smoothApproximation_fromSphere
#print axioms DaisyRips.BasedPointFoldData
#print axioms DaisyRips.BasedPointFoldData.mk
#print axioms DaisyRips.sphereLinearIsometryHomeomorph
#print axioms DaisyRips.threeSphereSpatial
#print axioms DaisyRips.threeSphereSpatialAxis
#print axioms DaisyRips.threeSphereSpatial_zero
#print axioms DaisyRips.threeSphereSpatialAxis_zero
#print axioms DaisyRips.threeSphereSpatialAxis_norm
#print axioms DaisyRips.threeSpherePointReflection
#print axioms DaisyRips.threeSpherePointReflection_spatial
#print axioms DaisyRips.threeSpherePointReflection_axis
#print axioms DaisyRips.threeSpherePointReflection_apply
#print axioms DaisyRips.threeSpherePointRotation
#print axioms DaisyRips.threeSpherePointRotation_basepoint
#print axioms DaisyRips.threeSpherePointRotation_mem_meridian
#print axioms DaisyRips.threeSpherePointFold
#print axioms DaisyRips.BasedPointFoldData.wedgeLeft
#print axioms DaisyRips.BasedPointFoldData.wedgeRight
#print axioms DaisyRips.sphereBouquetThreePointFold_nonempty
#print axioms DaisyRips.sphereBouquetThreePointFold

-- Actual all-count, unbased map nullhomotopy and concrete local package.
#check DaisyRips.sphere_exists_smoothApproximation
#check DaisyRips.smoothThreeSphere_family_exists_avoided_point
#check DaisyRips.sphereBouquetThreePointFold
#check DaisyRips.twoSphere_threeSphere_fixedNullhomotopy
#check DaisyRips.twoBouquet_threeBouquet_nullhomotopic
#check DaisyRips.concreteSphereBouquet_modelMapsNull
#check DaisyRips.concreteSphereBouquet_localTopologyPackage
example (m n : ℕ)
    (f : ContinuousMap (DaisyRips.SphereBouquetTwo m) (DaisyRips.SphereBouquetThree n)) :
    f.Nullhomotopic := DaisyRips.concreteSphereBouquet_modelMapsNull m n f

-- Actual global finite-downset theorem, without a topology package premise.
#check DaisyRips.scaleTwoRips_hasSphereBouquetModel
#check DaisyRips.finiteDownset_scaleTwoRips_hasSphereBouquetModel
example {α : Type*} [Finite α] [DecidableEq α] {D : Set (Finset α)}
    (hD : DaisyRips.DownClosed D) (hne : D.Nonempty) :
    DaisyRips.HasHomotopyModel DaisyRips.SphereBouquetThree (DaisyRips.scaleTwoRipsComplex D) :=
  DaisyRips.finiteDownset_scaleTwoRips_hasSphereBouquetModel hD hne

-- Complete public named declaration audit for the twelve new count modules.
#print axioms DaisyRips.graphTwoEuler_simplicial_delete
#print axioms DaisyRips.connectedChordalTwoSkeleton_countedSphereModel
#print axioms DaisyRips.connectedChordal_graphTwoEuler_nonneg
#print axioms DaisyRips.chordalLineGraph_countedSphereModel
#print axioms DaisyRips.earlierLink_countedSphereModel
#print axioms DaisyRips.subdivisionStage_countedCircleModel
#print axioms DaisyRips.completeRootOneSkeleton_countedCircleModel
#print axioms DaisyRips.completeGraphOneSkeleton_countedCircleModel
#print axioms DaisyRips.scaleTwoRips_countedSphereModel
#print axioms DaisyRips.scaleTwoRips_faceObstructionSphereModel
#print axioms DaisyRips.scaleTwoRips_degreeThreeSphereModel
#print axioms DaisyRips.scaleTwoRips_degreeFourSphereModel
#print axioms DaisyRips.scaleTwoRips_minimalNonfaces_degreeThreeSphereModel
#print axioms DaisyRips.scaleTwoRips_minimalNonfaces_degreeFourSphereModel
#print axioms DaisyRips.scaleTwoRips_graphIndependenceSphereModel
#print axioms DaisyRips.activeAuxCoreSet
#print axioms DaisyRips.auxCore_isClique
#print axioms DaisyRips.auxCore_compl_isIndepSet
#print axioms DaisyRips.activeAuxOutsideEquiv
#print axioms DaisyRips.activeAux_outside_weighted_sum
#print axioms DaisyRips.activeAux_graphTwoEuler_eq_explicitLocalSphereCount
#print axioms DaisyRips.activeAux_graphTwoSphereCount_eq_explicitLocalSphereCount
#print axioms DaisyRips.graphEdgeCount
#print axioms DaisyRips.graphCliqueCount
#print axioms DaisyRips.graphEdgeCount_eq_card
#print axioms DaisyRips.graphCliqueCount_eq_card
#print axioms DaisyRips.graphTriangleCount
#print axioms DaisyRips.graphTwoEuler
#print axioms DaisyRips.graphTwoSphereCount
#print axioms DaisyRips.graphCliqueCount_induce
#print axioms DaisyRips.graphCliqueCount_top
#print axioms DaisyRips.graphCliqueCount_two
#print axioms DaisyRips.graphCliqueCount_containing_vertex
#print axioms DaisyRips.graphCliqueCount_delete
#print axioms DaisyRips.graphCliqueCount_one
#print axioms DaisyRips.graphCliqueCount_le_choose
#print axioms DaisyRips.graphEdgeCount_top
#print axioms DaisyRips.graphVertexCount_delete
#print axioms DaisyRips.graphCliqueCount_simplicial_delete
#print axioms DaisyRips.graphEdgeCount_delete
#print axioms DaisyRips.graphTriangleCount_simplicial_delete
#print axioms DaisyRips.graphTwoEuler_of_subsingleton
#print axioms DaisyRips.auxGraph_adj_outside_iff_eligibleSwap
#print axioms DaisyRips.some_mem_auxSupport_iff_eligibleSwapCount_pos
#print axioms DaisyRips.coreSet_subset_auxSupport
#print axioms DaisyRips.activeAuxCoreEquiv
#print axioms DaisyRips.activeAuxCore_card
#print axioms DaisyRips.activeAuxOutsideNeighborEquiv
#print axioms DaisyRips.activeAuxOutside_neighbor_card
#print axioms DaisyRips.IsMinimalNonface
#print axioms DaisyRips.MinimalNonfaceSizeBound
#print axioms DaisyRips.exists_minimalNonface_subset
#print axioms DaisyRips.MinimalNonfaceSizeBound.smallNonfaceWitnesses
#print axioms DaisyRips.SmallNonfaceWitnesses.minimalNonfaceSizeBound
#print axioms DaisyRips.minimalNonfaceSizeBound_iff_smallNonfaceWitnesses
#print axioms DaisyRips.SmallNonfaceWitnesses.mono
#print axioms DaisyRips.illegalInsertionObstructionCount_eq_zero_of_minimal_nonfaces
#print axioms DaisyRips.explicitGlobalSphereCount_eq_faceSize_of_minimal_nonfaces_degree_three
#print axioms DaisyRips.explicitGlobalSphereCount_eq_degree_four_of_minimal_nonfaces
#print axioms DaisyRips.graphIndependenceFamily
#print axioms DaisyRips.graphIndependenceFamily_downClosed
#print axioms DaisyRips.graphIndependenceFamily_small_nonfaces
#print axioms DaisyRips.graphIndependenceFamily_minimal_nonfaces
#print axioms DaisyRips.explicitGlobalSphereCount_graphIndependenceFamily
#print axioms DaisyRips.subdivisionNonstarEdges_card_eq_graphEdgeCount
#print axioms DaisyRips.subdivisionNonstarEdges_card_of_complete
#print axioms DaisyRips.SmallNonfaceWitnesses
#print axioms DaisyRips.eligibleSwapCount_lt_of_small_nonfaces
#print axioms DaisyRips.illegalInsertionObstructionCount_eq_zero_of_small_nonfaces
#print axioms DaisyRips.illegalInsertionWeightedCount_eq_zero_of_degree_three
#print axioms DaisyRips.explicitGlobalSphereCount_eq_faceSize_of_degree_three
#print axioms DaisyRips.illegalInsertionWeightedCount_eq_degree_four_correction
#print axioms DaisyRips.explicitGlobalSphereCount_eq_degree_four_correction
#print axioms DaisyRips.sphereCount_core_euler_identity
#print axioms DaisyRips.sphereCount_outside_euler_identity
#print axioms DaisyRips.sphereCount_split_euler_identity
#print axioms DaisyRips.sphereCount_nonempty_core_identity
#print axioms DaisyRips.eligibleSwapIndices
#print axioms DaisyRips.eligibleSwapCount
#print axioms DaisyRips.mem_eligibleSwapIndices
#print axioms DaisyRips.eligibleSwapCount_le_card
#print axioms DaisyRips.explicitLocalSphereCount
#print axioms DaisyRips.explicitGlobalSphereCount
#print axioms DaisyRips.eligibleSwapCount_empty
#print axioms DaisyRips.explicitLocalSphereCount_empty
#print axioms DaisyRips.eligibleSwapIndices_of_legal
#print axioms DaisyRips.eligibleSwapCount_of_legal
#print axioms DaisyRips.sum_choose_higher_count_sub_one
#print axioms DaisyRips.outsideInsertionPairs
#print axioms DaisyRips.legalInsertionPairs
#print axioms DaisyRips.illegalInsertionPairs
#print axioms DaisyRips.markedFacePairs
#print axioms DaisyRips.mem_outsideInsertionPairs
#print axioms DaisyRips.mem_legalInsertionPairs
#print axioms DaisyRips.mem_illegalInsertionPairs
#print axioms DaisyRips.mem_markedFacePairs
#print axioms DaisyRips.sum_outsideInsertionPairs
#print axioms DaisyRips.sum_markedFacePairs
#print axioms DaisyRips.legalInsertion_weighted_reindex
#print axioms DaisyRips.legalInsertion_weighted_sum
#print axioms DaisyRips.faceSizeSphereCount
#print axioms DaisyRips.illegalInsertionWeightedCount
#print axioms DaisyRips.explicitGlobalSphereCount_eq_faceSize_add_illegal
#print axioms DaisyRips.illegalInsertionObstructionCount
#print axioms DaisyRips.illegalInsertion_weighted_histogram
#print axioms DaisyRips.insertionWeight_eq_zero_of_le_two
#print axioms DaisyRips.illegalInsertion_weighted_histogram_from_three
#print axioms DaisyRips.explicitGlobalSphereCount_eq_faceSize_add_obstructions
#print axioms DaisyRips.eligibleReplacement_colex_lt
#print axioms DaisyRips.eligibleSwapIndices_delete_colex_greatest
#print axioms DaisyRips.eligibleSwapCount_delete_colex_greatest
#print axioms DaisyRips.explicitLocalSphereCount_delete_colex_greatest
#print axioms DaisyRips.explicitGlobalSphereCount_delete_colex_greatest
#print axioms DaisyRips.split_clique_outside_card_le_one
#print axioms DaisyRips.split_clique_indicator_sum
#print axioms DaisyRips.graphCliqueCount_split_decomposition
#print axioms DaisyRips.split_outside_neighbor_subset_core
#print axioms DaisyRips.induce_eq_top_of_isClique
#print axioms DaisyRips.graphCliqueCount_split
#print axioms DaisyRips.graphEdgeCount_split
#print axioms DaisyRips.graphTriangleCount_split
#print axioms DaisyRips.split_vertex_card_partition
#print axioms DaisyRips.graphTwoEuler_split

-- Actual independently defined graph/local/global count formulas.
#print DaisyRips.graphTwoEuler
#check DaisyRips.graphCliqueCount_delete
#check DaisyRips.graphTwoEuler_split
#check DaisyRips.activeAux_graphTwoEuler_eq_explicitLocalSphereCount
#check DaisyRips.explicitGlobalSphereCount_eq_faceSize_add_obstructions
#check DaisyRips.minimalNonfaceSizeBound_iff_smallNonfaceWitnesses
#check DaisyRips.illegalInsertionObstructionCount_eq_zero_of_minimal_nonfaces

-- Actual topology/count bridges: no model/count/Euler/homology premise.
#check DaisyRips.completeGraphOneSkeleton_countedCircleModel
#check DaisyRips.connectedChordalTwoSkeleton_countedSphereModel
#check DaisyRips.chordalLineGraph_countedSphereModel
#check DaisyRips.earlierLink_countedSphereModel
#check DaisyRips.scaleTwoRips_countedSphereModel
#check DaisyRips.scaleTwoRips_faceObstructionSphereModel
#check DaisyRips.scaleTwoRips_minimalNonfaces_degreeThreeSphereModel
#check DaisyRips.scaleTwoRips_minimalNonfaces_degreeFourSphereModel
#check DaisyRips.scaleTwoRips_graphIndependenceSphereModel
example {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DaisyRips.DownClosed D) (hne : D.Nonempty) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex D))
      (DaisyRips.SphereBouquetThree (DaisyRips.explicitGlobalSphereCount D))) :=
  DaisyRips.scaleTwoRips_countedSphereModel hD hne
example {α : Type*} [LinearOrder α] [Fintype α] (G : SimpleGraph α) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex (DaisyRips.graphIndependenceFamily G)))
      (DaisyRips.SphereBouquetThree (DaisyRips.faceSizeSphereCount (DaisyRips.graphIndependenceFamily G)))) :=
  DaisyRips.scaleTwoRips_graphIndependenceSphereModel G

-- Complete public declaration audit for the three polynomial presentation modules.
#print axioms DaisyRips.explicitGlobalSphereCount_eq_polynomial_add_obstructions
#print axioms DaisyRips.explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_three
#print axioms DaisyRips.explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_four
#print axioms DaisyRips.explicitGlobalSphereCount_graphIndependence_eq_polynomial
#print axioms DaisyRips.scaleTwoRips_polynomialObstructionSphereModel
#print axioms DaisyRips.scaleTwoRips_degreeThreePolynomialSphereModel
#print axioms DaisyRips.scaleTwoRips_degreeFourPolynomialSphereModel
#print axioms DaisyRips.scaleTwoRips_graphIndependencePolynomialSphereModel
#print axioms DaisyRips.faceEnumerator
#print axioms DaisyRips.faceEnumerator_eval_one
#print axioms DaisyRips.faceEnumerator_eval_zero
#print axioms DaisyRips.faceEnumerator_iterate_derivative_eval_one
#print axioms DaisyRips.faceEnumerator_derivative_eval_one
#print axioms DaisyRips.faceEnumerator_second_derivative_eval_one
#print axioms DaisyRips.faceEnumerator_third_derivative_eval_one
#print axioms DaisyRips.faceSpherePolynomialValue
#print axioms DaisyRips.faceSizeSphereCount_eq_faceSpherePolynomialValue_general
#print axioms DaisyRips.faceSizeSphereCount_eq_faceSpherePolynomialValue
#print axioms DaisyRips.faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed
#print axioms DaisyRips.explicitGlobalSphereCount_eq_polynomial_add_illegal_general
#print axioms DaisyRips.explicitGlobalSphereCount_eq_polynomial_add_illegal
#print axioms DaisyRips.sphereCount_weight_binomial
#print axioms DaisyRips.sphereCount_weight_descFactorial
#print axioms DaisyRips.sphereCount_weight_descFactorial_all

-- Actual face polynomial, its formal derivatives and exact rational count.
#print DaisyRips.faceEnumerator
#print DaisyRips.faceSpherePolynomialValue
#check DaisyRips.faceEnumerator_eval_zero
#check DaisyRips.faceEnumerator_iterate_derivative_eval_one
#check DaisyRips.faceSizeSphereCount_eq_faceSpherePolynomialValue_general
#check DaisyRips.faceSizeSphereCount_eq_faceSpherePolynomialValue_of_downClosed
#check DaisyRips.explicitGlobalSphereCount_eq_polynomial_add_obstructions
#check DaisyRips.explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_three
#check DaisyRips.scaleTwoRips_polynomialObstructionSphereModel
#check DaisyRips.scaleTwoRips_degreeThreePolynomialSphereModel
#check DaisyRips.scaleTwoRips_degreeFourPolynomialSphereModel
#check DaisyRips.scaleTwoRips_graphIndependencePolynomialSphereModel
example {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DaisyRips.DownClosed D) (hne : D.Nonempty) (hmin : DaisyRips.MinimalNonfaceSizeBound D 3) :
    ∃ b : ℕ,(b : ℚ)=DaisyRips.faceSpherePolynomialValue (DaisyRips.faceEnumerator D) ∧
      Nonempty (ContinuousMap.HomotopyEquiv
        (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex D))
        (DaisyRips.SphereBouquetThree b)) :=
  DaisyRips.scaleTwoRips_degreeThreePolynomialSphereModel hD hne hmin
example {α : Type*} [LinearOrder α] [Fintype α] (G : SimpleGraph α) :
    ∃ b : ℕ,(b : ℚ)=DaisyRips.faceSpherePolynomialValue
        (DaisyRips.faceEnumerator (DaisyRips.graphIndependenceFamily G)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv
        (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex (DaisyRips.graphIndependenceFamily G)))
        (DaisyRips.SphereBouquetThree b)) :=
  DaisyRips.scaleTwoRips_graphIndependencePolynomialSphereModel G

-- Every public named declaration of the actual singular homology bridge and integral models.
#print axioms DaisyRips.integralSingularHomology
#print axioms DaisyRips.integralSingularHomologyIso
#print axioms DaisyRips.integralSingularHomology_rank_eq_of_homotopyEquiv
#print axioms DaisyRips.integralSingularHomologyZeroIsoInt
#print axioms DaisyRips.integralSingularHomologyZero_rank
#print axioms DaisyRips.integralSingularHomologyZero_finrank
#print axioms DaisyRips.isZero_integralSingularHomology_of_contractible
#print axioms DaisyRips.integralSingularHomology_rank_of_contractible
#print axioms DaisyRips.scaleTwoRips_integralSingularHomologyIso
#print axioms DaisyRips.scaleTwoRips_integralSingularHomology_rank_eq
#print axioms DaisyRips.scaleTwoRips_integralSingularHomologyZeroIsoInt
#print axioms DaisyRips.scaleTwoRips_integralSingularHomologyZero_rank
#print axioms DaisyRips.scaleTwoRips_integralSingularHomologyZero_finrank
#print axioms DaisyRips.scaleTwoRips_contractible_of_count_zero
#print axioms DaisyRips.scaleTwoRips_positive_integralSingularHomology_isZero_of_count_zero
#print axioms DaisyRips.scaleTwoRips_positive_integralSingularHomology_rank_zero_of_count_zero
#print axioms DaisyRips.earlierLink_integralSingularHomologyIso
#print axioms DaisyRips.earlierLink_integralSingularHomologyZeroIsoInt
#print axioms DaisyRips.scaleTwoRips_contractible_of_degreeThree_polynomial_zero
#print axioms DaisyRips.scaleTwoRips_positive_integralSingularHomology_isZero_of_degreeThree_polynomial_zero
#print axioms DaisyRips.singularChainHomotopyEquivOfHomotopyEquiv
#print axioms DaisyRips.singularHomologyIsoOfHomotopyEquiv
#print axioms DaisyRips.isZero_singularHomology_of_contractible
#print axioms DaisyRips.singularHomologyZeroIsoOfPathConnected

-- Genuine library singular homology, exact integral coefficients and no sphere-homology premise.
noncomputable section
#print DaisyRips.integralSingularHomology
#check DaisyRips.singularChainHomotopyEquivOfHomotopyEquiv
#check DaisyRips.singularHomologyIsoOfHomotopyEquiv
#check DaisyRips.isZero_singularHomology_of_contractible
#check DaisyRips.singularHomologyZeroIsoOfPathConnected
#check DaisyRips.scaleTwoRips_integralSingularHomologyIso
#check DaisyRips.scaleTwoRips_integralSingularHomologyZeroIsoInt
#check DaisyRips.scaleTwoRips_integralSingularHomologyZero_rank
#check DaisyRips.scaleTwoRips_integralSingularHomologyZero_finrank
#check DaisyRips.scaleTwoRips_contractible_of_count_zero
#check DaisyRips.scaleTwoRips_positive_integralSingularHomology_isZero_of_count_zero
#check DaisyRips.scaleTwoRips_positive_integralSingularHomology_rank_zero_of_count_zero
#check DaisyRips.earlierLink_integralSingularHomologyIso
#check DaisyRips.earlierLink_integralSingularHomologyZeroIsoInt
#check DaisyRips.scaleTwoRips_positive_integralSingularHomology_isZero_of_degreeThree_polynomial_zero
example {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DaisyRips.DownClosed D) (hne : D.Nonempty) :
    CategoryTheory.Iso
      (DaisyRips.integralSingularHomology 0
        (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex D)))
      (ModuleCat.of ℤ ℤ) :=
  DaisyRips.scaleTwoRips_integralSingularHomologyZeroIsoInt hD hne
example {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DaisyRips.DownClosed D) (hne : D.Nonempty)
    (hzero : DaisyRips.explicitGlobalSphereCount D = 0) :
    CategoryTheory.Limits.IsZero
      (DaisyRips.integralSingularHomology 3
        (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex D))) :=
  DaisyRips.scaleTwoRips_positive_integralSingularHomology_isZero_of_count_zero
    hD hne hzero 3 (by decide)
example {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DaisyRips.DownClosed D) (hne : D.Nonempty) :
    Module.rank ℤ (DaisyRips.integralSingularHomology 0
      (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex D))) = 1 :=
  DaisyRips.scaleTwoRips_integralSingularHomologyZero_rank hD hne
example {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DaisyRips.DownClosed D) (hne : D.Nonempty)
    (hmin : DaisyRips.MinimalNonfaceSizeBound D 3)
    (hphi : DaisyRips.faceSpherePolynomialValue (DaisyRips.faceEnumerator D) = 0) :
    CategoryTheory.Limits.IsZero
      (DaisyRips.integralSingularHomology 3
        (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex D))) :=
  DaisyRips.scaleTwoRips_positive_integralSingularHomology_isZero_of_degreeThree_polynomial_zero
    hD hne hmin hphi 3 (by decide)

end

-- Every public source declaration and generated reassoc lemma in the two chain-foundation modules.
#print axioms DaisyRips.boundaryNondegenerateEquiv
#print axioms DaisyRips.boundaryNondegenerate_natCard
#print axioms DaisyRips.normalizedChainBasisIso
#print axioms DaisyRips.normalizedChainsDesc
#print axioms DaisyRips.normalizedChainsDesc_ι
#print axioms DaisyRips.simplexNormalizedTopIso
#print axioms DaisyRips.boundaryNormalizedChains_isZero
#print axioms DaisyRips.boundaryNormalizedInclusionInverse
#print axioms DaisyRips.boundaryNormalizedInclusionIso
#print axioms DaisyRips.boundaryNormalizedInclusionIso_hom
#print axioms DaisyRips.singularSubset
#print axioms DaisyRips.singularSubset_mem
#print axioms DaisyRips.singularSubset_mono
#print axioms DaisyRips.singularSubset_inter
#print axioms DaisyRips.singularSubset_univ
#print axioms DaisyRips.smallSingularSubset
#print axioms DaisyRips.smallSingularSubset_mem
#print axioms DaisyRips.smallSingularSubset_le_union
#print axioms DaisyRips.singularSubsetIso
#print axioms DaisyRips.simplicialChains_preservePushouts
#print axioms DaisyRips.subcomplexUnion_chainPushout
#print axioms DaisyRips.singularSubsetChainIso
#print axioms DaisyRips.smallSingularChainComplex
#print axioms DaisyRips.smallSingularToAll
#print axioms DaisyRips.smallSingularToAll_mono
#print axioms DaisyRips.subcomplexUnion_chainShortComplex
#print axioms DaisyRips.subcomplexUnion_chainShortExact
#print axioms DaisyRips.smallSingular_chainShortComplex
#print axioms DaisyRips.smallSingular_chainShortExact
#print axioms DaisyRips.smallSingularIntersectionChainIso
#print axioms DaisyRips.smallSingularCoverMiddleIso
#print axioms DaisyRips.smallSingularCoverTerminalIso
#print axioms DaisyRips.smallSingularCoverChainSequence
#print axioms DaisyRips.smallSingularCoverChainSequenceIso
#print axioms DaisyRips.smallSingularCoverChainSequence_shortExact
#print axioms DaisyRips.smallSingularCoverMiddleHomologyIso
#print axioms DaisyRips.smallSingularCoverConnecting
#print axioms DaisyRips.smallSingularCoverConnecting_comp
#print axioms DaisyRips.comp_smallSingularCoverConnecting
#print axioms DaisyRips.smallSingularCover_exactAtIntersection
#print axioms DaisyRips.smallSingularCover_exactAtSmall
#print axioms DaisyRips.smallSingularCover_homologyExact
#print axioms DaisyRips.normalizedChainsDesc_ι_assoc
#print axioms DaisyRips.smallSingularCoverConnecting_comp_assoc
#print axioms DaisyRips.comp_smallSingularCoverConnecting_assoc

noncomputable section
#check DaisyRips.boundaryNondegenerateEquiv
#check DaisyRips.boundaryNondegenerate_natCard
#check DaisyRips.normalizedChainBasisIso
#check DaisyRips.simplexNormalizedTopIso
#check DaisyRips.boundaryNormalizedChains_isZero
#check DaisyRips.boundaryNormalizedInclusionIso
#check DaisyRips.boundaryNormalizedInclusionIso_hom
#check DaisyRips.singularSubsetIso
#check DaisyRips.simplicialChains_preservePushouts
#check DaisyRips.smallSingularCoverChainSequence
#check DaisyRips.smallSingularCoverChainSequence_shortExact
#check DaisyRips.smallSingularCoverMiddleHomologyIso
#check DaisyRips.smallSingularCoverConnecting
#check DaisyRips.smallSingularCover_exactAtIntersection
#check DaisyRips.smallSingularCover_homologyExact
#check DaisyRips.smallSingularCover_exactAtSmall
#check DaisyRips.smallSingularToAll
#check DaisyRips.smallSingularToAll_mono
open scoped Simplicial in
example : Nat.card ((SSet.boundary.{0} 4 : SSet).nonDegenerate 3) = 5 := by
  simpa using DaisyRips.boundaryNondegenerate_natCard 4 3 (by decide)
open scoped Simplicial in
example : ((SSet.stdSimplex.{0}.obj (SimplexCategory.mk 4)).normalizedChainComplex
    (ModuleCat.of ℤ ℤ)).X 4 ≅ ModuleCat.of ℤ ℤ :=
  DaisyRips.simplexNormalizedTopIso (ModuleCat.of ℤ ℤ) 4
example (U V : Set (DaisyRips.SphereBouquetThree 1)) :
    (DaisyRips.smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ)
      (TopCat.of (DaisyRips.SphereBouquetThree 1)) U V).ShortExact :=
  DaisyRips.smallSingularCoverChainSequence_shortExact (ModuleCat.of ℤ ℤ) _ U V
example (U V : Set (DaisyRips.SphereBouquetThree 1)) :
    CategoryTheory.Mono (DaisyRips.smallSingularToAll (ModuleCat.of ℤ ℤ)
      (TopCat.of (DaisyRips.SphereBouquetThree 1)) U V) :=
  DaisyRips.smallSingularToAll_mono (ModuleCat.of ℤ ℤ) _ U V
end

-- Every public source declaration of actual relative normalization, quotient, contraction and boundary homology.
#print axioms DaisyRips.boundaryNormalizedQuotient
#print axioms DaisyRips.boundaryNormalizedQuotientComponentIso
#print axioms DaisyRips.boundaryNormalizedQuotient_isZero_below
#print axioms DaisyRips.boundaryNormalizedQuotient_isZero_above
#print axioms DaisyRips.boundaryNormalizedQuotientTopIso
#print axioms DaisyRips.boundaryNormalizedQuotient_isZero_of_ne
#print axioms DaisyRips.boundaryNormalizedQuotient_d_eq_zero
#print axioms DaisyRips.boundaryNormalizedQuotientDegreeIso
#print axioms DaisyRips.boundaryNormalizedQuotientIsoSingle
#print axioms DaisyRips.boundaryNormalizedQuotientHomologyIso
#print axioms DaisyRips.boundaryNormalizedQuotientHomology_isZero
#print axioms DaisyRips.simplexBoundary_relativeNormalizationIso
#print axioms DaisyRips.simplexBoundary_relativeHomologyTopIso
#print axioms DaisyRips.simplexBoundary_relativeHomology_isZero
#print axioms DaisyRips.simplexBoundary_positiveHomologyIsoRelative
#print axioms DaisyRips.simplexBoundary_topPositiveHomologyIso
#print axioms DaisyRips.simplexBoundary_positiveHomology_isZero
#print axioms DaisyRips.integralSimplexBoundaryRelativeHomology
#print axioms DaisyRips.integralSimplexBoundaryRelativeTopIso
#print axioms DaisyRips.integralSimplexBoundaryRelativeTop_rank
#print axioms DaisyRips.integralSimplexBoundaryRelativeTop_finrank
#print axioms DaisyRips.integralSimplexBoundaryRelative_isZero
#print axioms DaisyRips.integralSimplexBoundaryRelative_rank_zero
#print axioms DaisyRips.integralSimplicialBoundaryHomology
#print axioms DaisyRips.integralSimplicialBoundaryTopIso
#print axioms DaisyRips.integralSimplicialBoundaryTop_rank
#print axioms DaisyRips.integralSimplicialBoundaryTop_finrank
#print axioms DaisyRips.integralSimplicialBoundary_positive_isZero
#print axioms DaisyRips.integralSimplicialBoundary_positive_rank_zero
#print axioms DaisyRips.normalizedMap_fromNormalized
#print axioms DaisyRips.simplicialChainMap_mono
#print axioms DaisyRips.normalizedChainMap_mono
#print axioms DaisyRips.relativeNormalizedChainComplex
#print axioms DaisyRips.relativeNormalizedShortComplex
#print axioms DaisyRips.relativeNormalized_shortExact
#print axioms DaisyRips.relativeNormalizationDesc
#print axioms DaisyRips.relativeNormalizationMap
#print axioms DaisyRips.relativeNormalizationMap_π
#print axioms DaisyRips.relativeNormalizationDiagram
#print axioms DaisyRips.relativeNormalizationMap_quasiIso
#print axioms DaisyRips.relativeNormalizationHomologyIso
#print axioms DaisyRips.simplexChainHomotopyEquivSingleZero
#print axioms DaisyRips.simplexHomology_isZero

noncomputable section
#print DaisyRips.relativeNormalizedChainComplex
#print DaisyRips.integralSimplicialBoundaryHomology
#check DaisyRips.normalizedMap_fromNormalized
#check DaisyRips.normalizedChainMap_mono
#check DaisyRips.relativeNormalizationDesc
#check DaisyRips.relativeNormalizationMap_π
#check DaisyRips.relativeNormalizationMap_quasiIso
#check DaisyRips.relativeNormalizationHomologyIso
#check DaisyRips.boundaryNormalizedQuotientIsoSingle
#check DaisyRips.boundaryNormalizedQuotientHomologyIso
#check DaisyRips.simplexChainHomotopyEquivSingleZero
#check DaisyRips.simplexHomology_isZero
#check DaisyRips.simplexBoundary_relativeHomologyTopIso
#check DaisyRips.simplexBoundary_relativeHomology_isZero
#check DaisyRips.simplexBoundary_positiveHomologyIsoRelative
#check DaisyRips.simplexBoundary_topPositiveHomologyIso
#check DaisyRips.simplexBoundary_positiveHomology_isZero
#check DaisyRips.integralSimplexBoundaryRelativeTop_rank
#check DaisyRips.integralSimplicialBoundaryTop_rank
#check DaisyRips.integralSimplicialBoundary_positive_rank_zero
example (P : SSetPair.{0}) :
    QuasiIso (DaisyRips.relativeNormalizationMap (ModuleCat.of ℤ ℤ) P) :=
  DaisyRips.relativeNormalizationMap_quasiIso (ModuleCat.of ℤ ℤ) P
example : DaisyRips.integralSimplexBoundaryRelativeHomology 4 4 ≅ ModuleCat.of ℤ ℤ :=
  DaisyRips.integralSimplexBoundaryRelativeTopIso 4
example : DaisyRips.integralSimplicialBoundaryHomology 4 3 ≅ ModuleCat.of ℤ ℤ :=
  DaisyRips.integralSimplicialBoundaryTopIso 3 (by decide)
example : Module.rank ℤ (DaisyRips.integralSimplicialBoundaryHomology 4 3) = 1 :=
  DaisyRips.integralSimplicialBoundaryTop_rank 3 (by decide)
example : CategoryTheory.Limits.IsZero (DaisyRips.integralSimplicialBoundaryHomology 4 2) :=
  DaisyRips.integralSimplicialBoundary_positive_isZero 4 2 (by decide) (by decide)
end

-- Every public new source declaration, structure constructor and structure projection.
#print axioms DaisyRips.simplexFirstVertexEdge
#print axioms DaisyRips.simplex_isConnected
#print axioms DaisyRips.simplicialH0Generator
#print axioms DaisyRips.simplicialH0Generator_augmentation
#print axioms DaisyRips.simplicialH0Generator_naturality
#print axioms DaisyRips.simplicialH0_hom_ext
#print axioms DaisyRips.simplicialH0_augmentation_naturality
#print axioms DaisyRips.finiteStdSimplex_contractible
#print axioms DaisyRips.topologicalSimplex_contractible
#print axioms DaisyRips.simplexSingularComparison
#print axioms DaisyRips.simplexSingularComparison_quasiIso
#print axioms DaisyRips.simplexSingularComparisonHomologyIso
#print axioms DaisyRips.realizationSingularComparison
#print axioms DaisyRips.realizationSingularComparison_naturality
#print axioms DaisyRips.realizationSimplexComparison_factor
#print axioms DaisyRips.realizationSimplexComparison_quasiIso
#print axioms DaisyRips.realizationSimplexComparisonHomologyIso
#print axioms DaisyRips.PointedSimplicialModel
#print axioms DaisyRips.PointedSimplicialModel.mk
#print axioms DaisyRips.simplicialBoundaryFourPoint
#print axioms DaisyRips.simplicialThreeBouquetModel
#print axioms DaisyRips.SimplicialThreeBouquet
#print axioms DaisyRips.simplicialThreeBouquet_homology_isZero
#print axioms DaisyRips.integralSimplicialThreeBouquetH3
#print axioms DaisyRips.integralFinFunctionSuccIso
#print axioms DaisyRips.simplicialThreeBouquet_integralH3Iso
#print axioms DaisyRips.simplicialThreeBouquet_integralH3_rank
#print axioms DaisyRips.simplicialThreeBouquet_integralH3_finrank
#print axioms DaisyRips.simplicialThreeBouquet_count_eq_of_H3Iso
#print axioms DaisyRips.simplicialThreeBouquet_count_eq_of_chainHomotopyEquiv
#print axioms DaisyRips.simplicialWedge
#print axioms DaisyRips.simplicialWedge_chainPushout
#print axioms DaisyRips.simplicialWedge_chainShortComplex
#print axioms DaisyRips.simplicialWedge_chainShortExact
#print axioms DaisyRips.simplicialWedgeHomologyIso
#print axioms DaisyRips.PointedSimplicialModel.space
#print axioms DaisyRips.PointedSimplicialModel.point

noncomputable section
#print DaisyRips.SimplicialThreeBouquet
#print DaisyRips.integralSimplicialThreeBouquetH3
#print DaisyRips.realizationSingularComparison
#check DaisyRips.simplicialWedgeHomologyIso
#check DaisyRips.simplicialThreeBouquet_homology_isZero
#check DaisyRips.simplicialThreeBouquet_integralH3Iso
#check DaisyRips.simplicialThreeBouquet_integralH3_rank
#check DaisyRips.simplicialThreeBouquet_integralH3_finrank
#check DaisyRips.simplicialThreeBouquet_count_eq_of_H3Iso
#check DaisyRips.simplicialThreeBouquet_count_eq_of_chainHomotopyEquiv
#check DaisyRips.simplicialH0_augmentation_naturality
#check DaisyRips.topologicalSimplex_contractible
#check DaisyRips.simplexSingularComparison_quasiIso
#check DaisyRips.simplexSingularComparisonHomologyIso
#check DaisyRips.realizationSingularComparison_naturality
#check DaisyRips.realizationSimplexComparison_quasiIso
#check DaisyRips.realizationSimplexComparisonHomologyIso
example (n : ℕ) : DaisyRips.integralSimplicialThreeBouquetH3 n ≅ ModuleCat.of ℤ (Fin n → ℤ) :=
  DaisyRips.simplicialThreeBouquet_integralH3Iso n
example (n : ℕ) : Module.rank ℤ (DaisyRips.integralSimplicialThreeBouquetH3 n) = n :=
  DaisyRips.simplicialThreeBouquet_integralH3_rank n
example {m n : ℕ} (e : DaisyRips.integralSimplicialThreeBouquetH3 m ≅
    DaisyRips.integralSimplicialThreeBouquetH3 n) : m = n :=
  DaisyRips.simplicialThreeBouquet_count_eq_of_H3Iso e
open scoped Simplicial in
example (n : ℕ) : QuasiIso (DaisyRips.realizationSingularComparison
    (ModuleCat.of ℤ ℤ) (Δ[n] : SSet.{0})) :=
  DaisyRips.realizationSimplexComparison_quasiIso (ModuleCat.of ℤ ℤ) n
open scoped Simplicial in
example : (Δ[4] : SSet.{0}).homology (ModuleCat.of ℤ ℤ) 3 ≅
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
      (ModuleCat.of ℤ ℤ)).obj (SSet.toTop.obj (Δ[4] : SSet.{0}))) :=
  DaisyRips.realizationSimplexComparisonHomologyIso (ModuleCat.of ℤ ℤ) 4 3
end

-- Actual finite-family locality and geometric mesh audit.
#print axioms DaisyRips.compactCoordinate_openCover_locality
#check DaisyRips.compactCoordinate_openCover_locality
#print axioms DaisyRips.finiteFamilyCoordinate_openCover_locality
#check DaisyRips.finiteFamilyCoordinate_openCover_locality
#print axioms DaisyRips.finiteSimplexLiftMap
#check DaisyRips.finiteSimplexLiftMap
#print axioms DaisyRips.singularSimplexPrecompose
#check DaisyRips.singularSimplexPrecompose
#print axioms DaisyRips.finiteSingularSimplex_openCover_locality
#check DaisyRips.finiteSingularSimplex_openCover_locality
#print axioms DaisyRips.smallSingularGenerator_lifts
#check DaisyRips.smallSingularGenerator_lifts
#print axioms DaisyRips.simplexL1Distance
#check DaisyRips.simplexL1Distance
#print axioms DaisyRips.simplexL1Distance_nonneg
#check DaisyRips.simplexL1Distance_nonneg
#print axioms DaisyRips.simplexL1Distance_le_two
#check DaisyRips.simplexL1Distance_le_two
#print axioms DaisyRips.simplexCoordinateDist_le_L1
#check DaisyRips.simplexCoordinateDist_le_L1
#print axioms DaisyRips.simplexBarycentricMap_commonMass_contract
#check DaisyRips.simplexBarycentricMap_commonMass_contract
#print axioms DaisyRips.flagBarycenter
#check DaisyRips.flagBarycenter
#print axioms DaisyRips.flagBarycenter_weights
#check DaisyRips.flagBarycenter_weights
#print axioms DaisyRips.flagBarycenter_first_weight
#check DaisyRips.flagBarycenter_first_weight
#print axioms DaisyRips.flagSubdivisionMap
#check DaisyRips.flagSubdivisionMap
#print axioms DaisyRips.subdivisionRatio
#check DaisyRips.subdivisionRatio
#print axioms DaisyRips.subdivisionRatio_nonneg
#check DaisyRips.subdivisionRatio_nonneg
#print axioms DaisyRips.subdivisionRatio_lt_one
#check DaisyRips.subdivisionRatio_lt_one
#print axioms DaisyRips.flagSubdivisionMap_contract
#check DaisyRips.flagSubdivisionMap_contract
#print axioms DaisyRips.iteratedFlagMap
#check DaisyRips.iteratedFlagMap
#print axioms DaisyRips.iteratedFlagMap_contract
#check DaisyRips.iteratedFlagMap_contract
#print axioms DaisyRips.iteratedFlagMap_mesh_le
#check DaisyRips.iteratedFlagMap_mesh_le
#print axioms DaisyRips.exists_flagMesh_depth
#check DaisyRips.exists_flagMesh_depth
#print axioms DaisyRips.finiteSingularSimplex_flag_depth
#check DaisyRips.finiteSingularSimplex_flag_depth
#print axioms DaisyRips.finiteSingularSimplex_flag_generators_lift
#check DaisyRips.finiteSingularSimplex_flag_generators_lift

open CategoryTheory CategoryTheory.Limits Convexity
example : DaisyRips.subdivisionRatio 0 < 1 := DaisyRips.subdivisionRatio_lt_one 0
example (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ l : List (Equiv.Perm (Fin 1)), l.length = k →
      ∀ x y, dist (fun v => (DaisyRips.iteratedFlagMap 0 l x).weights v)
        (fun v => (DaisyRips.iteratedFlagMap 0 l y).weights v) < ε :=
  DaisyRips.exists_flagMesh_depth 0 ε hε
example {ι : Type} (X : TopCat.{0}) (n : ℕ) (F : Finset ι)
    (σ : ι → (SimplexCategory.toTop.{0}.obj (SimplexCategory.mk n) ⟶ X))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ) :
    ∃ k : ℕ, ∀ i ∈ F, ∀ l : List (Equiv.Perm (Fin (n+1))), l.length = k →
      DaisyRips.singularSimplexPrecompose X (σ i) (DaisyRips.iteratedFlagMap n l) ∈
        (DaisyRips.smallSingularSubset X U V).obj (Opposite.op (SimplexCategory.mk n)) :=
  DaisyRips.finiteSingularSimplex_flag_depth X n F σ U V hU hV hc
example {ι : Type} (X : TopCat.{0}) (n : ℕ) (F : Finset ι)
    (σ : ι → (SimplexCategory.toTop.{0}.obj (SimplexCategory.mk n) ⟶ X))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ) :
    ∃ k : ℕ, ∀ i ∈ F, ∀ l : List (Equiv.Perm (Fin (n+1))), l.length = k →
      ∃ g : ModuleCat.of ℤ ℤ ⟶
          (DaisyRips.smallSingularChainComplex (ModuleCat.of ℤ ℤ) X U V).X n,
        g ≫ (DaisyRips.smallSingularToAll (ModuleCat.of ℤ ℤ) X U V).f n =
          (TopCat.toSSet.obj X).ιChainComplex
            (DaisyRips.singularSimplexPrecompose X (σ i) (DaisyRips.iteratedFlagMap n l)) :=
  DaisyRips.finiteSingularSimplex_flag_generators_lift (ModuleCat.of ℤ ℤ) X n F σ U V hU hV hc

-- Actual signed subdivision and proved chain homotopy audit.
#print axioms DaisyRips.externalFlagPermutation
#check DaisyRips.externalFlagPermutation
#print axioms DaisyRips.externalFlagPermutation_castSucc
#check DaisyRips.externalFlagPermutation_castSucc
#print axioms DaisyRips.externalFlagPermutation_last
#check DaisyRips.externalFlagPermutation_last
#print axioms DaisyRips.externalFlagPermutation_symm_vertex
#check DaisyRips.externalFlagPermutation_symm_vertex
#print axioms DaisyRips.externalFlagPermutation_symm_succAbove
#check DaisyRips.externalFlagPermutation_symm_succAbove
#print axioms DaisyRips.externalFlagEquiv
#check DaisyRips.externalFlagEquiv
#print axioms DaisyRips.externalFlagEquiv_apply
#check DaisyRips.externalFlagEquiv_apply
#print axioms DaisyRips.externalFlagPermutation_orientation
#check DaisyRips.externalFlagPermutation_orientation
#print axioms DaisyRips.externalFlagBarycenter
#check DaisyRips.externalFlagBarycenter
#print axioms DaisyRips.externalFlagMap_face
#check DaisyRips.externalFlagMap_face
#print axioms DaisyRips.singularSimplexPrecompose_face
#check DaisyRips.singularSimplexPrecompose_face
#print axioms DaisyRips.singularSimplexFace_precompose
#check DaisyRips.singularSimplexFace_precompose
#print axioms DaisyRips.signed_externalFlagBoundary_sum
#check DaisyRips.signed_externalFlagBoundary_sum
#print axioms DaisyRips.simplexFaceMap
#check DaisyRips.simplexFaceMap
#print axioms DaisyRips.simplexBarycentricMap_single_identity
#check DaisyRips.simplexBarycentricMap_single_identity
#print axioms DaisyRips.simplexFaceMap_apply
#check DaisyRips.simplexFaceMap_apply
#print axioms DaisyRips.adjacentFlagSwap
#check DaisyRips.adjacentFlagSwap
#print axioms DaisyRips.adjacentFlagSwap_involutive
#check DaisyRips.adjacentFlagSwap_involutive
#print axioms DaisyRips.adjacentFlagSwap_ne_self
#check DaisyRips.adjacentFlagSwap_ne_self
#print axioms DaisyRips.adjacentFlagSwap_sign
#check DaisyRips.adjacentFlagSwap_sign
#print axioms DaisyRips.adjacentSwap_prefix_le_iff
#check DaisyRips.adjacentSwap_prefix_le_iff
#print axioms DaisyRips.sum_sign_adjacentInvariant_eq_zero
#check DaisyRips.sum_sign_adjacentInvariant_eq_zero
#print axioms DaisyRips.flagBarycenter_adjacentSwap_of_ne
#check DaisyRips.flagBarycenter_adjacentSwap_of_ne
#print axioms DaisyRips.flagSubdivisionMap_internalFace_swap
#check DaisyRips.flagSubdivisionMap_internalFace_swap
#print axioms DaisyRips.signed_internalFlagFace_sum_zero
#check DaisyRips.signed_internalFlagFace_sum_zero
#print axioms DaisyRips.signed_internalFlagBoundary_sum_zero
#check DaisyRips.signed_internalFlagBoundary_sum_zero
#print axioms DaisyRips.singular_internalFlagBoundary_sum_zero
#check DaisyRips.singular_internalFlagBoundary_sum_zero
#print axioms DaisyRips.signedFlagGenerator
#check DaisyRips.signedFlagGenerator
#print axioms DaisyRips.signedSubdivisionDegree
#check DaisyRips.signedSubdivisionDegree
#print axioms DaisyRips.ι_signedSubdivisionDegree
#check DaisyRips.ι_signedSubdivisionDegree
#print axioms DaisyRips.signedSubdivisionDegree_naturality
#check DaisyRips.signedSubdivisionDegree_naturality
#print axioms DaisyRips.signedFlagGenerator_boundary
#check DaisyRips.signedFlagGenerator_boundary
#print axioms DaisyRips.signedSubdivisionDegree_zero
#check DaisyRips.signedSubdivisionDegree_zero
#print axioms DaisyRips.ι_signedSubdivisionDegree_assoc
#check DaisyRips.ι_signedSubdivisionDegree_assoc
#print axioms DaisyRips.positiveCycleFillOfSingleZeroContraction
#check DaisyRips.positiveCycleFillOfSingleZeroContraction
#print axioms DaisyRips.singularContractibleChainContraction
#check DaisyRips.singularContractibleChainContraction
#print axioms DaisyRips.singularSimplexChainContraction
#check DaisyRips.singularSimplexChainContraction
#print axioms DaisyRips.singularSimplexPositiveCycleFill
#check DaisyRips.singularSimplexPositiveCycleFill
#print axioms DaisyRips.singularSimplexPositiveCycleFill_postcompose
#check DaisyRips.singularSimplexPositiveCycleFill_postcompose
#print axioms DaisyRips.signedFlagGenerator_boundary_eq
#check DaisyRips.signedFlagGenerator_boundary_eq
#print axioms DaisyRips.signedSubdivisionDegree_boundary
#check DaisyRips.signedSubdivisionDegree_boundary
#print axioms DaisyRips.signedSubdivisionChainMap
#check DaisyRips.signedSubdivisionChainMap
#print axioms DaisyRips.signedSubdivisionChainMap_f
#check DaisyRips.signedSubdivisionChainMap_f
#print axioms DaisyRips.signedSubdivisionChainMap_naturality
#check DaisyRips.signedSubdivisionChainMap_naturality
#print axioms DaisyRips.signedSubdivisionChainMap_f_zero
#check DaisyRips.signedSubdivisionChainMap_f_zero
#print axioms DaisyRips.subdivisionSingularChains
#check DaisyRips.subdivisionSingularChains
#print axioms DaisyRips.subdivisionSingularMap
#check DaisyRips.subdivisionSingularMap
#print axioms DaisyRips.singularIdentitySimplex
#check DaisyRips.singularIdentitySimplex
#print axioms DaisyRips.singularUniversalExtension
#check DaisyRips.singularUniversalExtension
#print axioms DaisyRips.ι_singularUniversalExtension
#check DaisyRips.ι_singularUniversalExtension
#print axioms DaisyRips.singularUniversalExtension_naturality
#check DaisyRips.singularUniversalExtension_naturality
#print axioms DaisyRips.singularIdentityGenerator_push
#check DaisyRips.singularIdentityGenerator_push
#print axioms DaisyRips.subdivisionResidualDegree
#check DaisyRips.subdivisionResidualDegree
#print axioms DaisyRips.subdivisionSimplexContraction
#check DaisyRips.subdivisionSimplexContraction
#print axioms DaisyRips.subdivisionHomotopyDegree
#check DaisyRips.subdivisionHomotopyDegree
#print axioms DaisyRips.subdivisionHomotopyDegree_zero
#check DaisyRips.subdivisionHomotopyDegree_zero
#print axioms DaisyRips.subdivisionHomotopyDegree_naturality
#check DaisyRips.subdivisionHomotopyDegree_naturality
#print axioms DaisyRips.subdivisionResidualDegree_naturality
#check DaisyRips.subdivisionResidualDegree_naturality
#print axioms DaisyRips.subdivisionHomotopyDegree_step_of_cycle
#check DaisyRips.subdivisionHomotopyDegree_step_of_cycle
#print axioms DaisyRips.subdivisionHomotopyDegree_step
#check DaisyRips.subdivisionHomotopyDegree_step
#print axioms DaisyRips.subdivisionHomotopyDegree_equation
#check DaisyRips.subdivisionHomotopyDegree_equation
#print axioms DaisyRips.signedSubdivisionHomotopy
#check DaisyRips.signedSubdivisionHomotopy
#print axioms DaisyRips.signedSubdivisionHomotopy_component
#check DaisyRips.signedSubdivisionHomotopy_component
#print axioms DaisyRips.signedSubdivisionChainHomotopyEquiv
#check DaisyRips.signedSubdivisionChainHomotopyEquiv
#print axioms DaisyRips.signedSubdivision_homologyMap_eq_id
#check DaisyRips.signedSubdivision_homologyMap_eq_id
#print axioms DaisyRips.signedSubdivisionChainMap_quasiIso
#check DaisyRips.signedSubdivisionChainMap_quasiIso
#print axioms DaisyRips.ι_singularUniversalExtension_assoc
#check DaisyRips.ι_singularUniversalExtension_assoc
#print axioms DaisyRips.singularIdentityGenerator_push_assoc
#check DaisyRips.singularIdentityGenerator_push_assoc
#print axioms DaisyRips.chainMapResidual_cycle_of_previous
#check DaisyRips.chainMapResidual_cycle_of_previous
#print axioms DaisyRips.subdivisionResidual_cycle
#check DaisyRips.subdivisionResidual_cycle
#print axioms DaisyRips.subdivisionResidual_cycle_succ
#check DaisyRips.subdivisionResidual_cycle_succ
#print axioms DaisyRips.subdivisionResidual_cycle_one
#check DaisyRips.subdivisionResidual_cycle_one
#print axioms DaisyRips.degreeRaisingComponent
#check DaisyRips.degreeRaisingComponent
#print axioms DaisyRips.degreeRaisingComponent_succ
#check DaisyRips.degreeRaisingComponent_succ
#print axioms DaisyRips.homotopyOfSubdivisionDegreeEquations
#check DaisyRips.homotopyOfSubdivisionDegreeEquations

noncomputable example (X : TopCat.{0}) : _root_.Homotopy
    (DaisyRips.signedSubdivisionChainMap (ModuleCat.of ℤ ℤ) X)
    (𝟙 (DaisyRips.subdivisionSingularChains (ModuleCat.of ℤ ℤ) X)) :=
  DaisyRips.signedSubdivisionHomotopy (ModuleCat.of ℤ ℤ) X
noncomputable example (X : TopCat.{0}) : _root_.HomotopyEquiv
    (DaisyRips.subdivisionSingularChains (ModuleCat.of ℤ ℤ) X)
    (DaisyRips.subdivisionSingularChains (ModuleCat.of ℤ ℤ) X) :=
  DaisyRips.signedSubdivisionChainHomotopyEquiv (ModuleCat.of ℤ ℤ) X
example (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap (DaisyRips.signedSubdivisionChainMap (ModuleCat.of ℤ ℤ) X) n = 𝟙 _ :=
  DaisyRips.signedSubdivision_homologyMap_eq_id (ModuleCat.of ℤ ℤ) X n
example (X : TopCat.{0}) : QuasiIso (DaisyRips.signedSubdivisionChainMap (ModuleCat.of ℤ ℤ) X) :=
  DaisyRips.signedSubdivisionChainMap_quasiIso (ModuleCat.of ℤ ℤ) X
example (X : TopCat.{0}) : DaisyRips.subdivisionHomotopyDegree (ModuleCat.of ℤ ℤ) 0 X = 0 :=
  DaisyRips.subdivisionHomotopyDegree_zero (ModuleCat.of ℤ ℤ) X

-- Actual integral small-to-all open-cover comparison audit.
#print axioms DaisyRips.integralSubdivision_generator
#check DaisyRips.integralSubdivision_generator
#print axioms DaisyRips.singularSimplexPrecompose_id
#check DaisyRips.singularSimplexPrecompose_id
#print axioms DaisyRips.singularSimplexPrecompose_comp_same
#check DaisyRips.singularSimplexPrecompose_comp_same
#print axioms DaisyRips.integralSubdivisionIterate_generator_mem
#check DaisyRips.integralSubdivisionIterate_generator_mem
#print axioms DaisyRips.integralSmallSingularGenerator_mem_range
#check DaisyRips.integralSmallSingularGenerator_mem_range
#print axioms DaisyRips.integralSingularChain_eventually_small
#check DaisyRips.integralSingularChain_eventually_small
#print axioms DaisyRips.integralSingularChains
#check DaisyRips.integralSingularChains
#print axioms DaisyRips.integralSingularSimplex
#check DaisyRips.integralSingularSimplex
#print axioms DaisyRips.integralSingularGenerator
#check DaisyRips.integralSingularGenerator
#print axioms DaisyRips.integralSingularChainFinsuppIso
#check DaisyRips.integralSingularChainFinsuppIso
#print axioms DaisyRips.integralSingularChainFinsuppIso_single
#check DaisyRips.integralSingularChainFinsuppIso_single
#print axioms DaisyRips.integralSingularChainFinsuppIso_single_eq_smul
#check DaisyRips.integralSingularChainFinsuppIso_single_eq_smul
#print axioms DaisyRips.integralSingularChain_exists_finite_expansion
#check DaisyRips.integralSingularChain_exists_finite_expansion
#print axioms DaisyRips.integralSubdivisionIterate
#check DaisyRips.integralSubdivisionIterate
#print axioms DaisyRips.integralSubdivisionIterate_zero
#check DaisyRips.integralSubdivisionIterate_zero
#print axioms DaisyRips.integralSubdivisionIterate_succ
#check DaisyRips.integralSubdivisionIterate_succ
#print axioms DaisyRips.cycle_boundary_of_nilpotent_homotopy
#check DaisyRips.cycle_boundary_of_nilpotent_homotopy
#print axioms DaisyRips.exactAt_of_locallyNilpotentHomotopy
#check DaisyRips.exactAt_of_locallyNilpotentHomotopy
#print axioms DaisyRips.isZero_homology_of_locallyNilpotentHomotopy
#check DaisyRips.isZero_homology_of_locallyNilpotentHomotopy
#print axioms DaisyRips.integralQuotientSubdivision_apply_projection
#check DaisyRips.integralQuotientSubdivision_apply_projection
#print axioms DaisyRips.integralQuotientSubdivision_iterate_projection
#check DaisyRips.integralQuotientSubdivision_iterate_projection
#print axioms DaisyRips.integralQuotientSubdivision_locallyNilpotent
#check DaisyRips.integralQuotientSubdivision_locallyNilpotent
#print axioms DaisyRips.integralSmallSingularQuotient_homology_isZero
#check DaisyRips.integralSmallSingularQuotient_homology_isZero
#print axioms DaisyRips.integralSmallSingularQuotient_shortExact
#check DaisyRips.integralSmallSingularQuotient_shortExact
#print axioms DaisyRips.smallSingularToAll_integral_quasiIso
#check DaisyRips.smallSingularToAll_integral_quasiIso
#print axioms DaisyRips.smallSingularIntegralHomologyComparisonIso
#check DaisyRips.smallSingularIntegralHomologyComparisonIso
#print axioms DaisyRips.smallSubdivisionQuotient
#check DaisyRips.smallSubdivisionQuotient
#print axioms DaisyRips.smallSubdivisionQuotientπ
#check DaisyRips.smallSubdivisionQuotientπ
#print axioms DaisyRips.smallSubdivisionQuotientComponentIso
#check DaisyRips.smallSubdivisionQuotientComponentIso
#print axioms DaisyRips.smallSubdivisionQuotientπ_component
#check DaisyRips.smallSubdivisionQuotientπ_component
#print axioms DaisyRips.smallSubdivisionQuotientπ_f_epi
#check DaisyRips.smallSubdivisionQuotientπ_f_epi
#print axioms DaisyRips.smallSubdivisionQuotient_condition
#check DaisyRips.smallSubdivisionQuotient_condition
#print axioms DaisyRips.quotientSignedSubdivisionChainMap
#check DaisyRips.quotientSignedSubdivisionChainMap
#print axioms DaisyRips.quotientSignedSubdivisionChainMap_comp
#check DaisyRips.quotientSignedSubdivisionChainMap_comp
#print axioms DaisyRips.quotientSignedSubdivisionDegree_comp
#check DaisyRips.quotientSignedSubdivisionDegree_comp
#print axioms DaisyRips.quotientSubdivisionHomotopyDegree
#check DaisyRips.quotientSubdivisionHomotopyDegree
#print axioms DaisyRips.quotientSubdivisionHomotopyDegree_comp
#check DaisyRips.quotientSubdivisionHomotopyDegree_comp
#print axioms DaisyRips.quotientSignedSubdivisionDegree_zero
#check DaisyRips.quotientSignedSubdivisionDegree_zero
#print axioms DaisyRips.quotientSubdivisionHomotopyDegree_zero
#check DaisyRips.quotientSubdivisionHomotopyDegree_zero
#print axioms DaisyRips.quotientSubdivisionHomotopyDegree_equation
#check DaisyRips.quotientSubdivisionHomotopyDegree_equation
#print axioms DaisyRips.quotientSignedSubdivisionHomotopy
#check DaisyRips.quotientSignedSubdivisionHomotopy
#print axioms DaisyRips.smallSubsetSpaceInclusion
#check DaisyRips.smallSubsetSpaceInclusion
#print axioms DaisyRips.subsetIntoSmallSingular
#check DaisyRips.subsetIntoSmallSingular
#print axioms DaisyRips.subsetIntoSmallSingular_comp
#check DaisyRips.subsetIntoSmallSingular_comp
#print axioms DaisyRips.subsetIntoSmallChains
#check DaisyRips.subsetIntoSmallChains
#print axioms DaisyRips.smallSubdivisionInclusion
#check DaisyRips.smallSubdivisionInclusion
#print axioms DaisyRips.subsetIntoSmallChains_comp
#check DaisyRips.subsetIntoSmallChains_comp
#print axioms DaisyRips.subsetIntoSmallChains_f_comp
#check DaisyRips.subsetIntoSmallChains_f_comp
#print axioms DaisyRips.smallSubdivisionInclusion_f_mono
#check DaisyRips.smallSubdivisionInclusion_f_mono
#print axioms DaisyRips.smallSimplexCarrier
#check DaisyRips.smallSimplexCarrier
#print axioms DaisyRips.restrictSmallNaturalDegree
#check DaisyRips.restrictSmallNaturalDegree
#print axioms DaisyRips.ι_restrictSmallNaturalDegree
#check DaisyRips.ι_restrictSmallNaturalDegree
#print axioms DaisyRips.restrictSmallNaturalDegree_comp
#check DaisyRips.restrictSmallNaturalDegree_comp
#print axioms DaisyRips.smallSignedSubdivisionDegree
#check DaisyRips.smallSignedSubdivisionDegree
#print axioms DaisyRips.smallSignedSubdivisionDegree_comp
#check DaisyRips.smallSignedSubdivisionDegree_comp
#print axioms DaisyRips.smallSubdivisionHomotopyDegree
#check DaisyRips.smallSubdivisionHomotopyDegree
#print axioms DaisyRips.smallSubdivisionHomotopyDegree_comp
#check DaisyRips.smallSubdivisionHomotopyDegree_comp
#print axioms DaisyRips.smallSignedSubdivisionDegree_boundary
#check DaisyRips.smallSignedSubdivisionDegree_boundary
#print axioms DaisyRips.smallSignedSubdivisionChainMap
#check DaisyRips.smallSignedSubdivisionChainMap
#print axioms DaisyRips.smallSignedSubdivisionChainMap_comp
#check DaisyRips.smallSignedSubdivisionChainMap_comp
#print axioms DaisyRips.smallSignedSubdivisionDegree_zero
#check DaisyRips.smallSignedSubdivisionDegree_zero
#print axioms DaisyRips.smallSubdivisionHomotopyDegree_zero
#check DaisyRips.smallSubdivisionHomotopyDegree_zero
#print axioms DaisyRips.smallSubdivisionHomotopyDegree_equation
#check DaisyRips.smallSubdivisionHomotopyDegree_equation
#print axioms DaisyRips.smallSignedSubdivisionHomotopy
#check DaisyRips.smallSignedSubdivisionHomotopy

example (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) : QuasiIso (DaisyRips.smallSingularToAll (ModuleCat.of ℤ ℤ) X U V) :=
  DaisyRips.smallSingularToAll_integral_quasiIso X U V hU hV hcover
noncomputable example (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (n : ℕ) :
    (DaisyRips.smallSingularChainComplex (ModuleCat.of ℤ ℤ) X U V).homology n ≅
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) :=
  DaisyRips.smallSingularIntegralHomologyComparisonIso X U V hU hV hcover n
example (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) :
    IsZero ((DaisyRips.smallSubdivisionQuotient (ModuleCat.of ℤ ℤ) X U V).homology 0) :=
  DaisyRips.integralSmallSingularQuotient_homology_isZero X U V hU hV hcover 0
noncomputable example (X : TopCat.{0}) (U V : Set X) :
    _root_.Homotopy (DaisyRips.smallSignedSubdivisionChainMap (ModuleCat.of ℤ ℤ) X U V)
      (𝟙 (DaisyRips.smallSingularChainComplex (ModuleCat.of ℤ ℤ) X U V)) :=
  DaisyRips.smallSignedSubdivisionHomotopy (ModuleCat.of ℤ ℤ) X U V
example : QuasiIso (DaisyRips.smallSingularToAll (ModuleCat.of ℤ ℤ) (TopCat.of Empty)
    (Set.univ : Set Empty) Set.univ) := by
  apply DaisyRips.smallSingularToAll_integral_quasiIso
  · exact isOpen_univ
  · exact isOpen_univ
  · exact Set.union_self _

#print axioms DaisyRips.integralCoverHomology
#check DaisyRips.integralCoverHomology
#print axioms DaisyRips.integralCoverIntersectionLeft
#check DaisyRips.integralCoverIntersectionLeft
#print axioms DaisyRips.integralCoverIntersectionRight
#check DaisyRips.integralCoverIntersectionRight
#print axioms DaisyRips.integralCoverChain_first_fst
#check DaisyRips.integralCoverChain_first_fst
#print axioms DaisyRips.integralCoverChain_first_snd
#check DaisyRips.integralCoverChain_first_snd
#print axioms DaisyRips.integralCoverChain_inl_second
#check DaisyRips.integralCoverChain_inl_second
#print axioms DaisyRips.integralCoverChain_inr_second
#check DaisyRips.integralCoverChain_inr_second
#print axioms DaisyRips.integralCoverHomologyMap
#check DaisyRips.integralCoverHomologyMap
#print axioms DaisyRips.integralMayerVietorisFirst
#check DaisyRips.integralMayerVietorisFirst
#print axioms DaisyRips.integralMayerVietorisSecond
#check DaisyRips.integralMayerVietorisSecond
#print axioms DaisyRips.integralMayerVietorisFirst_eq_transport
#check DaisyRips.integralMayerVietorisFirst_eq_transport
#print axioms DaisyRips.integralMayerVietorisSecond_eq_transport
#check DaisyRips.integralMayerVietorisSecond_eq_transport
#print axioms DaisyRips.integralMayerVietorisFirst_comp_second
#check DaisyRips.integralMayerVietorisFirst_comp_second
#print axioms DaisyRips.integralMayerVietorisConnecting
#check DaisyRips.integralMayerVietorisConnecting
#print axioms DaisyRips.integralMayerVietorisConnecting_comp_first
#check DaisyRips.integralMayerVietorisConnecting_comp_first
#print axioms DaisyRips.integralMayerVietorisSecond_comp_connecting
#check DaisyRips.integralMayerVietorisSecond_comp_connecting
#print axioms DaisyRips.integralMayerVietoris_exactAtCover
#check DaisyRips.integralMayerVietoris_exactAtCover
#print axioms DaisyRips.integralMayerVietoris_exactAtIntersection
#check DaisyRips.integralMayerVietoris_exactAtIntersection
#print axioms DaisyRips.integralMayerVietoris_exactAtSpace
#check DaisyRips.integralMayerVietoris_exactAtSpace
#print axioms DaisyRips.integralMayerVietorisSecond_zero_epi
#check DaisyRips.integralMayerVietorisSecond_zero_epi
#print axioms DaisyRips.singularCoverIntersectionMap_left
#check DaisyRips.singularCoverIntersectionMap_left
#print axioms DaisyRips.singularCoverIntersectionMap_right
#check DaisyRips.singularCoverIntersectionMap_right
#print axioms DaisyRips.integralCoverChainSequenceMap
#check DaisyRips.integralCoverChainSequenceMap
#print axioms DaisyRips.integralMayerVietorisFirst_naturality
#check DaisyRips.integralMayerVietorisFirst_naturality
#print axioms DaisyRips.integralMayerVietorisSecond_naturality
#check DaisyRips.integralMayerVietorisSecond_naturality
#print axioms DaisyRips.smallSingularCoverConnecting_naturality
#check DaisyRips.smallSingularCoverConnecting_naturality
#print axioms DaisyRips.integralMayerVietorisConnecting_naturality
#check DaisyRips.integralMayerVietorisConnecting_naturality
#print axioms DaisyRips.positiveRadiusOne
#check DaisyRips.positiveRadiusOne
#print axioms DaisyRips.positiveRadiusOne_coe
#check DaisyRips.positiveRadiusOne_coe
#print axioms DaisyRips.positiveRadiusProjection
#check DaisyRips.positiveRadiusProjection
#print axioms DaisyRips.positiveRadiusSection
#check DaisyRips.positiveRadiusSection
#print axioms DaisyRips.positiveRadiusProjection_apply
#check DaisyRips.positiveRadiusProjection_apply
#print axioms DaisyRips.positiveRadiusProjection_section
#check DaisyRips.positiveRadiusProjection_section
#print axioms DaisyRips.positiveRadiusHomotopy
#check DaisyRips.positiveRadiusHomotopy
#print axioms DaisyRips.positiveRadiusHomotopy_section
#check DaisyRips.positiveRadiusHomotopy_section
#print axioms DaisyRips.positiveRadiusHomotopyEquiv
#check DaisyRips.positiveRadiusHomotopyEquiv
#print axioms DaisyRips.positiveRadiusHomotopyEquiv_apply
#check DaisyRips.positiveRadiusHomotopyEquiv_apply
#print axioms DaisyRips.positiveRadiusHomotopyEquiv_symm_apply
#check DaisyRips.positiveRadiusHomotopyEquiv_symm_apply
#print axioms DaisyRips.singularCoverSubspaceMap
#check DaisyRips.singularCoverSubspaceMap
#print axioms DaisyRips.singularCoverIntersectionMap
#check DaisyRips.singularCoverIntersectionMap
#print axioms DaisyRips.singularCoverSubspaceMap_inclusion
#check DaisyRips.singularCoverSubspaceMap_inclusion
#print axioms DaisyRips.smallSingularCoverMap
#check DaisyRips.smallSingularCoverMap
#print axioms DaisyRips.smallSingularCoverMap_inclusion
#check DaisyRips.smallSingularCoverMap_inclusion
#print axioms DaisyRips.smallSingularCoverMap_id
#check DaisyRips.smallSingularCoverMap_id
#print axioms DaisyRips.smallSingularCoverMap_comp
#check DaisyRips.smallSingularCoverMap_comp
#print axioms DaisyRips.smallSingularCoverChainMap
#check DaisyRips.smallSingularCoverChainMap
#print axioms DaisyRips.smallSingularCoverChainMap_inclusion
#check DaisyRips.smallSingularCoverChainMap_inclusion
#print axioms DaisyRips.smallSingularCoverChainMap_id
#check DaisyRips.smallSingularCoverChainMap_id
#print axioms DaisyRips.smallSingularCoverChainMap_comp
#check DaisyRips.smallSingularCoverChainMap_comp
#print axioms DaisyRips.smallSingularIntegralComparison_hom
#check DaisyRips.smallSingularIntegralComparison_hom
#print axioms DaisyRips.smallSingularIntegralComparison_naturality
#check DaisyRips.smallSingularIntegralComparison_naturality
#print axioms DaisyRips.smallSingularIntegralComparison_inv_naturality
#check DaisyRips.smallSingularIntegralComparison_inv_naturality
#print axioms DaisyRips.euclideanSphere_poles_ne
#check DaisyRips.euclideanSphere_poles_ne
#print axioms DaisyRips.sphereNorthComplement
#check DaisyRips.sphereNorthComplement
#print axioms DaisyRips.sphereSouthComplement
#check DaisyRips.sphereSouthComplement
#print axioms DaisyRips.sphereNorthComplement_open
#check DaisyRips.sphereNorthComplement_open
#print axioms DaisyRips.sphereSouthComplement_open
#check DaisyRips.sphereSouthComplement_open
#print axioms DaisyRips.spherePoleComplements_cover
#check DaisyRips.spherePoleComplements_cover
#print axioms DaisyRips.puncturedEuclideanSphere_contractible
#check DaisyRips.puncturedEuclideanSphere_contractible
#print axioms DaisyRips.sphereNorthComplement_contractible
#check DaisyRips.sphereNorthComplement_contractible
#print axioms DaisyRips.sphereSouthComplement_contractible
#check DaisyRips.sphereSouthComplement_contractible
#print axioms DaisyRips.spherePoleCover_middleHomology_isZero
#check DaisyRips.spherePoleCover_middleHomology_isZero
#print axioms DaisyRips.spherePoleCoverHomologyIso
#check DaisyRips.spherePoleCoverHomologyIso
#print axioms DaisyRips.spherePoleCoverHomologyIso_hom
#check DaisyRips.spherePoleCoverHomologyIso_hom
#print axioms DaisyRips.SphereDoublePuncture
#check DaisyRips.SphereDoublePuncture
#print axioms DaisyRips.SpherePoleHyperplane
#check DaisyRips.SpherePoleHyperplane
#print axioms DaisyRips.puncturedSphereHomeomorph_antipode
#check DaisyRips.puncturedSphereHomeomorph_antipode
#print axioms DaisyRips.sphereDoublePunctureNestedHomeomorph
#check DaisyRips.sphereDoublePunctureNestedHomeomorph
#print axioms DaisyRips.sphereDoublePunctureVectorHomeomorph
#check DaisyRips.sphereDoublePunctureVectorHomeomorph
#print axioms DaisyRips.sphereDoublePuncturePolarHomeomorph
#check DaisyRips.sphereDoublePuncturePolarHomeomorph
#print axioms DaisyRips.sphereDoublePunctureHyperplaneHomotopyEquiv
#check DaisyRips.sphereDoublePunctureHyperplaneHomotopyEquiv
#print axioms DaisyRips.spherePoleHyperplaneSphereHomeomorph
#check DaisyRips.spherePoleHyperplaneSphereHomeomorph
#print axioms DaisyRips.sphereDoublePunctureLowerSphereHomotopyEquiv
#check DaisyRips.sphereDoublePunctureLowerSphereHomotopyEquiv
#print axioms DaisyRips.euclideanSphereIntegralHomologyShiftIso
#check DaisyRips.euclideanSphereIntegralHomologyShiftIso
#print axioms DaisyRips.threeSphereThirdHomologyIsoCircleFirst
#check DaisyRips.threeSphereThirdHomologyIsoCircleFirst

example (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = Set.univ) (n : ℕ) :
    (ShortComplex.mk (DaisyRips.integralMayerVietorisFirst X U V n)
      (DaisyRips.integralMayerVietorisSecond X U V n)
      (DaisyRips.integralMayerVietorisFirst_comp_second X U V n)).Exact :=
  DaisyRips.integralMayerVietoris_exactAtCover X U V hU hV hc n
example (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = Set.univ) (n m : ℕ) (h : m+1=n) :
    (ShortComplex.mk (DaisyRips.integralMayerVietorisSecond X U V n)
      (DaisyRips.integralMayerVietorisConnecting X U V hU hV hc n m h)
      (DaisyRips.integralMayerVietorisSecond_comp_connecting X U V hU hV hc n m h)).Exact :=
  DaisyRips.integralMayerVietoris_exactAtSpace X U V hU hV hc n m h
example (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = Set.univ) (n m : ℕ) (h : m+1=n) :
    (ShortComplex.mk (DaisyRips.integralMayerVietorisConnecting X U V hU hV hc n m h)
      (DaisyRips.integralMayerVietorisFirst X U V m)
      (DaisyRips.integralMayerVietorisConnecting_comp_first X U V hU hV hc n m h)).Exact :=
  DaisyRips.integralMayerVietoris_exactAtIntersection X U V hU hV hc n m h
noncomputable example (d : ℕ) :
    ContinuousMap.HomotopyEquiv (DaisyRips.SphereDoublePuncture (d+1))
      (DaisyRips.EuclideanSphereModel d) :=
  DaisyRips.sphereDoublePunctureLowerSphereHomotopyEquiv d
noncomputable example :
    DaisyRips.integralCoverHomology (TopCat.of (DaisyRips.EuclideanSphereModel 3)) 3 ≅
      DaisyRips.integralCoverHomology (TopCat.of (DaisyRips.EuclideanSphereModel 1)) 1 :=
  DaisyRips.threeSphereThirdHomologyIsoCircleFirst
example : Epi (DaisyRips.integralMayerVietorisSecond (TopCat.of Empty)
    (Set.univ : Set Empty) Set.univ 0) :=
  DaisyRips.integralMayerVietorisSecond_zero_epi _ _ _ isOpen_univ isOpen_univ
    (Set.union_self _)

#print axioms DaisyRips.circleDoublePunctureBoolHomotopyEquiv
#check DaisyRips.circleDoublePunctureBoolHomotopyEquiv
#print axioms DaisyRips.circleDoublePunctureHomologyZeroIso
#check DaisyRips.circleDoublePunctureHomologyZeroIso
#print axioms DaisyRips.circleDoublePunctureHomologyZeroIso_hom
#check DaisyRips.circleDoublePunctureHomologyZeroIso_hom
#print axioms DaisyRips.circleNorthHomologyZeroIso
#check DaisyRips.circleNorthHomologyZeroIso
#print axioms DaisyRips.circleSouthHomologyZeroIso
#check DaisyRips.circleSouthHomologyZeroIso
#print axioms DaisyRips.circleNorthHomologyZeroIso_hom
#check DaisyRips.circleNorthHomologyZeroIso_hom
#print axioms DaisyRips.circleSouthHomologyZeroIso_hom
#check DaisyRips.circleSouthHomologyZeroIso_hom
#print axioms DaisyRips.circleMayerVietorisConnecting_mono
#check DaisyRips.circleMayerVietorisConnecting_mono
#print axioms DaisyRips.zeroSphereIntegralHomologyZeroIso
#check DaisyRips.zeroSphereIntegralHomologyZeroIso
#print axioms DaisyRips.circleIntersectionHomologyZeroIso
#check DaisyRips.circleIntersectionHomologyZeroIso
#print axioms DaisyRips.circleIntersectionHomologyZeroIso_hom_comp_sum
#check DaisyRips.circleIntersectionHomologyZeroIso_hom_comp_sum
#print axioms DaisyRips.circleCoverHomologyZeroIso
#check DaisyRips.circleCoverHomologyZeroIso
#print axioms DaisyRips.circleMayerVietorisFirst_normalForm
#check DaisyRips.circleMayerVietorisFirst_normalForm
#print axioms DaisyRips.circleIntegralConnectingToPair
#check DaisyRips.circleIntegralConnectingToPair
#print axioms DaisyRips.circleIntegralConnectingToPair_mono
#check DaisyRips.circleIntegralConnectingToPair_mono
#print axioms DaisyRips.circleIntegralConnectingToPair_comp_signedSum
#check DaisyRips.circleIntegralConnectingToPair_comp_signedSum
#print axioms DaisyRips.circleIntegralConnectingToPair_exact
#check DaisyRips.circleIntegralConnectingToPair_exact
#print axioms DaisyRips.circleIntegralHomologyOneIso
#check DaisyRips.circleIntegralHomologyOneIso
#print axioms DaisyRips.circleIntegralHomologyOneIso_hom_apply
#check DaisyRips.circleIntegralHomologyOneIso_hom_apply
#print axioms DaisyRips.threeSphereIntegralHomologyThreeIso
#check DaisyRips.threeSphereIntegralHomologyThreeIso
#print axioms DaisyRips.circleIntegralHomologyOne_rank
#check DaisyRips.circleIntegralHomologyOne_rank
#print axioms DaisyRips.circleIntegralHomologyOne_finrank
#check DaisyRips.circleIntegralHomologyOne_finrank
#print axioms DaisyRips.threeSphereIntegralHomologyThree_rank
#check DaisyRips.threeSphereIntegralHomologyThree_rank
#print axioms DaisyRips.threeSphereIntegralHomologyThree_finrank
#check DaisyRips.threeSphereIntegralHomologyThree_finrank
#print axioms DaisyRips.integralPairSum
#check DaisyRips.integralPairSum
#print axioms DaisyRips.integralPairSum_apply
#check DaisyRips.integralPairSum_apply
#print axioms DaisyRips.integralCircleSignedSum
#check DaisyRips.integralCircleSignedSum
#print axioms DaisyRips.integralCircleSignedSum_apply
#check DaisyRips.integralCircleSignedSum_apply
#print axioms DaisyRips.integralCircleSignedSum_comp_fst
#check DaisyRips.integralCircleSignedSum_comp_fst
#print axioms DaisyRips.integralCircleSignedSum_comp_snd
#check DaisyRips.integralCircleSignedSum_comp_snd
#print axioms DaisyRips.integralCircleKernel_first_bijective
#check DaisyRips.integralCircleKernel_first_bijective
#print axioms DaisyRips.integralCircleKernelIso
#check DaisyRips.integralCircleKernelIso
#print axioms DaisyRips.integralCircleKernelIso_hom_apply
#check DaisyRips.integralCircleKernelIso_hom_apply
#print axioms DaisyRips.singularH0Augmentation_naturality
#check DaisyRips.singularH0Augmentation_naturality
#print axioms DaisyRips.integralH0Augmentation_naturality
#check DaisyRips.integralH0Augmentation_naturality
#print axioms DaisyRips.boolZerothHomotopyEquiv
#check DaisyRips.boolZerothHomotopyEquiv
#print axioms DaisyRips.boolZerothHomotopyEquiv_mk
#check DaisyRips.boolZerothHomotopyEquiv_mk
#print axioms DaisyRips.integralBoolH0Iso
#check DaisyRips.integralBoolH0Iso
#print axioms DaisyRips.integralBoolH0Iso_hom_comp_sum
#check DaisyRips.integralBoolH0Iso_hom_comp_sum

noncomputable example :
    DaisyRips.integralSingularHomology 0 (DaisyRips.EuclideanSphereModel 0) ≅
      ModuleCat.of ℤ (ℤ × ℤ) := DaisyRips.zeroSphereIntegralHomologyZeroIso
noncomputable example :
    DaisyRips.integralSingularHomology 1 (DaisyRips.EuclideanSphereModel 1) ≅
      ModuleCat.of ℤ ℤ := DaisyRips.circleIntegralHomologyOneIso
noncomputable example :
    DaisyRips.integralSingularHomology 3 (DaisyRips.EuclideanSphereModel 3) ≅
      ModuleCat.of ℤ ℤ := DaisyRips.threeSphereIntegralHomologyThreeIso
example : Module.rank ℤ (DaisyRips.integralSingularHomology 1
    (DaisyRips.EuclideanSphereModel 1)) = 1 := DaisyRips.circleIntegralHomologyOne_rank
example : Module.finrank ℤ (DaisyRips.integralSingularHomology 1
    (DaisyRips.EuclideanSphereModel 1)) = 1 := DaisyRips.circleIntegralHomologyOne_finrank
example : Module.rank ℤ (DaisyRips.integralSingularHomology 3
    (DaisyRips.EuclideanSphereModel 3)) = 1 := DaisyRips.threeSphereIntegralHomologyThree_rank
example : Module.finrank ℤ (DaisyRips.integralSingularHomology 3
    (DaisyRips.EuclideanSphereModel 3)) = 1 := DaisyRips.threeSphereIntegralHomologyThree_finrank

#print axioms DaisyRips.scaleTwoRipsIntegralH3Iso
#check DaisyRips.scaleTwoRipsIntegralH3Iso
#print axioms DaisyRips.scaleTwoRipsIntegralH3_rank
#check DaisyRips.scaleTwoRipsIntegralH3_rank
#print axioms DaisyRips.scaleTwoRipsIntegralH3_finrank
#check DaisyRips.scaleTwoRipsIntegralH3_finrank
#print axioms DaisyRips.earlierLinkIntegralH2Iso
#check DaisyRips.earlierLinkIntegralH2Iso
#print axioms DaisyRips.earlierLinkIntegralH2_rank
#check DaisyRips.earlierLinkIntegralH2_rank
#print axioms DaisyRips.earlierLinkIntegralH2_finrank
#check DaisyRips.earlierLinkIntegralH2_finrank
#print axioms DaisyRips.sphereBouquetThree_model_count_unique
#check DaisyRips.sphereBouquetThree_model_count_unique
#print axioms DaisyRips.sphereBouquetTwo_model_count_unique
#check DaisyRips.sphereBouquetTwo_model_count_unique
#print axioms DaisyRips.scaleTwoRipsSphereModel_count_unique
#check DaisyRips.scaleTwoRipsSphereModel_count_unique
#print axioms DaisyRips.earlierLinkSphereModel_count_unique
#check DaisyRips.earlierLinkSphereModel_count_unique
#print axioms DaisyRips.scaleTwoRipsIntegralH3_finrank_polynomial_obstructions
#check DaisyRips.scaleTwoRipsIntegralH3_finrank_polynomial_obstructions
#print axioms DaisyRips.scaleTwoRipsIntegralH3_finrank_polynomial_degree_three
#check DaisyRips.scaleTwoRipsIntegralH3_finrank_polynomial_degree_three
#print axioms DaisyRips.scaleTwoRipsIntegralH3_finrank_polynomial_degree_four
#check DaisyRips.scaleTwoRipsIntegralH3_finrank_polynomial_degree_four
#print axioms DaisyRips.graphIndependenceRipsIntegralH3_finrank_polynomial
#check DaisyRips.graphIndependenceRipsIntegralH3_finrank_polynomial
#print axioms DaisyRips.pointedWedgeIntegralHomologyAdditivityIso
#check DaisyRips.pointedWedgeIntegralHomologyAdditivityIso
#print axioms DaisyRips.sphereBouquetIntegralHomologySuccIso
#check DaisyRips.sphereBouquetIntegralHomologySuccIso
#print axioms DaisyRips.sphereBouquetIntegralHomologyIsoOfSphere
#check DaisyRips.sphereBouquetIntegralHomologyIsoOfSphere
#print axioms DaisyRips.twoSphereIntegralHomologyTwoIso
#check DaisyRips.twoSphereIntegralHomologyTwoIso
#print axioms DaisyRips.sphereBouquetThreeIntegralH3Iso
#check DaisyRips.sphereBouquetThreeIntegralH3Iso
#print axioms DaisyRips.sphereBouquetTwoIntegralH2Iso
#check DaisyRips.sphereBouquetTwoIntegralH2Iso
#print axioms DaisyRips.sphereBouquetThreeIntegralH3_rank
#check DaisyRips.sphereBouquetThreeIntegralH3_rank
#print axioms DaisyRips.sphereBouquetThreeIntegralH3_finrank
#check DaisyRips.sphereBouquetThreeIntegralH3_finrank
#print axioms DaisyRips.sphereBouquetTwoIntegralH2_rank
#check DaisyRips.sphereBouquetTwoIntegralH2_rank
#print axioms DaisyRips.sphereBouquetTwoIntegralH2_finrank
#check DaisyRips.sphereBouquetTwoIntegralH2_finrank
#print axioms DaisyRips.sphereBouquetThree_count_eq_of_integralH3Iso
#check DaisyRips.sphereBouquetThree_count_eq_of_integralH3Iso
#print axioms DaisyRips.sphereBouquetTwo_count_eq_of_integralH2Iso
#check DaisyRips.sphereBouquetTwo_count_eq_of_integralH2Iso
#print axioms DaisyRips.sphereBouquetThree_count_eq_of_homotopyEquiv
#check DaisyRips.sphereBouquetThree_count_eq_of_homotopyEquiv
#print axioms DaisyRips.sphereBouquetTwo_count_eq_of_homotopyEquiv
#check DaisyRips.sphereBouquetTwo_count_eq_of_homotopyEquiv
#print axioms DaisyRips.integralOpenCoverSecond_mono
#check DaisyRips.integralOpenCoverSecond_mono
#print axioms DaisyRips.integralOpenCoverSecond_epi
#check DaisyRips.integralOpenCoverSecond_epi
#print axioms DaisyRips.integralOpenCoverSecond_isIso
#check DaisyRips.integralOpenCoverSecond_isIso
#print axioms DaisyRips.integralOpenCoverHomologyAdditivityIso
#check DaisyRips.integralOpenCoverHomologyAdditivityIso
#print axioms DaisyRips.integralOpenCoverHomologyAdditivityIso_inv
#check DaisyRips.integralOpenCoverHomologyAdditivityIso_inv
#print axioms DaisyRips.PointedOpenContraction
#check DaisyRips.PointedOpenContraction
#print axioms DaisyRips.pointedWedgeAxesHomeomorph_point
#check DaisyRips.pointedWedgeAxesHomeomorph_point
#print axioms DaisyRips.wedgeOpenLeft
#check DaisyRips.wedgeOpenLeft
#print axioms DaisyRips.wedgeOpenRight
#check DaisyRips.wedgeOpenRight
#print axioms DaisyRips.wedgeOpenLeft_isOpen
#check DaisyRips.wedgeOpenLeft_isOpen
#print axioms DaisyRips.wedgeOpenRight_isOpen
#check DaisyRips.wedgeOpenRight_isOpen
#print axioms DaisyRips.wedgeOpenCover
#check DaisyRips.wedgeOpenCover
#print axioms DaisyRips.wedgeOpenLeftProjection
#check DaisyRips.wedgeOpenLeftProjection
#print axioms DaisyRips.wedgeOpenLeftSection
#check DaisyRips.wedgeOpenLeftSection
#print axioms DaisyRips.wedgeOpenLeftContraction
#check DaisyRips.wedgeOpenLeftContraction
#print axioms DaisyRips.wedgeOpenLeftHomotopyEquiv
#check DaisyRips.wedgeOpenLeftHomotopyEquiv
#print axioms DaisyRips.wedgeOpenRightProjection
#check DaisyRips.wedgeOpenRightProjection
#print axioms DaisyRips.wedgeOpenRightSection
#check DaisyRips.wedgeOpenRightSection
#print axioms DaisyRips.wedgeOpenRightContraction
#check DaisyRips.wedgeOpenRightContraction
#print axioms DaisyRips.wedgeOpenRightHomotopyEquiv
#check DaisyRips.wedgeOpenRightHomotopyEquiv
#print axioms DaisyRips.wedgePointedOpenContraction
#check DaisyRips.wedgePointedOpenContraction
#print axioms DaisyRips.wedgePointedOpenContraction_carrier
#check DaisyRips.wedgePointedOpenContraction_carrier
#print axioms DaisyRips.PointedOpenContraction.contractibleSpace
#check DaisyRips.PointedOpenContraction.contractibleSpace
#print axioms DaisyRips.unitPointedOpenContraction
#check DaisyRips.unitPointedOpenContraction
#print axioms DaisyRips.spherePointedOpenContraction
#check DaisyRips.spherePointedOpenContraction
#print axioms DaisyRips.sphereBouquetPointedOpenContraction
#check DaisyRips.sphereBouquetPointedOpenContraction
#print axioms DaisyRips.PointedOpenContraction.mk
#check DaisyRips.PointedOpenContraction.mk
#print axioms DaisyRips.PointedOpenContraction.carrier
#check DaisyRips.PointedOpenContraction.carrier
#print axioms DaisyRips.PointedOpenContraction.isOpen
#check DaisyRips.PointedOpenContraction.isOpen
#print axioms DaisyRips.PointedOpenContraction.mem_point
#check DaisyRips.PointedOpenContraction.mem_point
#print axioms DaisyRips.PointedOpenContraction.contraction
#check DaisyRips.PointedOpenContraction.contraction
#print axioms DaisyRips.PointedOpenContraction.stationary
#check DaisyRips.PointedOpenContraction.stationary

noncomputable example (b : ℕ) :
    DaisyRips.integralSingularHomology 3 (DaisyRips.SphereBouquetThree b) ≅
      ModuleCat.of ℤ (Fin b → ℤ) := DaisyRips.sphereBouquetThreeIntegralH3Iso b
noncomputable example (b : ℕ) :
    DaisyRips.integralSingularHomology 2 (DaisyRips.SphereBouquetTwo b) ≅
      ModuleCat.of ℤ (Fin b → ℤ) := DaisyRips.sphereBouquetTwoIntegralH2Iso b
example (b : ℕ) : Module.rank ℤ (DaisyRips.integralSingularHomology 3
    (DaisyRips.SphereBouquetThree b)) = b := DaisyRips.sphereBouquetThreeIntegralH3_rank b
example (b : ℕ) : Module.finrank ℤ (DaisyRips.integralSingularHomology 2
    (DaisyRips.SphereBouquetTwo b)) = b := DaisyRips.sphereBouquetTwoIntegralH2_finrank b
example {b c : ℕ} (e : ContinuousMap.HomotopyEquiv
    (DaisyRips.SphereBouquetThree b) (DaisyRips.SphereBouquetThree c)) : b=c :=
  DaisyRips.sphereBouquetThree_count_eq_of_homotopyEquiv e
example : Module.finrank ℤ (DaisyRips.integralSingularHomology 3
    (DaisyRips.SphereBouquetThree 0)) = 0 := DaisyRips.sphereBouquetThreeIntegralH3_finrank 0
noncomputable example {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DaisyRips.DownClosed D) (hne : D.Nonempty) :
    DaisyRips.integralSingularHomology 3
      (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex D)) ≅
        ModuleCat.of ℤ (Fin (DaisyRips.explicitGlobalSphereCount D) → ℤ) :=
  DaisyRips.scaleTwoRipsIntegralH3Iso hD hne
example {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DaisyRips.DownClosed D) (hne : D.Nonempty) :
    Module.finrank ℤ (DaisyRips.integralSingularHomology 3
      (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex D))) =
        DaisyRips.explicitGlobalSphereCount D := DaisyRips.scaleTwoRipsIntegralH3_finrank hD hne
noncomputable example {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DaisyRips.DownClosed D) (hS : S∈D)
    (hne : S.Nonempty) :
    DaisyRips.integralSingularHomology 2
      (DaisyRips.geometricRealization (DaisyRips.earlierLinkComplex D S)) ≅
        ModuleCat.of ℤ (Fin (DaisyRips.explicitLocalSphereCount D S) → ℤ) :=
  DaisyRips.earlierLinkIntegralH2Iso hD hS hne

#print axioms DaisyRips.matroidCircuitTag
#check DaisyRips.matroidCircuitTag
#print axioms DaisyRips.matroidIllegalWeighted_eq_inGround
#check DaisyRips.matroidIllegalWeighted_eq_inGround
#print axioms DaisyRips.matroidCircuitTag_mem
#check DaisyRips.matroidCircuitTag_mem
#print axioms DaisyRips.matroidEligibleSwapCount_eq_tag
#check DaisyRips.matroidEligibleSwapCount_eq_tag
#print axioms DaisyRips.matroidCircuitTagFiber
#check DaisyRips.matroidCircuitTagFiber
#print axioms DaisyRips.matroidCircuitTagFiberEquiv
#check DaisyRips.matroidCircuitTagFiberEquiv
#print axioms DaisyRips.matroidCircuitTagFiber_card
#check DaisyRips.matroidCircuitTagFiber_card
#print axioms DaisyRips.sum_matroidMarkedCircuitPairs
#check DaisyRips.sum_matroidMarkedCircuitPairs
#print axioms DaisyRips.matroidIllegalWeighted_eq_markedCircuitSum
#check DaisyRips.matroidIllegalWeighted_eq_markedCircuitSum
#print axioms DaisyRips.matroidIllegalWeighted_eq_circuitContractions
#check DaisyRips.matroidIllegalWeighted_eq_circuitContractions
#print axioms DaisyRips.matroidExplicitGlobalSphereCount_circuitFormula
#check DaisyRips.matroidExplicitGlobalSphereCount_circuitFormula
#print axioms DaisyRips.MatroidFundCircuitFiber
#check DaisyRips.MatroidFundCircuitFiber
#print axioms DaisyRips.MatroidClosureContractionIndep
#check DaisyRips.MatroidClosureContractionIndep
#print axioms DaisyRips.matroidCircuit_sdiff_singleton_isBasis_closure
#check DaisyRips.matroidCircuit_sdiff_singleton_isBasis_closure
#print axioms DaisyRips.matroidCircuitFiber_subset
#check DaisyRips.matroidCircuitFiber_subset
#print axioms DaisyRips.matroidCircuitFiber_closure_inter
#check DaisyRips.matroidCircuitFiber_closure_inter
#print axioms DaisyRips.matroidCircuitFiber_decomposition
#check DaisyRips.matroidCircuitFiber_decomposition
#print axioms DaisyRips.matroidCircuitFiber_remainder_indep
#check DaisyRips.matroidCircuitFiber_remainder_indep
#print axioms DaisyRips.matroidCircuit_union_contractionIndep
#check DaisyRips.matroidCircuit_union_contractionIndep
#print axioms DaisyRips.matroidCircuit_contractionRemainder_union
#check DaisyRips.matroidCircuit_contractionRemainder_union
#print axioms DaisyRips.matroidCircuitFiber_iff_exists
#check DaisyRips.matroidCircuitFiber_iff_exists
#print axioms DaisyRips.matroidCircuitFiberEquiv
#check DaisyRips.matroidCircuitFiberEquiv
#print axioms DaisyRips.matroidCircuitFiberEquiv_apply
#check DaisyRips.matroidCircuitFiberEquiv_apply
#print axioms DaisyRips.matroidCircuitFiberEquiv_symm_apply
#check DaisyRips.matroidCircuitFiberEquiv_symm_apply
#print axioms DaisyRips.matroidCircuitFiberFinsetEquiv
#check DaisyRips.matroidCircuitFiberFinsetEquiv
#print axioms DaisyRips.matroidSphereCountCircuitFormula
#check DaisyRips.matroidSphereCountCircuitFormula
#print axioms DaisyRips.matroidExplicitGlobalSphereCount_order_independent
#check DaisyRips.matroidExplicitGlobalSphereCount_order_independent
#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3CircuitIso
#check DaisyRips.matroidScaleTwoRipsIntegralH3CircuitIso
#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_circuitFormula
#check DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_circuitFormula
#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_rank_circuitFormula
#check DaisyRips.matroidScaleTwoRipsIntegralH3_rank_circuitFormula
#print axioms DaisyRips.matroidIndependenceFamily_downClosed
#check DaisyRips.matroidIndependenceFamily_downClosed
#print axioms DaisyRips.matroidIndependenceFamily_empty
#check DaisyRips.matroidIndependenceFamily_empty
#print axioms DaisyRips.matroidIndependenceFamily_nonempty
#check DaisyRips.matroidIndependenceFamily_nonempty
#print axioms DaisyRips.matroidEligibleSwapIndices_of_notMem_ground
#check DaisyRips.matroidEligibleSwapIndices_of_notMem_ground
#print axioms DaisyRips.matroidEligibleSwapCount_of_notMem_ground
#check DaisyRips.matroidEligibleSwapCount_of_notMem_ground
#print axioms DaisyRips.matroidIllegalInsertion_mem_closure
#check DaisyRips.matroidIllegalInsertion_mem_closure
#print axioms DaisyRips.matroidReplacement_coe
#check DaisyRips.matroidReplacement_coe
#print axioms DaisyRips.matroid_mem_fundCircuit_iff_replacement
#check DaisyRips.matroid_mem_fundCircuit_iff_replacement
#print axioms DaisyRips.matroidEligibleSwapIndices_eq_fundCircuit
#check DaisyRips.matroidEligibleSwapIndices_eq_fundCircuit
#print axioms DaisyRips.matroidEligibleSwapCount_eq_fundCircuit
#check DaisyRips.matroidEligibleSwapCount_eq_fundCircuit
#print axioms DaisyRips.matroidIndependenceFamily
#check DaisyRips.matroidIndependenceFamily
#print axioms DaisyRips.mem_matroidIndependenceFamily
#check DaisyRips.mem_matroidIndependenceFamily
#print axioms DaisyRips.matroidCircuitFinsets
#check DaisyRips.matroidCircuitFinsets
#print axioms DaisyRips.mem_matroidCircuitFinsets
#check DaisyRips.mem_matroidCircuitFinsets
#print axioms DaisyRips.matroidIndependentSetCount
#check DaisyRips.matroidIndependentSetCount
#print axioms DaisyRips.matroidIndependentSetCount_eq_natCard
#check DaisyRips.matroidIndependentSetCount_eq_natCard
#print axioms DaisyRips.matroidCircuitContractionCount
#check DaisyRips.matroidCircuitContractionCount
#print axioms DaisyRips.matroidMarkedCircuitPairs
#check DaisyRips.matroidMarkedCircuitPairs
#print axioms DaisyRips.mem_matroidMarkedCircuitPairs
#check DaisyRips.mem_matroidMarkedCircuitPairs
#print axioms DaisyRips.matroidInGroundIllegalPairs
#check DaisyRips.matroidInGroundIllegalPairs
#print axioms DaisyRips.mem_matroidInGroundIllegalPairs
#check DaisyRips.mem_matroidInGroundIllegalPairs

open scoped Classical Matroid

example {α : Type*} [LinearOrder α] [Fintype α] (M : Matroid α) :
    DaisyRips.explicitGlobalSphereCount (DaisyRips.matroidIndependenceFamily M) =
      (∑ S ∈ (DaisyRips.matroidIndependenceFamily M).toFinset,
        (S.card.choose 3 + (S.card-1).choose 3)) +
      ∑ C ∈ DaisyRips.matroidCircuitFinsets M,
        (C.card-1).choose 3 * DaisyRips.matroidIndependentSetCount
          (M ／ M.closure (C : Set α)) := DaisyRips.matroidSphereCountCircuitFormula M
example {α : Type*} [Fintype α] (M : Matroid α) (o₁ o₂ : LinearOrder α) :
    @DaisyRips.explicitGlobalSphereCount α o₁ _ (DaisyRips.matroidIndependenceFamily M) =
    @DaisyRips.explicitGlobalSphereCount α o₂ _ (DaisyRips.matroidIndependenceFamily M) :=
  DaisyRips.matroidExplicitGlobalSphereCount_order_independent M o₁ o₂
noncomputable example {α : Type} [LinearOrder α] [Fintype α] (M : Matroid α) :
    DaisyRips.integralSingularHomology 3
      (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex
        (DaisyRips.matroidIndependenceFamily M))) ≅
      ModuleCat.of ℤ (Fin
        ((∑ S ∈ (DaisyRips.matroidIndependenceFamily M).toFinset,
          (S.card.choose 3 + (S.card-1).choose 3)) +
         ∑ C ∈ DaisyRips.matroidCircuitFinsets M,
          (C.card-1).choose 3 * DaisyRips.matroidIndependentSetCount
            (M ／ M.closure (C : Set α))) → ℤ) :=
  DaisyRips.matroidScaleTwoRipsIntegralH3CircuitIso M
example {α : Type} [LinearOrder α] [Fintype α] (M : Matroid α) :
    Module.finrank ℤ (DaisyRips.integralSingularHomology 3
      (DaisyRips.geometricRealization (DaisyRips.scaleTwoRipsComplex
        (DaisyRips.matroidIndependenceFamily M)))) =
      (∑ S ∈ (DaisyRips.matroidIndependenceFamily M).toFinset,
        (S.card.choose 3 + (S.card-1).choose 3)) +
      ∑ C ∈ DaisyRips.matroidCircuitFinsets M,
        (C.card-1).choose 3 * DaisyRips.matroidIndependentSetCount
          (M ／ M.closure (C : Set α)) :=
  DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_circuitFormula M
noncomputable example {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (C : Finset α) (j : α)
    (hC : M.IsCircuit (C : Set α)) (hj : j ∈ C) :
    {S : Finset α // M.Indep (S : Set α) ∧ j ∉ S ∧
      M.fundCircuit j (S : Set α) = (C : Set α)} ≃
    {R : Finset α // (M ／ M.closure (C : Set α)).Indep (R : Set α)} :=
  DaisyRips.matroidCircuitFiberFinsetEquiv M C j hC hj

#print axioms DaisyRips.matroidFinsetRank

#print axioms DaisyRips.matroidFinsetRank_le_card

#print axioms DaisyRips.matroidFinsetRank_le_rank

#print axioms DaisyRips.matroidFinsetRank_eq_card_iff

#print axioms DaisyRips.matroidFinsetNullity_eq_zero_iff

#print axioms DaisyRips.matroidTuttePolynomial

#print axioms DaisyRips.matroidTuttePolynomial_eval

#print axioms DaisyRips.matroidTuttePolynomial_eval_two_one

#print axioms DaisyRips.matroidTuttePolynomial_eval_two_two

#print axioms DaisyRips.matroidCircuitContractionCount_eq_tutte_eval

#print axioms DaisyRips.matroidTuttePolynomial_emptyOn

#print axioms DaisyRips.matroidTuttePolynomial_single_loop

#print axioms DaisyRips.matroidTuttePolynomial_single_coloop

#print axioms DaisyRips.matroidTutteCircuitSphereCount

#print axioms DaisyRips.matroidTutteCircuitSphereCount_eq_circuitCount

#print axioms DaisyRips.matroidSphereCountTutteFormula

#print axioms DaisyRips.matroidSphereCountTutteFormula_int

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3TutteIso

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_tutteFormula

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_rank_tutteFormula

#print axioms DaisyRips.matroidFinsetRank_natCast

#print axioms DaisyRips.matroidRank_natCast

#print axioms DaisyRips.matroidFinsetRank_dual_add_rank

#print axioms DaisyRips.matroidRank_add_dual_rank

#print axioms DaisyRips.matroidFinset_dual_defects

#print axioms DaisyRips.matroidTuttePolynomial_dual

#print axioms DaisyRips.matroidTuttePolynomial_eval_dual

#print axioms DaisyRips.matroidSpanningSetCount

#print axioms DaisyRips.matroidDualIndependentSpanningEquiv

#print axioms DaisyRips.matroidSpanningSetCount_eq_dualIndependentSetCount

#print axioms DaisyRips.matroidTuttePolynomial_eval_one_two

#print axioms DaisyRips.matroidDeleteElem_groundFinset

#print axioms DaisyRips.matroidContractElem_groundFinset

#print axioms DaisyRips.matroidFinsetRank_ground

#print axioms DaisyRips.matroidFinsetRank_deleteElem

#print axioms DaisyRips.matroidRank_deleteElem

#print axioms DaisyRips.matroidRank_contractElem_add_singleton

#print axioms DaisyRips.matroidFinsetRank_contractElem_add_singleton

#print axioms DaisyRips.matroidTutteSubsetTerm

#print axioms DaisyRips.matroidTuttePolynomial_eq_sumTerm

#print axioms DaisyRips.matroidTutteSubsetTerm_deleteElem

#print axioms DaisyRips.matroidTutteSubsetTerm_insert_contractElem

#print axioms DaisyRips.matroidTuttePolynomial_delete_contraction_split

#print axioms DaisyRips.matroidRank_deleteElem_of_not_isColoop

#print axioms DaisyRips.matroidFinsetRank_singleton_of_isLoop

#print axioms DaisyRips.matroidFinsetRank_singleton_of_isNonloop

#print axioms DaisyRips.matroidTuttePolynomial_delete_contraction

#print axioms DaisyRips.matroidTuttePolynomial_loop

#print axioms DaisyRips.matroidTuttePolynomial_coloop

#print axioms DaisyRips.matroidTuttePolynomial_deleteElem_of_notMem_ground

#print axioms DaisyRips.matroidTuttePolynomial_contractElem_of_notMem_ground

#print axioms DaisyRips.matroidTuttePolynomial_eval_delete_contraction

#print axioms DaisyRips.matroidTuttePolynomial_eval_loop

#print axioms DaisyRips.matroidTuttePolynomial_eval_coloop

#print axioms DaisyRips.matroidIndependentSetCount_delete_contraction

#print axioms DaisyRips.matroidIndependentSetCount_delete_loop

#print axioms DaisyRips.matroidTuttePolynomial_exists_natLift

#print axioms DaisyRips.matroidTutteNatPolynomial

#print axioms DaisyRips.matroidTutteNatPolynomial_map_int

#print axioms DaisyRips.matroidTuttePolynomial_coeff_nonneg

#print axioms DaisyRips.matroidTutteNatPolynomial_coeff_cast

#print axioms DaisyRips.matroidTutteNatPolynomial_unique

#print axioms DaisyRips.matroidTutteNatPolynomial_emptyOn

#print axioms DaisyRips.matroidTutteNatPolynomial_delete_contraction

#print axioms DaisyRips.matroidTutteNatPolynomial_loop

#print axioms DaisyRips.matroidTutteNatPolynomial_coloop

#print axioms DaisyRips.matroidTuttePolynomial_ne_zero

#print axioms DaisyRips.matroidTutteNatPolynomial_ne_zero

#print axioms DaisyRips.matroidTuttePolynomial_coeff_pos_of_mem_support

#print axioms DaisyRips.matroidTuttePolynomial_eval_nonneg

#print axioms DaisyRips.matroidTuttePolynomial_eval_pos

#print axioms DaisyRips.matroidIndependentLayerFinsets

#print axioms DaisyRips.mem_matroidIndependentLayerFinsets

#print axioms DaisyRips.matroidIndependentLayerCount

#print axioms DaisyRips.matroidIndep_card_le_rank

#print axioms DaisyRips.matroidIndependentSetCount_eq_sum_layers

#print axioms DaisyRips.matroidIndependentLayerCount_zero

#print axioms DaisyRips.matroidIndependentLayerCount_eq_zero_of_rank_lt

#print axioms DaisyRips.matroidIndependentLayerCount_one

#print axioms DaisyRips.matroidIndependentSetCount_rank_two

#print axioms DaisyRips.matroidIndependentSetCount_rank_three

#print axioms DaisyRips.matroidSpanning_iff_exists_indep_card

#print axioms DaisyRips.matroidIndep_iff_dual_complement_rank

#print axioms DaisyRips.matroidIndep_iff_dual_complement_contains_basis

#print axioms DaisyRips.matroidIndep_of_dual_rank_two_iff

#print axioms DaisyRips.matroidIndep_of_dual_rank_three_iff

#print axioms DaisyRips.matroidLoopsFinset_subset_ground

#print axioms DaisyRips.matroidFinsetRank_eq_zero_iff_subset_loops

#print axioms DaisyRips.matroidFinsetRank_of_dual_rank_two

#print axioms DaisyRips.matroidFinsetRank_of_dual_rank_three

#print axioms DaisyRips.matroidTuttePolynomial_eval_two_one_rank_two

#print axioms DaisyRips.matroidTuttePolynomial_eval_two_one_rank_three

#print axioms DaisyRips.matroidDualRankLayerFinsets

#print axioms DaisyRips.mem_matroidDualRankLayerFinsets

#print axioms DaisyRips.matroidDualRankLayerCount

#print axioms DaisyRips.matroidDualComplementRankLayer

#print axioms DaisyRips.matroidDualComplementRankLayer_eval_one

#print axioms DaisyRips.matroidIndependencePolynomial_eq_dual_top_layer

#print axioms DaisyRips.matroidIndependentSetCount_eq_dual_top_layer

#print axioms DaisyRips.matroidDualComplementRankLayer_sum

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_two

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_three

#print axioms DaisyRips.matroidDualRankLayerFinsets_zero

#print axioms DaisyRips.matroidDualComplementRankLayer_zero

#print axioms DaisyRips.matroidDualRankLayerCount_zero

#print axioms DaisyRips.matroidIndependentSetCount_dual_rank_two

#print axioms DaisyRips.matroidIndependentSetCount_dual_rank_three

#print axioms DaisyRips.matroidTuttePolynomial_eval_two_one_dual_rank_two

#print axioms DaisyRips.matroidTuttePolynomial_eval_two_one_dual_rank_three

#print axioms DaisyRips.matroidClosureFinset

#print axioms DaisyRips.matroidClosureFinset_isFlat

#print axioms DaisyRips.matroidClosureFinset_rank

#print axioms DaisyRips.matroidSubset_closureFinset

#print axioms DaisyRips.matroidFlatFinset_subset_ground

#print axioms DaisyRips.matroidClosureFinset_subset_flat

#print axioms DaisyRips.matroidFinsetRank_mono

#print axioms DaisyRips.matroidClosureFinset_eq_flat_of_rank_eq

#print axioms DaisyRips.matroidRankFlatFinsets

#print axioms DaisyRips.mem_matroidRankFlatFinsets

#print axioms DaisyRips.matroidClosureFiberFinsets

#print axioms DaisyRips.mem_matroidClosureFiberFinsets

#print axioms DaisyRips.matroidClosureFiber_subset

#print axioms DaisyRips.matroidClosureFiber_rank

#print axioms DaisyRips.matroidClosureFiberPolynomial

#print axioms DaisyRips.matroidFlatWeight

#print axioms DaisyRips.matroidWeightedPowerset_eq_flatWeight

#print axioms DaisyRips.matroidFlat_rankStratum_eq_sum_closureFibers

#print axioms DaisyRips.matroidFlatWeight_eq_rankStrata

#print axioms DaisyRips.matroidClosureFinset_eq_self

#print axioms DaisyRips.matroidLoopsFinset_isFlat

#print axioms DaisyRips.matroidLoopsFinset_rank

#print axioms DaisyRips.matroidFlat_loopsFinset_subset

#print axioms DaisyRips.matroidRankFlatFinsets_zero

#print axioms DaisyRips.matroidRankFlatFinsets_below_zero

#print axioms DaisyRips.matroidRankFlatFinsets_below_self

#print axioms DaisyRips.matroidLoopFiberPolynomial

#print axioms DaisyRips.matroidFlatWeight_rank_one

#print axioms DaisyRips.matroidFlatWeight_rank_two

#print axioms DaisyRips.matroidRankStratumPolynomial

#print axioms DaisyRips.matroidRankStratumPolynomial_eq_sum_closureFibers

#print axioms DaisyRips.matroidDualComplementRankLayer_eq_stratum

#print axioms DaisyRips.matroidRankStratumPolynomial_zero

#print axioms DaisyRips.matroidParallelClassOfFlat

#print axioms DaisyRips.matroidNonloop_closure_eq_rankOneFlat

#print axioms DaisyRips.matroidRankOneFlat_parallelClass_rep

#print axioms DaisyRips.matroidFlat_card_eq_loops_add_nonloop_part

#print axioms DaisyRips.matroidRankOneFlat_parallelClass_nonempty

#print axioms DaisyRips.matroidIndependentPair_unique_line

#print axioms DaisyRips.matroidFlat_card_eq_loops_add_parallelClasses

#print axioms DaisyRips.matroidDistinctRankOneFlats_unique_line

#print axioms DaisyRips.matroidPointLineDegree

#print axioms DaisyRips.matroidFlatIncidenceEta

#print axioms DaisyRips.matroidRankStratumPolynomial_one_compressed

#print axioms DaisyRips.matroidLinePointFiber_sum

#print axioms DaisyRips.matroidRankStratumPolynomial_two_compressed

#print axioms DaisyRips.matroidFlatIncidenceEta_map

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_two_compressed

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_three_compressed

#print axioms DaisyRips.matroidLoopFiberPolynomial_closed

#print axioms DaisyRips.matroidRankOneFlatWeight_parallelClass

#print axioms DaisyRips.matroidLineClassMass

#print axioms DaisyRips.matroidRankTwoFlatWeight_lineClassMass

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_two_parallelClasses

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_three_lineIncidence

#print axioms DaisyRips.matroidFlatWeight_eval_one

#print axioms DaisyRips.matroidLoopFiberPolynomial_eval_one

#print axioms DaisyRips.matroidFlatIncidenceEtaInt

#print axioms DaisyRips.matroidFlatIncidenceEtaInt_cast

#print axioms DaisyRips.matroidIndependentSetCount_dual_rank_two_parallelClasses_rat

#print axioms DaisyRips.matroidIndependentSetCount_dual_rank_three_lineIncidence_rat

#print axioms DaisyRips.matroidIndependentSetCount_dual_rank_two_parallelClasses

#print axioms DaisyRips.matroidIndependentSetCount_dual_rank_three_lineIncidence

#print axioms DaisyRips.matroidTuttePolynomial_eval_two_one_dual_rank_two_parallelClasses

#print axioms DaisyRips.matroidTuttePolynomial_eval_two_one_dual_rank_three_lineIncidence

-- Actual circuit/dual-hyperplane correspondence and extended girth.

#print axioms DaisyRips.matroidIsHyperplaneFinset

#print axioms DaisyRips.matroidHyperplaneFinsets

#print axioms DaisyRips.mem_matroidHyperplaneFinsets

#print axioms DaisyRips.matroidHyperplane_subset_ground

#print axioms DaisyRips.matroidFlat_insert_rank

#print axioms DaisyRips.matroidFlat_eq_ground_of_rank_eq

#print axioms DaisyRips.matroidHyperplane_iff_maximalProperFlat

#print axioms DaisyRips.matroidCircuit_rank_add_one

#print axioms DaisyRips.matroidIsCircuit_iff_dual_complement_hyperplane

#print axioms DaisyRips.matroidCircuitHyperplaneEquiv

#print axioms DaisyRips.matroidCircuitFinsets_eq_image_dual_hyperplanes

#print axioms DaisyRips.matroidHyperplaneFinsets_rank_two

#print axioms DaisyRips.matroidHyperplaneFinsets_rank_three

#print axioms DaisyRips.matroidGirth

#print axioms DaisyRips.matroidCircuitFinsets_nonempty_iff_dual_rank_pos

#print axioms DaisyRips.matroidHyperplaneFinsets_nonempty_iff_rank_pos

#print axioms DaisyRips.matroidGirth_eq_top_iff_no_circuit

#print axioms DaisyRips.matroidGirth_eq_top_iff_dual_rank_zero

#print axioms DaisyRips.matroidGirth_le_circuit_card

#print axioms DaisyRips.matroidGirth_pos

#print axioms DaisyRips.matroidGirth_eq_ground_card_sub_max_dual_hyperplane

#print axioms DaisyRips.matroidCircuitFinsets_dual_rank_two

#print axioms DaisyRips.matroidCircuitFinsets_dual_rank_three

#print axioms DaisyRips.matroidCircuit_card_eq_dual_hyperplane_card

#print axioms DaisyRips.matroidCircuit_card_dual_rank_two

#print axioms DaisyRips.matroidCircuit_card_dual_rank_three

#print axioms DaisyRips.matroidRankOneFlats_max_card_eq_loops_add_max_class

#print axioms DaisyRips.matroidRankTwoFlats_max_card_eq_loops_add_max_line_mass

#print axioms DaisyRips.matroidGirth_dual_rank_two

#print axioms DaisyRips.matroidGirth_dual_rank_three

#print axioms DaisyRips.matroidGirth_attained_at_dual_hyperplane

-- Actual closure-contraction factors and closed weighted circuit corrections.

#print axioms DaisyRips.matroidContractClosure_indep_iff

#print axioms DaisyRips.matroidIndependentSetCount_contractClosure

#print axioms DaisyRips.matroidRestrictFlat_spanning_iff_closureFiber

#print axioms DaisyRips.matroidSpanningSetCount_restrict_flat

#print axioms DaisyRips.matroidDual_contract_complement_flat

#print axioms DaisyRips.matroidContractionCount_complement_flat

#print axioms DaisyRips.matroidClosureFiberPolynomial_eval_one

#print axioms DaisyRips.matroidClosureFiberCount_rank_one

#print axioms DaisyRips.matroidClosureFiberCount_rank_one_nat

#print axioms DaisyRips.matroidClosureFiberCount_rank_two

#print axioms DaisyRips.matroidLineSigmaInt

#print axioms DaisyRips.matroidLineSigmaInt_nonneg

#print axioms DaisyRips.matroidLineSigma

#print axioms DaisyRips.matroidLineSigma_cast

#print axioms DaisyRips.matroidClosureFiberCount_rank_two_nat

#print axioms DaisyRips.matroidContractionCount_rankOneFlat

#print axioms DaisyRips.matroidContractionCount_rankTwoFlat

#print axioms DaisyRips.matroidTutteClosureContraction_rankOneFlat

#print axioms DaisyRips.matroidTutteClosureContraction_rankTwoFlat

#print axioms DaisyRips.sum_matroidCircuits_eq_dual_hyperplanes

#print axioms DaisyRips.matroidCircuitCorrection

#print axioms DaisyRips.matroidCircuitCorrection_dual_rank_two

#print axioms DaisyRips.matroidCircuitCorrection_dual_rank_three

#print axioms DaisyRips.matroidSphereCount_dual_rank_two_closed_correction

#print axioms DaisyRips.matroidSphereCount_dual_rank_three_closed_correction

#print axioms DaisyRips.matroidSphereCount_dual_rank_two_phi_closed_correction

#print axioms DaisyRips.matroidSphereCount_dual_rank_three_phi_closed_correction

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_two_closed_correction

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_three_closed_correction

-- Affine Phi/linear binomial moments and genuine additive flat formulas.

#print axioms DaisyRips.faceSphereLinearValue

#print axioms DaisyRips.faceSpherePolynomialValue_eq_one_add_linear

#print axioms DaisyRips.shiftedBinomial_derivative_moments

#print axioms DaisyRips.faceSphereLinearValue_shiftedBinomial

#print axioms DaisyRips.matroidBooleanBeta

#print axioms DaisyRips.matroidFlatContribution

#print axioms DaisyRips.faceSpherePolynomialValue_boolean

#print axioms DaisyRips.faceSphereLinearValue_flat

#print axioms DaisyRips.faceSphereLinearValue_boolean

#print axioms DaisyRips.faceSphereLinearValue_flatWeight

#print axioms DaisyRips.faceSphereLinearValue_loopFiber

#print axioms DaisyRips.matroidIndependencePhi_dual_rank_two_additive

#print axioms DaisyRips.matroidIndependencePhi_dual_rank_three_additive

#print axioms DaisyRips.matroidPartitionQ

#print axioms DaisyRips.matroidSphereCount_dual_rank_two_partition

#print axioms DaisyRips.matroidSphereCount_dual_rank_three_incidence_additive

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_two_partition

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_three_incidence_additive

-- Genuine Q concavity, complete sharp capped-partition optimizer, actual sphere/H3 bounds.

#print axioms DaisyRips.matroidPartitionQ_zero

#print axioms DaisyRips.matroidPartitionQ_rational_formula

#print axioms DaisyRips.matroidQConcavityCertificate

#print axioms DaisyRips.matroidQConcavityCertificate_nonneg

#print axioms DaisyRips.matroidPartitionQ_second_difference_certificate

#print axioms DaisyRips.matroidPartitionQ_strict_second_difference

#print axioms DaisyRips.matroidPartitionQ_strict_decreasing_differences

#print axioms DaisyRips.matroidPartitionQ_strict_transfer

#print axioms DaisyRips.matroidPartitionQ_strict_subadditive

#print axioms DaisyRips.cappedCanonicalParts

#print axioms DaisyRips.cappedPartitionCost

#print axioms DaisyRips.cappedCanonicalParts_sum

#print axioms DaisyRips.cappedCanonicalParts_pos_le

#print axioms DaisyRips.cappedCanonicalPartition

#print axioms DaisyRips.cappedCanonicalParts_cost

#print axioms DaisyRips.strictTransfer_cappedPartition_minimum

#print axioms DaisyRips.cappedCanonicalParts_add_cap

#print axioms DaisyRips.matroidPartitionQ_all_capped_partitions_minimum

#print axioms DaisyRips.matroidPartitionQ_capped_partition_minimum

#print axioms DaisyRips.matroidParallelClassSizeParts

#print axioms DaisyRips.matroidMaxParallelClassSize

#print axioms DaisyRips.matroidParallelClassSizeParts_pos_le

#print axioms DaisyRips.matroidParallelClassSizeParts_sum

#print axioms DaisyRips.matroidParallelClassSizeParts_cost

#print axioms DaisyRips.matroidMaxParallelClassSize_rank_two_pos

#print axioms DaisyRips.matroidLoops_add_maxParallelClassSize_le_ground

#print axioms DaisyRips.matroidCorankTwo_ground_eq_loops_add_cap_add_girth

#print axioms DaisyRips.matroidFixedLoopCanonicalValue

#print axioms DaisyRips.matroidSphereCount_corank_two_fixed_loop_minimum

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_two_fixed_loop_minimum

-- All-cap cross-loop strict comparison and actual corank-two global sphere/H3 bounds.

#print axioms DaisyRips.matroidCrossLoopC

#print axioms DaisyRips.matroidCrossLoopJ

#print axioms DaisyRips.matroidCrossLoopR

#print axioms DaisyRips.matroidCrossLoopT

#print axioms DaisyRips.matroidCrossLoopN

#print axioms DaisyRips.matroidCrossLoopM

#print axioms DaisyRips.matroidCrossLoopGap

#print axioms DaisyRips.matroidCrossLoopGap_residue_formula

#print axioms DaisyRips.matroidCrossLoopGap_decomposition

#print axioms DaisyRips.matroidCrossLoopR_pos

#print axioms DaisyRips.matroidCrossLoopM_high_pos

#print axioms DaisyRips.matroidCrossLoopN_high_pos

#print axioms DaisyRips.matroidCrossLoopM_low_pos

#print axioms DaisyRips.matroidCrossLoopN_low_pos

#print axioms DaisyRips.matroidCrossLoopGap_cap2_residue0_pos

#print axioms DaisyRips.matroidCrossLoopGap_cap2_residue1_pos

#print axioms DaisyRips.matroidCrossLoopGap_cap3_residue0_pos

#print axioms DaisyRips.matroidCrossLoopGap_cap3_residue1_pos

#print axioms DaisyRips.matroidCrossLoopGap_cap3_residue2_pos

#print axioms DaisyRips.matroidCrossLoopGap_cap4_residue0_pos

#print axioms DaisyRips.matroidCrossLoopGap_cap4_residue1_pos

#print axioms DaisyRips.matroidCrossLoopGap_cap4_residue2_pos

#print axioms DaisyRips.matroidCrossLoopGap_cap4_residue3_pos

#print axioms DaisyRips.matroidCrossLoopGap_large_pos

#print axioms DaisyRips.matroidCrossLoopGap_pos

#print axioms DaisyRips.matroidCorankTwoGlobalReference

#print axioms DaisyRips.matroidFixedLoopCanonicalValue_cross_loop_strict

#print axioms DaisyRips.matroidFixedLoopCanonicalValue_cross_loop_all_admissible

#print axioms DaisyRips.matroidCorankTwoReferenceProfile

#print axioms DaisyRips.matroidCorankTwo_cap_one_iff_reference_profile

#print axioms DaisyRips.matroidSphereCount_corank_two_global_minimum

#print axioms DaisyRips.matroidSphereCount_corank_two_boundary

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_two_global_minimum

-- Genuine finite uniform/free realization and actual-ground isomorphism equality classification.

#print axioms DaisyRips.finiteUniformMatroid

#print axioms DaisyRips.finiteUniformMatroid_ground

#print axioms DaisyRips.finiteUniformMatroid_indep_iff

#print axioms DaisyRips.finiteUniformMatroid_isBase_of_card

#print axioms DaisyRips.finiteUniformMatroid_eRank

#print axioms DaisyRips.finiteUniformMatroid_isBase_iff

#print axioms DaisyRips.finiteUniformMatroid_dual

#print axioms DaisyRips.matroidSum_dual

#print axioms DaisyRips.MatroidGroundIso

#print axioms DaisyRips.MatroidGroundIso.indep_iff

#print axioms DaisyRips.MatroidGroundIso.ofIndepEquiv

#print axioms DaisyRips.MatroidGroundIso.refl

#print axioms DaisyRips.MatroidGroundIso.symm

#print axioms DaisyRips.MatroidGroundIso.trans

#print axioms DaisyRips.matroidMapEquiv_dual

#print axioms DaisyRips.MatroidGroundIso.dual

#print axioms DaisyRips.MatroidGroundIso.isBase_iff

#print axioms DaisyRips.matroidNonloopPairsIndependent

#print axioms DaisyRips.matroidCapOne_nonloopPairs

#print axioms DaisyRips.matroidNonloopPairs_capOne

#print axioms DaisyRips.matroidRankTwoSingleton_indep_iff

#print axioms DaisyRips.MatroidGroundIso.nonloop_iff

#print axioms DaisyRips.MatroidGroundIso.pair_indep_iff

#print axioms DaisyRips.MatroidGroundIso.nonloopPairs_of_target

#print axioms DaisyRips.matroidLoopSplitEquiv

#print axioms DaisyRips.matroidLoopPartitionEquiv

#print axioms DaisyRips.matroidLoopPartitionEquiv_nonloop_iff

#print axioms DaisyRips.matroidRankTwoSingleton_ground_indep_iff

#print axioms DaisyRips.matroidRankTwoSingleton_groundIso

#print axioms DaisyRips.finiteSumEnumerationOrder

#print axioms DaisyRips.matroidRankTwoLoopRepresentative

#print axioms DaisyRips.matroidUniformFreeRepresentative

#print axioms DaisyRips.matroidSum_loopy_eRank

#print axioms DaisyRips.matroidRankTwoLoopRepresentative_ground

#print axioms DaisyRips.matroidRankTwoLoopRepresentative_eRank

#print axioms DaisyRips.matroidRankTwoLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankTwoLoopRepresentative_loops

#print axioms DaisyRips.matroidRankTwoLoopRepresentative_nonloops

#print axioms DaisyRips.matroidRankTwoLoopRepresentative_loop_ncard

#print axioms DaisyRips.matroidRankTwoLoopRepresentative_nonloop_ncard

#print axioms DaisyRips.matroidRankTwoLoopRepresentative_nonloopPairs

#print axioms DaisyRips.matroidRankTwoLoopRepresentative_cap_one

#print axioms DaisyRips.matroidUniformFreeRepresentative_dual

#print axioms DaisyRips.matroidUniformFreeRepresentative_ground

#print axioms DaisyRips.matroidUniformFreeRepresentative_ground_card

#print axioms DaisyRips.matroidUniformFreeRepresentative_dual_rank

#print axioms DaisyRips.matroidUniformFreeRepresentative_rank

#print axioms DaisyRips.matroidUniformFreeRepresentative_girth

#print axioms DaisyRips.matroidUniformFreeRepresentative_profile

#print axioms DaisyRips.matroidUniformFreeRepresentative_sphere_value

#print axioms DaisyRips.matroidUniformFreeRepresentative_integralH3_finrank_value

#print axioms DaisyRips.matroidCorankTwo_girth_add_one_le_ground_card

#print axioms DaisyRips.matroidCorankTwoProfile_groundIso

#print axioms DaisyRips.matroidCorankTwo_profile_iff_uniformFree_iso

#print axioms DaisyRips.matroidSphereCount_corank_two_uniformFree_minimum

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_two_uniformFree_minimum

#print axioms DaisyRips.MatroidGroundIso.mk

#print axioms DaisyRips.MatroidGroundIso.toEquiv

#print axioms DaisyRips.MatroidGroundIso.map_eq

-- Actual weighted dual-line comparisons.

#print axioms DaisyRips.matroidPointsOnLine

#print axioms DaisyRips.matroidPointsOnLine_subset

#print axioms DaisyRips.matroidPointsOnLine_inter

#print axioms DaisyRips.matroidSelectedLinePairs

#print axioms DaisyRips.matroidPointPair_unique_line

#print axioms DaisyRips.matroidSelectedLinePairs_pairwiseDisjoint

#print axioms DaisyRips.matroidSelectedLinePairs_biUnion

#print axioms DaisyRips.matroidSelectedLinePairs_sum

#print axioms DaisyRips.matroidSelectedLinePairs_card

#print axioms DaisyRips.matroidSelectedLinePairs_weighted_budget

#print axioms DaisyRips.matroidTypedLinePairs

#print axioms DaisyRips.matroidTypedLinePairs_pairwiseDisjoint

#print axioms DaisyRips.matroidTypedLinePairs_biUnion

#print axioms DaisyRips.matroidTypedLinePairs_sum

#print axioms DaisyRips.matroidTypedLinePairs_card

#print axioms DaisyRips.matroidTypedLinePairs_budget

#print axioms DaisyRips.matroidPointDifference

#print axioms DaisyRips.matroidWeightedLineValue

#print axioms DaisyRips.matroidWeightedLineDelta

#print axioms DaisyRips.matroidPairBaseline

#print axioms DaisyRips.matroidPointsOnLine_sum

#print axioms DaisyRips.matroidWeightedLineValue_actual

#print axioms DaisyRips.matroidSphereCount_dual_rank_three_line_values

#print axioms DaisyRips.matroidSphereCount_dual_rank_three_weighted_line_replacement

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_three_weighted_line_replacement

#print axioms DaisyRips.weightedLineDelta111

#print axioms DaisyRips.weightedLineDelta211

#print axioms DaisyRips.weightedLineDelta1111

#print axioms DaisyRips.matroidWeightedLineDelta_pair

#print axioms DaisyRips.matroidWeightedLineDelta_111

#print axioms DaisyRips.matroidWeightedLineDelta_211

#print axioms DaisyRips.matroidWeightedLineDelta_1111

#print axioms DaisyRips.weightedLineC4

#print axioms DaisyRips.weightedLineP4

#print axioms DaisyRips.weightedLineQ4

#print axioms DaisyRips.weightedLineC4_pos

#print axioms DaisyRips.weightedLineP4_pos

#print axioms DaisyRips.weightedLineQ4_pos

#print axioms DaisyRips.weightedLineDelta1111_certificate

#print axioms DaisyRips.weightedLineDelta111_density_certificate

#print axioms DaisyRips.weightedLineDelta211_density_certificate

#print axioms DaisyRips.weightedLineDelta111_neg

#print axioms DaisyRips.weightedLineCapFour_cost_comparisons

#print axioms DaisyRips.weightedSingletonCount

#print axioms DaisyRips.weightedDoubleCount

#print axioms DaisyRips.weightedLineCapFour_profile

#print axioms DaisyRips.weightedLineCapFour_local_comparisons

#print axioms DaisyRips.matroidPointsOnLine_card_ge_two

#print axioms DaisyRips.matroidParallelClass_card_pos

#print axioms DaisyRips.matroidSingletonPoints

#print axioms DaisyRips.matroidDoublePoints

#print axioms DaisyRips.matroidSingletonPoints_subset

#print axioms DaisyRips.matroidDoublePoints_subset

#print axioms DaisyRips.matroidSingletonDoublePoints_disjoint

#print axioms DaisyRips.matroidSingletonPoints_onLine

#print axioms DaisyRips.matroidDoublePoints_onLine

#print axioms DaisyRips.matroidSingletonLinePairs_budget

#print axioms DaisyRips.matroidMixedLinePairs_budget

#print axioms DaisyRips.matroidSphereCount_dual_rank_three_cap_four_comparisons

#print axioms DaisyRips.matroidDualRankThree_cap_four_of_girth

#print axioms DaisyRips.matroidSphereCount_cap_four_eq_pairBaseline_iff

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_three_cap_four_comparisons

#print axioms DaisyRips.matroidSphereCount_dual_rank_three_girth_cap_four_comparisons

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_three_girth_cap_four_comparisons

-- Actual corank-three candidate and optimality layers.

#print axioms DaisyRips.corankThreeCandidateValue

#print axioms DaisyRips.corankThreeCapFourMixedBound

#print axioms DaisyRips.corankThreeCapFourSingletonBound

#print axioms DaisyRips.candidateChooseThreeCast

#print axioms DaisyRips.candidateChooseTwoCast

#print axioms DaisyRips.weightedPointPairValue_rational_formula

#print axioms DaisyRips.corankThreeGapSingleton

#print axioms DaisyRips.corankThreeGapSingleton_pos

#print axioms DaisyRips.corankThreeGapH

#print axioms DaisyRips.corankThreeGapH_pos

#print axioms DaisyRips.corankThreeGap1

#print axioms DaisyRips.corankThreeGap1_pos

#print axioms DaisyRips.corankThreeGap2

#print axioms DaisyRips.corankThreeGap2_pos

#print axioms DaisyRips.corankThreeGap3

#print axioms DaisyRips.corankThreeGap3_pos

#print axioms DaisyRips.corankThreeGapL

#print axioms DaisyRips.corankThreeGapL_pos

#print axioms DaisyRips.corankThreeGapSingleton_certificate

#print axioms DaisyRips.corankThreeGapH_certificate

#print axioms DaisyRips.corankThreeGap1_certificate

#print axioms DaisyRips.corankThreeGap2_certificate

#print axioms DaisyRips.corankThreeGap3_certificate

#print axioms DaisyRips.corankThreeGapL_certificate

#print axioms DaisyRips.corankThreeCapFour_profile_reference_strict

#print axioms DaisyRips.corankThreeCapThreeBound

#print axioms DaisyRips.corankThreeCapThreeD

#print axioms DaisyRips.corankThreeCapThreeD_pos

#print axioms DaisyRips.corankThreeCapThreeZ0

#print axioms DaisyRips.corankThreeCapThreeZ0_pos

#print axioms DaisyRips.corankThreeCapThreeZ1

#print axioms DaisyRips.corankThreeCapThreeZ1_pos

#print axioms DaisyRips.weightedLineDelta111_cap_three_certificate

#print axioms DaisyRips.weightedLineDelta111_cap_three_neg

#print axioms DaisyRips.corankThreeCapThreeZ0_certificate

#print axioms DaisyRips.corankThreeCapThreeZ1_certificate

#print axioms DaisyRips.matroidClassTypeCount

#print axioms DaisyRips.matroidClass_pair_mass_le_cap

#print axioms DaisyRips.matroidRankThree_point_count_ge_two

#print axioms DaisyRips.matroidCapFour_class_mass_bounds

#print axioms DaisyRips.matroidCapFour_class_profile

#print axioms DaisyRips.corankThreePairProfileValue

#print axioms DaisyRips.matroidPairBaseline_cap_four_profile

#print axioms DaisyRips.matroidRankThreeLoopRepresentative

#print axioms DaisyRips.matroidCorankThreeCandidate

#print axioms DaisyRips.matroidRankThreeLoopRepresentative_ground

#print axioms DaisyRips.matroidRankThreeLoopRepresentative_rank

#print axioms DaisyRips.matroidRankThreeLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankThreeLoopRepresentative_loops

#print axioms DaisyRips.matroidRankThreeLoopRepresentative_loop_card

#print axioms DaisyRips.matroidRankThreeLoopRepresentative_indep_iff

#print axioms DaisyRips.matroidNonloopPairs_class_card_one

#print axioms DaisyRips.matroidRankThreeLoopRepresentative_pairs

#print axioms DaisyRips.matroidRankThreeLoopRepresentative_line_mass

#print axioms DaisyRips.matroidRankThreeLoopRepresentative_type_counts

#print axioms DaisyRips.matroidCorankThreeCandidate_dual

#print axioms DaisyRips.matroidCorankThreeCandidate_ground

#print axioms DaisyRips.matroidCorankThreeCandidate_ground_card

#print axioms DaisyRips.matroidCorankThreeCandidate_dual_rank

#print axioms DaisyRips.matroidCorankThreeCandidate_rank

#print axioms DaisyRips.matroidCorankThreeCandidate_girth

#print axioms DaisyRips.matroidCorankThreeCandidate_sphere_value

#print axioms DaisyRips.matroidCorankThreeCandidate_integralH3_finrank_value

#print axioms DaisyRips.matroidSphereCount_corank_three_cap_four_reference_strict

#print axioms DaisyRips.matroidSphereCount_corank_three_cap_four_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_three_cap_four_candidate_strict

#print axioms DaisyRips.matroidRankOneFlatCount_singletons

#print axioms DaisyRips.matroidPairBaseline_singletons

#print axioms DaisyRips.matroidAllLinePairs_card

#print axioms DaisyRips.matroidPairBaseline_singletons_eq_closedForm

#print axioms DaisyRips.singletonLineDelta_eq_closedForm

#print axioms DaisyRips.matroidSphereCount_corank_three_singletons_eq_lineSum

#print axioms DaisyRips.corankThreeSingletonPairDensity

#print axioms DaisyRips.corankThreeSingletonPairDensity_le_line

#print axioms DaisyRips.matroidSphereCount_corank_three_singletons_pairDensity_lower

#print axioms DaisyRips.matroidSphereCount_corank_three_singletons_reference_strict

#print axioms DaisyRips.matroidSphereCount_corank_three_singletons_minimum

#print axioms DaisyRips.matroidSphereCount_corank_three_candidate_minimum

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_three_candidate_minimum

#print axioms DaisyRips.matroidDualRankThree_line_cap_of_girth

#print axioms DaisyRips.matroidCapThree_class_profile

#print axioms DaisyRips.weightedLineCapThree_local

#print axioms DaisyRips.matroidSphereCount_cap_three_pair_bound

#print axioms DaisyRips.matroidSphereCount_corank_three_cap_three_reference_strict

#print axioms DaisyRips.matroidSphereCount_corank_three_cap_two_reference

#print axioms DaisyRips.matroidCorankThree_actual_cap_data

#print axioms DaisyRips.matroidSphereCount_corank_three_small_caps_minimum

#print axioms DaisyRips.matroidSphereCount_corank_three_small_caps_candidate_minimum

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_three_small_caps_candidate_minimum

#print axioms DaisyRips.singletonLineDelta

#print axioms DaisyRips.singletonRatio2

#print axioms DaisyRips.singletonRatio2_pos

#print axioms DaisyRips.singletonRatio3

#print axioms DaisyRips.singletonRatio3_pos

#print axioms DaisyRips.singletonRatio4

#print axioms DaisyRips.singletonRatio4_pos

#print axioms DaisyRips.singletonRatioLarge

#print axioms DaisyRips.singletonRatioLarge_pos

#print axioms DaisyRips.singletonGap3

#print axioms DaisyRips.singletonGap3_pos

#print axioms DaisyRips.singletonGap4

#print axioms DaisyRips.singletonGap4_pos

#print axioms DaisyRips.singletonGapLarge

#print axioms DaisyRips.singletonGapLarge_pos

#print axioms DaisyRips.singletonRatio2_certificate

#print axioms DaisyRips.singletonRatio3_certificate

#print axioms DaisyRips.singletonRatio4_certificate

#print axioms DaisyRips.singletonRatioLarge_certificate

#print axioms DaisyRips.singletonGap3_certificate

#print axioms DaisyRips.singletonGap4_certificate

#print axioms DaisyRips.singletonGapLarge_certificate

#print axioms DaisyRips.matroidWeightedLineDelta_singletons

#print axioms DaisyRips.singletonLineDelta_two

#print axioms DaisyRips.singletonPairCount_pos

#print axioms DaisyRips.singletonLineDelta_adjacent_ratio

#print axioms DaisyRips.singletonLineDelta_adjacent_density

#print axioms DaisyRips.singletonLineDelta_density_mono

#print axioms DaisyRips.singletonCandidate_scaled_gap_pos

#print axioms DaisyRips.weightedPointPairValue

#print axioms DaisyRips.weightedPointPairValue_symm

#print axioms DaisyRips.matroidWeightedLineValue_pair

#print axioms DaisyRips.finset_pair_sum_twice

#print axioms DaisyRips.weightedTypeCount

#print axioms DaisyRips.finset_sum_three_types

#print axioms DaisyRips.weightedPairValue_sum_three_types

-- Actual corank-three equality ground isomorphism.

#print axioms DaisyRips.matroidLineClassMass_eq_nonloop_card

#print axioms DaisyRips.matroidRankThree_cap_two_indep_iff

#print axioms DaisyRips.matroidLineCap_le_two_of_nonloop_indep

#print axioms DaisyRips.matroidCorankThreeCapTwo_groundIso

#print axioms DaisyRips.matroidCorankThree_cap_two_iff_candidate_groundIso

#print axioms DaisyRips.matroidSphereCount_corank_three_candidate_iso_minimum

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_three_candidate_iso_minimum

-- Weighted pair and type profiles.

#print axioms DaisyRips.finset_sum_weight_types

#print axioms DaisyRips.weightedTypePairSum

#print axioms DaisyRips.weightedPairValue_sum_types

#print axioms DaisyRips.weightedProfileLineDelta

#print axioms DaisyRips.weightedLineDelta_profile

#print axioms DaisyRips.weightedProfileMass_eq

#print axioms DaisyRips.weightedProfileCard_eq

#print axioms DaisyRips.weightedTypeCount_eq_zero_iff

#print axioms DaisyRips.corankThreeTypedPairBaseline

#print axioms DaisyRips.matroidPairBaseline_types

#print axioms DaisyRips.matroidRankThree_class_mass_lt_cap

#print axioms DaisyRips.matroidOtherPointsOnLine_sum

#print axioms DaisyRips.matroidLineOtherWeight_sum

#print axioms DaisyRips.corankThreeUniformV

#print axioms DaisyRips.corankThreeUniformJ

#print axioms DaisyRips.corankThreeUniformLinePotential

#print axioms DaisyRips.corankThreeUniform_line_defect

#print axioms DaisyRips.corankThreeUniform_full_mass

#print axioms DaisyRips.matroidUniformLinePotential_sum

#print axioms DaisyRips.matroidSphereCount_corankThree_uniform_class_lower

#print axioms DaisyRips.corankThreeUniformCandidateLoss

#print axioms DaisyRips.corankThreeUniformLossUpper

#print axioms DaisyRips.corankThreeUniformCandidateLower

#print axioms DaisyRips.corankThreeUniformCandidateLower_le

#print axioms DaisyRips.corankThreeUniformGap

#print axioms DaisyRips.corankThreeUniformGap_pos

#print axioms DaisyRips.corankThreeUniformGap_le_candidateLower_sub_lossUpper

#print axioms DaisyRips.corankThreeUniformLossUpper_lt_candidateLower

#print axioms DaisyRips.corankThreeUniformLossUpper_lt_candidateLoss

#print axioms DaisyRips.corankThreeUniform_pow_class_le

#print axioms DaisyRips.corankThreeUniformClassLoss

#print axioms DaisyRips.corankThreeUniformClassLoss_le

#print axioms DaisyRips.corankThreeUniformC

#print axioms DaisyRips.corankThreeUniformQ

#print axioms DaisyRips.corankThreeUniformQ_pos

#print axioms DaisyRips.corankThreeUniformQ_mono

#print axioms DaisyRips.corankThreeUniformQ_ratio

#print axioms DaisyRips.corankThreeUniformScale

#print axioms DaisyRips.corankThreeUniformScale_pos

#print axioms DaisyRips.corankThreeUniformFlat_eq

#print axioms DaisyRips.corankThreeUniformChoose_eq

#print axioms DaisyRips.corankThreeUniformVnorm

#print axioms DaisyRips.corankThreeUniformV_eq

#print axioms DaisyRips.corankThreeUniformQ_one_le

#print axioms DaisyRips.corankThreeUniformQ_A_lt

#print axioms DaisyRips.corankThreeUniformVnorm_pos

#print axioms DaisyRips.corankThreeUniformVnorm_A_le

#print axioms DaisyRips.corankThreeUniformVnorm_top

#print axioms DaisyRips.corankThreeUniformQ_small_A

#print axioms DaisyRips.corankThreeUniform_local_core

#print axioms DaisyRips.corankThreeUniform_linePotential_le

#print axioms DaisyRips.corankThreeUniform_candidate_loss_eq

#print axioms DaisyRips.matroidCorankThree_classMass_sum

#print axioms DaisyRips.matroidSphereCount_corankThree_ge_scaled_gap_of_classLoss

#print axioms DaisyRips.matroidSphereCount_corank_three_ge_uniform_gap

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_three_ge_uniform_gap

#print axioms DaisyRips.matroidSphereCount_corank_three_uniform_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_three_uniform_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_three_candidate_iso_minimum_uniform_scope

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_three_candidate_iso_minimum_uniform_scope

-- All-cap corank-three middle-cap bridge.

#print axioms DaisyRips.CorankThreeBridgePoly.Term

#print axioms DaisyRips.CorankThreeBridgePoly.Term.mk

#print axioms DaisyRips.CorankThreeBridgePoly.Term.x

#print axioms DaisyRips.CorankThreeBridgePoly.Term.y

#print axioms DaisyRips.CorankThreeBridgePoly.Term.c

#print axioms DaisyRips.CorankThreeBridgePoly.Poly

#print axioms DaisyRips.CorankThreeBridgePoly.termEval

#print axioms DaisyRips.CorankThreeBridgePoly.eval

#print axioms DaisyRips.CorankThreeBridgePoly.insert

#print axioms DaisyRips.CorankThreeBridgePoly.add

#print axioms DaisyRips.CorankThreeBridgePoly.scale

#print axioms DaisyRips.CorankThreeBridgePoly.shift

#print axioms DaisyRips.CorankThreeBridgePoly.mul

#print axioms DaisyRips.CorankThreeBridgePoly.sub

#print axioms DaisyRips.CorankThreeBridgePoly.c

#print axioms DaisyRips.CorankThreeBridgePoly.xl

#print axioms DaisyRips.CorankThreeBridgePoly.yu

#print axioms DaisyRips.CorankThreeBridgePoly.eval_insert

#print axioms DaisyRips.CorankThreeBridgePoly.eval_add

#print axioms DaisyRips.CorankThreeBridgePoly.eval_scale

#print axioms DaisyRips.CorankThreeBridgePoly.eval_shift

#print axioms DaisyRips.CorankThreeBridgePoly.eval_mul

#print axioms DaisyRips.CorankThreeBridgePoly.eval_sub

#print axioms DaisyRips.CorankThreeBridgePoly.eval_c

#print axioms DaisyRips.CorankThreeBridgePoly.eval_xl

#print axioms DaisyRips.CorankThreeBridgePoly.eval_yu

#print axioms DaisyRips.CorankThreeBridgePoly.nonnegCoeffs

#print axioms DaisyRips.CorankThreeBridgePoly.positiveConstant

#print axioms DaisyRips.CorankThreeBridgePoly.eval_nonneg

#print axioms DaisyRips.CorankThreeBridgePoly.eval_pos

#print axioms DaisyRips.CorankThreeBridgePoly.massP

#print axioms DaisyRips.CorankThreeBridgePoly.gP

#print axioms DaisyRips.CorankThreeBridgePoly.CP

#print axioms DaisyRips.CorankThreeBridgePoly.qP

#print axioms DaisyRips.CorankThreeBridgePoly.vP

#print axioms DaisyRips.CorankThreeBridgePoly.kP

#print axioms DaisyRips.CorankThreeBridgePoly.ratioP

#print axioms DaisyRips.CorankThreeBridgePoly.w

#print axioms DaisyRips.CorankThreeBridgePoly.candidateLossP

#print axioms DaisyRips.CorankThreeBridgePoly.gapP

#print axioms DaisyRips.CorankThreeBridgePoly.check

#print axioms DaisyRips.corankThreeBridgeK

#print axioms DaisyRips.corankThreeBridgeLoss

#print axioms DaisyRips.corankThreeBridge_eval_q

#print axioms DaisyRips.corankThreeBridge_eval_C

#print axioms DaisyRips.corankThreeBridge_eval_candidateLoss

#print axioms DaisyRips.corankThreeBridge_eval_v

#print axioms DaisyRips.corankThreeBridge_eval_k

#print axioms DaisyRips.corankThreeBridge_eval_gap

#print axioms DaisyRips.corankThreeBridge_check

#print axioms DaisyRips.CorankThreeBridgePoly.check_gapP

#print axioms DaisyRips.corankThreeBridgeK_ratio_step

#print axioms DaisyRips.corankThreeBridgeK_ratio_of_check

#print axioms DaisyRips.corankThreeBridgeK_ratio

#print axioms DaisyRips.corankThreeBridgeLoss_lt_candidate

#print axioms DaisyRips.corankThreeBridge_sum_charge

#print axioms DaisyRips.corankThreeBridgeW_ratio

#print axioms DaisyRips.corankThreeBridge_classLoss_le_largest_class

#print axioms DaisyRips.corankThreeBridge_classLoss_lt_candidate

#print axioms DaisyRips.corankThreeBridge_linePotential_le

#print axioms DaisyRips.matroidSphereCount_corank_three_middle_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_three_middle_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_three_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_three_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidNonloopMass

#print axioms DaisyRips.matroidFlatsBelow

#print axioms DaisyRips.matroidFlat_card_eq_loopMass

#print axioms DaisyRips.matroidNonloopMass_eq_sum_points

#print axioms DaisyRips.matroidFlatWeight_rank_three

#print axioms DaisyRips.matroidRankOneValue

#print axioms DaisyRips.matroidRankTwoValue

#print axioms DaisyRips.matroidRankThreeValue

#print axioms DaisyRips.matroidThroughRankTwoValue

#print axioms DaisyRips.matroidThroughRankThreeValue

#print axioms DaisyRips.matroidRankOneValue_eq_fiber

#print axioms DaisyRips.matroidRankTwoValue_eq_fiber

#print axioms DaisyRips.matroidRankThreeValue_eq_fiber

#print axioms DaisyRips.matroidNonemptyChoice

#print axioms DaisyRips.matroidPlaneSigma

#print axioms DaisyRips.matroidPlaneSigma_scaled_eq_fiberCount

#print axioms DaisyRips.matroidPlaneSigma_nonneg

#print axioms DaisyRips.matroidHyperplaneFinsets_rank_four

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_four

#print axioms DaisyRips.matroidIndependencePhi_dual_rank_four

#print axioms DaisyRips.matroidCircuitCorrection_dual_rank_four

#print axioms DaisyRips.matroidSphereCount_dual_rank_four_incidence

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_four_incidence

#print axioms DaisyRips.matroidNonloopMass_mono

#print axioms DaisyRips.matroidNonloopMass_le_ground

#print axioms DaisyRips.matroidFinsetRank_le_nonloopMass

#print axioms DaisyRips.matroidNonloopMass_sub_eq_card_sdiff

#print axioms DaisyRips.matroidClosureInsert_rank_succ

#print axioms DaisyRips.matroidClosureInsert_contains

#print axioms DaisyRips.matroidExtendFlat_rank_mass

#print axioms DaisyRips.matroidRankThreeFlats_max_card_eq_loops_add_max_mass

#print axioms DaisyRips.matroidGirth_dual_rank_four

#print axioms DaisyRips.matroidRankFour_flat_mass_add_rank_gap_le_cap

#print axioms DaisyRips.matroidRankFour_cap_three_indep_iff

#print axioms DaisyRips.matroidRankCover_sum_card_sdiff

#print axioms DaisyRips.matroidRankCover_sum_mass

#print axioms DaisyRips.matroidRankCover_weighted_incidence

#print axioms DaisyRips.matroidFlatsBelow_ground

#print axioms DaisyRips.matroidGround_isFlat_finset

#print axioms DaisyRips.matroidRankCover_global_incidence

#print axioms DaisyRips.matroidMassChord

#print axioms DaisyRips.matroidMassChord_repr

#print axioms DaisyRips.matroidRankTwoValue_chord

#print axioms DaisyRips.matroidRankThreeValue_chord

#print axioms DaisyRips.matroidThroughRankTwoValue_chord

#print axioms DaisyRips.matroidThroughRankThreeValue_chord

#print axioms DaisyRips.matroidRankFourLoopRepresentative

#print axioms DaisyRips.matroidCorankFourCandidate

#print axioms DaisyRips.matroidRankFourLoopRepresentative_ground

#print axioms DaisyRips.matroidRankFourLoopRepresentative_rank

#print axioms DaisyRips.matroidRankFourLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankFourLoopRepresentative_loops

#print axioms DaisyRips.matroidRankFourLoopRepresentative_loop_card

#print axioms DaisyRips.matroidRankFourLoopRepresentative_indep_iff

#print axioms DaisyRips.matroidCorankFourCandidate_dual

#print axioms DaisyRips.matroidCorankFourCandidate_ground

#print axioms DaisyRips.matroidCorankFourCandidate_ground_card

#print axioms DaisyRips.matroidCorankFourCandidate_dual_rank

#print axioms DaisyRips.matroidCorankFourCandidate_rank

#print axioms DaisyRips.matroidCorankFour_actual_cap_data

#print axioms DaisyRips.matroidUniformRankFour_flat_mass

#print axioms DaisyRips.matroidRankFourLoopRepresentative_indep_nonloop

#print axioms DaisyRips.matroidCorankFourCandidate_girth

#print axioms DaisyRips.matroidCorankFourCapThree_groundIso

#print axioms DaisyRips.matroidCorankFour_cap_three_iff_candidate_groundIso

#print axioms DaisyRips.matroidUniformRankFour_flatsBelow_card

#print axioms DaisyRips.matroidUniformRankFour_rankFlats_card

#print axioms DaisyRips.matroidUniformRankFour_rankTwoValue

#print axioms DaisyRips.matroidUniformRankFour_rankThreeValue

#print axioms DaisyRips.corankFourUniformSphereValue

#print axioms DaisyRips.matroidSphereCount_uniform_rank_four_dual

#print axioms DaisyRips.matroidCorankFourCandidate_sphere_value

#print axioms DaisyRips.matroidSphereCount_corank_four_cap_three_eq_candidate

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_four_cap_three_eq_candidate

#print axioms DaisyRips.matroidRankTwoValue_linear

#print axioms DaisyRips.matroidRankThreeValue_linear

#print axioms DaisyRips.matroidThroughRankThreeValue_linear

#print axioms DaisyRips.matroidCorankFourCap

#print axioms DaisyRips.matroidCorankFourTail

#print axioms DaisyRips.matroidCorankFourPotential

#print axioms DaisyRips.matroidSphereLoss_dual_rank_four_split

#print axioms DaisyRips.matroidSphereLoss_dual_rank_four_chord_upper

/- Corank-four candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidDiscreteConvex_superadditive

#print axioms DaisyRips.matroidDiscreteConvex_sum

#print axioms DaisyRips.matroidDiscreteConvex_shiftDelta

#print axioms DaisyRips.matroidRankTwoValue_nonneg_of_delta_two

#print axioms DaisyRips.matroidRankThreeValue_nonneg_of_delta_three

#print axioms DaisyRips.matroidSphereCount_corank_four_large_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_four_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_four_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_four_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_four_candidate_iso_minimum_all_caps

/- Corank-five incidence and loss. -/

#print axioms DaisyRips.matroidFlatWeight_rank_four

#print axioms DaisyRips.matroidRankFourValue

#print axioms DaisyRips.matroidThroughRankFourValue

#print axioms DaisyRips.matroidRankFourValue_eq_fiber

#print axioms DaisyRips.matroidHyperplaneSigma

#print axioms DaisyRips.matroidHyperplaneSigma_scaled_eq_fiberCount

#print axioms DaisyRips.matroidHyperplaneSigma_nonneg

#print axioms DaisyRips.matroidHyperplaneFinsets_rank_five

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_five

#print axioms DaisyRips.matroidIndependencePhi_dual_rank_five

#print axioms DaisyRips.matroidCircuitCorrection_dual_rank_five

#print axioms DaisyRips.matroidSphereCount_dual_rank_five_incidence

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_five_incidence

#print axioms DaisyRips.matroidRankFourFlats_max_card_eq_loops_add_max_mass

#print axioms DaisyRips.matroidGirth_dual_rank_five

#print axioms DaisyRips.matroidRankFive_flat_mass_add_rank_gap_le_cap

#print axioms DaisyRips.matroidRankFive_cap_four_indep_iff

#print axioms DaisyRips.matroidCorankFiveCap

#print axioms DaisyRips.matroidCorankFive_actual_cap_data

#print axioms DaisyRips.matroidRankFiveLoopRepresentative

#print axioms DaisyRips.matroidCorankFiveCandidate

#print axioms DaisyRips.matroidRankFiveLoopRepresentative_ground

#print axioms DaisyRips.matroidRankFiveLoopRepresentative_rank

#print axioms DaisyRips.matroidRankFiveLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankFiveLoopRepresentative_loops

#print axioms DaisyRips.matroidRankFiveLoopRepresentative_loop_card

#print axioms DaisyRips.matroidRankFiveLoopRepresentative_indep_iff

#print axioms DaisyRips.matroidCorankFiveCandidate_dual

#print axioms DaisyRips.matroidCorankFiveCandidate_ground

#print axioms DaisyRips.matroidCorankFiveCandidate_ground_card

#print axioms DaisyRips.matroidCorankFiveCandidate_dual_rank

#print axioms DaisyRips.matroidCorankFiveCandidate_rank

#print axioms DaisyRips.matroidUniformRankFive_flat_mass

#print axioms DaisyRips.matroidRankFiveLoopRepresentative_indep_nonloop

#print axioms DaisyRips.matroidCorankFiveCandidate_girth

#print axioms DaisyRips.matroidCorankFiveCapFour_groundIso

#print axioms DaisyRips.matroidCorankFive_cap_four_iff_candidate_groundIso

#print axioms DaisyRips.matroidUniformRankFive_flatsBelow_card

#print axioms DaisyRips.matroidUniformRankFive_rankFlats_card

#print axioms DaisyRips.matroidUniformRankFive_rankTwoValue

#print axioms DaisyRips.matroidUniformRankFive_rankThreeValue

#print axioms DaisyRips.matroidUniformRankFive_rankFourValue

#print axioms DaisyRips.corankFiveUniformSphereValue

#print axioms DaisyRips.matroidSphereCount_uniform_rank_five_dual

#print axioms DaisyRips.matroidCorankFiveCandidate_sphere_value

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_five_candidate_value

#print axioms DaisyRips.matroidSphereCount_corank_five_cap_four_eq_candidate

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_five_cap_four_eq_candidate

#print axioms DaisyRips.matroidRankFourValue_linear

#print axioms DaisyRips.matroidThroughRankFourValue_linear

#print axioms DaisyRips.matroidRankFourValue_chord

#print axioms DaisyRips.matroidThroughRankFourValue_chord

#print axioms DaisyRips.matroidCorankFiveTail

#print axioms DaisyRips.matroidCorankFivePotential

#print axioms DaisyRips.matroidSphereLoss_dual_rank_five_split

#print axioms DaisyRips.matroidSphereLoss_dual_rank_five_chord_upper

#print axioms DaisyRips.matroidSpanningTransform

#print axioms DaisyRips.matroidTutteSpanningPoly

#print axioms DaisyRips.matroidSpanningTransform_eq

#print axioms DaisyRips.matroidTutteSpanningPoly_coeff_nonneg

#print axioms DaisyRips.matroidRemainderLinear

#print axioms DaisyRips.matroidRemainderLinear_X_pow

#print axioms DaisyRips.matroidGridDelta

#print axioms DaisyRips.matroidRemainderLinear_delta

#print axioms DaisyRips.matroidSpanningTransform_value_nonneg

#print axioms DaisyRips.matroidSupportTransform

#print axioms DaisyRips.matroidSupportTransform_value_nonneg

#print axioms DaisyRips.matroidSupportTransform_sum

#print axioms DaisyRips.matroidSupportTransform_loops

#print axioms DaisyRips.matroidRankOneValue_eq_supportTransform

#print axioms DaisyRips.matroidRankTwoValue_eq_supportTransform

#print axioms DaisyRips.matroidRankThreeValue_eq_supportTransform

#print axioms DaisyRips.matroidRankFourValue_eq_supportTransform

#print axioms DaisyRips.matroidRankFourValue_nonneg_of_delta_four

/- Corank-five fixed-girth specializations. -/

#print axioms DaisyRips.matroidSphereCount_corank_five_large_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_five_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_five_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_five_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_five_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidRankOneRealValue

#print axioms DaisyRips.matroidRankTwoRealValue

#print axioms DaisyRips.matroidRankThreeRealValue

#print axioms DaisyRips.matroidThroughRankTwoRealValue

#print axioms DaisyRips.matroidThroughRankThreeRealValue

#print axioms DaisyRips.matroidRankFourRealValue

#print axioms DaisyRips.matroidThroughRankFourRealValue

#print axioms DaisyRips.matroidRankTwoRealValue_linear

#print axioms DaisyRips.matroidRankThreeRealValue_linear

#print axioms DaisyRips.matroidThroughRankThreeRealValue_linear

#print axioms DaisyRips.matroidRankFourRealValue_linear

#print axioms DaisyRips.matroidThroughRankFourRealValue_linear

#print axioms DaisyRips.matroidRankOneRealValue_ratCast

#print axioms DaisyRips.matroidRankTwoRealValue_ratCast

#print axioms DaisyRips.matroidRankThreeRealValue_ratCast

#print axioms DaisyRips.matroidRankFourRealValue_ratCast

#print axioms DaisyRips.matroidThroughRankTwoRealValue_ratCast

#print axioms DaisyRips.matroidThroughRankThreeRealValue_ratCast

#print axioms DaisyRips.matroidThroughRankFourRealValue_ratCast

#print axioms DaisyRips.matroidRankCover_real_sum_mass

#print axioms DaisyRips.matroidRankCover_real_weighted_incidence

#print axioms DaisyRips.matroidRankCover_real_global_incidence

#print axioms DaisyRips.matroidMassRealChord

#print axioms DaisyRips.matroidMassRealChord_repr

#print axioms DaisyRips.matroidRankTwoRealValue_chord

#print axioms DaisyRips.matroidRankThreeRealValue_chord

#print axioms DaisyRips.matroidThroughRankTwoRealValue_chord

#print axioms DaisyRips.matroidThroughRankThreeRealValue_chord

#print axioms DaisyRips.matroidRankFourRealValue_chord

#print axioms DaisyRips.matroidThroughRankFourRealValue_chord

#print axioms DaisyRips.matroidRealBooleanBeta

#print axioms DaisyRips.matroidRealFlatContribution

#print axioms DaisyRips.matroidRealNonemptyChoice

#print axioms DaisyRips.matroidCorankFiveRealTail

#print axioms DaisyRips.matroidCorankFiveRealPotential

#print axioms DaisyRips.matroidSphereLoss_dual_rank_five_real_split

#print axioms DaisyRips.matroidSphereLoss_dual_rank_five_real_chord_upper

#print axioms DaisyRips.matroidRankTwoRealValue_scale

#print axioms DaisyRips.matroidRankThreeRealValue_scale

#print axioms DaisyRips.matroidRankFourRealValue_scale

#print axioms DaisyRips.matroidMassRealChord_scale

#print axioms DaisyRips.matroidRealRemainderLinear

#print axioms DaisyRips.matroidRealRemainderLinear_X_pow

#print axioms DaisyRips.matroidRealGridDelta

#print axioms DaisyRips.matroidRealRemainderLinear_delta

#print axioms DaisyRips.matroidSpanningTransform_real_value_nonneg

#print axioms DaisyRips.matroidSupportTransform_real_value_nonneg

#print axioms DaisyRips.matroidRankOneRealValue_eq_supportTransform

#print axioms DaisyRips.matroidRankTwoRealValue_eq_supportTransform

#print axioms DaisyRips.matroidRankThreeRealValue_eq_supportTransform

#print axioms DaisyRips.matroidRankFourRealValue_eq_supportTransform

#print axioms DaisyRips.matroidRankTwoRealValue_nonneg_of_delta_two

#print axioms DaisyRips.matroidRankThreeRealValue_nonneg_of_delta_three

#print axioms DaisyRips.matroidRankFourRealValue_nonneg_of_delta_four

/- Rank-six incidence, loss, and candidate. -/

#print axioms DaisyRips.matroidRankSixLoopRepresentative

#print axioms DaisyRips.matroidCorankSixCandidate

#print axioms DaisyRips.matroidRankSixLoopRepresentative_ground

#print axioms DaisyRips.matroidRankSixLoopRepresentative_rank

#print axioms DaisyRips.matroidRankSixLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankSixLoopRepresentative_loops

#print axioms DaisyRips.matroidRankSixLoopRepresentative_loop_card

#print axioms DaisyRips.matroidRankSixLoopRepresentative_indep_iff

#print axioms DaisyRips.matroidCorankSixCandidate_dual

#print axioms DaisyRips.matroidCorankSixCandidate_ground

#print axioms DaisyRips.matroidCorankSixCandidate_ground_card

#print axioms DaisyRips.matroidCorankSixCandidate_dual_rank

#print axioms DaisyRips.matroidCorankSixCandidate_rank

#print axioms DaisyRips.matroidUniformRankSix_flat_mass

#print axioms DaisyRips.matroidRankSixLoopRepresentative_indep_nonloop

#print axioms DaisyRips.matroidCorankSixCandidate_girth

#print axioms DaisyRips.matroidCorankSixCapFive_groundIso

#print axioms DaisyRips.matroidCorankSix_cap_five_iff_candidate_groundIso

#print axioms DaisyRips.matroidUniformRankSix_flatsBelow_card

#print axioms DaisyRips.matroidUniformRankSix_rankFlats_card

#print axioms DaisyRips.matroidUniformRankSix_rankFiveValue

#print axioms DaisyRips.corankSixUniformSphereValue

#print axioms DaisyRips.matroidSphereCount_uniform_rank_six_dual

#print axioms DaisyRips.matroidCorankSixCandidate_sphere_value

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_six_candidate_value

#print axioms DaisyRips.matroidSphereCount_corank_six_cap_five_eq_candidate

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_six_cap_five_eq_candidate

#print axioms DaisyRips.matroidFlatWeight_rank_five

#print axioms DaisyRips.matroidRankFiveValue

#print axioms DaisyRips.matroidThroughRankFiveValue

#print axioms DaisyRips.matroidRankFiveValue_eq_fiber

#print axioms DaisyRips.matroidRankFiveSigma

#print axioms DaisyRips.matroidRankFiveSigma_scaled_eq_fiberCount

#print axioms DaisyRips.matroidRankFiveSigma_nonneg

#print axioms DaisyRips.matroidHyperplaneFinsets_rank_six

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_six

#print axioms DaisyRips.matroidIndependencePhi_dual_rank_six

#print axioms DaisyRips.matroidCircuitCorrection_dual_rank_six

#print axioms DaisyRips.matroidSphereCount_dual_rank_six_incidence

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_six_incidence

#print axioms DaisyRips.matroidRankFiveFlats_max_card_eq_loops_add_max_mass

#print axioms DaisyRips.matroidGirth_dual_rank_six

#print axioms DaisyRips.matroidRankSix_flat_mass_add_rank_gap_le_cap

#print axioms DaisyRips.matroidRankSix_cap_five_indep_iff

#print axioms DaisyRips.matroidCorankSixCap

#print axioms DaisyRips.matroidCorankSix_actual_cap_data

#print axioms DaisyRips.matroidRankFiveValue_linear

#print axioms DaisyRips.matroidThroughRankFiveValue_linear

#print axioms DaisyRips.matroidRankFiveValue_chord

#print axioms DaisyRips.matroidThroughRankFiveValue_chord

#print axioms DaisyRips.matroidCorankSixTail

#print axioms DaisyRips.matroidCorankSixPotential

#print axioms DaisyRips.matroidSphereLoss_dual_rank_six_split

#print axioms DaisyRips.matroidRankFiveValue_eq_supportTransform

#print axioms DaisyRips.matroidRankFiveValue_nonneg_of_delta_five

/- Corank-six supporting lemmas. -/

#print axioms DaisyRips.matroidSpanningTransform_eq_dual_independent_layers

#print axioms DaisyRips.matroidRank_lt_independentLayerCount_one_of_no_coloops

#print axioms DaisyRips.matroidSpanningTransform_value_nonneg_of_nullity_le_two

#print axioms DaisyRips.matroidSupportTransform_value_nonneg_of_nullity_le_two

/- Corank-six candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidSphereCount_corank_six_uniform_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_six_uniform_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_six_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_six_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_six_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_six_candidate_iso_minimum_all_caps

/- Rank-seven incidence, loss, and candidate. -/

#print axioms DaisyRips.matroidFlatWeight_rank_six

#print axioms DaisyRips.matroidRankSixValue

#print axioms DaisyRips.matroidThroughRankSixValue

#print axioms DaisyRips.matroidRankSixValue_eq_fiber

#print axioms DaisyRips.matroidRankSixSigma

#print axioms DaisyRips.matroidRankSixSigma_scaled_eq_fiberCount

#print axioms DaisyRips.matroidRankSixSigma_nonneg

#print axioms DaisyRips.matroidHyperplaneFinsets_rank_seven

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_seven

#print axioms DaisyRips.matroidIndependencePhi_dual_rank_seven

#print axioms DaisyRips.matroidCircuitCorrection_dual_rank_seven

#print axioms DaisyRips.matroidSphereCount_dual_rank_seven_incidence

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_seven_incidence

#print axioms DaisyRips.matroidRankSixFlats_max_card_eq_loops_add_max_mass

#print axioms DaisyRips.matroidGirth_dual_rank_seven

#print axioms DaisyRips.matroidRankSeven_flat_mass_add_rank_gap_le_cap

#print axioms DaisyRips.matroidRankSeven_cap_six_indep_iff

#print axioms DaisyRips.matroidCorankSevenCap

#print axioms DaisyRips.matroidCorankSeven_actual_cap_data

#print axioms DaisyRips.matroidRankSixValue_linear

#print axioms DaisyRips.matroidThroughRankSixValue_linear

#print axioms DaisyRips.matroidRankSixValue_chord

#print axioms DaisyRips.matroidThroughRankSixValue_chord

#print axioms DaisyRips.matroidCorankSevenTail

#print axioms DaisyRips.matroidCorankSevenPotential

#print axioms DaisyRips.matroidSphereLoss_dual_rank_seven_split

#print axioms DaisyRips.matroidRankSixValue_eq_supportTransform

#print axioms DaisyRips.matroidRankSixValue_nonneg_of_delta_six

#print axioms DaisyRips.matroidRankSevenLoopRepresentative

#print axioms DaisyRips.matroidCorankSevenCandidate

#print axioms DaisyRips.matroidRankSevenLoopRepresentative_ground

#print axioms DaisyRips.matroidRankSevenLoopRepresentative_rank

#print axioms DaisyRips.matroidRankSevenLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankSevenLoopRepresentative_loops

#print axioms DaisyRips.matroidRankSevenLoopRepresentative_loop_card

#print axioms DaisyRips.matroidRankSevenLoopRepresentative_indep_iff

#print axioms DaisyRips.matroidCorankSevenCandidate_dual

#print axioms DaisyRips.matroidCorankSevenCandidate_ground

#print axioms DaisyRips.matroidCorankSevenCandidate_ground_card

#print axioms DaisyRips.matroidCorankSevenCandidate_dual_rank

#print axioms DaisyRips.matroidCorankSevenCandidate_rank

#print axioms DaisyRips.matroidUniformRankSeven_flat_mass

#print axioms DaisyRips.matroidRankSevenLoopRepresentative_indep_nonloop

#print axioms DaisyRips.matroidCorankSevenCandidate_girth

#print axioms DaisyRips.matroidCorankSevenCapSix_groundIso

#print axioms DaisyRips.matroidCorankSeven_cap_six_iff_candidate_groundIso

#print axioms DaisyRips.matroidUniformRankSeven_flatsBelow_card

#print axioms DaisyRips.matroidUniformRankSeven_rankFlats_card

#print axioms DaisyRips.corankSevenUniformSphereValue

#print axioms DaisyRips.matroidSphereCount_uniform_rank_seven_dual

#print axioms DaisyRips.matroidCorankSevenCandidate_sphere_value

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_seven_candidate_value

#print axioms DaisyRips.matroidSphereCount_corank_seven_cap_six_eq_candidate

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_seven_cap_six_eq_candidate

#print axioms DaisyRips.matroidRankSeven_selected_points_mass_bound

#print axioms DaisyRips.matroidRankSeven_small_cap_class_budget

#print axioms DaisyRips.matroidSpanningTransform_value_nonneg_of_nullity_le_one

#print axioms DaisyRips.matroidSupportTransform_value_nonneg_of_nullity_le_one

/- Corank-seven supporting lemmas. -/

#print axioms DaisyRips.matroidIndependentLayerCount_le_choose_ground

#print axioms DaisyRips.matroidIndependentLayerCount_rank_three_double_extension

#print axioms DaisyRips.matroidSpanningTransform_value_nonneg_of_nullity_le_three

#print axioms DaisyRips.matroidSupportTransform_value_nonneg_of_nullity_le_three

/- Corank-seven candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidSphereCount_corank_seven_uniform_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_seven_uniform_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_seven_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_seven_candidate_iso_minimum_all_caps

/- Rank-eight dual incidence, cap geometry and loss decomposition. -/

#print axioms DaisyRips.matroidFlatWeight_rank_seven

#print axioms DaisyRips.matroidRankSevenValue

#print axioms DaisyRips.matroidThroughRankSevenValue

#print axioms DaisyRips.matroidRankSevenValue_eq_fiber

#print axioms DaisyRips.matroidRankSevenSigma

#print axioms DaisyRips.matroidRankSevenSigma_scaled_eq_fiberCount

#print axioms DaisyRips.matroidRankSevenSigma_nonneg

#print axioms DaisyRips.matroidHyperplaneFinsets_rank_eight

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_eight

#print axioms DaisyRips.matroidIndependencePhi_dual_rank_eight

#print axioms DaisyRips.matroidCircuitCorrection_dual_rank_eight

#print axioms DaisyRips.matroidSphereCount_dual_rank_eight_incidence

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_eight_incidence

#print axioms DaisyRips.matroidRankSevenFlats_max_card_eq_loops_add_max_mass

#print axioms DaisyRips.matroidGirth_dual_rank_eight

#print axioms DaisyRips.matroidRankEight_flat_mass_add_rank_gap_le_cap

#print axioms DaisyRips.matroidRankEight_cap_seven_indep_iff

#print axioms DaisyRips.matroidCorankEightCap

#print axioms DaisyRips.matroidCorankEight_actual_cap_data

#print axioms DaisyRips.matroidRankSevenValue_linear

#print axioms DaisyRips.matroidThroughRankSevenValue_linear

#print axioms DaisyRips.matroidRankSevenValue_chord

#print axioms DaisyRips.matroidThroughRankSevenValue_chord

#print axioms DaisyRips.matroidCorankEightTail

#print axioms DaisyRips.matroidCorankEightPotential

#print axioms DaisyRips.matroidSphereLoss_dual_rank_eight_split

#print axioms DaisyRips.matroidRankSevenValue_eq_supportTransform

#print axioms DaisyRips.matroidRankSevenValue_nonneg_of_delta_seven

#print axioms DaisyRips.matroidThroughRankSevenValue_chord_le

/- Corank-eight candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidRankEightLoopRepresentative

#print axioms DaisyRips.matroidCorankEightCandidate

#print axioms DaisyRips.matroidRankEightLoopRepresentative_ground

#print axioms DaisyRips.matroidRankEightLoopRepresentative_rank

#print axioms DaisyRips.matroidRankEightLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankEightLoopRepresentative_loops

#print axioms DaisyRips.matroidRankEightLoopRepresentative_loop_card

#print axioms DaisyRips.matroidRankEightLoopRepresentative_indep_iff

#print axioms DaisyRips.matroidCorankEightCandidate_dual

#print axioms DaisyRips.matroidCorankEightCandidate_ground

#print axioms DaisyRips.matroidCorankEightCandidate_ground_card

#print axioms DaisyRips.matroidCorankEightCandidate_dual_rank

#print axioms DaisyRips.matroidCorankEightCandidate_rank

#print axioms DaisyRips.matroidUniformRankEight_flat_mass

#print axioms DaisyRips.matroidRankEightLoopRepresentative_indep_nonloop

#print axioms DaisyRips.matroidCorankEightCandidate_girth

#print axioms DaisyRips.matroidCorankEightCapSeven_groundIso

#print axioms DaisyRips.matroidCorankEight_cap_seven_iff_candidate_groundIso

#print axioms DaisyRips.matroidUniformRankEight_flatsBelow_card

#print axioms DaisyRips.matroidUniformRankEight_rankFlats_card

#print axioms DaisyRips.corankEightUniformSphereValue

#print axioms DaisyRips.matroidSphereCount_uniform_rank_eight_dual

#print axioms DaisyRips.matroidCorankEightCandidate_sphere_value

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_eight_candidate_value

#print axioms DaisyRips.matroidSphereCount_corank_eight_cap_seven_eq_candidate

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_eight_cap_seven_eq_candidate

#print axioms DaisyRips.matroidIndependentLayerCount_extension_bounds

#print axioms DaisyRips.matroidSupportTransform_dual_layer_data

#print axioms DaisyRips.matroidRankEight_selected_points_mass_bound

#print axioms DaisyRips.matroidRankEight_cap_le_thirteen_class_budget

#print axioms DaisyRips.sum_weights_one_through_seven

/- Corank-eight candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidSphereCount_corank_eight_uniform_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_eight_uniform_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_eight_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_eight_candidate_iso_minimum_all_caps

/- Rank-nine dual incidence, cap geometry and loss decomposition. -/

#print axioms DaisyRips.matroidFlatWeight_rank_eight

#print axioms DaisyRips.matroidRankEightValue

#print axioms DaisyRips.matroidThroughRankEightValue

#print axioms DaisyRips.matroidRankEightValue_eq_fiber

#print axioms DaisyRips.matroidRankEightSigma

#print axioms DaisyRips.matroidRankEightSigma_scaled_eq_fiberCount

#print axioms DaisyRips.matroidRankEightSigma_nonneg

#print axioms DaisyRips.matroidHyperplaneFinsets_rank_nine

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_nine

#print axioms DaisyRips.matroidIndependencePhi_dual_rank_nine

#print axioms DaisyRips.matroidCircuitCorrection_dual_rank_nine

#print axioms DaisyRips.matroidSphereCount_dual_rank_nine_incidence

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_nine_incidence

#print axioms DaisyRips.matroidRankEightFlats_max_card_eq_loops_add_max_mass

#print axioms DaisyRips.matroidGirth_dual_rank_nine

#print axioms DaisyRips.matroidRankNine_flat_mass_add_rank_gap_le_cap

#print axioms DaisyRips.matroidRankNine_cap_eight_indep_iff

#print axioms DaisyRips.matroidCorankNineCap

#print axioms DaisyRips.matroidCorankNine_actual_cap_data

#print axioms DaisyRips.matroidRankEightValue_linear

#print axioms DaisyRips.matroidThroughRankEightValue_linear

#print axioms DaisyRips.matroidRankEightValue_chord

#print axioms DaisyRips.matroidThroughRankEightValue_chord

#print axioms DaisyRips.matroidCorankNineTail

#print axioms DaisyRips.matroidCorankNinePotential

#print axioms DaisyRips.matroidSphereLoss_dual_rank_nine_split

#print axioms DaisyRips.matroidRankEightValue_eq_supportTransform

#print axioms DaisyRips.matroidRankEightValue_nonneg_of_delta_eight

#print axioms DaisyRips.matroidThroughRankEightValue_chord_le

/- Corank-nine candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidRankNineLoopRepresentative

#print axioms DaisyRips.matroidCorankNineCandidate

#print axioms DaisyRips.matroidRankNineLoopRepresentative_ground

#print axioms DaisyRips.matroidRankNineLoopRepresentative_rank

#print axioms DaisyRips.matroidRankNineLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankNineLoopRepresentative_loops

#print axioms DaisyRips.matroidRankNineLoopRepresentative_loop_card

#print axioms DaisyRips.matroidRankNineLoopRepresentative_indep_iff

#print axioms DaisyRips.matroidCorankNineCandidate_dual

#print axioms DaisyRips.matroidCorankNineCandidate_ground

#print axioms DaisyRips.matroidCorankNineCandidate_ground_card

#print axioms DaisyRips.matroidCorankNineCandidate_dual_rank

#print axioms DaisyRips.matroidCorankNineCandidate_rank

#print axioms DaisyRips.matroidUniformRankNine_flat_mass

#print axioms DaisyRips.matroidRankNineLoopRepresentative_indep_nonloop

#print axioms DaisyRips.matroidCorankNineCandidate_girth

#print axioms DaisyRips.matroidCorankNineCapEight_groundIso

#print axioms DaisyRips.matroidCorankNine_cap_eight_iff_candidate_groundIso

#print axioms DaisyRips.matroidUniformRankNine_flatsBelow_card

#print axioms DaisyRips.matroidUniformRankNine_rankFlats_card

#print axioms DaisyRips.corankNineUniformSphereValue

#print axioms DaisyRips.matroidSphereCount_uniform_rank_nine_dual

#print axioms DaisyRips.matroidCorankNineCandidate_sphere_value

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_nine_candidate_value

#print axioms DaisyRips.matroidSphereCount_corank_nine_cap_eight_eq_candidate

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_nine_cap_eight_eq_candidate

#print axioms DaisyRips.matroidRankNine_selected_points_mass_bound

#print axioms DaisyRips.matroidRankNine_cap_le_fifteen_class_budget

#print axioms DaisyRips.sum_weights_one_through_eight

/- Corank-nine candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidSphereCount_corank_nine_uniform_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_nine_uniform_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_nine_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_nine_candidate_iso_minimum_all_caps

/- Rank-ten dual incidence, cap geometry and loss decomposition. -/

#print axioms DaisyRips.matroidFlatWeight_rank_nine

#print axioms DaisyRips.matroidRankNineValue

#print axioms DaisyRips.matroidThroughRankNineValue

#print axioms DaisyRips.matroidRankNineValue_eq_fiber

#print axioms DaisyRips.matroidRankNineSigma

#print axioms DaisyRips.matroidRankNineSigma_scaled_eq_fiberCount

#print axioms DaisyRips.matroidRankNineSigma_nonneg

#print axioms DaisyRips.matroidHyperplaneFinsets_rank_ten

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_ten

#print axioms DaisyRips.matroidIndependencePhi_dual_rank_ten

#print axioms DaisyRips.matroidCircuitCorrection_dual_rank_ten

#print axioms DaisyRips.matroidSphereCount_dual_rank_ten_incidence

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_ten_incidence

#print axioms DaisyRips.matroidRankNineFlats_max_card_eq_loops_add_max_mass

#print axioms DaisyRips.matroidGirth_dual_rank_ten

#print axioms DaisyRips.matroidRankTen_flat_mass_add_rank_gap_le_cap

#print axioms DaisyRips.matroidRankTen_cap_nine_indep_iff

#print axioms DaisyRips.matroidCorankTenCap

#print axioms DaisyRips.matroidCorankTen_actual_cap_data

#print axioms DaisyRips.matroidRankNineValue_linear

#print axioms DaisyRips.matroidThroughRankNineValue_linear

#print axioms DaisyRips.matroidRankNineValue_chord

#print axioms DaisyRips.matroidThroughRankNineValue_chord

#print axioms DaisyRips.matroidCorankTenTail

#print axioms DaisyRips.matroidCorankTenPotential

#print axioms DaisyRips.matroidSphereLoss_dual_rank_ten_split

#print axioms DaisyRips.matroidRankNineValue_eq_supportTransform

#print axioms DaisyRips.matroidRankNineValue_nonneg_of_delta_nine

#print axioms DaisyRips.matroidThroughRankNineValue_chord_le

/- Corank-ten candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidRankTenLoopRepresentative

#print axioms DaisyRips.matroidCorankTenCandidate

#print axioms DaisyRips.matroidRankTenLoopRepresentative_ground

#print axioms DaisyRips.matroidRankTenLoopRepresentative_rank

#print axioms DaisyRips.matroidRankTenLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankTenLoopRepresentative_loops

#print axioms DaisyRips.matroidRankTenLoopRepresentative_loop_card

#print axioms DaisyRips.matroidRankTenLoopRepresentative_indep_iff

#print axioms DaisyRips.matroidCorankTenCandidate_dual

#print axioms DaisyRips.matroidCorankTenCandidate_ground

#print axioms DaisyRips.matroidCorankTenCandidate_ground_card

#print axioms DaisyRips.matroidCorankTenCandidate_dual_rank

#print axioms DaisyRips.matroidCorankTenCandidate_rank

#print axioms DaisyRips.matroidUniformRankTen_flat_mass

#print axioms DaisyRips.matroidRankTenLoopRepresentative_indep_nonloop

#print axioms DaisyRips.matroidCorankTenCandidate_girth

#print axioms DaisyRips.matroidCorankTenCapNine_groundIso

#print axioms DaisyRips.matroidCorankTen_cap_nine_iff_candidate_groundIso

#print axioms DaisyRips.matroidUniformRankTen_flatsBelow_card

#print axioms DaisyRips.matroidUniformRankTen_rankFlats_card

#print axioms DaisyRips.corankTenUniformSphereValue

#print axioms DaisyRips.matroidSphereCount_uniform_rank_ten_dual

#print axioms DaisyRips.matroidCorankTenCandidate_sphere_value

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_ten_candidate_value

#print axioms DaisyRips.matroidSphereCount_corank_ten_cap_nine_eq_candidate

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_ten_cap_nine_eq_candidate

/- Corank-ten candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidSphereCount_corank_ten_uniform_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_ten_uniform_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_ten_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_ten_candidate_iso_minimum_all_caps

/- Rank-eleven incidence and loss. -/

#print axioms DaisyRips.matroidFlatWeight_rank_ten

#print axioms DaisyRips.matroidRankTenValue

#print axioms DaisyRips.matroidThroughRankTenValue

#print axioms DaisyRips.matroidRankTenValue_eq_fiber

#print axioms DaisyRips.matroidRankTenSigma

#print axioms DaisyRips.matroidRankTenSigma_scaled_eq_fiberCount

#print axioms DaisyRips.matroidRankTenSigma_nonneg

#print axioms DaisyRips.matroidHyperplaneFinsets_rank_eleven

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_eleven

#print axioms DaisyRips.matroidIndependencePhi_dual_rank_eleven

#print axioms DaisyRips.matroidCircuitCorrection_dual_rank_eleven

#print axioms DaisyRips.matroidSphereCount_dual_rank_eleven_incidence

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_eleven_incidence

#print axioms DaisyRips.matroidRankTenFlats_max_card_eq_loops_add_max_mass

#print axioms DaisyRips.matroidGirth_dual_rank_eleven

#print axioms DaisyRips.matroidRankEleven_flat_mass_add_rank_gap_le_cap

#print axioms DaisyRips.matroidRankEleven_cap_ten_indep_iff

#print axioms DaisyRips.matroidCorankElevenCap

#print axioms DaisyRips.matroidCorankEleven_actual_cap_data

#print axioms DaisyRips.matroidRankTenValue_linear

#print axioms DaisyRips.matroidThroughRankTenValue_linear

#print axioms DaisyRips.matroidRankTenValue_chord

#print axioms DaisyRips.matroidThroughRankTenValue_chord

#print axioms DaisyRips.matroidCorankElevenTail

#print axioms DaisyRips.matroidCorankElevenPotential

#print axioms DaisyRips.matroidSphereLoss_dual_rank_eleven_split

#print axioms DaisyRips.matroidRankTenValue_eq_supportTransform

#print axioms DaisyRips.matroidRankTenValue_nonneg_of_delta_ten

#print axioms DaisyRips.matroidThroughRankTenValue_chord_le

/- Corank-eleven candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidRankElevenLoopRepresentative

#print axioms DaisyRips.matroidCorankElevenCandidate

#print axioms DaisyRips.matroidRankElevenLoopRepresentative_ground

#print axioms DaisyRips.matroidRankElevenLoopRepresentative_rank

#print axioms DaisyRips.matroidRankElevenLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankElevenLoopRepresentative_loops

#print axioms DaisyRips.matroidRankElevenLoopRepresentative_loop_card

#print axioms DaisyRips.matroidRankElevenLoopRepresentative_indep_iff

#print axioms DaisyRips.matroidCorankElevenCandidate_dual

#print axioms DaisyRips.matroidCorankElevenCandidate_ground

#print axioms DaisyRips.matroidCorankElevenCandidate_ground_card

#print axioms DaisyRips.matroidCorankElevenCandidate_dual_rank

#print axioms DaisyRips.matroidCorankElevenCandidate_rank

#print axioms DaisyRips.matroidUniformRankEleven_flat_mass

#print axioms DaisyRips.matroidRankElevenLoopRepresentative_indep_nonloop

#print axioms DaisyRips.matroidCorankElevenCandidate_girth

#print axioms DaisyRips.matroidCorankElevenCapTen_groundIso

#print axioms DaisyRips.matroidCorankEleven_cap_ten_iff_candidate_groundIso

#print axioms DaisyRips.matroidUniformRankEleven_flatsBelow_card

#print axioms DaisyRips.matroidUniformRankEleven_rankFlats_card

#print axioms DaisyRips.corankElevenUniformSphereValue

#print axioms DaisyRips.matroidSphereCount_uniform_rank_eleven_dual

#print axioms DaisyRips.matroidCorankElevenCandidate_sphere_value

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_eleven_candidate_value

#print axioms DaisyRips.matroidSphereCount_corank_eleven_cap_ten_eq_candidate

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_eleven_cap_ten_eq_candidate

/- Corank-eleven supporting lemmas. -/

/- Corank-eleven candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidSphereCount_corank_eleven_uniform_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_eleven_uniform_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_eleven_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_eleven_candidate_iso_minimum_all_caps

/- Rank-twelve incidence, girth, and loss. -/

#print axioms DaisyRips.matroidFlatWeight_rank_eleven

#print axioms DaisyRips.matroidRankElevenValue

#print axioms DaisyRips.matroidThroughRankElevenValue

#print axioms DaisyRips.matroidRankElevenValue_eq_fiber

#print axioms DaisyRips.matroidRankElevenSigma

#print axioms DaisyRips.matroidRankElevenSigma_scaled_eq_fiberCount

#print axioms DaisyRips.matroidRankElevenSigma_nonneg

#print axioms DaisyRips.matroidHyperplaneFinsets_rank_twelve

#print axioms DaisyRips.matroidIndependencePolynomial_dual_rank_twelve

#print axioms DaisyRips.matroidIndependencePhi_dual_rank_twelve

#print axioms DaisyRips.matroidCircuitCorrection_dual_rank_twelve

#print axioms DaisyRips.matroidSphereCount_dual_rank_twelve_incidence

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_dual_rank_twelve_incidence

#print axioms DaisyRips.matroidRankElevenFlats_max_card_eq_loops_add_max_mass

#print axioms DaisyRips.matroidGirth_dual_rank_twelve

#print axioms DaisyRips.matroidRankTwelve_flat_mass_add_rank_gap_le_cap

#print axioms DaisyRips.matroidRankTwelve_cap_eleven_indep_iff

#print axioms DaisyRips.matroidCorankTwelveCap

#print axioms DaisyRips.matroidCorankTwelve_actual_cap_data

#print axioms DaisyRips.matroidRankElevenValue_linear

#print axioms DaisyRips.matroidThroughRankElevenValue_linear

#print axioms DaisyRips.matroidRankElevenValue_chord

#print axioms DaisyRips.matroidThroughRankElevenValue_chord

#print axioms DaisyRips.matroidCorankTwelveTail

#print axioms DaisyRips.matroidCorankTwelvePotential

#print axioms DaisyRips.matroidSphereLoss_dual_rank_twelve_split

#print axioms DaisyRips.matroidRankElevenValue_eq_supportTransform

#print axioms DaisyRips.matroidRankElevenValue_nonneg_of_delta_eleven

#print axioms DaisyRips.matroidThroughRankElevenValue_chord_le

/- Corank-twelve candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidRankTwelveLoopRepresentative

#print axioms DaisyRips.matroidCorankTwelveCandidate

#print axioms DaisyRips.matroidRankTwelveLoopRepresentative_ground

#print axioms DaisyRips.matroidRankTwelveLoopRepresentative_rank

#print axioms DaisyRips.matroidRankTwelveLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankTwelveLoopRepresentative_loops

#print axioms DaisyRips.matroidRankTwelveLoopRepresentative_loop_card

#print axioms DaisyRips.matroidRankTwelveLoopRepresentative_indep_iff

#print axioms DaisyRips.matroidCorankTwelveCandidate_dual

#print axioms DaisyRips.matroidCorankTwelveCandidate_ground

#print axioms DaisyRips.matroidCorankTwelveCandidate_ground_card

#print axioms DaisyRips.matroidCorankTwelveCandidate_dual_rank

#print axioms DaisyRips.matroidCorankTwelveCandidate_rank

#print axioms DaisyRips.matroidUniformRankTwelve_flat_mass

#print axioms DaisyRips.matroidRankTwelveLoopRepresentative_indep_nonloop

#print axioms DaisyRips.matroidCorankTwelveCandidate_girth

#print axioms DaisyRips.matroidCorankTwelveCapEleven_groundIso

#print axioms DaisyRips.matroidCorankTwelve_cap_eleven_iff_candidate_groundIso

#print axioms DaisyRips.matroidUniformRankTwelve_flatsBelow_card

#print axioms DaisyRips.matroidUniformRankTwelve_rankFlats_card

#print axioms DaisyRips.corankTwelveUniformSphereValue

#print axioms DaisyRips.matroidSphereCount_uniform_rank_twelve_dual

#print axioms DaisyRips.matroidCorankTwelveCandidate_sphere_value

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_twelve_candidate_value

#print axioms DaisyRips.matroidSphereCount_corank_twelve_cap_eleven_eq_candidate

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_twelve_cap_eleven_eq_candidate

/- Corank-twelve supporting lemmas. -/

/- Corank-twelve candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidSphereCount_corank_twelve_uniform_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_twelve_uniform_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_twelve_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_twelve_candidate_iso_minimum_all_caps

/- Rank-independent matroid incidence, girth and loss split. -/

#print axioms DaisyRips.matroidFlatIncidenceValue

#print axioms DaisyRips.matroidRankIncidenceSum

#print axioms DaisyRips.matroidFlatIncidenceValue_eq_fiber

#print axioms DaisyRips.matroidIndependencePolynomial_sub_rankLayers

#print axioms DaisyRips.matroidIndependencePhi_rankIncidence

#print axioms DaisyRips.matroidFlatIncidenceValue_exp_scaled_eq_fiberCount

#print axioms DaisyRips.matroidFlatIncidenceValue_exp_nonneg

#print axioms DaisyRips.matroidHyperplaneFinsets_eq_rankFlats

#print axioms DaisyRips.matroidCircuitCorrection_rankIncidence

#print axioms DaisyRips.matroidSphereCount_rankIncidence

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_rankIncidence

#print axioms DaisyRips.matroidHyperplaneCap

#print axioms DaisyRips.matroidHyperplaneFinsets_sup_card_eq_loopCard_add_cap

#print axioms DaisyRips.matroidGirth_eq_nonloopMass_sub_cap

#print axioms DaisyRips.matroidFlat_mass_add_rank_gap_le_cap

#print axioms DaisyRips.matroidDualCap_data

#print axioms DaisyRips.matroidIndep_iff_nonloop_of_cap_le

#print axioms DaisyRips.matroidFlatIncidenceValue_linear

#print axioms DaisyRips.matroidRankIncidenceSum_linear

#print axioms DaisyRips.matroidFlatIncidenceValue_nonneg_of_delta

#print axioms DaisyRips.matroidHyperplaneCapCoefficient

#print axioms DaisyRips.matroidHyperplaneCapPotential

#print axioms DaisyRips.matroidSphereLoss_rankIncidence_split

/- Corank-thirteen candidate and fixed-girth specializations. -/

#print axioms DaisyRips.matroidCorankThirteenCap

#print axioms DaisyRips.matroidCorankThirteen_actual_cap_data

#print axioms DaisyRips.matroidRankThirteen_cap_twelve_indep_iff

#print axioms DaisyRips.matroidRankThirteenLoopRepresentative

#print axioms DaisyRips.matroidCorankThirteenCandidate

#print axioms DaisyRips.matroidRankThirteenLoopRepresentative_ground

#print axioms DaisyRips.matroidRankThirteenLoopRepresentative_rank

#print axioms DaisyRips.matroidRankThirteenLoopRepresentative_nonloop_iff

#print axioms DaisyRips.matroidRankThirteenLoopRepresentative_loops

#print axioms DaisyRips.matroidRankThirteenLoopRepresentative_loop_card

#print axioms DaisyRips.matroidRankThirteenLoopRepresentative_indep_iff

#print axioms DaisyRips.matroidCorankThirteenCandidate_dual

#print axioms DaisyRips.matroidCorankThirteenCandidate_ground

#print axioms DaisyRips.matroidCorankThirteenCandidate_ground_card

#print axioms DaisyRips.matroidCorankThirteenCandidate_dual_rank

#print axioms DaisyRips.matroidCorankThirteenCandidate_rank

#print axioms DaisyRips.matroidUniformRankThirteen_flat_mass

#print axioms DaisyRips.matroidRankThirteenLoopRepresentative_indep_nonloop

#print axioms DaisyRips.matroidCorankThirteenCandidate_girth

#print axioms DaisyRips.matroidCorankThirteenCapTwelve_groundIso

#print axioms DaisyRips.matroidCorankThirteen_cap_twelve_iff_candidate_groundIso

#print axioms DaisyRips.matroidUniformRankThirteen_flatsBelow_card

#print axioms DaisyRips.matroidUniformRankThirteen_rankFlats_card

#print axioms DaisyRips.corankThirteenUniformSphereValue

#print axioms DaisyRips.matroidSphereCount_uniform_rank_thirteen_dual

#print axioms DaisyRips.matroidCorankThirteenCandidate_sphere_value

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_thirteen_candidate_value

#print axioms DaisyRips.matroidSphereCount_corank_thirteen_cap_twelve_eq_candidate

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_thirteen_cap_twelve_eq_candidate

#print axioms DaisyRips.matroidFlatIncidenceValue_chord

#print axioms DaisyRips.matroidRankIncidenceSum_chord

#print axioms DaisyRips.matroidRankIncidenceSum_chord_iterate

#print axioms DaisyRips.matroidSelectedPoints_mass_bound

#print axioms DaisyRips.matroidClassCharge_lt_of_profiles

#print axioms DaisyRips.matroidSphereCount_corank_thirteen_uniform_candidate_strict

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_thirteen_uniform_candidate_strict

#print axioms DaisyRips.matroidSphereCount_corank_thirteen_candidate_iso_minimum_all_caps

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_thirteen_candidate_iso_minimum_all_caps

/- Fixed-girth minimum in arbitrary corank. -/

#print axioms DaisyRips.matroidInGroundIllegalPairs_card_eq_circuit_sum

#print axioms DaisyRips.matroidInGroundIllegalPairs_card_eq_sum

#print axioms DaisyRips.matroidInGroundIllegalPairs_layer_card

#print axioms DaisyRips.matroidCircuitInsertionCharge

#print axioms DaisyRips.matroidCircuitInsertionCharge_succ_sub

#print axioms DaisyRips.matroidCircuitInsertionCharge_strictMonoOn

#print axioms DaisyRips.matroidCircuitInsertionCharge_le

#print axioms DaisyRips.matroidIllegalWeighted_eq_circuitInsertionCharges

#print axioms DaisyRips.matroidGirthLayerWeight

#print axioms DaisyRips.matroidGirthLayerWeight_pos

#print axioms DaisyRips.matroidSphereCount_eq_girthWeightedLayers

#print axioms DaisyRips.matroidIndep_of_card_lt_circuits

#print axioms DaisyRips.matroidIndependentLayerCount_of_lt_circuits

#print axioms DaisyRips.matroidSphereCount_girthWeightedLayers_le

#print axioms DaisyRips.matroidSphereCount_le_of_independentLayerCounts

#print axioms DaisyRips.matroidIndependentLayerCount_delete_contract_succ

#print axioms DaisyRips.matroidIndependentLayerCount_ge_choose_rank

#print axioms DaisyRips.matroidGirthLayerPolynomial

#print axioms DaisyRips.matroidGirthLayerPolynomial_zero_corank

#print axioms DaisyRips.matroidGirthLayerPolynomial_zero_uniformRank

#print axioms DaisyRips.matroidGirthLayerPolynomial_pascal

#print axioms DaisyRips.matroidSmallSetsIndependent

#print axioms DaisyRips.matroidExists_noncoloop_of_rank_lt_ground

#print axioms DaisyRips.matroidSmallSetsIndependent_delete

#print axioms DaisyRips.matroidSmallSetsIndependent_contract

#print axioms DaisyRips.matroidRank_contractElem_of_nonloop

#print axioms DaisyRips.matroidGirthLayerPolynomial_coeff_le

#print axioms DaisyRips.matroidGirthLayerPolynomial_coeff_rank

#print axioms DaisyRips.matroidGirthMinimumBasis_coloops

#print axioms DaisyRips.matroidFixedGirthCandidate

#print axioms DaisyRips.matroidFixedGirthCandidate_ground

#print axioms DaisyRips.matroidFixedGirthCandidate_indep_iff

#print axioms DaisyRips.matroidFixedGirthCandidate_circuit_card

#print axioms DaisyRips.matroidFixedGirthCandidate_layerCount

#print axioms DaisyRips.matroidFixedGirthCandidate_ground_card

#print axioms DaisyRips.matroidFixedGirthCandidate_dual_rank

#print axioms DaisyRips.matroidFixedGirthCandidate_rank

#print axioms DaisyRips.matroidFixedGirthCandidate_girth

#print axioms DaisyRips.matroidFixedGirthCandidate_groundIso_of_coloop_lower

#print axioms DaisyRips.MatroidGroundIso.independentLayerCount_eq

#print axioms DaisyRips.matroidSphereCount_fixedGirth_minimum

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_fixedGirth_minimum

#print axioms DaisyRips.matroidSphereCount_fixedGirth_minimum_of_dual_rank_succ

/- Small girth and the second chain Tutte polynomial. -/

#print axioms DaisyRips.matroidCircuitInsertionCharge_eq_zero

#print axioms DaisyRips.matroidCircuitInsertionCharge_monotone

#print axioms DaisyRips.matroidSphereCount_le_of_independentLayerCounts_of_girth

#print axioms DaisyRips.matroidSphereCount_eq_zero_of_rank_lt_three

#print axioms DaisyRips.matroidSphereCount_fixedGirth_minimum_all

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_fixedGirth_minimum_all

#print axioms DaisyRips.matroidFixedGirthCandidate_sphereCount_of_small_uniformRank

#print axioms DaisyRips.matroidSphereCount_smallGirth_lower

#print axioms DaisyRips.matroid_eq_freeOn_of_girth_eq_top

#print axioms DaisyRips.matroidNullityOneFinsets

#print axioms DaisyRips.mem_matroidNullityOneFinsets

#print axioms DaisyRips.matroidFinsetNullity_eq_one_iff

#print axioms DaisyRips.matroidNullityOne_existsUnique_circuit

#print axioms DaisyRips.matroidNullityOne_subset_iff

#print axioms DaisyRips.matroidNullityOneCircuit

#print axioms DaisyRips.matroidNullityOneCircuit_spec

#print axioms DaisyRips.matroidNullityOneCircuit_eq

#print axioms DaisyRips.matroidNullityOneCircuitFiber_card

#print axioms DaisyRips.matroidSphereCount_eq_nullityOneSum

#print axioms DaisyRips.matroidTutteShiftedCoeff

#print axioms DaisyRips.matroidTutteShiftedCoeff_eq_card

#print axioms DaisyRips.matroidSizeRankFinsets

#print axioms DaisyRips.matroidFourCircuitCount_rank_three

#print axioms DaisyRips.matroidSphereCount_rank_three_eq_bases_add_fourCircuits

#print axioms DaisyRips.matroidTutte_eval_one_one_rank_three

#print axioms DaisyRips.matroidSphereCount_rank_three_tutte

#print axioms DaisyRips.matroidSphereCount_rank_three_eq_of_tutte_eq

#print axioms DaisyRips.matroidChainExponents

#print axioms DaisyRips.matroidSecondChainWhitney

#print axioms DaisyRips.matroidSecondChainTutte

#print axioms DaisyRips.matroidSecondChainWhitney_of_Tutte

#print axioms DaisyRips.matroidNullityOnePairWeight

#print axioms DaisyRips.matroidSphereCount_eq_of_secondChainTutte_eq

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_eq_of_secondChainTutte_eq

#print axioms DaisyRips.matroidTutteCounterexampleMatrix

#print axioms DaisyRips.matroidTutteCounterexampleColumns

#print axioms DaisyRips.matroidTutteCounterexample

#print axioms DaisyRips.matroidTutteCounterexample_isBase_iff

#print axioms DaisyRips.matroidTutteCounterexample_smallSetsIndependent

#print axioms DaisyRips.matroidTutteCounterexample_rank

#print axioms DaisyRips.matroidTutteCounterexample_tutte_eq

#print axioms DaisyRips.matroidTutteCounterexample_sphereCounts

#print axioms DaisyRips.matroidSphereCount_not_determined_by_tutte

#print axioms DaisyRips.matroidSupportTransform_rankStratum

/- Matroid deletion–contraction for profiles, circuits, and sphere counts. -/

#print axioms DaisyRips.matroidSum_ground_delete_insert

#print axioms DaisyRips.matroidNullityOne_mem_deleteElem_iff

#print axioms DaisyRips.matroidNullityOneCircuit_deleteElem

#print axioms DaisyRips.matroidNullityOne_mem_insert_nonloop_iff

#print axioms DaisyRips.matroidNullityOneOverlap_restrict_delete_eq_contract

#print axioms DaisyRips.matroidNullityOneCircuit_contractElem

#print axioms DaisyRips.matroidNullityOneCircuit_insert_avoids_iff

#print axioms DaisyRips.matroidNullityOneProfileTerm

#print axioms DaisyRips.matroidNullityOneProfile

#print axioms DaisyRips.matroidNullityOneOverlap

#print axioms DaisyRips.matroidNullityOneProfile_delete_contraction

#print axioms DaisyRips.matroidNullityOneProfile_coloop

#print axioms DaisyRips.matroidNullityOne_mem_insert_loop_iff

#print axioms DaisyRips.matroidNullityOneProfile_loop

#print axioms DaisyRips.matroidNullityOneProfile_eq_sum_pairs

#print axioms DaisyRips.matroidNullityOneChainSpecialization

#print axioms DaisyRips.matroidNullityOneProfile_eq_chainSpecialization

#print axioms DaisyRips.matroidCircuitSum_eq_nullityOneSum

#print axioms DaisyRips.matroidNullityOne_mem_overlap_iff

#print axioms DaisyRips.matroidCircuitPolynomial

#print axioms DaisyRips.matroidPointedOverlapPolynomial

#print axioms DaisyRips.matroidPointedCircuitPolynomial

#print axioms DaisyRips.matroidPointedOverlapPolynomial_eq_sum_circuits

#print axioms DaisyRips.matroidCircuitPolynomial_contractElem_eq_overlap_add_pointed

#print axioms DaisyRips.matroidCircuitPolynomial_delete_contraction

#print axioms DaisyRips.matroidNullityOneLaurentSpecialization

#print axioms DaisyRips.matroidNullityOneProfile_specialization

#print axioms DaisyRips.matroidNullityOneOverlap_specialization

#print axioms DaisyRips.matroidDeletionContractionFaceIncrement

#print axioms DaisyRips.matroidSphereCount_eq_faces_add_circuitTaylor

#print axioms DaisyRips.matroidDeletionContractionCircuitIncrement

#print axioms DaisyRips.matroidSphereCount_delete_contraction

#print axioms DaisyRips.matroidSphereCount_delete_loop

#print axioms DaisyRips.matroidSphereCount_delete_coloop

#print axioms DaisyRips.matroidSphereCount_delete_contraction_le

#print axioms DaisyRips.matroidSphereCount_delete_contraction_eq_iff

#print axioms DaisyRips.matroidDeletionContractionFaceIncrement_eq_derivatives

#print axioms DaisyRips.matroidDeletionContractionCircuitIncrement_eq_tutte_eval

#print axioms DaisyRips.degreeFourExampleNonfaces

#print axioms DaisyRips.degreeFourExample

#print axioms DaisyRips.degreeFourExample_downClosed

#print axioms DaisyRips.degreeFourExample_minimalNonfaces

#print axioms DaisyRips.degreeFourExample_faceEnumerator

#print axioms DaisyRips.degreeFourExample_faceSizeSphereCount

#print axioms DaisyRips.degreeFourExample_illegalInsertionObstructionCount

#print axioms DaisyRips.degreeFourExample_sphereCount

#print axioms DaisyRips.scaleTwoRips_graphIndependence_equiv_of_moments

#print axioms DaisyRips.scaleTwoRips_graphIndependence_equiv_of_polynomial

#print axioms DaisyRips.graphIndependenceSphereCount_ge_independentTriples

#print axioms DaisyRips.graphIndependenceSphereCount_eq_zero_iff

#print axioms DaisyRips.scaleTwoRips_graphIndependence_contractible_iff

#print axioms DaisyRips.graphOutsideClosedNeighborhood

#print axioms DaisyRips.graphIndependence_sum_delete_neighborhood

#print axioms DaisyRips.graphIndependencePolynomial_delete_neighborhood

#print axioms DaisyRips.graphIndependenceMoments_delete_neighborhood

#print axioms DaisyRips.graphSphereCount_delete_neighborhood

#print axioms DaisyRips.graphSphereCount_delete_neighborhood_derivatives

#print axioms DaisyRips.affineTransition

#print axioms DaisyRips.sphereMomentTransition

#print axioms DaisyRips.sphereMomentState

#print axioms DaisyRips.sphereMomentInitial

#print axioms DaisyRips.sphereMomentOutput

#print axioms DaisyRips.sphereMomentState_mulVec

#print axioms DaisyRips.sphereMomentState_pow

#print axioms DaisyRips.faceSpherePolynomialValue_eq_taylor

#print axioms DaisyRips.faceSpherePolynomialValue_dotProduct

#print axioms DaisyRips.finiteState_faceSpherePolynomialValue

#print axioms DaisyRips.sphereMomentTransition_resolvent_det

#print axioms DaisyRips.finiteState_graphSphereCount

#print axioms DaisyRips.sphereTransferDenominator

#print axioms DaisyRips.sphereTransferDenominator_eval_zero

#print axioms DaisyRips.finiteState_graphSphereGeneratingSeries

#print axioms DaisyRips.finiteState_graphSphereGeneratingSeries_mul_denominator

#print axioms DaisyRips.finiteState_graphSphereGeneratingSeries_reduced_denominator_dvd

#print axioms DaisyRips.finiteState_graphSphereCount_isSolution

#print axioms DaisyRips.transitionResolvent

#print axioms DaisyRips.transitionStateSeries

#print axioms DaisyRips.transitionResolvent_mul_stateSeries

#print axioms DaisyRips.transitionResolvent_det_eval_zero

#print axioms DaisyRips.transitionStateSeries_eq_inverse

#print axioms DaisyRips.transitionOutputSeries_eq_dotProduct

#print axioms DaisyRips.transitionOutputSeries_mul_det

#print axioms DaisyRips.one_sub_X_mul_constantOneSeries

#print axioms DaisyRips.constantOneSeries_eq_inv

#print axioms DaisyRips.reduced_denominator_dvd

#print axioms DaisyRips.isSolution_of_generatingSeries_mul_polynomial

#print axioms DaisyRips.seriesTaylorCoeff

#print axioms DaisyRips.seriesTaylorCoeff_mul

#print axioms DaisyRips.specializeSeriesDenominator

#print axioms DaisyRips.seriesTaylorCoeff_mul_denominator_pow

#print axioms DaisyRips.spherePolynomialValueSeries_eq_taylor

#print axioms DaisyRips.spherePolynomialValueSeries_mul_denominator

#print axioms DaisyRips.spherePolynomialValueSeries_isRational

#print axioms DaisyRips.rationalFamily_graphSphereSeries_eq_taylor

#print axioms DaisyRips.rationalFamily_graphSphereSeries_isRational

#print axioms DaisyRips.rationalFamily_graphSphereSeries_mul_denominator

#print axioms DaisyRips.rationalFamily_graphSphereSeries_eq_quotient

#print axioms DaisyRips.rationalFamily_graphSphereSeries_reduced_denominator_dvd

#print axioms DaisyRips.supportWordBit

#print axioms DaisyRips.regularDownsetSlice

#print axioms DaisyRips.tripleMarkedLanguage

#print axioms DaisyRips.targetMarkedLanguage

#print axioms DaisyRips.repairMarkedLanguage

#print axioms DaisyRips.swapMarkedLanguage

#print axioms DaisyRips.repairExistsLanguage

#print axioms DaisyRips.tripleMarkedLanguage_isRegular

#print axioms DaisyRips.targetMarkedLanguage_isRegular

#print axioms DaisyRips.repairMarkedLanguage_isRegular

#print axioms DaisyRips.swapMarkedLanguage_isRegular

#print axioms DaisyRips.repairExistsLanguage_isRegular

#print axioms DaisyRips.tripleMarkedLanguage_iff

#print axioms DaisyRips.targetMarkedLanguage_iff

#print axioms DaisyRips.repairMarkedLanguage_iff

#print axioms DaisyRips.swapMarkedLanguage_iff

#print axioms DaisyRips.tripleMarkedLanguage_lengthCount

#print axioms DaisyRips.swapMarkedLanguage_lengthCount

#print axioms DaisyRips.repairExistsLanguage_iff

#print axioms DaisyRips.repairExistsLanguage_lengthCount

#print axioms DaisyRips.regularDownsetSphereCount_eq_marked

#print axioms DaisyRips.regularDownsetSphereSeries_mul_polynomial

#print axioms DaisyRips.regularDownsetSphereCount_isSolution

#print axioms DaisyRips.regularDownsetSphereModel_isSolution

#print axioms DaisyRips.languageLengthCount

#print axioms DaisyRips.regularLanguage_lengthSeries_mul_polynomial

#print axioms DaisyRips.regularLanguage_isRegular_preimage

#print axioms DaisyRips.regularLanguage_isRegular_map

#print axioms DaisyRips.regularLanguage_isRegular_all

#print axioms DaisyRips.regularLanguage_isRegular_countP

#print axioms DaisyRips.regularLanguage_isRegular_pairwise

#print axioms DaisyRips.binaryWordEnumerator

#print axioms DaisyRips.binaryWordEnumerator_eq_faceEnumerator

#print axioms DaisyRips.binaryWordEnumerator_zero

#print axioms DaisyRips.binaryWordEnumerator_succ

#print axioms DaisyRips.no111Language

#print axioms DaisyRips.no111Language_mem_iff

#print axioms DaisyRips.no111Language_isRegular

#print axioms DaisyRips.no111Family

#print axioms DaisyRips.no111Family_downClosed

#print axioms DaisyRips.no111Family_nonempty

#print axioms DaisyRips.no111Family_minimalNonfaces

#print axioms DaisyRips.no111Family_has_three_element_minimalNonface

#print axioms DaisyRips.no111Family_ne_graphIndependenceFamily

#print axioms DaisyRips.no111Enumerator_initial

#print axioms DaisyRips.no111Enumerator_recurrence

#print axioms DaisyRips.no111EnumeratorNumerator

#print axioms DaisyRips.no111EnumeratorDenominator

#print axioms DaisyRips.no111EnumeratorSeries_mul_denominator

#print axioms DaisyRips.no111EnumeratorSeries_eq_quotient

#print axioms DaisyRips.no111SphereNumerator

#print axioms DaisyRips.no111SphereDenominator

#print axioms DaisyRips.no111SphereSeries_mul_denominator

#print axioms DaisyRips.no111SphereSeries_eq_quotient

#print axioms DaisyRips.no111SphereCount_isSolution

#print axioms DaisyRips.no111SphereCount_firstValues

#print axioms DaisyRips.no111SphereModel

#print axioms DaisyRips.bitsSupport

#print axioms DaisyRips.bitsSupport_supportWordBit

#print axioms DaisyRips.supportWordBit_bitsSupport

#print axioms DaisyRips.ofFn_countP_eq_card

#print axioms DaisyRips.polynomialTaylorCoeff

#print axioms DaisyRips.polynomialTaylorCoeff_add

#print axioms DaisyRips.polynomialTaylorCoeff_sub

#print axioms DaisyRips.polynomialTaylorCoeff_monomial

#print axioms DaisyRips.sphereSeriesNumerator

#print axioms DaisyRips.spherePolynomialValueSeries_mul_exact_denominator

#print axioms DaisyRips.ladderGraph

#print axioms DaisyRips.ladderEnumerator_initial

#print axioms DaisyRips.ladderEnumerator_recurrence

#print axioms DaisyRips.ladderEnumeratorNumerator

#print axioms DaisyRips.ladderEnumeratorDenominator

#print axioms DaisyRips.ladderEnumeratorSeries_mul_denominator

#print axioms DaisyRips.ladderEnumeratorSeries_eq_quotient

#print axioms DaisyRips.ladderSphereNumerator

#print axioms DaisyRips.ladderSphereDenominator

#print axioms DaisyRips.ladderSphereSeries_mul_denominator

#print axioms DaisyRips.ladderSphereSeries_eq_quotient

#print axioms DaisyRips.ladderSphereCount_denominatorRecurrence

#print axioms DaisyRips.ladderSphereCount_isSolution

#print axioms DaisyRips.ladderSphereCount_firstValues

#print axioms DaisyRips.ladderSphereModel

#print axioms DaisyRips.markedWordEnumerator

#print axioms DaisyRips.markedWordEnumerator_zero

#print axioms DaisyRips.markedWordEnumerator_succ

#print axioms DaisyRips.markedWordEnumerator_empty

#print axioms DaisyRips.isSolution_of_generatingSeries_mul_polynomial_of_degrees

#print axioms DaisyRips.no111SphereCount_denominatorRecurrence

#print axioms DaisyRips.coeff_polynomialMonomial_mul_mk

#print axioms DaisyRips.powerSeries_eq_mul_invOfUnit_of_poly

#print axioms DaisyRips.spacingGraph

#print axioms DaisyRips.spacingGraph_one

#print axioms DaisyRips.mem_spacingGraph_independenceFamily

#print axioms DaisyRips.graphIndependencePolynomial_eq_of_iso

#print axioms DaisyRips.spacingEnumerator

#print axioms DaisyRips.spacingEnumerator_zero

#print axioms DaisyRips.spacingEnumerator_succ

#print axioms DaisyRips.spacingEnumerator_coeff

#print axioms DaisyRips.faceEnumerator_coeff_card

#print axioms DaisyRips.spacingGraph_independentSets_card

#print axioms DaisyRips.spacingSphereCount_eq_sum

#print axioms DaisyRips.spacingSphereModel

#print axioms DaisyRips.spacingEnumeratorNumerator

#print axioms DaisyRips.spacingEnumeratorDenominator

#print axioms DaisyRips.spacingEnumeratorSeries_mul_denominator

#print axioms DaisyRips.spacingEnumeratorSeries_eq_quotient

#print axioms DaisyRips.spacingSphereNumerator

#print axioms DaisyRips.spacingSphereDenominator

#print axioms DaisyRips.spacingSphereSeries_mul_denominator

#print axioms DaisyRips.spacingSphereSeries_eq_quotient

#print axioms DaisyRips.spacingSphereCount_denominatorRecurrence

#print axioms DaisyRips.spacingSphereCount_eq_zero_of_lt

#print axioms DaisyRips.spacingSphereCount_first

#print axioms DaisyRips.fibonacciSphereCount

#print axioms DaisyRips.fibonacciSphereCount_eq_sum

#print axioms DaisyRips.fibonacciSphereCount_initial

#print axioms DaisyRips.fibonacciSphereCount_five

#print axioms DaisyRips.fibonacciEnumeratorSeries_eq_quotient

#print axioms DaisyRips.fibonacciSphereSeries_eq_quotient

#print axioms DaisyRips.fibonacciSphereCount_recurrence

#print axioms DaisyRips.fibonacciSphereModel

#print axioms DaisyRips.polynomialTaylorCoeff_sum

#print axioms DaisyRips.circularSpacingGraph

#print axioms DaisyRips.circularSpacingGraph_one

#print axioms DaisyRips.circularSpacingGraph_adj_of_le

#print axioms DaisyRips.circularSpacingEnumerator

#print axioms DaisyRips.circularSpacingEnumerator_derivative

#print axioms DaisyRips.circularSpacingEnumerator_eval_zero

#print axioms DaisyRips.circularSpacingEnumerator_zero

#print axioms DaisyRips.circularSpacingEnumerator_coeff_one

#print axioms DaisyRips.circularSpacingEnumerator_coeff_mul

#print axioms DaisyRips.circularSpacingEnumerator_coeff

#print axioms DaisyRips.circularSpacingSphereCount_eq_sum

#print axioms DaisyRips.circularSpacingSphereModel

#print axioms DaisyRips.normalizedCircularEnumerator

#print axioms DaisyRips.circularEnumeratorNumerator

#print axioms DaisyRips.normalizedCircularEnumeratorSeries_mul_denominator

#print axioms DaisyRips.circularSpacingSphereNumerator

#print axioms DaisyRips.circularSpacingSphereSeries_mul_denominator

#print axioms DaisyRips.circularSpacingSphereSeries_eq_quotient

#print axioms DaisyRips.circularSpacingSphereCount_denominatorRecurrence

#print axioms DaisyRips.lucasSphereCount

#print axioms DaisyRips.lucasIndependentSetCoefficient

#print axioms DaisyRips.lucasSphereCount_eq_sum

#print axioms DaisyRips.lucasSphereCount_small

#print axioms DaisyRips.lucasSphereSeries_eq_quotient

#print axioms DaisyRips.lucasSphereCount_denominatorRecurrence

#print axioms DaisyRips.lucasSphereModel

#print axioms DaisyRips.graphIndependence_sum_contains

#print axioms DaisyRips.graphIndependencePolynomial_derivative

#print axioms DaisyRips.spacingEnumeratorNumerator_coeff_zero

#print axioms DaisyRips.spacingEnumeratorNumerator_coeff_succ

#print axioms DaisyRips.spacingEnumeratorDenominator_taylor

/- Graph-metric models for daisy cubes and Zeckendorf representations. -/

#print axioms DaisyRips.mem_downClosed_iff_subset_maximal

#print axioms DaisyRips.hypercubeGraph

#print axioms DaisyRips.booleanDownsetGraph

#print axioms DaisyRips.hammingDist_supportBits

#print axioms DaisyRips.booleanDownsetGraph_exists_walk_length_eq

#print axioms DaisyRips.booleanDownsetGraph_preconnected

#print axioms DaisyRips.booleanDownsetGraph_connected

#print axioms DaisyRips.booleanDownsetGraph_edist_eq

#print axioms DaisyRips.booleanDownsetGraph_dist_eq

#print axioms DaisyRips.graphIso_edist_eq

#print axioms DaisyRips.hypercubeGraph_edist_eq

#print axioms DaisyRips.booleanDownsetGraph_isometric

#print axioms DaisyRips.graphDistanceGraph

#print axioms DaisyRips.graphMetricRipsComplex

#print axioms DaisyRips.mem_graphMetricRipsComplex_iff

#print axioms DaisyRips.graphMetricRipsComplex_two_eq_clique_square

#print axioms DaisyRips.graphDistanceGraphIso

#print axioms DaisyRips.booleanDownsetGraph_square_eq

#print axioms DaisyRips.booleanDownsetGraph_rips_eq

#print axioms DaisyRips.daisyCube_graphMetricSphereModel

#print axioms DaisyRips.daisyCube_of_embedding_graphMetricSphereModel

#print axioms DaisyRips.fullBooleanFaceEnumerator

#print axioms DaisyRips.hypercube_graphMetricSphereModel

#print axioms DaisyRips.simplicialFaceFamily

#print axioms DaisyRips.simplicialFaceFamily_downClosed

#print axioms DaisyRips.simplicialFaceFamilySphereModel

#print axioms DaisyRips.BoundedZeckendorf

#print axioms DaisyRips.boundedZeckendorfValueEquiv

#print axioms DaisyRips.fibonacciSupportZeckendorfEquiv

#print axioms DaisyRips.zeckendorfWordGraph

#print axioms DaisyRips.fibonacciSupportZeckendorfGraphIso

#print axioms DaisyRips.zeckendorfWordGraph_edist_eq

#print axioms DaisyRips.zeckendorfWordGraph_sphereModel

/- Derksen's G-invariant and the second chain Whitney polynomial. -/

#print axioms DaisyRips.matroidOrderingPrefix

#print axioms DaisyRips.matroidRankSequence

#print axioms DaisyRips.matroidRankSequence_length

#print axioms DaisyRips.matroidRankSequence_entry_le_one

#print axioms DaisyRips.matroidRankSequence_take_sum

#print axioms DaisyRips.matroidGInvariant

#print axioms DaisyRips.matroidGInvariant_size_rank_eq

#print axioms DaisyRips.matroidChainRankPairs

#print axioms DaisyRips.matroidGInvariant_rankPair_card

#print axioms DaisyRips.matroidSecondChainWhitney_eq_of_GInvariant_eq

#print axioms DaisyRips.matroidSphereCount_eq_of_GInvariant_eq

#print axioms DaisyRips.matroidCircuitPolynomial_eq_of_GInvariant_eq

#print axioms DaisyRips.matroid_exists_isBasis_inter_prefix_chain

#print axioms DaisyRips.matroid_exists_isBase_inter_orderingPrefix

#print axioms DaisyRips.matroidCircuitPolynomialFromSecondChainWhitney

#print axioms DaisyRips.matroidCircuitPolynomialFromSecondChainWhitney_apply

/- Matroid polytope valuations and the four nullity-one slices. -/

#print axioms DaisyRips.sum_nonempty_compact_convex_eq_zero_fin

#print axioms DaisyRips.sum_nonempty_compact_convex_eq_zero

#print axioms DaisyRips.matroidBasisVector

#print axioms DaisyRips.matroidBasePolytope

#print axioms DaisyRips.matroidBasePolytope_isCompact

#print axioms DaisyRips.matroidBasePolytope_convex

#print axioms DaisyRips.finsetInclusionChains

#print axioms DaisyRips.sum_inclusionChains_eq_zero_of_inter_mem

#print axioms DaisyRips.matroidBasePolytope_indicator_eq_inclusionChains

#print axioms DaisyRips.matroidBasePolytopeRelation_of_rankSequences

#print axioms DaisyRips.matroidBasePolytopeRelation_relabel_of_GInvariant

#print axioms DaisyRips.IsMatroidValuationOnRank

#print axioms DaisyRips.IsMatroidValuationOnRank.sum_eq_zero_of_GInvariant

#print axioms DaisyRips.matroidGInvariantRat

#print axioms DaisyRips.matroidGInvariantRat_valuative

#print axioms DaisyRips.IsMatroidValuationOnRank.sum_eq_zero_of_GInvariantRat

#print axioms DaisyRips.matroidGInvariant_universal
#print axioms DaisyRips.matroidTutte_universal_on_of_integer_GInvariant_relations

#print axioms DaisyRips.isMatroidValuationOnRank_iff_GInvariant_linear

#print axioms DaisyRips.matroidBinaryRankSequences

#print axioms DaisyRips.matroidGInvariantRat_support_subset_binaryRankSequences

#print axioms DaisyRips.matroidGInvariant_coefficients_span_valuations

#print axioms DaisyRips.matroidBasePolytope_sum_ground

#print axioms DaisyRips.matroidBasePolytope_eq_zero_off_ground

#print axioms DaisyRips.mem_matroidBasePolytope_iff

#print axioms DaisyRips.exists_groundOrdering_prefixChain

#print axioms DaisyRips.matroidGInvariant_apply

#print axioms DaisyRips.matroidRankSequence_mapEmbedding

#print axioms DaisyRips.MatroidBasePolytopeRelation

#print axioms DaisyRips.matroidRankChain_eq_relation

#print axioms DaisyRips.matroidRankPair_eq_relation

#print axioms DaisyRips.matroidChainWhitney_valuative

#print axioms DaisyRips.matroidChainTutte_valuative

#print axioms DaisyRips.matroidGInvariant_valuative

#print axioms DaisyRips.matroidSecondChainWhitney_valuative

#print axioms DaisyRips.matroidCircuitPolynomial_valuative

#print axioms DaisyRips.matroidSphereCount_valuative

#print axioms DaisyRips.matroidNullityOneProfileCoeff

#print axioms DaisyRips.matroidNullityOnePairWeight_eq

#print axioms DaisyRips.matroidCircuitTaylor_eq_four_nullityOneSlices

#print axioms DaisyRips.matroidTutteShiftedCoeff_eq_independentLayerCount

#print axioms DaisyRips.matroidSphereCount_eq_of_tutte_and_four_nullityOneSlices_eq

/- Fixed-rank minima and uniform matroid sphere counts. -/

#print axioms DaisyRips.matroidLooplessMinimum

#print axioms DaisyRips.matroidSimpleMinimum

#print axioms DaisyRips.matroidFixedGirthCandidate_unrestricted_value

#print axioms DaisyRips.matroidFixedGirthCandidate_loopless_value

#print axioms DaisyRips.matroidFixedGirthCandidate_simple_sub_loopless

#print axioms DaisyRips.matroidFixedGirthCandidate_simple_value

#print axioms DaisyRips.matroidBooleanBeta_eq_sum

#print axioms DaisyRips.matroidSimpleMinimum_rank_three

#print axioms DaisyRips.matroidSmallSetsIndependent_fixedGirthCandidate

#print axioms DaisyRips.matroidSphereCount_candidate_minimum_of_smallSetsIndependent

#print axioms DaisyRips.matroidSphereCount_fixedRank_minimum

#print axioms DaisyRips.matroidSmallSetsIndependent_one_of_loopless

#print axioms DaisyRips.matroidLoopless_ground_eq_empty_of_rank_zero

#print axioms DaisyRips.matroidSphereCount_loopless_minimum

#print axioms DaisyRips.matroidSphereCount_simple_minimum

#print axioms DaisyRips.matroidFixedGirthCandidate_loopless

#print axioms DaisyRips.matroidSimpleMinimum_eq_sum

#print axioms DaisyRips.matroidSimpleMinimum_sub_loopless

#print axioms DaisyRips.finiteUniformMatroid_finsetRank_of_subset

#print axioms DaisyRips.finiteUniformMatroid_nullityOneFinsets

#print axioms DaisyRips.finiteUniformMatroid_nullityOneProfile

#print axioms DaisyRips.finiteUniformMatroid_circuitPolynomial

#print axioms DaisyRips.finiteUniformMatroid_sphereCount

#print axioms DaisyRips.finiteUniformMatroid_rank_three_sphereCount

#print axioms DaisyRips.matroidNullityOne_restriction_coloops

#print axioms DaisyRips.matroidCircuitPolynomial_eq_nullityOneColoopSum

/- Relative integral singular excision. -/

#print axioms DaisyRips.singularRelativePair

#print axioms DaisyRips.integralRelativeSingularChains

#print axioms DaisyRips.integralRelativeSingularHomology

#print axioms DaisyRips.singularRelativePairMap

#print axioms DaisyRips.singularRelativeInclusion

#print axioms DaisyRips.singularRelativePairMap_comp

#print axioms DaisyRips.integralRelativeSingularChainsSubspaceIso

#print axioms DaisyRips.integralRelativeSingularChainsSubspaceIso_π

#print axioms DaisyRips.integralRelativeOpenCoverExcision_quasiIso

#print axioms DaisyRips.integralRelativeExcision_quasiIso

#print axioms DaisyRips.integralRelativeExcisionHomologyIso

#print axioms DaisyRips.integralRelativeExcisionHomologyIso_hom

/- Realization of simplex faces and open-cover comparison. -/

#print axioms DaisyRips.topSetInclusion

#print axioms DaisyRips.topCatClosedUnion_isPushout

#print axioms DaisyRips.simplexCoordinateFace

#print axioms DaisyRips.simplexCoordinateFace_isClosed

#print axioms DaisyRips.simplexCoordinateFace_inter

#print axioms DaisyRips.simplexSubcomplexCoordinates

#print axioms DaisyRips.simplexSubcomplexCoordinates_comp

#print axioms DaisyRips.simplexFaceCoordinates

#print axioms DaisyRips.simplexFace_inf_faceUnion

#print axioms DaisyRips.simplexFaceUnionCoordinates

#print axioms DaisyRips.simplexSubcomplex_eq_sup_faces

#print axioms DaisyRips.simplexSubcomplexCoordinateSet

#print axioms DaisyRips.simplexSubcomplexCoordinates_isClosedEmbedding

#print axioms DaisyRips.simplexSubcomplexCoordinatesHomeomorph

#print axioms DaisyRips.simplexSubcomplexCoordinatesHomeomorph_apply_coe

#print axioms DaisyRips.simplexCoordinateBoundary

#print axioms DaisyRips.simplexBoundaryCoordinates

#print axioms DaisyRips.simplexBoundaryCoordinatesHomeomorph

#print axioms DaisyRips.simplexBoundaryCoordinatesHomeomorph_apply_coe

#print axioms DaisyRips.simplexFaceUnionNeighborhood

#print axioms DaisyRips.simplexFaceUnionNeighborhood_isOpen

#print axioms DaisyRips.mem_simplexFaceUnionNeighborhood

#print axioms DaisyRips.simplexCoordinateUnion_subset_neighborhood

#print axioms DaisyRips.simplexFaceUnionNeighborhood_inter

#print axioms DaisyRips.simplexFaceUnionNeighborhoodHomotopyEquiv

#print axioms DaisyRips.simplexFaceUnionNeighborhoodHomotopyEquiv_apply_coe

#print axioms DaisyRips.realizationUnionComparison_quasiIso_of_openCover

#print axioms DaisyRips.realizationFaceUnionComparison_quasiIso

#print axioms DaisyRips.realizationSimplexSubcomplexComparison_quasiIso

#print axioms DaisyRips.realizationSimplexBoundaryComparison_quasiIso

#print axioms DaisyRips.realizationSimplexBoundaryComparisonHomologyIso

#print axioms DaisyRips.realizationSimplexBoundaryComparisonHomologyIso_hom

/- Realization of pointed wedges and comparison with Euclidean bouquets. -/

#print axioms DaisyRips.realizationPushoutComparison_quasiIso_of_openCover

#print axioms DaisyRips.simplexCoordinateBoundarySphereHomeomorph

#print axioms DaisyRips.realizationSimplexBoundarySphereHomeomorph

#print axioms DaisyRips.realizedSimplicialBasepoint

#print axioms DaisyRips.realizationWedgeIso

#print axioms DaisyRips.realizationWedgeIso_inl

#print axioms DaisyRips.realizationWedgeIso_inr

#print axioms DaisyRips.realizationWedgeIso_basepoint

#print axioms DaisyRips.realizationWedgeComparison_quasiIso

#print axioms DaisyRips.realizationSimplexBoundaryBasedSphereHomeomorph

#print axioms DaisyRips.simplexBoundaryEuclideanChainComparison

#print axioms DaisyRips.simplexBoundaryEuclideanChainComparison_quasiIso

#print axioms DaisyRips.PointedOpenContraction.pullback

#print axioms DaisyRips.realizationThreeBouquetBasedHomeomorph

#print axioms DaisyRips.realizationThreeBouquetComparison_quasiIso

#print axioms DaisyRips.simplicialThreeBouquetEuclideanChainComparison

#print axioms DaisyRips.simplicialThreeBouquetEuclideanChainComparison_quasiIso

#print axioms DaisyRips.simplicialThreeBouquetEuclideanHomologyIso

#print axioms DaisyRips.simplicialThreeBouquetEuclideanHomologyIso_hom

/- Circuit-polynomial and derivative deletion–contraction identities. -/

#print axioms DaisyRips.matroidCircuitCorrection_delete_contraction

#print axioms DaisyRips.matroidCircuitCorrection_delete_contraction_derivatives

#print axioms DaisyRips.matroidCircuitCorrection_eq_third_derivative_eval_one

#print axioms DaisyRips.matroidCircuitPolynomial_delete_coloop

#print axioms DaisyRips.matroidCircuitPolynomial_delete_contraction_sub

#print axioms DaisyRips.matroidCircuitPolynomial_delete_loop

#print axioms DaisyRips.matroidCircuitTaylorCoeff_three_eq_correction

#print axioms DaisyRips.matroidDeletionContractionCircuitIncrement_eq_second_derivatives

#print axioms DaisyRips.matroidSphereCount_delete_contraction_derivatives_tutte

/- Explicit binomial fixed-girth bounds and equality cases. -/

#print axioms DaisyRips.matroidGirthLayerPolynomial_eq_shifted_binomial_sum

#print axioms DaisyRips.matroidGirthBinomialLayer

#print axioms DaisyRips.matroidGirthLayerPolynomial_coeff_eq_binomialLayer

#print axioms DaisyRips.matroidGirthBinomialLayer_le

#print axioms DaisyRips.matroidGirthBinomialLayer_forall_eq_iff

#print axioms DaisyRips.matroidFaceSizeSphereCount_eq_layerSum

#print axioms DaisyRips.matroidCircuitContractionCount_ge_pow

#print axioms DaisyRips.matroidSphereCount_ge_girthBinomialLayerSum

#print axioms DaisyRips.matroidFixedGirthCandidate_circuitCount

#print axioms DaisyRips.matroidFixedGirthCandidate_circuitContractionCount

#print axioms DaisyRips.matroidFixedGirthCandidate_sphereCount_eq_binomialLayerSum

#print axioms DaisyRips.matroidSphereCount_fixedGirth_minimum_binomial

#print axioms DaisyRips.matroidCircuitFinsets_singleton_of_dual_rank_one

#print axioms DaisyRips.matroidFixedGirthCandidate_groundIso_of_dual_rank_one

#print axioms DaisyRips.matroid_eq_finiteUniformMatroid_of_girth_eq_rank_succ

/- Reduced local Betti ranks and downset homotopy classification. -/

#print axioms DaisyRips.simplicialChainsAugmentation

#print axioms DaisyRips.simplicialChainsAugmentation_generator

#print axioms DaisyRips.simplicialChainsAugmentation_natural

#print axioms DaisyRips.reducedSimplicialChains

#print axioms DaisyRips.reducedSimplicialChainsInclusion

#print axioms DaisyRips.reducedSimplicialHomologyPositiveIso

#print axioms DaisyRips.reducedSimplicialHomologyPositiveIso_hom

#print axioms DaisyRips.integralReducedSingularHomology

#print axioms DaisyRips.integralReducedSingularHomologyPositiveIso

#print axioms DaisyRips.chordalLineCliqueReducedIntegralH2_finrank_eq_graphTwoEuler

#print axioms DaisyRips.auxLineCliqueReducedIntegralH2Iso

#print axioms DaisyRips.auxLineCliqueReducedIntegralH2_rank

#print axioms DaisyRips.auxLineCliqueReducedIntegralH2_finrank

#print axioms DaisyRips.explicitGlobalSphereCount_eq_sum_auxLineReducedH2

#print axioms DaisyRips.scaleTwoRipsIntegralH3_finrank_eq_sum_auxLineReducedH2

#print axioms DaisyRips.scaleTwoRips_hasSphereBouquetThree_iff_nonempty

#print axioms DaisyRips.scaleTwoRips_empty_degreeThree_noSphereBouquet

#print axioms DaisyRips.scaleTwoRips_equiv_iff_sphereCount_eq

#print axioms DaisyRips.scaleTwoRips_degreeThree_equiv_of_faceCounts_eq

#print axioms DaisyRips.scaleTwoRips_degreeFour_equiv_iff_of_faceEnumerator_eq

#print axioms DaisyRips.degreeFourExamples_sameEnumerator_distinctRipsTypes

#print axioms DaisyRips.vertexDeletion

#print axioms DaisyRips.LinkVertex

#print axioms DaisyRips.vertexLink

#print axioms DaisyRips.mem_cliqueLinkVertex_iff_adj

#print axioms DaisyRips.vertexLink_cliqueComplex_eq

#print axioms DaisyRips.vertexLinkInclusion

#print axioms DaisyRips.deletionLinkMappingConeHomeomorph

#print axioms DaisyRips.deletionLink_splits_of_nullhomotopic

#print axioms DaisyRips.binaryWeight

#print axioms DaisyRips.binaryWeight_le_iff_colex_le

#print axioms DaisyRips.binaryWeight_lt_iff_colex_lt

#print axioms DaisyRips.binaryWeight_flip_lt_iff_max_mem

#print axioms DaisyRips.binaryPrefix

#print axioms DaisyRips.binaryPrefixLinkIsoAuxLineClique

#print axioms DaisyRips.scaleTwoPrefixLinkIsoEarlierLink

#print axioms DaisyRips.finiteBinaryWeight

#print axioms DaisyRips.finiteBinaryWeight_le_iff_colex_le

#print axioms DaisyRips.finiteBinaryWeight_lt_iff_colex_lt

#print axioms DaisyRips.finiteBinaryWeight_flip_lt_iff_max_mem

#print axioms DaisyRips.finiteBinaryPrefixLinkIsoAuxLineClique

#print axioms DaisyRips.scaleTwoPrefixLink_countedSphereModel

#print axioms DaisyRips.finiteBinaryPrefixLink_countedSphereModel

#print axioms DaisyRips.chordalLineGraph_sphereModel_count_eq_graphTwoEuler

#print axioms DaisyRips.explicitGlobalSphereCount_colexPrefix_step

#print axioms DaisyRips.explicitGlobalSphereCount_finiteBinaryPrefix_step

#print axioms DaisyRips.scaleTwoPrefixIntegralH3_finrank_step

#print axioms DaisyRips.finiteBinaryPrefixIntegralH3_finrank_step

#print axioms DaisyRips.abstractComplexSubcomplex

#print axioms DaisyRips.mem_abstractComplexSubcomplex_iff

#print axioms DaisyRips.abstractComplexRealizationHomeomorph

#print axioms DaisyRips.abstractComplexRealizationHomeomorph_coordinates

#print axioms DaisyRips.abstractComplexSubcomplex_mono

#print axioms DaisyRips.abstractComplexRealizationInclusion

#print axioms DaisyRips.abstractComplexRealizationHomeomorph_naturality

#print axioms DaisyRips.abstractComplexSingularComparison

#print axioms DaisyRips.abstractComplexSingularComparison_quasiIso

#print axioms DaisyRips.abstractComplexSingularComparison_naturality

#print axioms DaisyRips.abstractComplexSingularHomologyIso

#print axioms DaisyRips.abstractComplexSingularHomologyIso_hom

#print axioms DaisyRips.abstractComplexVertexEmbedding

#print axioms DaisyRips.scaleTwoRipsSimplicialH3Iso

#print axioms DaisyRips.pairChainsComparison

#print axioms DaisyRips.pairChainComplexMap_quasiIso

#print axioms DaisyRips.pairChainComplexMap_π

#print axioms DaisyRips.abstractComplexSubcomplex_le_of_embedding

#print axioms DaisyRips.abstractComplexRealizedSubspace

#print axioms DaisyRips.abstractComplexRealizedSubspaceHomeomorph

#print axioms DaisyRips.abstractComplexSimplicialPair

#print axioms DaisyRips.abstractComplexRelativePairComparison

#print axioms DaisyRips.abstractComplexRelativeSingularComparison

#print axioms DaisyRips.abstractComplexRelativeSingularComparison_quasiIso

#print axioms DaisyRips.abstractComplexRelativeSingularComparison_π

#print axioms DaisyRips.abstractComplexRelativeSingularHomologyIso

#print axioms DaisyRips.abstractComplexRelativeSingularHomologyIso_hom

#print axioms DaisyRips.abstractComplexRelativeSingularHomologyIso_δ

#print axioms DaisyRips.standardMappingCone_old_hasRetraction

#print axioms DaisyRips.vertexDeletion_hasRetraction

#print axioms DaisyRips.scaleTwoRipsSubfamily_face_iff

#print axioms DaisyRips.colexPrefix

#print axioms DaisyRips.strictColexPrefix

#print axioms DaisyRips.colexPrefixVertexEmbedding

#print axioms DaisyRips.colexPrefixVertexEmbedding_faces

#print axioms DaisyRips.colexPrefix_downClosed

#print axioms DaisyRips.strictColexPrefix_downClosed

#print axioms DaisyRips.strictColexPrefix_nonempty

#print axioms DaisyRips.scaleTwoColexPrefix_hasRetraction

#print axioms DaisyRips.integralPairHomologySplitting

#print axioms DaisyRips.scaleTwoColexPrefixSingularPair

#print axioms DaisyRips.scaleTwoColexPrefixSingularPairSplitMono

#print axioms DaisyRips.scaleTwoColexPrefixIntegralHomologySplitting

#print axioms DaisyRips.scaleTwoColexPrefixRelativeIntegralH3Iso

#print axioms DaisyRips.scaleTwoColexPrefixRelativeSimplicialH3Iso

#print axioms DaisyRips.integralOpenCoverFirst_zero_mono

#print axioms DaisyRips.integralOpenCoverHomologyOneIso

#print axioms DaisyRips.pointedWedgeIntegralPositiveHomologyAdditivityIso

#print axioms DaisyRips.euclideanSphereIntegralPositiveHomology_isZero

#print axioms DaisyRips.sphereBouquetIntegralPositiveHomology_isZero

#print axioms DaisyRips.simplicialThreeBouquet_integralPositiveHomology_isZero

#print axioms DaisyRips.scaleTwoRips_positive_integralSingularHomology_isZero_off_three

#print axioms DaisyRips.scaleTwoRipsSimplicialH0Iso

#print axioms DaisyRips.scaleTwoRips_positive_integralSimplicialHomology_isZero_off_three

#print axioms DaisyRips.scaleTwoColexPrefixLink_positive_integralReducedHomology_isZero_off_two

#print axioms DaisyRips.integralRelativeSingularHomology_zero_isZero_of_augmentations

#print axioms DaisyRips.scaleTwoColexPrefixRelativeIntegralHomology_isZero_off_three

#print axioms DaisyRips.scaleTwoColexPrefixRelativeSimplicialHomology_isZero_off_three

#print axioms DaisyRips.binaryWordHypercube

#print axioms DaisyRips.binaryWordCubeGraph

#print axioms DaisyRips.hammingDist_eq_support_symmDiff_card

#print axioms DaisyRips.binaryWordCubeSupportIso

#print axioms DaisyRips.binaryWordCube_edist_eq_hamming

#print axioms DaisyRips.mem_binaryWordCube_rips_iff

#print axioms DaisyRips.binaryWordCube_graphMetricSphereModel

#print axioms DaisyRips.linearSpacingWordFamily

#print axioms DaisyRips.circularSpacingWordFamily

#print axioms DaisyRips.mem_linearSpacingWordFamily_iff

#print axioms DaisyRips.mem_circularSpacingWordFamily_iff

#print axioms DaisyRips.fibonacciPCubeGraph

#print axioms DaisyRips.lucasPCubeGraph

#print axioms DaisyRips.fibonacciPCube_graphMetricSphereModel

#print axioms DaisyRips.fibonacciPCube_graphMetricSphereModel_eq_sum

#print axioms DaisyRips.lucasPCube_graphMetricSphereModel

#print axioms DaisyRips.lucasPCube_graphMetricSphereModel_eq_sum

#print axioms DaisyRips.fibonacciCube_graphMetricSphereModel

#print axioms DaisyRips.lucasCube_graphMetricSphereModel

#print axioms DaisyRips.fibonacci_lucasSphereCount_ne_at_five

#print axioms DaisyRips.no111Cube_graphMetricSphereModel

#print axioms DaisyRips.ladderIndependenceCube_graphMetricSphereModel

#print axioms DaisyRips.matroidGroundRipsGraphIso

#print axioms DaisyRips.MatroidGroundIso.scaleTwoRipsGraphIso

#print axioms DaisyRips.MatroidGroundIso.scaleTwoRipsHomeomorph

#print axioms DaisyRips.finiteMatroidSphereCount

#print axioms DaisyRips.finiteMatroidScaleTwoRipsSphereModel

#print axioms DaisyRips.finiteMatroidSphereCount_eq_explicit

#print axioms DaisyRips.MatroidGroundIso.finiteMatroidSphereCount_eq

#print axioms DaisyRips.finiteMatroidScaleTwoRipsIntegralH3Iso

#print axioms DaisyRips.matroidGroundRestrictionIso

#print axioms DaisyRips.matroidGroundRestriction_eRank

#print axioms DaisyRips.matroidGroundRestriction_dual_eRank

#print axioms DaisyRips.finiteMatroidRank_add_dual_rank

#print axioms DaisyRips.finiteMatroidGirth

#print axioms DaisyRips.matroidGroundRestriction_isCircuit_iff

#print axioms DaisyRips.finiteMatroidGirth_eq_matroidGirth

#print axioms DaisyRips.finiteMatroidSphereCount_fixedGirth_minimum

#print axioms DaisyRips.finiteMatroidScaleTwoRipsIntegralH3_finrank

#print axioms DaisyRips.finiteMatroidScaleTwoRipsIntegralH3_finrank_fixedGirth_minimum

#print axioms DaisyRips.matroidGroundRestrictionDeleteIso

#print axioms DaisyRips.matroidGroundRestrictionContractIso

#print axioms DaisyRips.matroidGroundRestriction_nonloop_iff

#print axioms DaisyRips.matroidGroundRestriction_loop_iff

#print axioms DaisyRips.matroidGroundRestriction_coloop_iff

#print axioms DaisyRips.finiteMatroidDeletionContractionFaceIncrement

#print axioms DaisyRips.finiteMatroidDeletionContractionCircuitIncrement

#print axioms DaisyRips.finiteMatroidSphereCount_delete_contraction

#print axioms DaisyRips.finiteMatroidSphereCount_delete_loop

#print axioms DaisyRips.finiteMatroidSphereCount_delete_coloop

#print axioms DaisyRips.finiteMatroidSphereCount_delete_contraction_le

#print axioms DaisyRips.finiteMatroidSphereCount_delete_contraction_eq_iff

#print axioms DaisyRips.finiteMatroidSphereCount_delete_contraction_derivatives_tutte

#print axioms DaisyRips.finiteMatroidScaleTwoRipsIntegralH3_finrank_delete_contraction

#print axioms DaisyRips.MatroidGroundIso.secondChainWhitney_eq

#print axioms DaisyRips.MatroidGroundIso.eRank_eq

#print axioms DaisyRips.MatroidGroundIso.nullityOneProfile_eq

#print axioms DaisyRips.MatroidGroundIso.circuitPolynomial_eq

#print axioms DaisyRips.finiteMatroidSecondChainWhitney

#print axioms DaisyRips.finiteMatroidSecondChainTutte

#print axioms DaisyRips.finiteMatroidSecondChainWhitney_eq_ambient

#print axioms DaisyRips.finiteMatroidSecondChainTutte_eq_ambient

#print axioms DaisyRips.MatroidGroundIso.finiteMatroidSecondChainWhitney_eq

#print axioms DaisyRips.MatroidGroundIso.finiteMatroidSecondChainTutte_eq

#print axioms DaisyRips.finiteMatroidSphereCount_eq_of_secondChainTutte_eq

#print axioms DaisyRips.finiteMatroidScaleTwoRipsIntegralH3_finrank_eq_of_secondChainTutte_eq

#print axioms DaisyRips.finiteMatroidNullityOneProfile

#print axioms DaisyRips.finiteMatroidNullityOneOverlap

#print axioms DaisyRips.finiteMatroidCircuitPolynomial

#print axioms DaisyRips.finiteMatroidPointedOverlapPolynomial

#print axioms DaisyRips.finiteMatroidPointedCircuitPolynomial

#print axioms DaisyRips.finiteMatroidNullityOneProfile_eq_chainSpecialization

#print axioms DaisyRips.finiteMatroidNullityOneProfile_eq_ambient

#print axioms DaisyRips.finiteMatroidCircuitPolynomial_eq_ambient

#print axioms DaisyRips.MatroidGroundIso.finiteMatroidNullityOneProfile_eq

#print axioms DaisyRips.MatroidGroundIso.finiteMatroidCircuitPolynomial_eq

#print axioms DaisyRips.matroidNullityOneOverlap_restrict_eq

#print axioms DaisyRips.finiteMatroidNullityOneProfile_delete_contraction

#print axioms DaisyRips.finiteMatroidNullityOneProfile_loop

#print axioms DaisyRips.finiteMatroidNullityOneProfile_coloop

#print axioms DaisyRips.finiteMatroidCircuitPolynomial_delete_contraction

#print axioms DaisyRips.finiteMatroidCircuitPolynomial_contractElem_eq_overlap_add_pointed

#print axioms DaisyRips.finiteMatroidCircuitPolynomial_delete_coloop

#print axioms DaisyRips.finiteMatroidCircuitPolynomial_delete_loop

#print axioms DaisyRips.finiteMatroidPointedOverlapPolynomial_eq_sum_circuits

#print axioms DaisyRips.finiteMatroidNullityOneProfile_specialization

#print axioms DaisyRips.finiteMatroidNullityOneOverlap_specialization

#print axioms DaisyRips.MatroidBasePolytopeRelation.restrictSubtype

#print axioms DaisyRips.finiteMatroidChainTutte_valuative

#print axioms DaisyRips.finiteMatroidGInvariant_valuative

#print axioms DaisyRips.finiteMatroidSecondChainWhitney_valuative

#print axioms DaisyRips.finiteMatroidNullityOneProfile_valuative

#print axioms DaisyRips.finiteMatroidCircuitPolynomial_valuative

#print axioms DaisyRips.finiteMatroidSphereCount_valuative

#print axioms DaisyRips.finiteMatroidScaleTwoRipsIntegralH3_finrank_valuative

#print axioms DaisyRips.MatroidGroundIso.GInvariant_eq

#print axioms DaisyRips.groundOrderings

#print axioms DaisyRips.mem_groundOrderings

#print axioms DaisyRips.matroidOrderingPrefix_subset

#print axioms DaisyRips.finiteMatroidGInvariant

#print axioms DaisyRips.finiteMatroidGInvariant_eq_ambient

#print axioms DaisyRips.MatroidGroundIso.finiteMatroidGInvariant_eq

#print axioms DaisyRips.finiteMatroidSecondChainWhitney_eq_of_GInvariant_eq

#print axioms DaisyRips.finiteMatroidCircuitPolynomial_eq_of_GInvariant_eq

#print axioms DaisyRips.finiteMatroidNullityOneProfile_eq_of_GInvariant_eq

#print axioms DaisyRips.finiteMatroidSphereCount_eq_of_GInvariant_eq

#print axioms DaisyRips.finiteMatroidScaleTwoRipsIntegralH3_finrank_eq_of_GInvariant_eq

#print axioms DaisyRips.matroidSimple

#print axioms DaisyRips.matroidSimple_iff_loopless_and_indep_pairs

#print axioms DaisyRips.matroidSimple_iff_smallSetsIndependent

#print axioms DaisyRips.matroidFixedGirthCandidate_simple

#print axioms DaisyRips.finiteMatroidSphereCount_fixedRank_minimum

#print axioms DaisyRips.finiteMatroidSphereCount_eq_zero_of_rank_lt_three

#print axioms DaisyRips.finiteMatroidLoopless_ground_eq_empty_of_rank_zero

#print axioms DaisyRips.finiteMatroidSphereCount_loopless_minimum

#print axioms DaisyRips.finiteMatroidSphereCount_simple_minimum

#print axioms DaisyRips.matroidGroundIso_mapEquiv

#print axioms DaisyRips.matroidFixedRankSphereValues

#print axioms DaisyRips.matroidFixedRank_unrestricted_isLeast

#print axioms DaisyRips.matroidFixedRank_loopless_isLeast

#print axioms DaisyRips.matroidFixedRank_simple_isLeast

#print axioms DaisyRips.matroidSimpleMinimum_eq_rank_sum

#print axioms DaisyRips.matroidFixedRank_extremalHierarchy

#print axioms DaisyRips.finiteMatroidScaleTwoRipsIntegralH3_finrank_fixedRank_bounds

#print axioms DaisyRips.matroidExists_circuit_card_of_girth

#print axioms DaisyRips.MatroidGroundIso.girth_eq

#print axioms DaisyRips.finiteMatroidIndependentLayerCount

#print axioms DaisyRips.finiteMatroidIndependentLayerCount_eq_ambient

#print axioms DaisyRips.MatroidGroundIso.finiteMatroidIndependentLayerCount_eq

#print axioms DaisyRips.finiteMatroidGirthBinomialLayer_le

#print axioms DaisyRips.finiteMatroidGirthBinomialLayer_forall_eq_iff

#print axioms DaisyRips.finiteMatroidSphereCount_ge_girthBinomialLayerSum

#print axioms DaisyRips.matroidFixedGirthMinimumCount

#print axioms DaisyRips.finiteMatroidSphereCount_fixedGirthCandidate_eq_binomial

#print axioms DaisyRips.finiteMatroidSphereCount_fixedGirth_minimum_binomial

#print axioms DaisyRips.finiteMatroidScaleTwoRipsIntegralH3_finrank_fixedGirth_minimum_binomial

#print axioms DaisyRips.matroidFixedGirthCandidateOnFin_girth

#print axioms DaisyRips.matroidFixedGirthMinimumCount_isLeast

#print axioms DaisyRips.matroidFixedGirthMinimumCount_isLeast_of_parameters

#print axioms DaisyRips.finiteMatroidExists_isCircuit_ncard_eq_girth

#print axioms DaisyRips.finiteMatroidFiniteGirth_parameters

#print axioms DaisyRips.matroidFixedGirth_parameters_iff

#print axioms DaisyRips.finiteMatroid_unique_circuit_of_ground_card_eq_rank_succ

#print axioms DaisyRips.finiteMatroidFixedGirthCandidate_groundIso_of_ground_card_eq_rank_succ

#print axioms DaisyRips.finiteMatroid_indep_iff_of_girth_eq_rank_succ

#print axioms DaisyRips.matroidFixedGirthCandidateOnFin

#print axioms DaisyRips.matroidFixedGirthCandidateOnFin_ground

#print axioms DaisyRips.matroidFixedGirthCandidateOnFin_rank

#print axioms DaisyRips.matroidFixedGirthCandidateOnFin_sphereCount

#print axioms DaisyRips.MatroidGroundIso.finiteMatroidGirth_eq

#print axioms DaisyRips.chainOrderingMultiplicity

#print axioms DaisyRips.matroidWeakChains

#print axioms DaisyRips.matroidChainRankProfile

#print axioms DaisyRips.matroidChainRankFinsets

#print axioms DaisyRips.matroidGInvariant_rankChain_card

#print axioms DaisyRips.matroidChainRankFinsets_card_eq_of_GInvariant_eq

#print axioms DaisyRips.matroidChainWeightedSum_eq_of_GInvariant_eq

#print axioms DaisyRips.matroidChainWhitney

#print axioms DaisyRips.matroidChainTutte

#print axioms DaisyRips.matroidChainWhitney_eq_of_GInvariant_eq

#print axioms DaisyRips.matroidChainTutte_eq_of_GInvariant_eq

#print axioms DaisyRips.matroidChainTutte_eq_weakChain_sum

#print axioms DaisyRips.sum_matroidWeakChains_delete_insert

#print axioms DaisyRips.matroidChainTutteSubsetTerm

#print axioms DaisyRips.matroidSplitChainTutte

#print axioms DaisyRips.matroidChainTutte_delete_contraction

#print axioms DaisyRips.matroidSplitChainTutte_zero

#print axioms DaisyRips.matroidSplitChainTutte_last

#print axioms DaisyRips.matroidChainTutte_delete_add_contract_add_split

#print axioms DaisyRips.matroidChainTutte_delete_loop

#print axioms DaisyRips.matroidChainTutte_contract_coloop

#print axioms DaisyRips.matroidChainTutte_empty_ground

#print axioms DaisyRips.matroidChainTutte_delete_loop_mul_singleton

#print axioms DaisyRips.matroidChainTutte_contract_coloop_mul_singleton

#print axioms DaisyRips.matroidSplitChainTutte_eq_minor_polynomials

#print axioms DaisyRips.finiteMatroidSplitChainTutte

#print axioms DaisyRips.finiteMatroidChainTutte_delete_contraction

#print axioms DaisyRips.finiteMatroidChainTutte_delete_add_contract_add_split

#print axioms DaisyRips.finiteMatroidChainTutte_delete_loop

#print axioms DaisyRips.finiteMatroidChainTutte_contract_coloop

#print axioms DaisyRips.matroidChainTutte_one_rename

#print axioms DaisyRips.matroidSecondChainVariable

#print axioms DaisyRips.matroidChainWhitney_two_rename

#print axioms DaisyRips.matroidChainTutte_two_rename

#print axioms DaisyRips.finiteMatroidChainTutte

#print axioms DaisyRips.finiteMatroidChainTutte_eq_of_GInvariant_eq

#print axioms DaisyRips.finiteMatroidChainTutte_eq_ambient

#print axioms DaisyRips.MatroidGroundIso.finiteMatroidChainTutte_eq

#print axioms DaisyRips.matroidTutteCounterexample_indep_iff_linearIndepOn

#print axioms DaisyRips.matroidTutteCounterexample_tutte_value

#print axioms DaisyRips.matroidTutteCounterexample_simple

#print axioms DaisyRips.matroidTutteCounterexample_circuitProfile

#print axioms DaisyRips.matroidTutteCounterexample_circuitPolynomial

#print axioms DaisyRips.matroidTutteCounterexample_independencePolynomial

#print axioms DaisyRips.matroidTutteCounterexample_faceContribution

#print axioms DaisyRips.matroidTutteCounterexample_circuitContribution

#print axioms DaisyRips.matroidTutteCounterexample_no_rips_homotopy_equiv

#print axioms DaisyRips.matroidRipsHomotopyType_not_determined_by_tutte

#print axioms DaisyRips.matroidIsCyclic

#print axioms DaisyRips.matroidIsCyclicFlat

#print axioms DaisyRips.matroidCyclicCore

#print axioms DaisyRips.matroidIsCyclic_subset_ground

#print axioms DaisyRips.mem_matroidCyclicCore_iff

#print axioms DaisyRips.matroidIsCyclic_matroidCyclicCore

#print axioms DaisyRips.matroidIsCyclic_subset_cyclicCore

#print axioms DaisyRips.matroidCyclicCore_mono

#print axioms DaisyRips.matroidIsCyclic_iff_cyclicCore_eq

#print axioms DaisyRips.matroidIsCyclic_union

#print axioms DaisyRips.matroidIsCyclic_closure

#print axioms DaisyRips.inter_closure_matroidCyclicCore

#print axioms DaisyRips.matroidIsCyclicFlat_cyclicCore_of_flat

#print axioms DaisyRips.matroidIsCyclicFlat_closure_union

#print axioms DaisyRips.matroidCyclicCore_rank_add_coloops

#print axioms DaisyRips.matroid_eRk_le_cyclicFlat_expression

#print axioms DaisyRips.matroidCyclicFlatOfSubset

#print axioms DaisyRips.matroidIsCyclicFlat_cyclicFlatOfSubset

#print axioms DaisyRips.matroidCyclicFlatOfSubset_encard_decomposition

#print axioms DaisyRips.matroid_eRk_eq_cyclicFlatOfSubset_expression

#print axioms DaisyRips.matroid_eRk_eq_iInf_cyclicFlats

#print axioms DaisyRips.matroid_eq_of_labeled_cyclicFlats

#print axioms DaisyRips.matroidIsCyclic_iff_forall_mem_closure_sdiff

#print axioms DaisyRips.matroidIsCyclicFlat_mono_top

#print axioms DaisyRips.matroidIsCyclicFlat_loops

#print axioms DaisyRips.matroidIsCyclicFlat_cyclicCore_ground

#print axioms DaisyRips.matroidIsCyclicFlat_cyclicCore_inter

#print axioms DaisyRips.matroidCyclicFlatOfSubset_sdiff_indep

#print axioms DaisyRips.matroidCyclicCore_union_of_contract_indep

#print axioms DaisyRips.matroidCyclicFlatFiberEquiv

#print axioms DaisyRips.matroidCyclicFlatFiber_card

#print axioms DaisyRips.matroidIsCyclic_restrict_iff

#print axioms DaisyRips.matroidIsCyclicFlat_restrict_iff

#print axioms DaisyRips.matroidIsCyclic_contract_iff

#print axioms DaisyRips.matroidIsCyclicFlat_contract_iff

#print axioms DaisyRips.matroidIsCyclicFlat_contract_sdiff_iff

#print axioms DaisyRips.matroid_eRk_contract_sdiff_add

#print axioms DaisyRips.matroidCyclicFlatRestrictOrderIso

#print axioms DaisyRips.matroidCyclicFlatContractOrderIso

#print axioms DaisyRips.MatroidCyclicFlatConfigIso

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.top_eq

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.coloops_encard_eq

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.eRank_eq

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.restrict

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.contract

#print axioms DaisyRips.matroidCyclicSpanningLayerCount

#print axioms DaisyRips.matroidCyclic_subsetLayers

#print axioms DaisyRips.matroidCyclicFlatLayerTerm

#print axioms DaisyRips.matroidProperCyclicFlats

#print axioms DaisyRips.matroidCyclicLayerRecurrence

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.loopless_layerCounts_eq

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.independentLayerCount_eq

#print axioms DaisyRips.matroidIndependentClosureFiberEquiv

#print axioms DaisyRips.matroidIndependentFlatLayerCount

#print axioms DaisyRips.matroidIndependentClosureLayerTerm

#print axioms DaisyRips.matroidIndependentLayer_eq_sum_independentFlatLayers

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.independentFlatLayerCount_eq

#print axioms DaisyRips.matroidFlatCoreFiberEquiv

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.symm

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.trans

#print axioms DaisyRips.matroidCyclicFlatConfigIso_mapEmbedding

#print axioms DaisyRips.matroidCyclicFlatConfigIso_restrictSubtype

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.restrictFlat

#print axioms DaisyRips.matroidGInvariant_apply_eq_card

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.exists_flatEquiv

#print axioms DaisyRips.matroidSpanningSequenceCount

#print axioms DaisyRips.matroidSpanningExtensionWeight

#print axioms DaisyRips.matroidSpanningSequenceCount_append

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.spanningSequenceCount_eq

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.GInvariant_eq

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.finiteMatroidGInvariant_eq

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.finiteMatroidChainTutte_eq

#print axioms DaisyRips.MatroidCyclicFlatConfigIso.finiteMatroidSphereCount_eq

#print axioms DaisyRips.matroidMapEmbedding_closure_image

#print axioms DaisyRips.matroidFinsetRank_eq_add_sdiff_card_iff

#print axioms DaisyRips.matroidFlatColoopCount

#print axioms DaisyRips.matroidFlatColoopCount_eq_of_GInvariant_eq

#print axioms DaisyRips.finiteMatroidFlatColoopCount

#print axioms DaisyRips.finiteMatroidFlatColoopCount_eq_of_GInvariant_eq

#print axioms DaisyRips.finiteMatroidFlatColoopCount_zero_eq_cyclicFlatCard

#print axioms DaisyRips.matroidFanoLines

#print axioms DaisyRips.matroidFano

#print axioms DaisyRips.matroidCapTwentyFourLongLine

#print axioms DaisyRips.matroidCapTwentyFourSimpleLines

#print axioms DaisyRips.matroidCapTwentyFourSimpleDual

#print axioms DaisyRips.matroidFano_ground

#print axioms DaisyRips.matroidCapTwentyFourSimpleDual_ground

#print axioms DaisyRips.matroidFano_rank

#print axioms DaisyRips.matroidCapTwentyFourSimpleDual_rank

#print axioms DaisyRips.matroidFano_loopless

#print axioms DaisyRips.matroidCapTwentyFourSimpleDual_loopless

#print axioms DaisyRips.matroidFano_rankOneFlats

#print axioms DaisyRips.matroidFano_rankTwoFlats

#print axioms DaisyRips.matroidCapTwentyFourSimpleDual_rankOneFlats

#print axioms DaisyRips.matroidCapTwentyFourSimpleDual_rankTwoFlats

#print axioms DaisyRips.matroidCapTwentyFourDual

#print axioms DaisyRips.matroidFano_dual_girth

#print axioms DaisyRips.matroidFano_dual_sphereCount

#print axioms DaisyRips.matroidFano_dual_candidateGap

#print axioms DaisyRips.matroidCapTwentyFourDual_ground

#print axioms DaisyRips.matroidCapTwentyFourDual_rank

#print axioms DaisyRips.matroidCapTwentyFourDual_loopless

#print axioms DaisyRips.matroidCapTwentyFourDual_points

#print axioms DaisyRips.matroidCapTwentyFourDual_lines

#print axioms DaisyRips.matroidCapTwentyFourDual_max_line_mass

#print axioms DaisyRips.matroidCapTwentyFour_primal_parameters

#print axioms DaisyRips.matroidCapTwentyFour_primal_candidateGap

#print axioms DaisyRips.corankThreeCapTwentyFourTriangularGap

#print axioms DaisyRips.corankThreeCapTwentyFourTriangularGap_value

#print axioms DaisyRips.matroidCapTwentyFour_primal_triangularGap

#print axioms DaisyRips.matroidFixedLoopCanonicalValue_adjacent_strict

#print axioms DaisyRips.matroidFixedLoopCanonicalValue_strictMonoOn_twoHundred

#print axioms DaisyRips.CorankTwoProfileGround

#print axioms DaisyRips.matroidRankTwoProfileDual

#print axioms DaisyRips.matroidRankTwoProfileDual_ground

#print axioms DaisyRips.matroidRankTwoProfileDual_eRank

#print axioms DaisyRips.matroidRankTwoProfileDual_loop_card

#print axioms DaisyRips.matroidRankTwoProfileDual_classSizes

#print axioms DaisyRips.CorankTwoPartitionGround

#print axioms DaisyRips.matroidCorankTwoPartitionPrimal

#print axioms DaisyRips.matroidCorankTwoPartitionPrimal_classSizes

#print axioms DaisyRips.matroidCorankTwoPartitionPrimal_ground_card

#print axioms DaisyRips.matroidCorankTwoPartitionPrimal_dualRank

#print axioms DaisyRips.matroidCorankTwoPartitionPrimal_loop_card

#print axioms DaisyRips.matroidCorankTwoPartitionPrimal_cap_girth

#print axioms DaisyRips.matroidCorankTwoPartitionPrimal_sphereCount

#print axioms DaisyRips.matroidCorankTwoCanonicalPrimal_attains

#print axioms DaisyRips.matroidFixedLoopCanonicalValue_adjacent_strict_all

#print axioms DaisyRips.matroidFixedLoopCanonicalValue_strictMonoOn

#print axioms DaisyRips.CappedNatPartition

#print axioms DaisyRips.corankTwoProfiles_card

#print axioms DaisyRips.corankTwoPartitionProfile_value_ge_reference

#print axioms DaisyRips.corankTwoPartitionProfileCount

#print axioms DaisyRips.corankTwoPartitionProfileCount_twentyEight

#print axioms DaisyRips.corankTwoCanonicalParameterCount

#print axioms DaisyRips.corankTwoCanonicalParameterCount_eq_choose

#print axioms DaisyRips.corankTwoCanonicalParameterCount_twoHundred

#print axioms DaisyRips.corankThreePairSum

#print axioms DaisyRips.corankThreePairSum_eq_sum_powersetCard

#print axioms DaisyRips.corankThreePairSum_add

#print axioms DaisyRips.corankThreePairSum_mul_left

#print axioms DaisyRips.corankThreePairSum_add_flip

#print axioms DaisyRips.corankThreePairSum_prod

#print axioms DaisyRips.corankThreePairSum_average_flip

#print axioms DaisyRips.corankThreePriceScale

#print axioms DaisyRips.corankThreeUniformFlatKernel

#print axioms DaisyRips.corankThreeUniformFlatKernel_eq_cubic

#print axioms DaisyRips.corankThreeUniform_scaledV_eq_flatKernel

#print axioms DaisyRips.corankThreeUniformPairTerm

#print axioms DaisyRips.corankThreeUniformPairTerm_eq_flatKernel

#print axioms DaisyRips.corankThreeUniformPairTerm_eq_lineValue

#print axioms DaisyRips.corankThreeUniform_normalizedCost_eq_decomposition

#print axioms DaisyRips.corankThreeUniformFullMassPair

#print axioms DaisyRips.corankThreeUniformFullMassPair_comm

#print axioms DaisyRips.corankThreeUniform_normalizedCost_eq_fullMassPairs

#print axioms DaisyRips.corankThreeUniformSingletonCost

#print axioms DaisyRips.corankThreeUniformSingletonCost_eq_normalizedDelta

#print axioms DaisyRips.corankThreeUniformReferencePrice

#print axioms DaisyRips.corankThreeUniformReferencePrice_one_one

#print axioms DaisyRips.corankThreeUniform_referencePrice_sum

#print axioms DaisyRips.corankThreeUniformOneTwoRatio

#print axioms DaisyRips.corankThreeUniformMixedMultiplier

#print axioms DaisyRips.corankThreeUniformOneTwoRatio_lt_half

#print axioms DaisyRips.corankThreeUniform_ratio_le_mixedMultiplier

#print axioms DaisyRips.corankThreeUniform_mixedMultiplier_le_iff

#print axioms DaisyRips.corankThreeUniform_mixedMultiplier_bounds

#print axioms DaisyRips.corankThreeUniform_mixedMultiplier_even

#print axioms DaisyRips.corankThreeUniformFullMassSlack

#print axioms DaisyRips.corankThreeUniform_fullMassSlack_nonneg

#print axioms DaisyRips.corankThreeUniformPriceAdjustment

#print axioms DaisyRips.corankThreeUniformFullMassPrice

#print axioms DaisyRips.corankThreeUniformSingletonAnchor

#print axioms DaisyRips.corankThreeUniformDoubleAnchor

#print axioms DaisyRips.corankThreeUniformFullMassPrice_comm

#print axioms DaisyRips.corankThreeUniformFullMassPrice_one_one

#print axioms DaisyRips.corankThreeUniformSingletonAnchor_mul_choose

#print axioms DaisyRips.corankThreeUniformDoubleAnchor_mul_choose

#print axioms DaisyRips.corankThreeUniformFullMassPrice_one_two

#print axioms DaisyRips.corankThreeUniformFullMassPrice_two_two

#print axioms DaisyRips.corankThreeUniformFullMassPrice_one_weight

#print axioms DaisyRips.corankThreeUniformFullMassPrice_weight_weight

#print axioms DaisyRips.corankThreeUniform_priceAdjustment_sum

#print axioms DaisyRips.corankThreeUniform_fullMassPrice_sum

#print axioms DaisyRips.corankThreeUniform_fullMassPrice_feasible

#print axioms DaisyRips.corankThreeUniformSingletonAnchor_pos

#print axioms DaisyRips.corankThreeUniformDoubleAnchor_pos

#print axioms DaisyRips.corankThreeUniform_fullMassPrice_feasible_of_cap

#print axioms DaisyRips.corankThreeUniformOddPivot

#print axioms DaisyRips.corankThreeUniform_mixedMultiplier_odd

#print axioms DaisyRips.corankThreeUniform_oneTwo_residual

#print axioms DaisyRips.corankThreeUniform_mixedMultiplier_attained

#print axioms DaisyRips.corankThreeUniform_mixedMultiplier_le_iff_oneTwo

#print axioms DaisyRips.corankThreeUniformDensePrice

#print axioms DaisyRips.corankThreeUniformDensePrice_comm

#print axioms DaisyRips.corankThreeUniformDensePrice_eq_fullMassPrice

#print axioms DaisyRips.corankThreeUniform_densePrice_sum

#print axioms DaisyRips.corankThreeUniform_densePrice_feasible

#print axioms DaisyRips.corankThreeUniformDensePrice_one_weight

#print axioms DaisyRips.corankThreeUniformDensePrice_diagonal

#print axioms DaisyRips.corankThreeUniformDensePrice_diagonal_anchor

#print axioms DaisyRips.corankThreeUniformDenseGamma

#print axioms DaisyRips.corankThreeUniformDenseDelta

#print axioms DaisyRips.corankThreeUniform_denseGamma_bounds

#print axioms DaisyRips.corankThreeUniform_denseDelta_bounds

#print axioms DaisyRips.corankThreeUniform_denseMixedCoefficient_bound

#print axioms DaisyRips.corankThreeUniform_fullMassSlack_factor

#print axioms DaisyRips.corankThreeUniform_densePureSlack_eq

#print axioms DaisyRips.corankThreeUniform_densePureSlack_nonneg

#print axioms DaisyRips.corankThreeUniformDenseSlack

#print axioms DaisyRips.corankThreeUniform_denseSlack_nonneg

#print axioms DaisyRips.corankThreeUniform_densePrice_eq_at_denseLine

#print axioms DaisyRips.corankThreeUniform_scaledV_eq_Vnorm

#print axioms DaisyRips.corankThreeUniform_pairTerm_one_two_pos

#print axioms DaisyRips.corankThreeUniform_singletonAnchor_upper

#print axioms DaisyRips.corankThreeUniformDiscountedPrice

#print axioms DaisyRips.corankThreeUniformDiscountedPrice_eq

#print axioms DaisyRips.corankThreeUniformDiscountedPrice_comm

#print axioms DaisyRips.corankThreeUniform_discountedPrice_sum

#print axioms DaisyRips.corankThreeUniformDiscountDeviation

#print axioms DaisyRips.corankThreeUniform_discountedPrice_slack_eq

#print axioms DaisyRips.corankThreeUniform_discountedPrice_feasible

#print axioms DaisyRips.corankThreeUniform_denseGamma_ge_quarter

#print axioms DaisyRips.corankThreeUniform_denseDiagonalReserve

#print axioms DaisyRips.corankThreeUniformDiscountWeights

#print axioms DaisyRips.corankThreeUniform_discountWeights_bounds

#print axioms DaisyRips.corankThreeUniform_mixedWeightReserve

#print axioms DaisyRips.corankThreeUniform_denseSlack_covers_discount

#print axioms DaisyRips.corankThreeUniformPriceDefect

#print axioms DaisyRips.corankThreeUniform_priceDefect_eq

#print axioms DaisyRips.corankThreeUniform_normalizedCost_eq_pairs_add_defect

#print axioms DaisyRips.corankThreeUniform_referencePrice_sum_eq_requirement_add_defect

#print axioms DaisyRips.corankThreeUniformVnorm_mass_deficit_upper

#print axioms DaisyRips.corankThreeUniformMassProduct

#print axioms DaisyRips.corankThreeUniformPointCharge

#print axioms DaisyRips.corankThreeUniform_massProduct_eq_pairSum

#print axioms DaisyRips.corankThreeUniform_massProduct_nonneg

#print axioms DaisyRips.corankThreeUniform_near_priceDefect_strict

#print axioms DaisyRips.corankThreeUniform_far_priceDefect_strict

#print axioms DaisyRips.corankThreeUniform_priceDefect_pos

#print axioms DaisyRips.corankThreeUniform_properSingleton_density

#print axioms DaisyRips.corankThreeUniform_massProduct_ge_five_mixed

#print axioms DaisyRips.corankThreeUniform_far_discountedPrice_strict

#print axioms DaisyRips.corankThreeUniform_near_discountedPrice_strict

#print axioms DaisyRips.corankThreeUniform_proper_discountedPrice_strict

#print axioms DaisyRips.corankThreeUniformDiscountDeviation_comm

#print axioms DaisyRips.corankThreeUniformDiscountDeviation_one_one

#print axioms DaisyRips.corankThreeUniformDiscountDeviation_one_weight

#print axioms DaisyRips.corankThreeUniform_discountDeviation_one_weight_bounds

#print axioms DaisyRips.corankThreeUniform_discountDeviation_nonSingleton_nonneg

#print axioms DaisyRips.corankThreeUniform_pointCharge_lower

#print axioms DaisyRips.corankThreeUniform_sigma_nonneg

#print axioms DaisyRips.corankThreeUniform_fullMassPair_neg_of_proper

#print axioms DaisyRips.corankThreeUniform_discountedPrice_pos

#print axioms DaisyRips.corankThreeUniform_priceDefect_pos_of_otherMass

#print axioms DaisyRips.corankThreeUniform_singletonPair_priceDefect_strict

#print axioms DaisyRips.corankThreeUniform_smallPair_priceDefect_pos

#print axioms DaisyRips.corankThreeUniform_normalizedCost_ge_fullMassPairs

#print axioms DaisyRips.corankThreeUniformVnorm_near_lower

#print axioms DaisyRips.matroidPairSum_eq_sum_lines

#print axioms DaisyRips.matroidSphereCount_corankThree_normalized_lineReplacement

#print axioms DaisyRips.matroidSphereCount_corankThree_uniform_loss_add_defects

#print axioms DaisyRips.matroidCorankThree_uniform_line_defect_nonneg

#print axioms DaisyRips.matroidCorankThree_uniform_sum_defect_eq_zero_iff

#print axioms DaisyRips.matroidSphereCount_corankThree_uniform_loss_add_defects_eq_classLoss

#print axioms DaisyRips.corankThreePairSum_eq_pair

#print axioms DaisyRips.corankThreeUniformPairTerm_comm

#print axioms DaisyRips.corankThreeUniformFullMassPair_sum

#print axioms DaisyRips.corankThreeUniform_priceDefect_pos_of_proper

#print axioms DaisyRips.corankThreeUniform_priceScale_mul_scale

#print axioms DaisyRips.singularSigmaCofanIsColimit

#print axioms DaisyRips.realizationCoproductComparison_quasiIso

#print axioms DaisyRips.realizationSimplexCoproductComparison_quasiIso

#print axioms DaisyRips.realizationBoundaryCoproductComparison_quasiIso

#print axioms DaisyRips.simplexCoordinateBoundaryCollar

#print axioms DaisyRips.simplexCoordinateBoundaryCollar_isOpen

#print axioms DaisyRips.simplexCoordinateBoundary_subset_collar

#print axioms DaisyRips.simplexCoordinateBoundary_isClosed

#print axioms DaisyRips.simplexCoordinateBoundaryDeformation

#print axioms DaisyRips.simplexCoordinateBoundaryDeformation_zero

#print axioms DaisyRips.simplexCoordinateBoundaryDeformation_fixed

#print axioms DaisyRips.simplexCoordinateBoundaryDeformation_mem_collar

#print axioms DaisyRips.simplexCoordinateBoundaryDeformation_one

#print axioms DaisyRips.simplicialPair_hom_ext_right

#print axioms DaisyRips.integralRelativePairMap_quasiIso_of_absolute

#print axioms DaisyRips.integralRelativePairMap_quasiIso_of_openCovers

#print axioms DaisyRips.chainShortExact_middle_quasiIso

#print axioms DaisyRips.attachmentPushout_isPushout

#print axioms DaisyRips.attachmentInterior_isOpenEmbedding

#print axioms DaisyRips.attachmentInteriorHomeomorph

#print axioms DaisyRips.attachmentOld_isClosedEmbedding

#print axioms DaisyRips.attachmentOpenNeighborhood

#print axioms DaisyRips.attachmentRight_mem_neighborhood

#print axioms DaisyRips.attachmentOpenNeighborhood_isOpen

#print axioms DaisyRips.attachmentParametrizedMap

#print axioms DaisyRips.attachmentParametrizedMap_left

#print axioms DaisyRips.attachmentParametrizedMap_right

#print axioms DaisyRips.subspaceDeformationHomotopyEquiv

#print axioms DaisyRips.subspaceDeformationHomotopyEquiv_apply_coe

#print axioms DaisyRips.attachmentNeighborhoodHomotopyEquiv

#print axioms DaisyRips.attachmentNeighborhoodHomotopyEquiv_apply_coe

#print axioms DaisyRips.simplicialSkeleton_eq_top_of_hasDimensionLT

#print axioms DaisyRips.finiteRelativeSimplicialCells

#print axioms DaisyRips.realizationFiniteComparison_quasiIso_of_cellAttachment

#print axioms DaisyRips.integralAttachmentRelativeMap_quasiIso

#print axioms DaisyRips.realizationComparison_quasiIso_of_cellAttachment

#print axioms DaisyRips.realizationFiniteComparison_quasiIso

#print axioms DaisyRips.realizationFiniteComparisonHomologyIso

#print axioms DaisyRips.finiteSimplicialRealization_isClosedEmbedding

#print axioms DaisyRips.finiteSimplicialRealizedSubspace

#print axioms DaisyRips.finiteSimplicialRealizationRelativeComparison

#print axioms DaisyRips.finiteSimplicialRealizationRelativeComparison_quasiIso

#print axioms DaisyRips.finiteSimplicialRealizationRelativeHomologyIso

#print axioms DaisyRips.pairChainComplexMap_isIso_of_isPushout

#print axioms DaisyRips.matroidIndependenceEnumerator_eq_tutte_reciprocal

#print axioms DaisyRips.matroidCircuitClosureFlats

#print axioms DaisyRips.matroidCircuitClosureCount

#print axioms DaisyRips.matroidCircuitClosureFlats_isFlat

#print axioms DaisyRips.matroidCircuitPolynomial_eq_sum_closureFlats

#print axioms DaisyRips.matroidCircuitPolynomial_eq_sum_closureFlats_tutte

#print axioms DaisyRips.matroidCircuitPolynomial_eq_sum_circuits_tutte

#print axioms DaisyRips.matroidPointedOverlapPolynomial_eq_sum_circuits_tutte

#print axioms DaisyRips.matroidCircuitPolynomial_contractElem_sub_overlap_eq_sum_circuits_tutte

#print axioms DaisyRips.matroidSphereCount_eq_faces_add_circuitDerivative

#print axioms DaisyRips.finiteSimplicialRealizationComparisonPairMap

#print axioms DaisyRips.finiteSimplicialRealizedSubspace_mapsTo

#print axioms DaisyRips.finiteSimplicialRealizationRelativeComparison_naturality

#print axioms DaisyRips.finiteSimplicialRealizationRelativeComparison_π

#print axioms DaisyRips.finiteSimplicialRealizationRelativeHomologyIso_hom

#print axioms DaisyRips.finiteSimplicialRealizationRelativeHomologyIso_naturality

#print axioms DaisyRips.finiteSimplicialRealizationRelativeHomologyIso_δ

#print axioms DaisyRips.matroidFixedRank_extremalHierarchy_polynomial

#print axioms DaisyRips.matroidCorankTwoSphereValues

#print axioms DaisyRips.matroidCorankTwo_fixedCap_isLeast

#print axioms DaisyRips.matroidCorankTwo_oneParameterReduction

#print axioms DaisyRips.matroidCorankTwo_canonical_isLeast_iff

#print axioms DaisyRips.matroidWeightedLineDelta_eq_expanded

#print axioms DaisyRips.spacingSphereDenominator_one_recurrence

#print axioms DaisyRips.lucasSphereCount_recurrence

#print axioms DaisyRips.sphereThree_exists_avoided_tail

#print axioms DaisyRips.pointedWedge_fixedNullhomotopy_at

#print axioms DaisyRips.cube_threeSphere_fixedNullhomotopy

#print axioms DaisyRips.cube_threeBouquet_fixedNullhomotopy

#print axioms DaisyRips.sphereBouquetThree_subsingleton_homotopyGroup

#print axioms DaisyRips.sphereBouquetThree_simplyConnected

#print axioms DaisyRips.sphereBouquetThree_twoConnected

#print axioms DaisyRips.scaleTwoRips_simplyConnected

#print axioms DaisyRips.MatroidGroundIso.loops_ncard_eq

#print axioms DaisyRips.matroidFixedGirthCandidate_coloop_count

#print axioms DaisyRips.matroidFixedGirth_basis_and_cap_eq_iff

#print axioms DaisyRips.matroidSphereCount_fixedGirth_strict_iff_cap

#print axioms DaisyRips.finiteMatroidHyperplaneCap

#print axioms DaisyRips.finiteMatroidFixedGirth_basis_and_cap_eq_iff

#print axioms DaisyRips.finiteMatroidSphereCount_fixedGirth_strict_iff_cap

#print axioms DaisyRips.finiteMatroidScaleTwoRipsIntegralH3_finrank_fixedGirth_strict_iff_cap

#print axioms DaisyRips.matroidCircuitInsertionCharge_eq_iff

#print axioms DaisyRips.matroidSphereCount_girthWeightedLayers_eq_iff

#print axioms DaisyRips.matroidSphereCount_girthWeightedLayers_eq_iff_allCircuits_eq

#print axioms DaisyRips.matroidNullityOneProfileCoeff_eq_zero_of_not_supported

#print axioms DaisyRips.matroidNullityOneProfileSlice

#print axioms DaisyRips.matroidNullityOneProfileSlice_coeff

#print axioms DaisyRips.nullityOneEulerShift

#print axioms DaisyRips.matroidCircuitThirdDerivative_eq_eulerSlices

#print axioms DaisyRips.matroidSecondChainWhitneyNullitySlice

#print axioms DaisyRips.matroidSecondChainWhitneyNullitySlice_eq_sum_pairs

#print axioms DaisyRips.matroidNullityOneProfile_eq_laurentSpecialization

#print axioms DaisyRips.chainWhitneyLowerLevel

#print axioms DaisyRips.chainWhitneyLowerLevel_apply

#print axioms DaisyRips.chainTutteLowerLevel

#print axioms DaisyRips.chainTutteLowerLevel_apply

#print axioms DaisyRips.matroidChainTutte_eq_of_higher_eq

#print axioms DaisyRips.matroidTuttePolynomial_eq_of_chainTutte_eq

#print axioms DaisyRips.finiteMatroidChainTutte_eq_of_higher_eq

#print axioms DaisyRips.finiteMatroidSphereCount_eq_of_chainTutte_eq

#print axioms DaisyRips.matroidSphereCount_not_determined_by_chainTutte_one

#print axioms DaisyRips.matroidSecondChainWhitney_diagonal_coeff_eq_independentLayerCount

#print axioms DaisyRips.CorankThreeCapTen.smallerMass

#print axioms DaisyRips.CorankThreeCapTen.Chamber.count

#print axioms DaisyRips.CorankThreeCapTen.Chamber.singletons

#print axioms DaisyRips.CorankThreeCapTen.Chamber.girthOffset

#print axioms DaisyRips.CorankThreeCapTen.chambers

#print axioms DaisyRips.CorankThreeCapTen.chambers_cover

#print axioms DaisyRips.CorankThreeCapTen.chambers_sound

#print axioms DaisyRips.CorankThreeCapTen.chambers_disjoint

#print axioms DaisyRips.CorankThreeCapTen.Chamber.hasNonSingleton

#print axioms DaisyRips.CorankThreeCapTen.classCounts

#print axioms DaisyRips.CorankThreeCapTen.point_mass_eq_count_mass

#print axioms DaisyRips.CorankThreeWeightedProfile.point_profile_in_family

#print axioms DaisyRips.CorankThreeWeightedProfile.gapChambers_sound

#print axioms DaisyRips.CorankThreeWeightedProfile.gapChambers_disjoint

#print axioms DaisyRips.CorankThreeWeightedProfile.gapChambers_cover

#print axioms DaisyRips.CorankThreeWeightedProfile.matroid_profile_in_gapChamber

#print axioms DaisyRips.CorankThreeWeightedProfile.capTenChamberCounts

#print axioms DaisyRips.CorankThreeWeightedProfile.capElevenChamberCounts

#print axioms DaisyRips.CorankThreeWeightedLine.mem_patterns_iff

#print axioms DaisyRips.CorankThreeWeightedLine.mem_mixedPatterns

#print axioms DaisyRips.CorankThreeWeightedLine.eval_slackP

#print axioms DaisyRips.CorankThreeWeightedLine.eval_pos_of_integerCubicRow

#print axioms DaisyRips.CorankThreeWeightedLine.singletonCost_neg_of_rows

#print axioms DaisyRips.CorankThreeWeightedLine.eval_price_pos_of_rows

#print axioms DaisyRips.CorankThreeWeightedLine.eval_slack_eq_zero_or_pos_of_rows

#print axioms DaisyRips.CorankThreeWeightedGap.cappedResourcePrice_comm

#print axioms DaisyRips.CorankThreeWeightedLine.baseResourcePrice_comm

#print axioms DaisyRips.CorankThreeWeightedLine.line_bound_of_weighted_slack

#print axioms DaisyRips.CorankThreeWeightedLine.incidencePrice_line_bound

#print axioms DaisyRips.CorankThreeWeightedGap.chamberVariables

#print axioms DaisyRips.CorankThreeWeightedGap.girthOffsetP

#print axioms DaisyRips.CorankThreeWeightedGap.eval_girthOffsetP

#print axioms DaisyRips.CorankThreeWeightedGap.familyCountsP

#print axioms DaisyRips.CorankThreeWeightedGap.eval_familyCountsP

#print axioms DaisyRips.CorankThreeWeightedGap.mem_familyWeights

#print axioms DaisyRips.CorankThreeWeightedGap.familyWeights_nodup

#print axioms DaisyRips.CorankThreeWeightedGap.boundedPairs

#print axioms DaisyRips.CorankThreeWeightedGap.mem_boundedPairs

#print axioms DaisyRips.CorankThreeWeightedGap.multiplicityP

#print axioms DaisyRips.CorankThreeWeightedGap.eval_multiplicityP

#print axioms DaisyRips.CorankThreeWeightedGap.familyPair_mass_le_cap

#print axioms DaisyRips.CorankThreeWeightedGap.pairSumP

#print axioms DaisyRips.CorankThreeWeightedGap.eval_pairSumP

#print axioms DaisyRips.CorankThreeWeightedGap.baselineLossP

#print axioms DaisyRips.CorankThreeWeightedGap.eval_baselineLossP

#print axioms DaisyRips.CorankThreeWeightedGap.eval_globalGapP

#print axioms DaisyRips.CorankThreeWeightedGap.globalGap_ge_minimum_of_mem

#print axioms DaisyRips.CorankThreeWeightedGap.globalGap_ge_minimum_of_certificate

#print axioms DaisyRips.CorankThreeWeightedGap.sphereGap_ge_of_normalizedPairBound

#print axioms DaisyRips.CorankThreeWeightedGap.sphereGap_ge_globalGap_of_pairBound

#print axioms DaisyRips.CorankThreeWeightedGap.sphereGap_ge_anchoredGap_of_pairBound

#print axioms DaisyRips.CorankThreeSparseGap.Exponents.value_powerAt

#print axioms DaisyRips.CorankThreeSparseGap.eval_mul

#print axioms DaisyRips.CorankThreeSparseGap.eval_substitute

#print axioms DaisyRips.CorankThreeSparseGap.eval_ge_constant

#print axioms DaisyRips.CorankThreeWeightedGap.profile_pair_sum

#print axioms DaisyRips.CorankThreeWeightedGap.incidencePairSum_eq_profile

#print axioms DaisyRips.CorankThreeWeightedGap.normalizedPairBound_of_matroid

#print axioms DaisyRips.CorankThreeWeightedGap.sphereCount_certificate_strict

#print axioms DaisyRips.CorankThreeWeightedGap.globalGap_congr_counts

#print axioms DaisyRips.CorankThreeWeightedGap.sum_pairCharges_congr_counts

#print axioms DaisyRips.CorankThreeWeightedGap.pairChargeSum_add

#print axioms DaisyRips.CorankThreeWeightedGap.gap_ge_minimum_of_checked_chambers

#print axioms DaisyRips.corankThreePublishedGapConstant_isLeast

#print axioms DaisyRips.corankThreePublishedGapConstant_pos

#print axioms DaisyRips.corankThreePublishedGap_le_scalarGap

#print axioms DaisyRips.corankThreeBridgeK_ratio_through_forty

#print axioms DaisyRips.matroidSphereCount_corank_three_ge_published_gap

#print axioms DaisyRips.matroidScaleTwoRipsIntegralH3_finrank_corank_three_ge_published_gap

#print axioms DaisyRips.CorankThreeWeightedGap.normalizedPairBound_of_matroid_using_price

#print axioms DaisyRips.CorankThreeWeightedLine.eval_anchoredSlackP

#print axioms DaisyRips.CorankThreeWeightedLine.anchoredPrice_line_bound

#print axioms DaisyRips.CorankThreeWeightedGap.eval_anchoredGapP

#print axioms DaisyRips.CorankThreeWeightedGap.anchoredGap_ge_minimum_of_certificate

#print axioms DaisyRips.CorankThreeWeightedGap.sphereCount_anchored_certificate_strict

#print axioms DaisyRips.CorankThreeSparseGap.eval_eq_sum

#print axioms DaisyRips.CorankThreeSparseGap.coefficients_nonnegative_of_truncatedHornerCheck

#print axioms DaisyRips.CorankThreeSparseGap.coefficients_integral_horner

#print axioms DaisyRips.CorankThreeWeightedGap.anchoredGapP_nonnegative_integral_coefficients

#print axioms DaisyRips.CorankThreeWeightedGap.anchoredGapBeforeGirth_eq_precomputed

#print axioms DaisyRips.CorankThreeWeightedProfile.gapChambers_nodup

#print axioms DaisyRips.CorankThreeWeightedLine.patterns_nodup

#print axioms DaisyRips.CorankThreeWeightedGap.eval_anchoredGapBeforeGirth_combined

#print axioms DaisyRips.CorankThreeWeightedGap.combined_substituteGirth_eq

#print axioms DaisyRips.CorankThreeWeightedGap.combinedRow_nonnegative_integral_coefficients

#print axioms DaisyRips.CorankThreeWeightedGap.combinedGap_ge_minimum_of_mem

#print axioms DaisyRips.CorankThreeWeightedGap.anchoredGap_ge_minimum_of_combined_certificate

#print axioms DaisyRips.CorankThreeWeightedGap.sphereCount_anchored_gap_strict

#print axioms DaisyRips.CorankThreeWeightedProfile.family_range_of_mem_gapChambers

#print axioms DaisyRips.CorankThreeWeightedGap.sphereCount_anchored_gap_bound

/- Further consequences of the literature study. -/
#print axioms DaisyRips.coordinateCubes_card_eq_faceEnumerator_comp_coeff
#print axioms DaisyRips.scaleTwoRipsIntegralH3_finrank_coordinateCubes
#print axioms DaisyRips.coordinateFourCubeMarker_maximal
#print axioms DaisyRips.fourCubeScaleThreeGraphIso
#print axioms DaisyRips.splitConstraintMultiplicities_eq_of_mixedCoefficients_eq
#print axioms DaisyRips.finiteMatroidInvariants_eq_of_GInvariant_eq
#print axioms DaisyRips.coordinateFourCubeMarker_separates_cubes
#print axioms DaisyRips.scaleThreeRips_integralH7_rank_pos_of_coordinateFourCube
#print axioms DaisyRips.matroid_loop_coloop_cards_eq_of_tutte_eq
#print axioms DaisyRips.matroidUniformCore_invariants_eq_of_tutte_eq
#print axioms DaisyRips.matroidUniformCore_groundIso_of_cards_eq
#print axioms DaisyRips.matroidUniformCore_tutte_universal
#print axioms DaisyRips.matroidGInvariant_sum_eq_zero_of_reducedCoreTutteKey
#print axioms DaisyRips.scaleThreeRips_integralH7_rank_ge_coordinateCubes
#print axioms DaisyRips.matroidCyclicFlatAntichain_invariants_eq_of_tutte_eq
#print axioms DaisyRips.matroidPaving_invariants_eq_of_tutte_eq
#print axioms DaisyRips.matroidReducedCoreAntichain_invariants_eq_of_tutte_eq
#print axioms DaisyRips.matroid_indep_iff_of_singleBaseConstraint
#print axioms DaisyRips.matroid_eRk_eq_of_singleIndependenceConstraint
#print axioms DaisyRips.hasAtMostOneProperCyclicFlat_reducedCore_of_graphic_schubert
#print axioms DaisyRips.graphicSchubert_reducedCore_singleBaseConstraint
#print axioms DaisyRips.graphicSchubert_reducedCore_minimal_bases
#print axioms DaisyRips.matroidTuttePolynomial_coeff_restrict_le_of_base
#print axioms DaisyRips.matroidGraphicSchubert_invariants_eq_of_tutte_eq
#print axioms DaisyRips.matroidGraphicSchubert_tutte_universal
#print axioms DaisyRips.hasLoopTriangleMinor_dual_iff
#print axioms DaisyRips.avoidsLoopTriangleAndDual_iff
#print axioms DaisyRips.hasPavingOrPairCore_of_avoidsLoopTriangleAndDual
#print axioms DaisyRips.matroidAvoidsLoopTriangleAndDual_invariants_eq_of_tutte_eq
#print axioms DaisyRips.avoidsLoopTriangleAndDual_profile_or_pairs
#print axioms DaisyRips.matroidTutteShiftedCoeff_eq_zero_of_properCyclicFlats_defects_one
#print axioms DaisyRips.ParallelPairPartition.tutte
#print axioms DaisyRips.ParallelPairPartition.dual
#print axioms DaisyRips.matroidAvoidsLoopTriangleAndDual_tutte_universal
#print axioms DaisyRips.matroidSingleBaseConstraintCore_invariants_eq_of_tutte_eq
#print axioms DaisyRips.matroidSingleConstraintCore_invariants_eq_of_tutte_eq
#print axioms DaisyRips.matroidPavingOrPairCore_invariants_eq_of_tutte_eq
#print axioms DaisyRips.inducedHypercubes_card_eq_faceEnumerator_comp_coeff
#print axioms DaisyRips.rootedDistanceCubePolynomial_empty
#print axioms DaisyRips.inducedHypercubes_card_eq_iterate_derivative
#print axioms DaisyRips.scaleTwoRipsIntegralH3_finrank_inducedHypercubes
#print axioms DaisyRips.scaleThreeRips_integralH7_rank_ge_chooseSum
#print axioms DaisyRips.properCyclicFlatsAntichain_of_dual_paving
#print axioms DaisyRips.matroidOneProperCyclicFlatCore_invariants_eq_of_tutte_eq

/- Deletion counts, direct-sum formulas, and scale-three cube splittings. -/
#print axioms DaisyRips.explicitGlobalSphereCount_eq_faceDeletion
#print axioms DaisyRips.illegalInsertionObstructionCount_eq_card_faceDeletion
#print axioms DaisyRips.faceDeletionIndices_card_gt_three_iff_unique_four
#print axioms DaisyRips.scaleTwoRipsIntegralH3_finrank_faceDeletion
#print axioms DaisyRips.matroidTuttePolynomial_sum
#print axioms DaisyRips.matroidFaceEnumerator_sum
#print axioms DaisyRips.matroidNullityOneProfile_sum
#print axioms DaisyRips.matroidCircuitPolynomial_sum
#print axioms DaisyRips.closeSkewPairs_ball_le_of_skew_bound
#print axioms DaisyRips.exists_coordinateFourCubeMarker_through
#print axioms DaisyRips.scaleThreeRips_flag_retract
#print axioms DaisyRips.scaleThreeRips_flag_integralHomology_split
#print axioms DaisyRips.scaleThreeRips_integralH7_coordinateCubes_split
#print axioms DaisyRips.scaleThreeRips_integralH7_rank_ge_coordinateCubes_of_subset

/- Connected Tutte factors and restriction of the scale-three cube basis. -/
#print axioms DaisyRips.MatroidRankConnected.delete_or_contract
#print axioms DaisyRips.MatroidRankConnected.exists_linearCoeff_ne_zero
#print axioms DaisyRips.matroidTutte_irreducible_of_linearCoeff_ne_zero
#print axioms DaisyRips.matroidIndependenceEnumerator_eq_of_tutte_eq
#print axioms DaisyRips.MatroidDirectSum.rel_components_of_tutte_eq
#print axioms DaisyRips.MatroidDirectSum.profile_circuit_sphereCount_eq_of_tutte_eq_of_connected
#print axioms DaisyRips.MatroidDirectSum.class_invariants_eq_of_connected_tutte_eq
#print axioms DaisyRips.matroid_invariants_eq_of_connected_component_tutte_eq
#print axioms DaisyRips.scaleThreeRips_flag_inclusion_retract
#print axioms DaisyRips.scaleThreeRips_flag_integralHomology_inclusion_split
#print axioms DaisyRips.scaleThreeRips_missingCube_detector
#print axioms DaisyRips.scaleThreeRipsCubeClass_linearIndependent
#print axioms DaisyRips.scaleThreeRipsCubeClass_map
#print axioms DaisyRips.scaleThreeRipsCubeBasis_of_ambient
#print axioms DaisyRips.scaleThreeRipsCubeBasis_of_ambient_apply
#print axioms DaisyRips.scaleThreeRipsCubeClass_span_eq_top_of_rank
#print axioms DaisyRips.scaleThreeRipsCubeBasis_of_ambient_rank
#print axioms DaisyRips.scaleThreeRipsCubeBasis_flag_of_ambient_rank
#print axioms DaisyRips.scaleThreeRips_smallDownset_sevenBouquet
#print axioms DaisyRips.scaleThreeRipsCubeBasis_smallDownset

/- The full-cube filtration and its first four-set stage. -/
#print axioms DaisyRips.coordinateCubes_card_univ
#print axioms DaisyRips.scaleThreePrefixLinkIso
#print axioms DaisyRips.mem_scaleThreeTranslatedLink_iff
#print axioms DaisyRips.realizationFaceRemovalEquiv
#print axioms DaisyRips.starClusterRealizationEquiv
#print axioms DaisyRips.scaleThreeLayerCommonNeighbors_exists_center
#print axioms DaisyRips.scaleThreeLinkLayer_starClusterEquiv
#print axioms DaisyRips.scaleThreeTriangleLayer_coreNeighbor_iff
#print axioms DaisyRips.scaleThreeLinkAfterMaxLayer_equiv
#print axioms DaisyRips.scaleThreeFourCoreHomeomorph
#print axioms DaisyRips.scaleThreeFirstFourSet_link_equiv_core
#print axioms DaisyRips.scaleThreeRips_firstFourSet_sevenSphere
#print axioms DaisyRips.scaleThreeRipsCubeBasis_firstFourSet
#print axioms DaisyRips.sphere_fixedNullhomotopy_of_lt
#print axioms DaisyRips.sphereBouquet_to_mixedWedge_nullhomotopic
#print axioms DaisyRips.scaleThreeSphereWedge_integralH7Iso
#print axioms DaisyRips.scaleThreeSphereWedge_integralH4Iso
#print axioms DaisyRips.scaleThreeRips_flag_integralH4Iso
#print axioms DaisyRips.scaleThreeRips_flag_integralH4_finrank
#print axioms DaisyRips.scaleThreeRipsCubeBasis_of_fullCubeWedge
#print axioms DaisyRips.scaleThreeRips_flag_integralHomology_isZero_of_fullCubeWedge

/- The general link models and the actual full-cube H₇ computation. -/
#print axioms DaisyRips.realizationFaceFamilyRemovalEquiv
#print axioms DaisyRips.realizationFacetAttachmentHomeomorph
#print axioms DaisyRips.realizationFacetFamilyAttachmentWedgeEquiv
#print axioms DaisyRips.sphereBouquetSuspensionBasedHomotopyEquiv
#print axioms DaisyRips.mixedSphereBouquetSuspensionBasedHomotopyEquiv
#print axioms DaisyRips.scaleThreeLinkLayer_mixedWedge
#print axioms DaisyRips.scaleThreeShellTripleLink_bouquet
#print axioms DaisyRips.scaleThreeLinkDeletionShell_bouquet
#print axioms DaisyRips.scaleThreeTranslatedLink_mixedWedge
#print axioms DaisyRips.scaleThreeFullCube_wedge_of_null
#print axioms DaisyRips.vertexDeletion_integralHomology_step
#print axioms DaisyRips.scaleThreePrefix_integralH6_zero_and_H7_free
#print axioms DaisyRips.scaleThreeFullCube_integralH7Iso
#print axioms DaisyRips.scaleThreeFullCube_integralH7CubeBasis
#print axioms DaisyRips.scaleThreeRipsCubeBasis_of_H7_injective
#print axioms DaisyRips.scaleThreeRipsCubeBasis_flag
#print axioms DaisyRips.crossPolytope_withoutPositiveFacet_contractible
#print axioms DaisyRips.realizationFacetFamilyAttachmentSplit
#print axioms DaisyRips.scaleThreeMarkedCubeFacet_boundary_nullhomotopic
#print axioms DaisyRips.scaleThreeMarkedCubeComplement_pathConnected
#print axioms DaisyRips.scaleThreeRips_markedCubeSphereSplitting

/- Hamming skew pairs and the exact H₇ basis for arbitrary vertex subsets. -/
#print axioms DaisyRips.hammingSkewPairs_le
#print axioms DaisyRips.vertexDeletion_integralHomology_isZero
#print axioms DaisyRips.vertexDeletion_integralHomology_mono
#print axioms DaisyRips.scaleThreeRips_ball_integralHomology_isZero
#print axioms DaisyRips.scaleThreeRipsInclusion_integralH7_mono
#print axioms DaisyRips.scaleThreeRipsCubeBasis
#print axioms DaisyRips.scaleThreeRips_integralH7_rank_eq_coordinateCubes
#print axioms DaisyRips.scaleThreeRipsCubeBasis_apply
#print axioms DaisyRips.scaleThreeRipsCubeBasis_map
#print axioms DaisyRips.scaleThreeRipsInclusion_integralH7_split

/- Full-cube homology and the marked complement of a flag downset. -/
#print axioms DaisyRips.realizationOnFaces_compactSpace
#print axioms DaisyRips.realizationOnFaces_pointedOpenContraction
#print axioms DaisyRips.scaleThreePrefix_integralH3_zero_and_H4_free
#print axioms DaisyRips.scaleThreePrefix_integralHomology_isZero
#print axioms DaisyRips.scaleThreeFullCube_integralH4Iso
#print axioms DaisyRips.scaleThreeFullCube_integralHomology_isZero
#print axioms DaisyRips.scaleThreeRips_flag_integralHomology_isZero
#print axioms DaisyRips.scaleThreeRips_flag_integralH4_finite_free
#print axioms DaisyRips.scaleThreeMarkedCubeComplement_integralH7_isZero
#print axioms DaisyRips.scaleThreeMarkedCubeComplement_integralH4Iso
#print axioms DaisyRips.scaleThreeMarkedCubeComplement_flag_integralH4Iso
#print axioms DaisyRips.scaleThreeMarkedCubeComplement_flag_integralHomology_isZero
#print axioms DaisyRips.scaleThreeMarkedCubeComplement_flag_integralH4_finite_free

/- Coordinate six-spheres in the full-cube attaching maps. -/
#print axioms DaisyRips.scaleThreePrefixFourCoreLinkMap
#print axioms DaisyRips.scaleThreePrefixFourCore_attachment_nullhomotopic

/- The full-cube attaching nullhomotopies and wedge theorem. -/
#print axioms DaisyRips.starClusterRealizationEquiv_onFaces
#print axioms DaisyRips.faceRestrictedComplexRealizationHomeomorph
#print axioms DaisyRips.mappingCone_nullhomotopic_of_old_and_subcone
#print axioms DaisyRips.realizationFacetAttachment_nullhomotopic
#print axioms DaisyRips.crossPolytope_withoutFacet_contractible
#print axioms DaisyRips.negativeHemisphereHomeomorphClosedBall
#print axioms DaisyRips.crossPolytope_withoutFacet_homeomorphClosedBall
#print axioms DaisyRips.crossPolytope_withoutFacet_isClosedBall
#print axioms DaisyRips.realizationOnFaces_crossPolytope_withoutFacet_homeomorphClosedBall
#print axioms DaisyRips.realizationOnFaces_crossPolytope_withoutFacet_isClosedBall
#print axioms DaisyRips.scaleThreeLinkDeletionShell_trim_contractible
#print axioms DaisyRips.scaleThreeTranslatedLink_trim_bouquet
#print axioms DaisyRips.scaleThreePrefix_attachment_nullhomotopic
#print axioms DaisyRips.scaleThreeFullCube_mixedWedge
#print axioms DaisyRips.scaleThreeFullCube_wedge
#print axioms DaisyRips.flagDownset_insert_mem_iff
#print axioms DaisyRips.flagLayer_replacement_mem_iff
#print axioms DaisyRips.scaleThreeFlagLink_new_mem_iff
#print axioms DaisyRips.scaleThreeFlagLinkLayer_constrained_isStar
#print axioms DaisyRips.scaleThreeDownsetLinkLayer_trim_mixedWedge
#print axioms DaisyRips.scaleThreeDownsetLinkLayer_remove_maximal_deletion_faces
#print axioms DaisyRips.scaleThreeDownsetTranslatedLink_trim_bouquet
#print axioms DaisyRips.scaleThreeOrderMarkedCubeComplement_downset_bouquet
#print axioms DaisyRips.scaleThreeRips_downset_wedge
#print axioms DaisyRips.scaleThreeReplacementCount_sum_relabel
#print axioms DaisyRips.scaleThreeReplacementCount_eq_orderFree
#print axioms DaisyRips.scaleThreeRips_downset_integralH4_finrank_orderFree
#print axioms DaisyRips.scaleThreeFlagTranslatedLink_trim_bouquet
#print axioms DaisyRips.scaleThreeOrderMarkedCubeComplement_flag_bouquet
#print axioms DaisyRips.scaleThreeRips_flag_mixedWedge
#print axioms DaisyRips.scaleThreeRips_flag_wedge
#print axioms DaisyRips.scaleThreeFlagSphereCount_eq_sum_choose
#print axioms DaisyRips.scaleThreeReplacementLayerCount_eq_flag
#print axioms DaisyRips.scaleThreeReplacementCount_eq_sum_choose_of_flag
#print axioms DaisyRips.scaleThreeRips_flag_wedge_faceSizes
#print axioms DaisyRips.scaleThreeRips_flag_wedge_finite
#print axioms DaisyRips.intervalCone_homotopicRel_of_contractible
#print axioms DaisyRips.mappingCone_swap_of_contractible
#print axioms DaisyRips.realizationFacetSwap_equiv
#print axioms DaisyRips.realizationOnFaces_crossPolytope_withoutFacet_contractible
#print axioms DaisyRips.scaleThreeCubeMarking_complementEquiv
#print axioms DaisyRips.scaleThreeCubeMarking_complement_pathConnected
#print axioms DaisyRips.scaleThreeCubeMarking_sphereSplitting
#print axioms DaisyRips.scaleThreeCubeMarking_complement_integralH7_isZero
#print axioms DaisyRips.scaleThreeCubeMarking_flag_integralH4Iso
#print axioms DaisyRips.properCyclicFlatsAntichain_of_no_loopParallelPairColoopMinor
#print axioms DaisyRips.matroidElementarySplit_invariants_eq_of_tutte_eq
#print axioms DaisyRips.splitFlatMultiplicity_sum_eq_zero_of_tutte_relation
#print axioms DaisyRips.elementarySplit_nested_ranks_eq_capacity_or_uniform
#print axioms DaisyRips.elementarySplit_GInvariant_sum_eq_zero_of_tutte_relation
#print axioms DaisyRips.matroidElementarySplit_tutte_universal
#print axioms DaisyRips.hasUniformCore_iff_reducedCore_uniform
#print axioms DaisyRips.hammingRips_ball_integralHomology_isZero
#print axioms DaisyRips.hammingRips_ball_integralHomology_free
#print axioms DaisyRips.hammingRipsInclusion_topHomology_split
#print axioms DaisyRips.generatedFaceFamily_collapsible_of_ordered_witness_bound
#print axioms DaisyRips.hammingRips_ball_collapsible
#print axioms DaisyRips.FaceCollapsible.exists_simplicialCollapse_card_le
#print axioms DaisyRips.geometricRealization_homotopy_dimension_of_collapsible
#print axioms DaisyRips.hammingRips_ball_homotopy_dimension
#print axioms DaisyRips.scaleThreeCubeMarking_downset_bouquet
#print axioms DaisyRips.sphericalHurewiczHom
#print axioms DaisyRips.singularSSet_kanComplex
#print axioms DaisyRips.simplexBoundarySphere_isQuotientMap
#print axioms DaisyRips.reducedSingularSSet_exists_retraction
#print axioms DaisyRips.reducedSingularChains_boundary_iff
#print axioms DaisyRips.reducedNormalizedSingularChains_boundary_iff
#print axioms DaisyRips.sphereMapSimplexCycle_orientation
#print axioms DaisyRips.sphereMapSimplexCycle_exists_boundary
#print axioms DaisyRips.CubicalBoundaryMap.boundary_sum
#print axioms DaisyRips.CubicalBoundaryMap.loopClass_perm
#print axioms DaisyRips.simplexFaceCubeLoop_alternating_sum
#print axioms DaisyRips.sphericalHurewicz_injective
#print axioms DaisyRips.scaleThreeCubeMarking_complement_reducedSingular_retraction
#print axioms DaisyRips.scaleThreeCubeMarking_complement_hurewicz_surjective
#print axioms DaisyRips.scaleThreeCubeMarking_complement_homologyEquivalence_of_basis
#print axioms DaisyRips.finiteRealization_contractible_of_homotopyGroups_subsingleton
#print axioms DaisyRips.finiteRealization_contractible_of_acyclic_of_hurewiczInjective
#print axioms DaisyRips.finiteRealization_contractible_of_acyclic
#print axioms DaisyRips.scaleThreeLinkDeletionShell_trim_reattach
#print axioms DaisyRips.scaleThreeLinkDeletionShell_trim_simplyConnected
#print axioms DaisyRips.scaleThreeLinkDeletionShell_trim_integralHomology_isZero
#print axioms DaisyRips.scaleThreeLinkDeletionShell_trim_contractible_of_whitehead
#print axioms DaisyRips.scaleThreeCubeMarking_cubeComplement_homeomorphClosedBall
#print axioms DaisyRips.scaleThreeCubeMarking_cubeComplement_isClosedBall
#print axioms DaisyRips.sphericalHurewicz_injective_of_bouquet
#print axioms DaisyRips.scaleThreeCubeMarking_complement_homotopyEquiv_of_homologyIso_of_hurewiczInjective
#print axioms DaisyRips.scaleThreeCubeMarking_complement_hurewicz_injective
#print axioms DaisyRips.scaleThreeCubeMarking_complement_homotopyEquiv_of_homologyIso
#print axioms DaisyRips.scaleThreeCubeMarking_complement_homotopyEquiv_of_basis
#print axioms DaisyRips.scaleThreeRips_downset_integralHomologicalEulerCharacteristic
#print axioms DaisyRips.scaleThreeReplacementCount_eq_eulerCharacteristic
#print axioms DaisyRips.abstractComplexSimplexEulerCharacteristic_eq_homological
#print axioms DaisyRips.scaleThreeReplacementCount_eq_simplexEulerCharacteristic
#print axioms DaisyRips.booleanDownsetGraph_isMedianGraph_iff
#print axioms DaisyRips.booleanDownsetGraph_median_iff_exists_simplexGraph
#print axioms DaisyRips.scaleThreeCubeMarking_flag_bouquet
#print axioms DaisyRips.scaleThreeMarkedCubeComplement_flag_bouquet

-- Connected components, line realizations, real estimates and the downset examples.
#print axioms DaisyRips.nonfaceDeletionCorrection_disjointFaceProduct
#print axioms DaisyRips.scaleThreeNonflagFamily_not_flag
#print axioms DaisyRips.scaleThreeNonflagFamily_wedge
#print axioms DaisyRips.matroid_exists_connectedDirectSum
#print axioms DaisyRips.matroid_rank_partition_iff_forall_circuit_subset
#print axioms DaisyRips.matroid_invariants_eq_of_rankComponents_tutte_eq
#print axioms DaisyRips.rankThreeMatroid_realizes_lines
#print axioms DaisyRips.rankThreeMatroid_realizes_weighted_lines
#print axioms DaisyRips.rankThreeMatroid_realizes_weighted_line_flats
#print axioms DaisyRips.corankThreeUniform_realDiscountedPrice_pos
#print axioms DaisyRips.corankThreeUniform_realDiscountedPrice_feasible
#print axioms DaisyRips.corankThreeUniform_proper_realDiscountedPrice_strict
#print axioms DaisyRips.corankThreeUniformRealQ_pos
#print axioms DaisyRips.corankThreeUniformRealQ_strictMonoOn
#print axioms DaisyRips.corankThreeUniformRealQ_ratio_antitone
#print axioms DaisyRips.corankThreeUniform_realPriceAndCubicBounds
