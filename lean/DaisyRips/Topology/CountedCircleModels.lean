/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SubdivisionBouquet
import DaisyRips.Combinatorics.NonstarEdgeCounts

open ContinuousMap Set SimpleGraph
open scoped Classical

namespace DaisyRips

/-- The constructive subdivision induction retains the exact number of
selected nonstar edges: each such midpoint contributes one actual circle. -/
theorem subdivisionStage_countedCircleModel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) (T : Finset G.edgeSet)
    (hT : ∀ e∈T,r∉e.1) :
    Nonempty (geometricRealization (cliqueComplex (subdivisionStageGraph G r T)) ≃ₕ
      SphereBouquet 1 T.card) := by
  classical
  revert hT
  induction T using Finset.induction_on with
  | empty =>
    intro _
    let : ContractibleSpace (geometricRealization (cliqueComplex (subdivisionStarGraph G r))) :=
      subdivisionStar_contractible G r hcl
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit
      (geometricRealization (cliqueComplex (subdivisionStarGraph G r)))
    refine ⟨?_⟩
    exact (realizationHomeomorphOfIso
      (cliqueComplexIsoOfGraphIso (subdivisionStageEmptyIso G r))).toHomotopyEquiv.trans e
  | @insert e T he ih =>
    intro hT
    have hr : r∉e.1 := hT e (Finset.mem_insert_self e T)
    have hOld : ∀ f∈T,r∉f.1 := fun f hf=>hT f (Finset.mem_insert_of_mem hf)
    obtain ⟨eModel⟩ := ih hOld
    let H := subdivisionStageGraph G r (insert e T)
    let p := subdivisionStageNewVertex G r T e
    let K := H.induce {x | x≠p}
    let N : Set {x : SubdivisionStageVertex G r (insert e T) // x≠p} := {x | H.Adj p x.1}
    let eOld : geometricRealization (cliqueComplex K) ≃ₕ SphereBouquet 1 T.card :=
      (realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso
        (subdivisionStageDeleteIso G r T e he hr))).symm.toHomotopyEquiv.trans eModel
    let eLink : geometricRealization (cliqueComplex (K.induce N)) ≃ₜ Bool :=
      subdivisionNewLinkHomeomorph G r T e
    let eAttach := twoPointAttachmentCircleModelEquiv K N T.card eOld eLink
    rw [Finset.card_insert_of_notMem he]
    refine ⟨?_⟩
    exact (realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso
      (attachVertexGraphDeletionIso H p))).symm.toHomotopyEquiv.trans eAttach

/-- An exact circle count for the actual complete-root one-skeleton. The
next counting lemma identifies this finite edge list with choose(|V|-1,2). -/
theorem completeRootOneSkeleton_countedCircleModel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) :
    Nonempty (geometricRealization (cliqueSkeleton G 1) ≃ₕ
      SphereBouquet 1 (subdivisionNonstarEdges G r).card) := by
  classical
  obtain ⟨e⟩ := subdivisionStage_countedCircleModel G r hcl (subdivisionNonstarEdges G r)
    (fun f hf=>(mem_subdivisionNonstarEdges G r f).mp hf)
  exact ⟨(edgeSubdivisionHomeomorph G).symm.toHomotopyEquiv.trans
    ((realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso
      (subdivisionStageFullIso G r))).symm.toHomotopyEquiv.trans e)⟩

/-- The exact graph-statistic circle count is obtained by counting the actual
nonstar edge slots, not by defining a new copy count. -/
theorem completeGraphOneSkeleton_countedCircleModel (V : Type*)
    [Fintype V] [DecidableEq V] [Nonempty V] :
    Nonempty (geometricRealization (cliqueSkeleton (⊤ : SimpleGraph V) 1) ≃ₕ
      SphereBouquet 1 ((Fintype.card V-1).choose 2)) := by
  classical
  let r : V := Classical.choice inferInstance
  have hcl : (⊤ : SimpleGraph V).IsClique Set.univ := fun x hx y hy hxy=>hxy
  have h := completeRootOneSkeleton_countedCircleModel (⊤ : SimpleGraph V) r hcl
  rw [subdivisionNonstarEdges_card_of_complete _ r hcl] at h
  exact h

end DaisyRips
