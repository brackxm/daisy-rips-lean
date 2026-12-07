/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.GraphDeletion
import DaisyRips.Topology.TwoBouquetAttachment
import DaisyRips.Topology.SubdivisionBouquet
import DaisyRips.Topology.TwoSkeletonPushout
import DaisyRips.Topology.LineSkeletonHomotopy

open ContinuousMap Convexity SimpleGraph

universe u

namespace DaisyRips

/-- The one-vertex root induction base is an actual contraction of its
two-skeleton, with no model or connectivity theorem assumed. -/
theorem cliqueTwoSkeleton_contractible_of_subsingleton {V : Type*}
    [DecidableEq V] [Finite V] [Subsingleton V] [Nonempty V] (G : SimpleGraph V) :
    ContractibleSpace (geometricRealization (cliqueSkeleton G 2)) := by
  let v : V := Classical.choice inferInstance
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨realizationVertex (cliqueSkeleton G 2) v,⟨?_⟩⟩
  exact realizationConeHomotopy (cliqueSkeleton G 2) v (ContinuousMap.id _) (by
    intro x
    refine ⟨Finset.insert_nonempty _ _,?_,?_⟩
    · intro a _ b _ hab
      exact False.elim (hab (Subsingleton.elim a b))
    · exact (Finset.card_le_one_of_subsingleton _).trans (by omega))

/-- In a subsingleton nonempty root, the actual finite sphere bouquet
model has zero copies. -/
theorem cliqueTwoSkeleton_hasModel_of_subsingleton {V : Type*}
    [DecidableEq V] [Finite V] [Subsingleton V] [Nonempty V] (G : SimpleGraph V) :
    HasHomotopyModel SphereBouquetTwo (cliqueSkeleton G 2) := by
  let : ContractibleSpace (geometricRealization (cliqueSkeleton G 2)) :=
    cliqueTwoSkeleton_contractible_of_subsingleton G
  exact hasSphereBouquetModel_of_contractible 2 (cliqueSkeleton G 2)

private theorem connected_chordal_twoSkeleton_aux (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V=n → G.Connected → IsChordal G →
      HasHomotopyModel SphereBouquetTwo (cliqueSkeleton G 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G hcard hconn hchord
    classical
    let : Nonempty V := hconn.nonempty
    obtain ⟨v,hv⟩ := hchord.exists_simplicialVertex
    by_cases hother : ∃ x : V,x≠v
    · let W := {x : V // x≠v}
      let D : SimpleGraph W := G.induce {x | x≠v}
      let N : Set W := {x | G.Adj v x.1}
      have hN : D.IsClique N := by
        intro x hx y hy hxy
        exact hv hx hy (fun h=>hxy (Subtype.ext h))
      have hne : N.Nonempty := by
        obtain ⟨a,ha⟩ := connected_exists_neighbor_of_other hconn v hother
        exact ⟨⟨a,ha.ne.symm⟩,ha⟩
      have hlt : Fintype.card W<n := by
        have hh := Fintype.card_subtype_lt (p:=fun x : V=>x≠v) (x:=v) (by simp)
        change Fintype.card W<Fintype.card V at hh
        omega
      have hold : HasHomotopyModel SphereBouquetTwo (cliqueSkeleton D 2) :=
        ih (Fintype.card W) hlt W D rfl (hv.connected_delete hconn hother)
          (hchord.induce {x | x≠v})
      have hlink : HasHomotopyModel (SphereBouquet 1) (cliqueSkeleton (D.induce N) 1) := by
        obtain ⟨a,ha⟩ := hne
        let : Nonempty N := ⟨⟨a,ha⟩⟩
        rw [D.induce_eq_top.mpr hN]
        exact completeGraphOneSkeleton_hasCircleBouquetModel N
      obtain ⟨m,⟨eG⟩⟩ := hold
      obtain ⟨k,⟨eN⟩⟩ := hlink
      have hf := twoSkeletonNeighborInclusion_nullhomotopic_of_clique D N hN hne
      let eattach : geometricRealization (cliqueSkeleton (attachVertexGraph D N) 2) ≃ₕ
          SphereBouquetTwo (m+k) :=
        (twoSkeletonAttachmentMappingConeHomeomorph D N).symm.toHomotopyEquiv.trans
          (mappingConeTwoBouquetModelEquiv (twoSkeletonNeighborInclusion D N) m k eG eN hf)
      exact ⟨m+k,⟨(attachVertexDeletionSkeletonHomeomorph G v 2).symm.toHomotopyEquiv.trans eattach⟩⟩
    · let : Subsingleton V := ⟨by
        intro x y
        have hx : x=v := by
          by_contra hx
          exact hother ⟨x,hx⟩
        have hy : y=v := by
          by_contra hy
          exact hother ⟨y,hy⟩
        exact hx.trans hy.symm⟩
      exact cliqueTwoSkeleton_hasModel_of_subsingleton G

/-- The actual two-skeleton of every finite connected chordal graph is a
finite bouquet of the ordinary Euclidean two-sphere. Both the elimination
step and every topological attachment are proved rather than assumed. -/
theorem connectedChordalTwoSkeleton_hasSphereBouquetModel {V : Type u}
    [Finite V] [DecidableEq V] (G : SimpleGraph V) (hconn : G.Connected)
    (hchord : IsChordal G) : HasHomotopyModel SphereBouquetTwo (cliqueSkeleton G 2) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  exact connected_chordal_twoSkeleton_aux (Fintype.card V) V G rfl hconn hchord

/-- The concrete chordal line-graph theorem: its premises are exactly finite
connectedness, actual induced-cycle chordality, and an actual nonempty edge
set. No topology package or bouquet-model premise remains. -/
theorem chordalLineGraphSphereBouquetTwo :
    ChordalLineGraphPrinciple.{u} (HasHomotopyModel SphereBouquetTwo) := by
  intro V _ G hconn hchord hedge
  classical
  obtain ⟨n,⟨e⟩⟩ := connectedChordalTwoSkeleton_hasSphereBouquetModel G hconn hchord
  exact ⟨n,⟨(connectedLineCliqueTwoSkeletonHomotopyEquiv G hconn hedge).trans e⟩⟩

/-- Every nonempty earlier Boolean-downset Rips link now has the actual
finite Euclidean two-sphere-bouquet model, without an external chordal-line
principle hypothesis. -/
theorem earlierLink_hasSphereBouquetTwo {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hdown : DownClosed D) (hS : S∈D)
    (hne : S.Nonempty) : HasHomotopyModel SphereBouquetTwo (earlierLinkComplex D S) :=
  earlierLink_hasHomotopyModel_of_chordalLineGraph SphereBouquetTwo
    chordalLineGraphSphereBouquetTwo hdown hS hne

end DaisyRips
