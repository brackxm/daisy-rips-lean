/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.CountedCircleModels
import DaisyRips.Combinatorics.GraphCounts
import DaisyRips.Combinatorics.SphereCountArithmetic
import DaisyRips.Combinatorics.ExplicitLocalCount

open ContinuousMap Convexity SimpleGraph
open scoped Classical

set_option backward.isDefEq.respectTransparency false

universe u

namespace DaisyRips

/-- The actual reduced root-two-skeleton statistic has the same simplicial
vertex increment as the explicitly counted circle link. -/
theorem graphTwoEuler_simplicial_delete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (hv : IsSimplicialVertex G v)
    (hne : Nonempty (G.neighborSet v)) :
    graphTwoEuler G=graphTwoEuler (G.induce {x | x≠v})+
      (((Fintype.card (G.neighborSet v)-1).choose 2 : ℕ) : ℤ) := by
  classical
  have ht := graphTriangleCount_simplicial_delete G v hv
  have he := graphEdgeCount_delete G v
  have hc := graphVertexCount_delete v
  have hn : 0<Fintype.card (G.neighborSet v) := Fintype.card_pos_iff.mpr hne
  have ha := sphereCount_outside_euler_identity hn
  unfold graphTwoEuler
  rw [ht,he,← hc]
  push_cast
  simp only [← Nat.card_eq_fintype_card] at *
  change (graphTriangleCount (G.induce {x | x≠v}) : ℤ)+
      ((Nat.card (G.neighborSet v)).choose 2 : ℤ)-
      ((graphEdgeCount (G.induce {x | x≠v}) : ℤ)+(Nat.card (G.neighborSet v) : ℤ))+
      ((Nat.card {x : V // x≠v} : ℤ)+1)-1 =
    (graphTriangleCount (G.induce {x | x≠v}) : ℤ)-graphEdgeCount (G.induce {x | x≠v})+
      (Nat.card {x : V // x≠v} : ℤ)-1+((Nat.card (G.neighborSet v)-1).choose 2 : ℤ)
  linarith

private theorem connected_chordal_counted_aux (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V=n → G.Connected → IsChordal G →
      ∃ m : ℕ,(m : ℤ)=graphTwoEuler G ∧
        Nonempty (geometricRealization (cliqueSkeleton G 2) ≃ₕ SphereBouquetTwo m) := by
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
      obtain ⟨m,hm,⟨eG⟩⟩ := ih (Fintype.card W) hlt W D rfl
        (hv.connected_delete hconn hother) (hchord.induce {x | x≠v})
      let : Nonempty N := hne.to_subtype
      let k := (Fintype.card N-1).choose 2
      have hlink : Nonempty (geometricRealization (cliqueSkeleton (D.induce N) 1) ≃ₕ
          SphereBouquet 1 k) := by
        rw [D.induce_eq_top.mpr hN]
        exact completeGraphOneSkeleton_countedCircleModel N
      obtain ⟨eN⟩ := hlink
      have hf := twoSkeletonNeighborInclusion_nullhomotopic_of_clique D N hN hne
      let eattach : geometricRealization (cliqueSkeleton (attachVertexGraph D N) 2) ≃ₕ
          SphereBouquetTwo (m+k) :=
        (twoSkeletonAttachmentMappingConeHomeomorph D N).symm.toHomotopyEquiv.trans
          (mappingConeTwoBouquetModelEquiv (twoSkeletonNeighborInclusion D N) m k eG eN hf)
      have ec : N ≃ G.neighborSet v :=
        ⟨fun x=>⟨x.1.1,x.2⟩,fun x=>⟨⟨x.1,x.2.ne.symm⟩,x.2⟩,fun _=>rfl,fun _=>rfl⟩
      have hkc : k=(Fintype.card (G.neighborSet v)-1).choose 2 := by
        dsimp [k]
        rw [Fintype.card_congr ec]
      have hnG : Nonempty (G.neighborSet v) := ⟨ec (Classical.choice inferInstance)⟩
      have hstep := graphTwoEuler_simplicial_delete G v hv hnG
      refine ⟨m+k,?_,⟨?_⟩⟩
      · rw [Nat.cast_add,hkc,hm]
        have h := hstep.symm
        simp only [graphTwoEuler,graphTriangleCount,graphCliqueCount,graphEdgeCount,
          ← Nat.card_eq_fintype_card] at h ⊢
        change (Nat.card (D.cliqueSet 3) : ℤ)-Nat.card D.edgeSet+
            (Nat.card W : ℤ)-1+((Nat.card (G.neighborSet v)-1).choose 2 : ℤ) =
          (Nat.card (G.cliqueSet 3) : ℤ)-Nat.card G.edgeSet+(Nat.card V : ℤ)-1 at h
        exact h
      · exact (attachVertexDeletionSkeletonHomeomorph G v 2).symm.toHomotopyEquiv.trans eattach
    · let : Subsingleton V := ⟨by
        intro x y
        have hx : x=v := by by_contra hx;exact hother ⟨x,hx⟩
        have hy : y=v := by by_contra hy;exact hother ⟨y,hy⟩
        exact hx.trans hy.symm⟩
      let : ContractibleSpace (geometricRealization (cliqueSkeleton G 2)) :=
        cliqueTwoSkeleton_contractible_of_subsingleton G
      obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (geometricRealization (cliqueSkeleton G 2))
      exact ⟨0,by simpa using (graphTwoEuler_of_subsingleton G).symm,⟨e⟩⟩

/-- An actual counted model, with the graph-statistic multiplicity obtained
by the certified simplicial-attachment induction. -/
theorem connectedChordalTwoSkeleton_countedSphereModel {V : Type u}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hc : G.Connected) (hch : IsChordal G) :
    Nonempty (geometricRealization (cliqueSkeleton G 2) ≃ₕ
      SphereBouquetTwo (graphTwoSphereCount G)) := by
  obtain ⟨m,hm,he⟩ := connected_chordal_counted_aux (Fintype.card V) V G rfl hc hch
  unfold graphTwoSphereCount
  rw [← hm,Int.toNat_natCast]
  exact he

theorem connectedChordal_graphTwoEuler_nonneg {V : Type u}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hc : G.Connected) (hch : IsChordal G) :
    0≤graphTwoEuler G := by
  obtain ⟨m,hm,he⟩ := connected_chordal_counted_aux (Fintype.card V) V G rfl hc hch
  rw [← hm]
  exact Nat.cast_nonneg m

/-- The line-clique model has exactly t-e+v-1 actual two-sphere summands. -/
theorem chordalLineGraph_countedSphereModel {V : Type u}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hc : G.Connected)
    (hch : IsChordal G) (he : G.edgeSet.Nonempty) :
    Nonempty (geometricRealization (cliqueComplex G.lineGraph) ≃ₕ
      SphereBouquetTwo (graphTwoSphereCount G)) := by
  obtain ⟨e⟩ := connectedChordalTwoSkeleton_countedSphereModel G hc hch
  exact ⟨(connectedLineCliqueTwoSkeletonHomotopyEquiv G hc he).trans e⟩

/-- The actual local replacement formula gives the exact multiplicity of
the actual earlier-link realization, rather than a merely defined statistic. -/
theorem earlierLink_countedSphereModel {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hdown : DownClosed D) (hS : S∈D)
    (hne : S.Nonempty) :
    Nonempty (geometricRealization (earlierLinkComplex D S) ≃ₕ
      SphereBouquetTwo (explicitLocalSphereCount D S)) := by
  classical
  let G := activeAuxGraph D S
  obtain ⟨e⟩ := chordalLineGraph_countedSphereModel G
    (activeAuxGraph_connected_of_base_nonempty hne)
    ((activeAuxGraph_isSplit hdown hS).hasPerfectEliminationRank.isChordal)
    (activeAuxGraph_edgeSet_nonempty_of_base_nonempty hne)
  rw [activeAux_graphTwoSphereCount_eq_explicitLocalSphereCount hdown hS hne] at e
  exact ⟨(realizationHomeomorphOfIso (activeLineCliqueComplexIsoEarlierLink hdown hS)).symm.toHomotopyEquiv.trans e⟩

end DaisyRips
