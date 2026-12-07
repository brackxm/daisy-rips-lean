/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.LineCliqueCover

open ContinuousMap Set Convexity

namespace DaisyRips

/-- A graph whose full vertex set is a clique has the actual standard simplex
as its clique realization. No homotopy-model premise is involved. -/
noncomputable def cliqueRealizationSimplexHomeomorph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsClique Set.univ) :
    geometricRealization (cliqueComplex G) ≃ₜ StdSimplex ℝ V where
  toFun := Subtype.val
  invFun x := ⟨x,x.support_weights_nonempty,hG.subset (Set.subset_univ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- Explicit straight-line contraction of a finite clique realization to any
of its actual vertices. -/
noncomputable def cliqueRealizationContraction {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (hG : G.IsClique Set.univ) (v : V) :
    Homotopy (ContinuousMap.id (geometricRealization (cliqueComplex G)))
      (ContinuousMap.const _ (realizationVertex (cliqueComplex G) v)) :=
  realizationConeHomotopy (cliqueComplex G) v (ContinuousMap.id _) (fun _x =>
    ⟨Finset.insert_nonempty _ _,hG.subset (Set.subset_univ _)⟩)

theorem cliqueRealization_contractible {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (hG : G.IsClique Set.univ) (v : V) :
    ContractibleSpace (geometricRealization (cliqueComplex G)) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨realizationVertex (cliqueComplex G) v,⟨cliqueRealizationContraction G hG v⟩⟩

theorem induce_clique_univ {V : Type*} (G : SimpleGraph V) (T : Set V) (hT : G.IsClique T) :
    (G.induce T).IsClique Set.univ := by
  intro x _ y _ hxy
  exact hT x.2 y.2 (fun h => hxy (Subtype.ext h))

theorem inducedCliqueRealizationInclusion_range_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (T : Set V) (x : geometricRealization (cliqueComplex G)) :
    x∈Set.range (inducedCliqueRealizationInclusion G T) ↔
      (x.1.weights.support : Set V)⊆T := by
  classical
  have hfaces (s : Finset T) : s.image Subtype.val∈cliqueComplex G ↔ s∈cliqueComplex (G.induce T) :=
    cliqueComplex_image_face_iff (G.induce T) G Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl) s
  have hm : realizationMap Subtype.val (fun s hs => (hfaces s).mpr hs)=
      inducedCliqueRealizationInclusion G T := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    rfl
  rw [← hm]
  simpa only [Subtype.range_val] using
    realizationMap_range_iff Subtype.val Subtype.val_injective hfaces x

noncomputable def inducedCliqueRealizationRangeHomeomorph {V : Type*}
    [DecidableEq V] [Finite V] (G : SimpleGraph V) (T : Set V) :
    geometricRealization (cliqueComplex (G.induce T)) ≃ₜ
      Set.range (inducedCliqueRealizationInclusion G T) :=
  (isEmbedding_inducedCliqueRealizationInclusion G T).toHomeomorph

theorem inducedCliqueRealization_contractible {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (T : Set V) (hT : G.IsClique T) (hne : T.Nonempty) :
    ContractibleSpace (geometricRealization (cliqueComplex (G.induce T))) := by
  obtain ⟨v,hv⟩ := hne
  exact cliqueRealization_contractible (G.induce T) (induce_clique_univ G T hT) ⟨v,hv⟩

/-- Intersections of the actual realization ranges are exactly the realization
of the intersection vertex set, by a genuine homeomorphism. -/
noncomputable def cliqueCoverIntersectionHomeomorph {V I : Type*}
    [DecidableEq V] [Finite V] (G : SimpleGraph V) (T : I→Set V) :
    geometricRealization (cliqueComplex (G.induce (⋂ i,T i))) ≃ₜ
      {x : geometricRealization (cliqueComplex G) | ∀ i,x∈Set.range (inducedCliqueRealizationInclusion G (T i))} := by
  have hs : Set.range (inducedCliqueRealizationInclusion G (⋂ i,T i))=
      {x : geometricRealization (cliqueComplex G) | ∀ i,x∈Set.range (inducedCliqueRealizationInclusion G (T i))} := by
    ext x
    simp only [inducedCliqueRealizationInclusion_range_iff,Set.mem_ofPred_eq,Set.subset_iInter_iff]
  exact (inducedCliqueRealizationRangeHomeomorph G (⋂ i,T i)).trans (Homeomorph.setCongr hs)

/-- Every nonempty intersection of clique cover vertex sets has an explicitly
contractible realized intersection. A nonempty index family is essential. -/
theorem cliqueCoverIntersection_contractible {V I : Type*}
    [DecidableEq V] [Finite V] [Nonempty I] (G : SimpleGraph V) (T : I→Set V)
    (hT : ∀ i,G.IsClique (T i)) (hne : (⋂ i,T i).Nonempty) :
    ContractibleSpace {x : geometricRealization (cliqueComplex G) |
      ∀ i,x∈Set.range (inducedCliqueRealizationInclusion G (T i))} := by
  let i := Classical.choice ‹Nonempty I›
  let := inducedCliqueRealization_contractible G (⋂ i,T i)
    ((hT i).subset (Set.iInter_subset T i)) hne
  exact (cliqueCoverIntersectionHomeomorph G T).symm.contractibleSpace

/-- The actual line-graph realization is covered by the star and triangle
realization images. These are actual continuous embeddings of simplices. -/
theorem lineClique_realization_star_or_triangle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : geometricRealization (cliqueComplex G.lineGraph)) :
    (∃ v : V,x∈Set.range (inducedCliqueRealizationInclusion G.lineGraph (lineGraphStar G v))) ∨
      ∃ a b c : V,G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
        x∈Set.range (inducedCliqueRealizationInclusion G.lineGraph (lineGraphTriangle G a b c)) := by
  rcases lineClique_face_star_or_triangle G x.2 with ⟨v,hv⟩|⟨a,b,c,hab,hac,hbc,ht⟩
  · exact Or.inl ⟨v,(inducedCliqueRealizationInclusion_range_iff _ _ x).mpr hv⟩
  · exact Or.inr ⟨a,b,c,hab,hac,hbc,(inducedCliqueRealizationInclusion_range_iff _ _ x).mpr ht⟩

/-- A root-star line graph is a complete graph, so its actual realization
has the zero-copy concrete two-sphere bouquet model. -/
theorem lineClique_has_zero_model_of_common_vertex {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (v : V) (hne : G.edgeSet.Nonempty) (hv : ∀ e : G.edgeSet,v∈e.1) :
    HasHomotopyModel SphereBouquetTwo (cliqueComplex G.lineGraph) := by
  obtain ⟨e,he⟩ := hne
  have hc : G.lineGraph.IsClique Set.univ := by
    intro a _ b _ hab
    exact (SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hab,v,hv a,hv b⟩
  let := cliqueRealization_contractible G.lineGraph hc ⟨e,he⟩
  exact hasSphereBouquetModel_of_contractible 2 _

end DaisyRips
