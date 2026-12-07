/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.AttachmentGraph

open Finset Set SimpleGraph Convexity ContinuousMap

namespace DaisyRips

/-- The straight barycentric path from a simplex point to the vertex `a`. -/
noncomputable def simplexCone {V : Type*} (t : unitInterval)
    (x : StdSimplex ℝ V) (a : V) : StdSimplex ℝ V :=
  convexCombPair (1 - (t : ℝ)) (t : ℝ) (sub_nonneg.mpr t.2.2) t.2.1
    (sub_add_cancel _ _) x (StdSimplex.single a)

@[simp] theorem simplexCone_zero {V : Type*} (x : StdSimplex ℝ V) (a : V) :
    simplexCone 0 x a = x := by
  simp [simplexCone, convexCombPair_one]

@[simp] theorem simplexCone_one {V : Type*} (x : StdSimplex ℝ V) (a : V) :
    simplexCone 1 x a = StdSimplex.single a := by
  simp [simplexCone, convexCombPair_zero]

/-- Coning introduces no vertex other than the chosen apex. -/
theorem simplexCone_support_subset {V : Type*} [DecidableEq V]
    (t : unitInterval) (x : StdSimplex ℝ V) (a : V) :
    (simplexCone t x a).weights.support ⊆ insert a x.weights.support := by
  rw [simplexCone, StdSimplex.weights_convexCombPair]
  have h : ((1 - (t : ℝ)) • x.weights + (t : ℝ) • (StdSimplex.single a).weights).support ⊆
      x.weights.support ∪ (StdSimplex.single a).weights.support :=
    Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
  simpa [StdSimplex.weights_single, Finset.union_comm] using h

/-- Finite vertex sets permit checking continuity in each barycentric coordinate. -/
theorem continuous_simplexCone {V : Type*} [Finite V] (a : V) :
    Continuous (fun p : unitInterval × StdSimplex ℝ V => simplexCone p.1 p.2 a) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous_iff.mpr
  apply continuous_pi
  intro v
  simp only [Function.comp_def, simplexCone, StdSimplex.weights_convexCombPair,
    Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  fun_prop

/-- Every vertex is a point in the realization, without a nonemptiness premise. -/
noncomputable def realizationVertex {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (a : V) : geometricRealization K :=
  ⟨StdSimplex.single a, by
    change (StdSimplex.single a).weights.support ∈ K.faces
    simpa [StdSimplex.weights_single] using K.singleton_mem a⟩

/-- A face-preserving injective vertex map gives an actual topological
embedding of realizations when the source vertex set is finite. -/
theorem isEmbedding_realizationMap
    {V W : Type*} [DecidableEq V] [DecidableEq W] [Finite V]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : V → W) (hf : Function.Injective f)
    (hface : ∀ s : Finset V, s ∈ K → s.image f ∈ L) :
    Topology.IsEmbedding (realizationMap f hface) := by
  let readCoordinates : geometricRealization L → V → ℝ :=
    fun x v => x.1.weights (f v)
  have hread : Continuous readCoordinates := by
    apply continuous_pi
    intro v
    exact (StdSimplex.continuous_weights_apply ℝ (f v)).comp continuous_subtype_val
  have heq : readCoordinates ∘ realizationMap f hface =
      (fun x : geometricRealization K => (x.1.weights : V → ℝ)) := by
    funext x v
    exact Finsupp.mapDomain_apply_of_injective hf x.1.weights v
  apply Topology.IsEmbedding.of_comp (realizationMap f hface).continuous hread
  rw [heq]
  exact (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).comp .subtypeVal

/-- In particular, the old stage is genuinely embedded in the attachment. -/
theorem isEmbedding_attachOldRealizationInclusion
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V) :
    Topology.IsEmbedding (attachOldRealizationInclusion G N) :=
  isEmbedding_realizationMap Option.some (Option.some_injective V) _

/-- The actual neighborhood inclusion into the old stage is an embedding. -/
theorem isEmbedding_inducedCliqueRealizationInclusion
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V) :
    Topology.IsEmbedding (inducedCliqueRealizationInclusion G N) := by
  unfold inducedCliqueRealizationInclusion
  exact isEmbedding_realizationMap (fun v : N => v.1) Subtype.val_injective _

/-- The neighborhood is also genuinely embedded in the attached realization. -/
theorem isEmbedding_attachNeighborRealizationInclusion
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V) :
    Topology.IsEmbedding (attachNeighborRealizationInclusion G N) :=
  (isEmbedding_attachOldRealizationInclusion G N).comp
    (isEmbedding_inducedCliqueRealizationInclusion G N)

/-- A concrete homotopy to the apex whenever all image supports can be coned
inside `K`. This constructs the homotopy, rather than assuming nullhomotopy. -/
noncomputable def realizationConeHomotopy
    {V X : Type*} [DecidableEq V] [Finite V] [TopologicalSpace X]
    (K : AbstractSimplicialComplex V) (a : V)
    (f : C(X, geometricRealization K))
    (hcone : ∀ x, insert a (f x).1.weights.support ∈ K) :
    Homotopy f (ContinuousMap.const X (realizationVertex K a)) where
  toFun p := ⟨simplexCone p.1 (f p.2).1 a,
    (K.isRelLowerSet_faces (hcone p.2)).2
      (simplexCone_support_subset _ _ _) (StdSimplex.support_weights_nonempty _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hf : Continuous (fun x : X => (f x).1) :=
      continuous_subtype_val.comp f.continuous
    let q : unitInterval × X → unitInterval × StdSimplex ℝ V :=
      fun p => (p.1, (f p.2).1)
    have hq : Continuous q := continuous_fst.prodMk (hf.comp continuous_snd)
    change Continuous ((fun p : unitInterval × StdSimplex ℝ V => simplexCone p.1 p.2 a) ∘ q)
    exact (continuous_simplexCone a).comp hq
  map_zero_left x := by apply Subtype.ext; exact simplexCone_zero _ _
  map_one_left x := by apply Subtype.ext; exact simplexCone_one _ _

/-- Explicit contraction of the neighborhood inclusion *into the attached
space*. This is distinct from nullhomotopy of its inclusion into the old stage. -/
noncomputable def attachNeighborConeHomotopy {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) :
    Homotopy (attachNeighborRealizationInclusion G N)
      (ContinuousMap.const _ (realizationVertex (cliqueComplex (attachVertexGraph G N)) none)) :=
  realizationConeHomotopy _ none (attachNeighborRealizationInclusion G N) (by
    intro x
    rw [attachNeighborRealizationInclusion_val, StdSimplex.weights_map,
      Finsupp.support_mapDomain_of_nonneg x.1.nonneg]
    exact attachVertexGraph_cone_face G N x.1.weights.support x.2)

/-- The neighborhood map into the attached realization is always nullhomotopic. -/
theorem attachNeighborRealizationInclusion_nullhomotopic
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V) :
    (attachNeighborRealizationInclusion G N).Nullhomotopic :=
  ⟨_, ⟨attachNeighborConeHomotopy G N⟩⟩

/-- When the apex is adjacent to every old vertex, every face can be coned. -/
theorem attachVertexGraph_univ_cone_face {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (s : Finset (Option V))
    (hs : s ∈ cliqueComplex (attachVertexGraph G Set.univ)) :
    insert none s ∈ cliqueComplex (attachVertexGraph G Set.univ) := by
  rw [attachVertexGraph_face_iff] at hs ⊢
  refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
  · simpa using hs.2.1
  · simp

/-- Actual contraction of the full cone realization, also valid for an empty
old vertex type. -/
noncomputable def attachUniversalConeHomotopy
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) :
    Homotopy (ContinuousMap.id (geometricRealization (cliqueComplex (attachVertexGraph G Set.univ))))
      (ContinuousMap.const _
        (realizationVertex (cliqueComplex (attachVertexGraph G Set.univ)) none)) :=
  realizationConeHomotopy _ none (ContinuousMap.id _) (by
    intro x
    exact attachVertexGraph_univ_cone_face G x.1.weights.support x.2)

/-- A completed topological result with no model-family assumptions: the
realization of the graph cone over any finite graph is contractible. -/
theorem attachUniversalCone_contractible
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) :
    ContractibleSpace (geometricRealization (cliqueComplex (attachVertexGraph G Set.univ))) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  exact ⟨_, ⟨attachUniversalConeHomotopy G⟩⟩

end DaisyRips
