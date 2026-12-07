/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.StarConeTopology

open ContinuousMap Convexity

namespace DaisyRips

/-- A finite stochastic matrix acts on actual barycentric coordinates. -/
noncomputable def simplexBarycentricMap {I J : Type*} [Fintype I] [Fintype J]
    (m : I → StdSimplex ℝ J) (x : StdSimplex ℝ I) : StdSimplex ℝ J := by
  classical
  refine ⟨Finsupp.equivFunOnFinite.symm (fun j => ∑ i, x.weights i * (m i).weights j), ?_, ?_⟩
  · intro j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (x.nonneg i) ((m i).nonneg j))
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ j, ∑ i, x.weights i * (m i).weights j) = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one]
    exact x.total_of_fintype

@[simp] theorem simplexBarycentricMap_weights {I J : Type*} [Fintype I] [Fintype J]
    (m : I → StdSimplex ℝ J) (x : StdSimplex ℝ I) (j : J) :
    (simplexBarycentricMap m x).weights j = ∑ i, x.weights i * (m i).weights j := rfl

theorem continuous_simplexBarycentricMap {I J : Type*} [Fintype I] [Fintype J]
    (m : I → StdSimplex ℝ J) : Continuous (simplexBarycentricMap m) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ J).continuous_iff.mpr
  apply continuous_pi
  intro j
  exact continuous_finsetSum Finset.univ (fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i).mul continuous_const)

/-- Continuous affine extension of prescribed probability distributions at vertices. -/
noncomputable def simplexBarycentricContinuousMap {I J : Type*} [Fintype I] [Fintype J]
    (m : I → StdSimplex ℝ J) : C(StdSimplex ℝ I, StdSimplex ℝ J) :=
  ⟨simplexBarycentricMap m, continuous_simplexBarycentricMap m⟩

@[simp] theorem simplexBarycentricMap_single {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (m : I → StdSimplex ℝ J) (i : I) :
    simplexBarycentricMap m (StdSimplex.single i) = m i := by
  apply StdSimplex.ext
  ext j
  simp [simplexBarycentricMap_weights, StdSimplex.weights_single, Finsupp.single_apply]

/-- An output coordinate can be positive only when an active source vertex
assigns positive mass to that coordinate. -/
theorem simplexBarycentricMap_support {I J : Type*} [Fintype I] [Fintype J]
    (m : I → StdSimplex ℝ J) (x : StdSimplex ℝ I) {j : J}
    (hj : j ∈ (simplexBarycentricMap m x).weights.support) :
    ∃ i ∈ x.weights.support, j ∈ (m i).weights.support := by
  classical
  by_contra h
  push Not at h
  apply (Finsupp.mem_support_iff.mp hj)
  rw [simplexBarycentricMap_weights]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ x.weights.support
  · rw [Finsupp.notMem_support_iff.mp (h i hi), mul_zero]
  · rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

/-- Stochastic extension respects any support-closed target complex when
its vertex images jointly lie in a face on each actual source face. -/
noncomputable def realizationBarycentricMap {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (K : AbstractSimplicialComplex I) (L : AbstractSimplicialComplex J)
    (m : I → StdSimplex ℝ J)
    (hm : ∀ S ∈ K, ∃ T ∈ L, ∀ i ∈ S, (m i).weights.support ⊆ T) :
    C(geometricRealization K, geometricRealization L) := by
  refine ⟨fun x => ⟨simplexBarycentricMap m x.1, ?_⟩, ?_⟩
  · obtain ⟨T,hT,hsub⟩ := hm x.1.weights.support x.2
    apply (L.isRelLowerSet_faces hT).2 _ (simplexBarycentricMap m x.1).support_weights_nonempty
    intro j hj
    obtain ⟨i,hi,hij⟩ := simplexBarycentricMap_support m x.1 hj
    exact hsub i hi hij
  · exact ((continuous_simplexBarycentricMap m).comp continuous_subtype_val).subtype_mk _

/-- Barycentric extension commutes with relabeling its source vertices. -/
theorem simplexBarycentricMap_map {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J) (m : J → StdSimplex ℝ K) (x : StdSimplex ℝ I) :
    simplexBarycentricMap m (StdSimplex.map f x) =
      simplexBarycentricMap (fun i => m (f i)) x := by
  classical
  apply StdSimplex.ext
  ext k
  rw [simplexBarycentricMap_weights,simplexBarycentricMap_weights]
  change (∑ j,(x.weights.mapDomain f) j * (m j).weights k)=_
  rw [← Finsupp.sum_fintype (x.weights.mapDomain f) (fun j r => r * (m j).weights k) (by simp),
    Finsupp.sum_mapDomain_index]
  · rw [Finsupp.sum_fintype _ _ (by simp)]
  · simp
  · intro j a b
    exact add_mul a b _

/-- Composition is multiplication of the two finite stochastic matrices. -/
theorem simplexBarycentricMap_comp {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (m : I → StdSimplex ℝ J) (n : J → StdSimplex ℝ K) (x : StdSimplex ℝ I) :
    simplexBarycentricMap n (simplexBarycentricMap m x) =
      simplexBarycentricMap (fun i => simplexBarycentricMap n (m i)) x := by
  classical
  apply StdSimplex.ext
  ext k
  simp only [simplexBarycentricMap_weights]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The stochastic map preserves the actual affine homotopies used for gluing. -/
theorem simplexBarycentricMap_segment {I J : Type*} [Fintype I] [Fintype J]
    (m : I → StdSimplex ℝ J) (t : unitInterval) (x y : StdSimplex ℝ I) :
    simplexBarycentricMap m (simplexSegment t x y)=
      simplexSegment t (simplexBarycentricMap m x) (simplexBarycentricMap m y) := by
  classical
  apply StdSimplex.ext
  ext j
  simp only [simplexBarycentricMap_weights,simplexSegment,StdSimplex.weights_convexCombPair,
    Finsupp.coe_add,Pi.add_apply,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul]
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]

end DaisyRips
