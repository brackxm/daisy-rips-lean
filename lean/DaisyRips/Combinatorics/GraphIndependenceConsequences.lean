/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.PolynomialModels
import DaisyRips.Homology.BouquetHomologyModels

open ContinuousMap Polynomial
open scoped Classical

namespace DaisyRips

private theorem graphIndependenceFamily_nonempty {α : Type*} (G : SimpleGraph α) :
    (graphIndependenceFamily G).Nonempty :=
  ⟨∅, by simp [graphIndependenceFamily]⟩

/-- The four moments determine the graph-independence Rips homotopy type. -/
theorem scaleTwoRips_graphIndependence_equiv_of_moments
    {α β : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (h : ∀ k ≤ 3, ((derivative^[k]) (faceEnumerator (graphIndependenceFamily G))).eval 1 =
      ((derivative^[k]) (faceEnumerator (graphIndependenceFamily H))).eval 1) :
    Nonempty (geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily G)) ≃ₕ
      geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily H))) := by
  have hc : explicitGlobalSphereCount (graphIndependenceFamily G) =
      explicitGlobalSphereCount (graphIndependenceFamily H) := by
    exact_mod_cast (show (explicitGlobalSphereCount (graphIndependenceFamily G) : ℚ) =
        explicitGlobalSphereCount (graphIndependenceFamily H) from by
      rw [explicitGlobalSphereCount_graphIndependence_eq_polynomial,
        explicitGlobalSphereCount_graphIndependence_eq_polynomial]
      unfold faceSpherePolynomialValue
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      have h3 := h 3 (by decide)
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h0 h1 h2 h3
      rw [h0, h1, h2, h3])
  obtain ⟨e⟩ := scaleTwoRips_countedSphereModel (graphIndependenceFamily_downClosed G)
    (graphIndependenceFamily_nonempty G)
  obtain ⟨f⟩ := scaleTwoRips_countedSphereModel (graphIndependenceFamily_downClosed H)
    (graphIndependenceFamily_nonempty H)
  rw [hc] at e
  exact ⟨e.trans f.symm⟩

theorem scaleTwoRips_graphIndependence_equiv_of_polynomial
    {α β : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (h : faceEnumerator (graphIndependenceFamily G) = faceEnumerator (graphIndependenceFamily H)) :
    Nonempty (geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily G)) ≃ₕ
      geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily H))) :=
  scaleTwoRips_graphIndependence_equiv_of_moments G H (fun _ _ => by rw [h])

theorem graphIndependenceSphereCount_ge_independentTriples
    {α : Type*} [LinearOrder α] [Fintype α] (G : SimpleGraph α) :
    ((graphIndependenceFamily G).toFinset.filter (fun S => S.card = 3)).card ≤
      explicitGlobalSphereCount (graphIndependenceFamily G) := by
  rw [Finset.card_filter, explicitGlobalSphereCount_graphIndependenceFamily, faceSizeSphereCount]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : S.card = 3 <;> simp [h]

theorem graphIndependenceSphereCount_eq_zero_iff
    {α : Type*} [LinearOrder α] [Fintype α] (G : SimpleGraph α) :
    explicitGlobalSphereCount (graphIndependenceFamily G) = 0 ↔ G.indepNum ≤ 2 := by
  rw [explicitGlobalSphereCount_graphIndependenceFamily, faceSizeSphereCount]
  constructor
  · intro h
    obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    have hm : S ∈ (graphIndependenceFamily G).toFinset :=
      Set.mem_toFinset.mpr hS.isIndepSet
    have hlo := Finset.single_le_sum (f := fun T : Finset α =>
      T.card.choose 3 + (T.card - 1).choose 3) (fun _ _ => Nat.zero_le _) hm
    rw [h] at hlo
    by_contra ht
    have hp : 0 < S.card.choose 3 := Nat.choose_pos (by rw [hS.card_eq]; omega)
    omega
  · intro h
    apply Finset.sum_eq_zero
    intro S hS
    have hi : G.IsIndepSet (S : Set α) := Set.mem_toFinset.mp hS
    have hcard := hi.card_le_indepNum
    rw [Nat.choose_eq_zero_of_lt (by omega : S.card < 3),
      Nat.choose_eq_zero_of_lt (by omega : S.card - 1 < 3), Nat.add_zero]

theorem scaleTwoRips_graphIndependence_contractible_iff
    {α : Type} [LinearOrder α] [Fintype α] (G : SimpleGraph α) :
    ContractibleSpace (geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily G))) ↔
      G.indepNum ≤ 2 := by
  rw [← graphIndependenceSphereCount_eq_zero_iff G]
  have hD := graphIndependenceFamily_downClosed G
  have hne := graphIndependenceFamily_nonempty G
  refine ⟨fun h => ?_, scaleTwoRips_contractible_of_count_zero hD hne⟩
  let := h
  have hr := scaleTwoRipsIntegralH3_rank hD hne
  rw [integralSingularHomology_rank_of_contractible 3 _ (by decide)] at hr
  exact_mod_cast hr.symm

end DaisyRips
