/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.SphereCountPolynomial

open Finset Polynomial

namespace DaisyRips

/-- The two lists of forbidden four-sets in the degree-four sharpness example.
False indexes the first list, and true indexes the second. -/
def degreeFourExampleNonfaces (second : Bool) : Finset (Finset (Fin 6)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 4}, if second then {0, 1, 3, 5} else {0, 1, 3, 4}}

private def degreeFourExampleFaces (second : Bool) : Finset (Finset (Fin 6)) :=
  Finset.univ.filter (fun S => ¬ ∃ C ∈ degreeFourExampleNonfaces second, C ⊆ S)

/-- The downset obtained by excluding supersets of the specified four-sets. -/
def degreeFourExample (second : Bool) : Set (Finset (Fin 6)) :=
  degreeFourExampleFaces second

open scoped Classical in
private theorem degreeFourExample_toFinset (second : Bool) :
    (degreeFourExample second).toFinset = degreeFourExampleFaces second := by
  ext S
  exact Set.mem_toFinset

theorem degreeFourExample_downClosed (second : Bool) : DownClosed (degreeFourExample second) := by
  intro S T hS hTS
  simp only [degreeFourExample, degreeFourExampleFaces, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and] at hS ⊢
  rintro ⟨C, hC, hCT⟩
  exact hS ⟨C, hC, hCT.trans hTS⟩

private theorem nonface_card (second : Bool) (C : Finset (Fin 6))
    (hC : C ∈ degreeFourExampleNonfaces second) : C.card = 4 := by
  cases second <;> simp [degreeFourExampleNonfaces] at hC <;> aesop

theorem degreeFourExample_minimalNonfaces (second : Bool) (C : Finset (Fin 6)) :
    IsMinimalNonface (degreeFourExample second) C ↔ C ∈ degreeFourExampleNonfaces second := by
  classical
  have hbad (T : Finset (Fin 6)) : T ∉ degreeFourExample second ↔
      ∃ U ∈ degreeFourExampleNonfaces second, U ⊆ T := by
    simp [degreeFourExample, degreeFourExampleFaces]
  unfold IsMinimalNonface
  constructor
  · intro hn
    obtain ⟨U, hU, hUC⟩ := (hbad C).mp hn.1
    have he : U = C := by
      by_contra hu
      exact (hbad U).mpr ⟨U, hU, Finset.Subset.rfl⟩
        (hn.2 U (ssubset_of_subset_of_ne hUC hu))
    simpa [he] using hU
  · intro hC
    refine ⟨(hbad C).mpr ⟨C, hC, Finset.Subset.rfl⟩, ?_⟩
    intro T hTC
    by_contra hT
    obtain ⟨U, hU, hUT⟩ := (hbad T).mp hT
    have hlo := Finset.card_le_card hUT
    have hhi := Finset.card_lt_card hTC
    rw [nonface_card second U hU, nonface_card second C hC] at *
    omega

private def commonFaceSizes : Multiset ℕ :=
  {0} + 6 • {1} + 15 • {2} + 20 • {3} + 12 • {4} + 2 • {5}

private theorem degreeFourExample_faceSizes (second : Bool) :
    (degreeFourExampleFaces second).val.map Finset.card = commonFaceSizes := by
  cases second <;> decide +kernel

/-- Both examples have face vector (1, 6, 15, 20, 12, 2, 0). -/
theorem degreeFourExample_faceEnumerator (second : Bool) :
    faceEnumerator (degreeFourExample second) =
      1 + 6 * X + 15 * X^2 + 20 * X^3 + 12 * X^4 + 2 * X^5 := by
  simp only [faceEnumerator, degreeFourExample_toFinset]
  change ((degreeFourExampleFaces second).val.map ((fun k : ℕ => (X : Polynomial ℚ)^k) ∘ Finset.card)).sum = _
  rw [← Multiset.map_map, degreeFourExample_faceSizes]
  simp only [commonFaceSizes, Multiset.nsmul_singleton, Multiset.map_add, Multiset.sum_add,
    Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_replicate, Multiset.sum_replicate,
    pow_zero, pow_one, nsmul_eq_mul, Nat.cast_ofNat]

theorem degreeFourExample_faceSizeSphereCount (second : Bool) :
    faceSizeSphereCount (degreeFourExample second) = 108 := by
  unfold faceSizeSphereCount
  rw [degreeFourExample_toFinset]
  cases second <;> decide +kernel

private def exampleThreeSwapObstructions (second : Bool) : ℕ :=
  let D := degreeFourExampleFaces second
  (((D ×ˢ Finset.univ).filter (fun p => p.2 ∉ p.1)).filter
    (fun p => insert p.2 p.1 ∉ D)).filter
      (fun p => (p.1.filter fun i => p.2 < i ∧ insert p.2 (p.1.erase i) ∈ D).card = 3)
    |>.card

/-- The two obstruction corrections are the exact counts of illegal
insertions admitting three eligible swaps. -/
theorem degreeFourExample_illegalInsertionObstructionCount (second : Bool) :
    illegalInsertionObstructionCount (degreeFourExample second) 3 =
      if second then 5 else 6 := by
  have h : exampleThreeSwapObstructions second = if second then 5 else 6 := by
    cases second <;> decide +kernel
  rw [← h]
  unfold illegalInsertionObstructionCount illegalInsertionPairs outsideInsertionPairs
  rw [degreeFourExample_toFinset]
  simp only [eligibleSwapCount, eligibleSwapIndices, exampleThreeSwapObstructions,
    degreeFourExample, Finset.mem_coe]

/-- The corrected counts are 114 and 113 although the face enumerators agree. -/
theorem degreeFourExample_sphereCount (second : Bool) :
    explicitGlobalSphereCount (degreeFourExample second) = if second then 113 else 114 := by
  have hmin : MinimalNonfaceSizeBound (degreeFourExample second) 4 :=
    fun C hC => (nonface_card second C ((degreeFourExample_minimalNonfaces second C).mp hC)).le
  rw [explicitGlobalSphereCount_eq_degree_four_of_minimal_nonfaces
      (degreeFourExample_downClosed second) hmin,
    degreeFourExample_faceSizeSphereCount, degreeFourExample_illegalInsertionObstructionCount]
  cases second <;> decide

end DaisyRips
