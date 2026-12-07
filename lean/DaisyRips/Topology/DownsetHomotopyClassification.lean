/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.BouquetHomologyModels
import DaisyRips.Combinatorics.DegreeFourSharpness
import DaisyRips.Combinatorics.SpacingGraph

open Polynomial ContinuousMap

namespace DaisyRips

/-- The nonemptiness hypothesis on a finite downset is exactly what permits
a bouquet model, including the zero-summand bouquet. -/
theorem scaleTwoRips_hasSphereBouquetThree_iff_nonempty
    {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)} (hD : DownClosed D) :
    (∃ b : ℕ, Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ SphereBouquetThree b)) ↔
      D.Nonempty := by
  constructor
  · rintro ⟨b, ⟨e⟩⟩
    obtain ⟨v, _⟩ := (e.symm (sphereBouquetBasepoint 3 b)).val.support_weights_nonempty
    exact ⟨v.val, v.prop⟩
  · intro hn
    exact ⟨explicitGlobalSphereCount D, scaleTwoRips_countedSphereModel hD hn⟩

/-- The empty family satisfies the degree-three minimal-nonface bound,
while its realization admits no three-sphere bouquet model. -/
theorem scaleTwoRips_empty_degreeThree_noSphereBouquet
    (α : Type*) [LinearOrder α] [Fintype α] :
    MinimalNonfaceSizeBound (∅ : Set (Finset α)) 3 ∧
      ¬ ∃ b : ℕ, Nonempty (geometricRealization (scaleTwoRipsComplex (∅ : Set (Finset α))) ≃ₕ
        SphereBouquetThree b) := by
  refine ⟨?_, ?_⟩
  · intro C hC
    have he : C = ∅ := by
      by_contra! h
      exact hC.2 ∅ (Finset.empty_ssubset.mpr h)
    simp [he]
  · have hd : DownClosed (∅ : Set (Finset α)) := fun _ _ h _ => h.elim
    rw [scaleTwoRips_hasSphereBouquetThree_iff_nonempty hd]
    exact Set.not_nonempty_empty

/-- The exact sphere count classifies the scale-two Rips homotopy type of
nonempty finite downsets. -/
theorem scaleTwoRips_equiv_iff_sphereCount_eq
    {α β : Type} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β]
    {D : Set (Finset α)} {E : Set (Finset β)}
    (hD : DownClosed D) (hneD : D.Nonempty) (hE : DownClosed E) (hneE : E.Nonempty) :
    Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ
      geometricRealization (scaleTwoRipsComplex E)) ↔
        explicitGlobalSphereCount D = explicitGlobalSphereCount E := by
  constructor
  · rintro ⟨e⟩
    exact scaleTwoRipsSphereModel_count_unique hE hneE
      (e.symm.trans (scaleTwoRips_countedSphereModel hD hneD).some)
  · intro hb
    obtain ⟨e⟩ := scaleTwoRips_countedSphereModel hD hneD
    obtain ⟨f⟩ := scaleTwoRips_countedSphereModel hE hneE
    rw [hb] at e
    exact ⟨e.trans f.symm⟩

open scoped Classical in
/-- For nonempty downsets whose minimal nonfaces have size at most three,
equal face-size distributions give homotopy equivalent Rips realizations. -/
theorem scaleTwoRips_degreeThree_equiv_of_faceCounts_eq
    {α β : Type} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β]
    {D : Set (Finset α)} {E : Set (Finset β)}
    (hD : DownClosed D) (hneD : D.Nonempty) (hminD : MinimalNonfaceSizeBound D 3)
    (hE : DownClosed E) (hneE : E.Nonempty) (hminE : MinimalNonfaceSizeBound E 3)
    (h : ∀ k : ℕ, (D.toFinset.filter (fun S => S.card = k)).card =
      (E.toFinset.filter (fun S => S.card = k)).card) :
    Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ
      geometricRealization (scaleTwoRipsComplex E)) := by
  have hpoly : faceEnumerator D = faceEnumerator E := by
    ext k
    rw [faceEnumerator_coeff_card, faceEnumerator_coeff_card, h k]
  apply (scaleTwoRips_equiv_iff_sphereCount_eq hD hneD hE hneE).mpr
  exact_mod_cast (show (explicitGlobalSphereCount D : ℚ) = explicitGlobalSphereCount E from by
    rw [explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_three hD hneD hminD,
      explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_three hE hneE hminE, hpoly])

/-- With the face enumerator fixed, the degree-four obstruction count
classifies the scale-two homotopy type in the degree-four case. -/
theorem scaleTwoRips_degreeFour_equiv_iff_of_faceEnumerator_eq
    {α β : Type} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β]
    {D : Set (Finset α)} {E : Set (Finset β)}
    (hD : DownClosed D) (hneD : D.Nonempty) (hminD : MinimalNonfaceSizeBound D 4)
    (hE : DownClosed E) (hneE : E.Nonempty) (hminE : MinimalNonfaceSizeBound E 4)
    (h : faceEnumerator D = faceEnumerator E) :
    Nonempty (geometricRealization (scaleTwoRipsComplex D) ≃ₕ
      geometricRealization (scaleTwoRipsComplex E)) ↔
        illegalInsertionObstructionCount D 3 = illegalInsertionObstructionCount E 3 := by
  rw [scaleTwoRips_equiv_iff_sphereCount_eq hD hneD hE hneE]
  have hd := explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_four hD hneD hminD
  have he := explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_four hE hneE hminE
  constructor
  · intro hb
    have hc : (explicitGlobalSphereCount D : ℚ) = explicitGlobalSphereCount E := by exact_mod_cast hb
    rw [hd, he, h] at hc
    exact_mod_cast add_left_cancel hc
  · intro hcorr
    exact_mod_cast (show (explicitGlobalSphereCount D : ℚ) = explicitGlobalSphereCount E from by
      rw [hd, he, h, hcorr])

/-- The degree-four examples have identical face enumerators
and distinct Rips homotopy types. -/
theorem degreeFourExamples_sameEnumerator_distinctRipsTypes :
    faceEnumerator (degreeFourExample false) = faceEnumerator (degreeFourExample true) ∧
    ¬ Nonempty (geometricRealization (scaleTwoRipsComplex (degreeFourExample false)) ≃ₕ
      geometricRealization (scaleTwoRipsComplex (degreeFourExample true))) := by
  have hn (second : Bool) : (degreeFourExample second).Nonempty := by
    refine ⟨∅, ?_⟩
    change ∅ ∈ (Finset.univ.filter fun S : Finset (Fin 6) =>
      ¬ ∃ C ∈ degreeFourExampleNonfaces second, C ⊆ S)
    cases second <;> decide
  constructor
  · rw [degreeFourExample_faceEnumerator, degreeFourExample_faceEnumerator]
  · rw [scaleTwoRips_equiv_iff_sphereCount_eq (degreeFourExample_downClosed false) (hn false)
      (degreeFourExample_downClosed true) (hn true), degreeFourExample_sphereCount, degreeFourExample_sphereCount]
    decide

end DaisyRips
