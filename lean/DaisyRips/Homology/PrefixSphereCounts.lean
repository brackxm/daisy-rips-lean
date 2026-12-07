/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.ReducedSingularHomology

open AlgebraicTopology CategoryTheory ContinuousMap Finset Set SimpleGraph
open scoped symmDiff

namespace DaisyRips

/-- Binary weights with the finite coordinate indices numbered from one. -/
def finiteBinaryWeight {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ (i.val + 1)

theorem finiteBinaryWeight_le_iff_colex_le {n : ℕ} (S T : Finset (Fin n)) :
    finiteBinaryWeight S ≤ finiteBinaryWeight T ↔ toColex S ≤ toColex T := by
  let f : Fin n → ℕ := fun i => i.val + 1
  have hf : StrictMono f := fun _ _ h => Nat.succ_lt_succ (Fin.val_strictMono h)
  have he (A : Finset (Fin n)) : binaryWeight (A.image f) = finiteBinaryWeight A :=
    Finset.sum_image (fun _ _ _ _ h => hf.injective h)
  rw [← he S, ← he T, binaryWeight_le_iff_colex_le, Finset.Colex.toColex_image_le_toColex_image hf]

theorem finiteBinaryWeight_lt_iff_colex_lt {n : ℕ} (S T : Finset (Fin n)) :
    finiteBinaryWeight S < finiteBinaryWeight T ↔ toColex S < toColex T := by
  simpa only [not_le] using not_congr (finiteBinaryWeight_le_iff_colex_le T S)

/-- Flipping a nonempty finite set decreases the weight exactly when its
greatest coordinate is in the original set. -/
theorem finiteBinaryWeight_flip_lt_iff_max_mem {n : ℕ} (S F : Finset (Fin n))
    (hF : F.Nonempty) :
    finiteBinaryWeight (S ∆ F) < finiteBinaryWeight S ↔ F.max' hF ∈ S := by
  rw [finiteBinaryWeight_lt_iff_colex_lt, ← hasTopIn_symmDiff_iff_colex_lt,
    symmDiff_symmDiff_self']
  constructor
  · rintro ⟨m, hm, hmS, hmMax⟩
    rwa [(Finset.max'_eq_iff _ _ _).mpr ⟨hm, hmMax⟩]
  · intro hm
    exact ⟨_, Finset.max'_mem _ _, hm, fun i hi => Finset.le_max' _ i hi⟩

/-- The actual simplicial link at a finite binary-weight prefix stage
is the clique complex of the auxiliary line graph. -/
noncomputable def finiteBinaryPrefixLinkIsoAuxLineClique {n : ℕ}
    {D : Set (Finset (Fin n))} {S : Finset (Fin n)}
    (hD : DownClosed D) (hS : S ∈ D) :
    AbstractComplexIso
      (vertexLink (scaleTwoRipsComplex {T | T ∈ D ∧ finiteBinaryWeight T ≤ finiteBinaryWeight S})
        ⟨S, hS, le_rfl⟩)
      (auxLineCliqueComplex D S) := by
  let e := scaleTwoPrefixLinkIsoEarlierLink
    (P := {T | T ∈ D ∧ finiteBinaryWeight T ≤ finiteBinaryWeight S})
    (fun T => and_congr_right (fun _ => finiteBinaryWeight_le_iff_colex_le T S)) hS
  let f := (lineGraphCliqueComplexIsoEarlierLink hD hS).symm
  refine ⟨e.toEquiv.trans f.toEquiv, fun A => ?_⟩
  change A.map (e.toEquiv.toEmbedding.trans f.toEquiv.toEmbedding) ∈ auxLineCliqueComplex D S ↔ _
  rw [← Finset.map_map, f.map_face_iff, e.map_face_iff]

/-- At every noninitial prefix stage, the link has a sphere model with the local multiplicity. -/
theorem scaleTwoPrefixLink_countedSphereModel {α : Type*} [LinearOrder α] [Fintype α]
    {D P : Set (Finset α)} {S : Finset α}
    (hP : ∀ T, T ∈ P ↔ T ∈ D ∧ toColex T ≤ toColex S)
    (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    Nonempty (geometricRealization
      (vertexLink (scaleTwoRipsComplex P) ⟨S, (hP S).mpr ⟨hS, le_rfl⟩⟩) ≃ₕ
      SphereBouquetTwo (explicitLocalSphereCount D S)) := by
  obtain ⟨e⟩ := earlierLink_countedSphereModel hD hS hne
  exact ⟨(realizationHomotopyEquivOfIso (scaleTwoPrefixLinkIsoEarlierLink hP hS)).trans e⟩

/-- The actual link at a stage of the literal finite binary-weight filtration. -/
theorem finiteBinaryPrefixLink_countedSphereModel {n : ℕ}
    {D : Set (Finset (Fin n))} {S : Finset (Fin n)}
    (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    Nonempty (geometricRealization
      (vertexLink (scaleTwoRipsComplex {T | T ∈ D ∧ finiteBinaryWeight T ≤ finiteBinaryWeight S})
        ⟨S, hS, le_rfl⟩) ≃ₕ SphereBouquetTwo (explicitLocalSphereCount D S)) :=
  scaleTwoPrefixLink_countedSphereModel
    (fun T => and_congr_right (fun _ => finiteBinaryWeight_le_iff_colex_le T S)) hD hS hne

/-- The number of spheres in any two-sphere bouquet model of a connected chordal
line-graph clique complex equals the root graph's two-skeleton Euler count. -/
theorem chordalLineGraph_sphereModel_count_eq_graphTwoEuler
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hc : G.Connected) (hch : IsChordal G) (he : G.edgeSet.Nonempty) {r : ℕ}
    (e : geometricRealization (cliqueComplex G.lineGraph) ≃ₕ SphereBouquetTwo r) :
    (r : ℤ) = graphTwoEuler G := by
  rw [sphereBouquetTwo_model_count_unique e (chordalLineGraph_countedSphereModel G hc hch he).some,
    graphTwoSphereCount, Int.toNat_of_nonneg (connectedChordal_graphTwoEuler_nonneg G hc hch)]

private theorem eligibleSwapCount_prefix {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S j : Finset α) (a : α) (hle : toColex j ≤ toColex S) :
    eligibleSwapCount {T | T ∈ D ∧ toColex T ≤ toColex S} j a = eligibleSwapCount D j a := by
  unfold eligibleSwapCount
  congr 1
  ext i
  simp only [mem_eligibleSwapIndices, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hi, hlt, hD, _⟩ => ⟨hi, hlt, hD⟩,
    fun ⟨hi, hlt, hD⟩ => ⟨hi, hlt, hD, (eligibleReplacement_colex_lt j a i hi hlt).le.trans hle⟩⟩

/-- Passing from the strict prefix to the prefix containing the next face adds
exactly that face's local sphere count in the original family. -/
theorem explicitGlobalSphereCount_colexPrefix_step {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hS : S ∈ D) :
    explicitGlobalSphereCount {T | T ∈ D ∧ toColex T ≤ toColex S} =
      explicitGlobalSphereCount {T | T ∈ D ∧ toColex T < toColex S} +
        explicitLocalSphereCount D S := by
  let P : Set (Finset α) := {T | T ∈ D ∧ toColex T ≤ toColex S}
  have hdel : {T | T ∈ P ∧ T ≠ S} = {T | T ∈ D ∧ toColex T < toColex S} := by
    ext T
    simp only [P, Set.mem_ofPred_eq, lt_iff_le_and_ne, toColex.injective.ne_iff, and_assoc]
  have hloc : explicitLocalSphereCount P S = explicitLocalSphereCount D S := by
    unfold explicitLocalSphereCount P
    simp_rw [eligibleSwapCount_prefix D S S _ le_rfl]
  rw [explicitGlobalSphereCount_delete_colex_greatest P S ⟨hS, le_rfl⟩ (fun _ hT => hT.2), hdel, hloc]

/-- The stepwise sphere count for the literal binary-weight filtration. -/
theorem explicitGlobalSphereCount_finiteBinaryPrefix_step {n : ℕ}
    {D : Set (Finset (Fin n))} {S : Finset (Fin n)} (hS : S ∈ D) :
    explicitGlobalSphereCount {T | T ∈ D ∧ finiteBinaryWeight T ≤ finiteBinaryWeight S} =
      explicitGlobalSphereCount {T | T ∈ D ∧ finiteBinaryWeight T < finiteBinaryWeight S} +
        explicitLocalSphereCount D S := by
  simpa only [Set.mem_ofPred_eq, finiteBinaryWeight_le_iff_colex_le,
    finiteBinaryWeight_lt_iff_colex_lt] using explicitGlobalSphereCount_colexPrefix_step hS

private theorem scaleTwoPrefixIntegralH3_finrank_step_of_mem_iff
    {α : Type} [LinearOrder α] [Fintype α] {D P Q : Set (Finset α)} {S : Finset α}
    (hP : ∀ T, T ∈ P ↔ T ∈ D ∧ toColex T ≤ toColex S)
    (hQ : ∀ T, T ∈ Q ↔ T ∈ D ∧ toColex T < toColex S)
    (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex P))) =
      Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex Q))) +
        Module.finrank ℤ (integralReducedSingularHomology 2
          (geometricRealization
            (vertexLink (scaleTwoRipsComplex P) ⟨S, (hP S).mpr ⟨hS, le_rfl⟩⟩))) := by
  have hPd : DownClosed P := fun A B hA hBA => by
    obtain ⟨hAD, hAL⟩ := (hP A).mp hA
    exact (hP B).mpr ⟨hD hAD hBA, (Finset.Colex.toColex_le_toColex_of_subset hBA).trans hAL⟩
  have hQd : DownClosed Q := fun A B hA hBA => by
    obtain ⟨hAD, hAL⟩ := (hQ A).mp hA
    exact (hQ B).mpr ⟨hD hAD hBA, (Finset.Colex.toColex_le_toColex_of_subset hBA).trans_lt hAL⟩
  have hQn : Q.Nonempty := ⟨∅, (hQ ∅).mpr ⟨hD hS (Finset.empty_subset _),
    lt_of_le_of_ne (Finset.Colex.toColex_le_toColex_of_subset (Finset.empty_subset _))
      (fun h => hne.ne_empty (toColex.injective h.symm))⟩⟩
  have hstep : explicitGlobalSphereCount P =
      explicitGlobalSphereCount Q + explicitLocalSphereCount D S := by
    rw [show P = {T | T ∈ D ∧ toColex T ≤ toColex S} from Set.ext hP,
      show Q = {T | T ∈ D ∧ toColex T < toColex S} from Set.ext hQ]
    exact explicitGlobalSphereCount_colexPrefix_step hS
  rw [scaleTwoRipsIntegralH3_finrank hPd ⟨S, (hP S).mpr ⟨hS, le_rfl⟩⟩,
    scaleTwoRipsIntegralH3_finrank hQd hQn, hstep]
  obtain ⟨e⟩ := scaleTwoPrefixLink_countedSphereModel hP hD hS hne
  let x := e.symm (sphereBouquetBasepoint 2 (explicitLocalSphereCount D S))
  let i := integralReducedSingularHomologyPositiveIso 2 (by decide) x ≪≫
    integralSingularHomologyIso 2 e ≪≫ sphereBouquetTwoIntegralH2Iso (explicitLocalSphereCount D S)
  rw [i.toLinearEquiv.finrank_eq]
  simp

/-- At each noninitial stage, the rank gained in integral H₃ is the reduced
integral H₂ rank of the actual attaching link. -/
theorem scaleTwoPrefixIntegralH3_finrank_step
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)} {S : Finset α}
    (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    let P : Set (Finset α) := {T | T ∈ D ∧ toColex T ≤ toColex S}
    let Q : Set (Finset α) := {T | T ∈ D ∧ toColex T < toColex S}
    Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex P))) =
      Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex Q))) +
        Module.finrank ℤ (integralReducedSingularHomology 2
          (geometricRealization (vertexLink (scaleTwoRipsComplex P) ⟨S, hS, le_rfl⟩))) := by
  intro P Q
  exact scaleTwoPrefixIntegralH3_finrank_step_of_mem_iff (fun _ => Iff.rfl) (fun _ => Iff.rfl) hD hS hne

/-- In the literal binary-weight filtration, the increase in integral H₃
rank equals the reduced H₂ rank of the actual attaching link. -/
theorem finiteBinaryPrefixIntegralH3_finrank_step {n : ℕ}
    {D : Set (Finset (Fin n))} {S : Finset (Fin n)}
    (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    let P : Set (Finset (Fin n)) := {T | T ∈ D ∧ finiteBinaryWeight T ≤ finiteBinaryWeight S}
    let Q : Set (Finset (Fin n)) := {T | T ∈ D ∧ finiteBinaryWeight T < finiteBinaryWeight S}
    Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex P))) =
      Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex Q))) +
        Module.finrank ℤ (integralReducedSingularHomology 2
          (geometricRealization (vertexLink (scaleTwoRipsComplex P) ⟨S, hS, le_rfl⟩))) := by
  intro P Q
  exact scaleTwoPrefixIntegralH3_finrank_step_of_mem_iff
    (fun T => and_congr_right (fun _ => finiteBinaryWeight_le_iff_colex_le T S))
    (fun T => and_congr_right (fun _ => finiteBinaryWeight_lt_iff_colex_lt T S))
    hD hS hne

end DaisyRips
