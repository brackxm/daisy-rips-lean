/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.ExampleMatroids
import DaisyRips.Matroid.CorankThree.Candidate
import DaisyRips.Matroid.GroundRipsModels
import DaisyRips.Certificates.Shared.WeightedTypeProfiles

open Finset Set
open scoped Matroid

namespace DaisyRips

/-- The cap-24 example with each of the ten simple dual points replaced by
three parallel elements. -/
noncomputable def matroidCapTwentyFourDual : Matroid (Fin 10 × Fin 3) :=
  matroidCapTwentyFourSimpleDual.comap Prod.fst

noncomputable section

open scoped Classical

private def copyFinset {α : Type*} (w : ℕ) (S : Finset α) : Finset (α × Fin w) :=
  S ×ˢ Finset.univ

private theorem coe_copyFinset {α : Type*} (w : ℕ) (S : Finset α) :
    (↑(copyFinset w S) : Set (α × Fin w)) = Prod.fst ⁻¹' (S : Set α) := by
  ext p
  simp [copyFinset]

private theorem fst_surjective {α : Type*} {w : ℕ} (hw : 0 < w) :
    Function.Surjective (Prod.fst : α × Fin w → α) :=
  fun a => ⟨(a, ⟨0, hw⟩), rfl⟩

private def copyEmbedding {α : Type*} {w : ℕ} (hw : 0 < w) : Finset α ↪ Finset (α × Fin w) :=
  ⟨copyFinset w, fun A B h => by
    apply Finset.coe_injective
    apply (fst_surjective hw).preimage_injective
    simpa only [← coe_copyFinset] using congrArg (fun S : Finset (α × Fin w) => (S : Set (α × Fin w))) h⟩

private theorem copyEmbedding_card {α : Type*} {w : ℕ} (hw : 0 < w) (A : Finset α) :
    (copyEmbedding hw A).card = A.card * w := by
  change (copyFinset w A).card = A.card * w
  simp [copyFinset, Finset.card_product]

private theorem comap_fst_rank {α : Type*} (N : Matroid α) {w : ℕ} (hw : 0 < w) :
    (N.comap (Prod.fst : α × Fin w → α)).eRank = N.eRank := by
  rw [← Matroid.eRk_ground, Matroid.eRk_comap, Matroid.comap_ground_eq,
    (fst_surjective hw).image_preimage, Matroid.eRk_ground]

private theorem comap_fst_loopless {α : Type*} (N : Matroid α) (hL : N.Loopless) (w : ℕ) :
    (N.comap (Prod.fst : α × Fin w → α)).Loopless := by
  constructor
  rw [← Matroid.closure_empty, Matroid.comap_closure_eq, Set.image_empty, Matroid.closure_empty,
    hL.loops_eq_empty, Set.preimage_empty]

private theorem rankFlats_comap_fst {α : Type*} [Fintype α] (N : Matroid α) {w : ℕ}
    (hw : 0 < w) (r : ℕ) :
    matroidRankFlatFinsets (N.comap (Prod.fst : α × Fin w → α)) r =
      (matroidRankFlatFinsets N r).map (copyEmbedding hw) := by
  let f : α × Fin w → α := Prod.fst
  let C := N.comap f
  have hsurj : Function.Surjective f := fst_surjective hw
  have hp (A : Finset α) :
      (copyEmbedding hw A : Set (α × Fin w)) = f ⁻¹' (A : Set α) :=
    coe_copyFinset w A
  have hf (A : Finset α) : C.IsFlat (copyEmbedding hw A : Set (α × Fin w)) ↔ N.IsFlat (A : Set α) := by
    rw [Matroid.isFlat_iff_closure_eq, Matroid.isFlat_iff_closure_eq, hp, Matroid.comap_closure_eq,
      hsurj.image_preimage, hsurj.preimage_injective.eq_iff]
  have hr (A : Finset α) : matroidFinsetRank C (copyEmbedding hw A) = matroidFinsetRank N A := by
    simp only [matroidFinsetRank, hp, C, Matroid.eRk_comap,
      hsurj.image_preimage]
  ext F
  rw [mem_matroidRankFlatFinsets, Finset.mem_map]
  constructor
  · rintro ⟨hF, hFr⟩
    let A := (N.closure (f '' (F : Set (α × Fin w)))).toFinset
    have he : copyEmbedding hw A = F := by
      apply Finset.coe_injective
      rw [hp, Set.coe_toFinset, ← Matroid.comap_closure_eq, hF.closure]
    refine ⟨A, (mem_matroidRankFlatFinsets N r A).mpr ⟨?_, ?_⟩, he⟩
    · exact (hf A).mp (he ▸ hF)
    · exact (hr A).symm.trans (he ▸ hFr)
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨hAf, hAr⟩ := (mem_matroidRankFlatFinsets N r A).mp hA
    exact ⟨(hf A).mpr hAf, (hr A).trans hAr⟩

private theorem groundFinset_eq_univ {α : Type*} [Fintype α] {N : Matroid α}
    (h : N.E = Set.univ) : N.E.toFinset = Finset.univ := by
  ext x
  simp [h]

private theorem loopFinset_eq_empty {α : Type*} [Fintype α] {N : Matroid α}
    (h : N.Loopless) : N.loops.toFinset = ∅ := by
  ext x
  simp

private def uniformLineCardValue (n a h : ℕ) : ℚ :=
  (h / a : ℕ) * matroidPointDifference n 0 a - matroidPointDifference n 0 h +
    ((2 : ℚ) ^ h - 1 - (h / a : ℕ) * ((2 : ℚ) ^ a - 1)) * ((n - h - 1).choose 3 : ℚ)

private theorem matroidLineClassMass_eq_card_of_loopless {α : Type*} [Fintype α]
    (N : Matroid α) (hL : N.Loopless) (H : Finset α) (hH : H ∈ matroidRankFlatFinsets N 2) :
    matroidLineClassMass N H = H.card := by
  have h := matroidFlat_card_eq_loops_add_parallelClasses N H
    ((mem_matroidRankFlatFinsets N 2 H).mp hH).1
  simpa only [matroidLineClassMass, loopFinset_eq_empty hL, Finset.card_empty, zero_add] using h.symm

private theorem loopless_rankThree_dual_sphereCount {α : Type} [Fintype α] [LinearOrder α]
    (N : Matroid α) (hr : N.eRank = 3) (hL : N.Loopless)
    {a : ℕ} (ha : 0 < a) (hA : ∀ P ∈ matroidRankFlatFinsets N 1, P.card = a) :
    (finiteMatroidSphereCount N✶ : ℚ) =
      matroidBooleanBeta N.E.toFinset.card - matroidFlatContribution N.E.toFinset.card 0 -
      (matroidRankFlatFinsets N 1).card * matroidPointDifference N.E.toFinset.card 0 a +
      ∑ H ∈ matroidRankFlatFinsets N 2, uniformLineCardValue N.E.toFinset.card a H.card := by
  have hClass (P : Finset α) (hP : P ∈ matroidRankFlatFinsets N 1) :
      (matroidParallelClassOfFlat N P).card = a := by
    simp only [matroidParallelClassOfFlat, loopFinset_eq_empty hL, Finset.sdiff_empty, hA P hP]
  have hs := matroidSphereCount_dual_rank_three_line_values N✶ (by simpa only [Matroid.dual_dual] using hr)
  rw [Matroid.dual_dual, Matroid.dual_ground, loopFinset_eq_empty hL, Finset.card_empty] at hs
  rw [finiteMatroidSphereCount_eq_explicit, hs]
  have hPoints :
      (∑ P ∈ matroidRankFlatFinsets N 1, matroidPointDifference N.E.toFinset.card 0
        (matroidParallelClassOfFlat N P).card) =
      (matroidRankFlatFinsets N 1).card * matroidPointDifference N.E.toFinset.card 0 a := by
    calc
      _ = ∑ P ∈ matroidRankFlatFinsets N 1, matroidPointDifference N.E.toFinset.card 0 a :=
        Finset.sum_congr rfl fun P hP => by rw [hClass P hP]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hPoints]
  congr 1
  apply Finset.sum_congr rfl
  intro H hH
  let U := matroidPointsOnLine N H
  have hU (P : Finset α) (hP : P ∈ U) :
      (matroidParallelClassOfFlat N P).card = a :=
    hClass P (matroidPointsOnLine_subset N H hP)
  have hmass : (∑ P ∈ U, (matroidParallelClassOfFlat N P).card) = H.card :=
    matroidLineClassMass_eq_card_of_loopless N hL H hH
  have hk : U.card = H.card / a := by
    rw [← hmass, Finset.sum_congr rfl hU, Finset.sum_const]
    simp [Nat.mul_div_cancel _ ha]
  unfold uniformLineCardValue
  change matroidWeightedLineValue _ _ U _ = _
  unfold matroidWeightedLineValue
  simp only [hmass, pow_zero, one_mul, Nat.sub_zero]
  have hw (f : ℕ → ℚ) : (∑ P ∈ U, f (matroidParallelClassOfFlat N P).card) = U.card * f a := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun P hP => by rw [hU P hP]
  rw [hw (matroidPointDifference _ _), hw (fun w => (2 : ℚ) ^ w - 1), hk]

end

noncomputable section

open scoped Classical

private theorem loopless_rankThree_dual_girth {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 3) (hL : N.Loopless) :
    matroidGirth N✶ =
      ((N.E.toFinset.card - (matroidRankFlatFinsets N 2).sup Finset.card : ℕ) : ℕ∞) := by
  have h := matroidGirth_dual_rank_three N✶ (by simpa only [Matroid.dual_dual] using hr)
  rw [Matroid.dual_dual, Matroid.dual_ground, loopFinset_eq_empty hL,
    Finset.card_empty, Nat.sub_zero] at h
  rw [h]
  congr 2
  exact Finset.sup_congr rfl fun H hH => matroidLineClassMass_eq_card_of_loopless N hL H hH

private theorem pointFlats_card_one_of_eq_singletons {α : Type*} [Fintype α] [DecidableEq α] (N : Matroid α)
    (h : matroidRankFlatFinsets N 1 = (Finset.univ : Finset α).image fun a => {a}) :
    (matroidRankFlatFinsets N 1).card = Fintype.card α ∧
      ∀ P ∈ matroidRankFlatFinsets N 1, P.card = 1 := by
  rw [h]
  constructor
  · rw [Finset.card_image_of_injective, Finset.card_univ]
    intro a b hab
    exact Finset.singleton_injective hab
  · intro P hP
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hP
    exact Finset.card_singleton a

/-- The dual Fano matroid has girth four. Its seven rank-two dual flats
are the three-point Fano lines. -/
theorem matroidFano_dual_girth : matroidGirth matroidFano✶ = 4 := by
  rw [loopless_rankThree_dual_girth matroidFano matroidFano_rank matroidFano_loopless,
    groundFinset_eq_univ matroidFano_ground, matroidFano_rankTwoFlats, Finset.card_univ,
    Fintype.card_fin]
  have hsup : matroidFanoLines.sup Finset.card = 3 := by decide +kernel
  rw [hsup]
  rfl

/-- The sphere count of the dual Fano matroid is 203. -/
theorem matroidFano_dual_sphereCount : finiteMatroidSphereCount matroidFano✶ = 203 := by
  have hp := pointFlats_card_one_of_eq_singletons matroidFano matroidFano_rankOneFlats
  have hs := loopless_rankThree_dual_sphereCount matroidFano matroidFano_rank matroidFano_loopless
    (by decide : 0 < (1 : ℕ)) hp.2
  rw [groundFinset_eq_univ matroidFano_ground, Finset.card_univ, hp.1, Fintype.card_fin,
    matroidFano_rankTwoFlats] at hs
  have hv : matroidBooleanBeta 7 - matroidFlatContribution 7 0 -
      (7 : ℚ) * matroidPointDifference 7 0 1 +
      ∑ H ∈ matroidFanoLines, uniformLineCardValue 7 1 H.card = 203 := by decide +kernel
  norm_num only [Nat.cast_ofNat] at hs
  rw [hv] at hs
  exact_mod_cast hs

private theorem corankThreeCandidate_finiteSphereValue (n g : ℕ) (hg : 1 ≤ g) (hn : g + 2 ≤ n) :
    (finiteMatroidSphereCount (matroidCorankThreeCandidate n g) : ℚ) = corankThreeCandidateValue n g := by
  let : LinearOrder (Fin (g + 2) ⊕ Fin (n - g - 2)) := finiteSumEnumerationOrder _ _
  rw [finiteMatroidSphereCount_eq_explicit]
  exact matroidCorankThreeCandidate_sphere_value n g hg hn

/-- The dual Fano gap over the uniform/free candidate attains the stated
cap-three relaxed gap. -/
theorem matroidFano_dual_candidateGap :
    (finiteMatroidSphereCount matroidFano✶ : ℚ) -
      (finiteMatroidSphereCount (matroidCorankThreeCandidate 7 4) : ℚ) =
      corankThreeCapThreeZ0 0 0 / 72 ∧
    (finiteMatroidSphereCount (matroidCorankThreeCandidate 7 4) : ℚ) = 165 := by
  rw [matroidFano_dual_sphereCount, corankThreeCandidate_finiteSphereValue 7 4 (by decide) (by decide)]
  constructor <;> decide +kernel

theorem matroidCapTwentyFourDual_ground : matroidCapTwentyFourDual.E = Set.univ := by
  rw [matroidCapTwentyFourDual, Matroid.comap_ground_eq, matroidCapTwentyFourSimpleDual_ground,
    Set.preimage_univ]

theorem matroidCapTwentyFourDual_rank : matroidCapTwentyFourDual.eRank = 3 :=
  (comap_fst_rank matroidCapTwentyFourSimpleDual (by decide : 0 < (3 : ℕ))).trans
    matroidCapTwentyFourSimpleDual_rank

theorem matroidCapTwentyFourDual_loopless : matroidCapTwentyFourDual.Loopless :=
  comap_fst_loopless matroidCapTwentyFourSimpleDual matroidCapTwentyFourSimpleDual_loopless 3

private theorem capTwentyFourDual_rankFlats (r : ℕ) :
    matroidRankFlatFinsets matroidCapTwentyFourDual r =
      (matroidRankFlatFinsets matroidCapTwentyFourSimpleDual r).map (copyEmbedding (by decide : 0 < (3 : ℕ))) :=
  rankFlats_comap_fst matroidCapTwentyFourSimpleDual (by decide) r

/-- The cap-24 dual has ten parallel classes of size three. -/
theorem matroidCapTwentyFourDual_points :
    (matroidRankFlatFinsets matroidCapTwentyFourDual 1).card = 10 ∧
      ∀ P ∈ matroidRankFlatFinsets matroidCapTwentyFourDual 1, P.card = 3 := by
  have hp := pointFlats_card_one_of_eq_singletons matroidCapTwentyFourSimpleDual
    matroidCapTwentyFourSimpleDual_rankOneFlats
  rw [capTwentyFourDual_rankFlats]
  refine ⟨(Finset.card_map _).trans hp.1, ?_⟩
  intro P hP
  obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hP
  rw [copyEmbedding_card, hp.2 A hA]

/-- The cap-24 dual lines are the full parallel expansions of its simple lines. -/
theorem matroidCapTwentyFourDual_lines :
    matroidRankFlatFinsets matroidCapTwentyFourDual 2 =
      matroidCapTwentyFourSimpleLines.image (fun H => H ×ˢ (Finset.univ : Finset (Fin 3))) := by
  rw [capTwentyFourDual_rankFlats, matroidCapTwentyFourSimpleDual_rankTwoFlats,
    Finset.map_eq_image]
  rfl

private theorem capTwentyFourDual_card : matroidCapTwentyFourDual.E.toFinset.card = 30 := by
  rw [groundFinset_eq_univ matroidCapTwentyFourDual_ground, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The largest dual line of the cap-24 example has mass 24. -/
theorem matroidCapTwentyFourDual_max_line_mass :
    (matroidRankFlatFinsets matroidCapTwentyFourDual 2).sup (matroidLineClassMass matroidCapTwentyFourDual) = 24 := by
  have h := Finset.sup_congr rfl (fun H hH =>
    matroidLineClassMass_eq_card_of_loopless matroidCapTwentyFourDual matroidCapTwentyFourDual_loopless H hH)
  rw [h, capTwentyFourDual_rankFlats, Finset.sup_map, matroidCapTwentyFourSimpleDual_rankTwoFlats]
  change matroidCapTwentyFourSimpleLines.sup (fun H => (copyEmbedding (by decide : 0 < (3 : ℕ)) H).card) = 24
  simp_rw [copyEmbedding_card]
  decide +kernel

/-- The primal matroid in the cap-24 example has rank 27 and girth six. -/
theorem matroidCapTwentyFour_primal_parameters :
    matroidCapTwentyFourDual✶.eRank = 27 ∧ matroidGirth matroidCapTwentyFourDual✶ = 6 := by
  constructor
  · have h := matroidRank_add_dual_rank matroidCapTwentyFourDual
    rw [capTwentyFourDual_card, matroidCapTwentyFourDual_rank] at h
    have hr : matroidCapTwentyFourDual✶.eRank.toNat = 27 := by
      change 3 + matroidCapTwentyFourDual✶.eRank.toNat = 30 at h
      omega
    rw [← matroidRank_natCast, hr]
    rfl
  · have h := matroidGirth_dual_rank_three matroidCapTwentyFourDual✶ (by
      simpa only [Matroid.dual_dual] using matroidCapTwentyFourDual_rank)
    rw [Matroid.dual_dual, Matroid.dual_ground, capTwentyFourDual_card,
      loopFinset_eq_empty matroidCapTwentyFourDual_loopless, Finset.card_empty,
      matroidCapTwentyFourDual_max_line_mass] at h
    exact h

private theorem capTwentyFour_sphereFormula :
    (finiteMatroidSphereCount matroidCapTwentyFourDual✶ : ℚ) =
      matroidBooleanBeta 30 - matroidFlatContribution 30 0 -
      (10 : ℚ) * matroidPointDifference 30 0 3 +
      ∑ H ∈ matroidCapTwentyFourSimpleLines, uniformLineCardValue 30 3 (H.card * 3) := by
  let : LinearOrder (Fin 10 × Fin 3) := (Fintype.equivFin (Fin 10 × Fin 3)).linearOrder
  have hs := loopless_rankThree_dual_sphereCount matroidCapTwentyFourDual matroidCapTwentyFourDual_rank
    matroidCapTwentyFourDual_loopless (by decide : 0 < (3 : ℕ)) matroidCapTwentyFourDual_points.2
  rw [capTwentyFourDual_card, matroidCapTwentyFourDual_points.1, capTwentyFourDual_rankFlats,
    Finset.sum_map, matroidCapTwentyFourSimpleDual_rankTwoFlats] at hs
  simpa only [copyEmbedding_card, Nat.cast_ofNat] using hs

/-- The actual sphere-count gap in the cap-24 example is positive. -/
theorem matroidCapTwentyFour_primal_candidateGap :
    (finiteMatroidSphereCount matroidCapTwentyFourDual✶ : ℚ) -
      (finiteMatroidSphereCount (matroidCorankThreeCandidate 30 6) : ℚ) = 189001765795 := by
  rw [capTwentyFour_sphereFormula, corankThreeCandidate_finiteSphereValue 30 6 (by decide) (by decide)]
  decide +kernel

private theorem capTwentyFour_primal_pairBaseline :
    matroidPairBaseline matroidCapTwentyFourDual✶ = corankThreeTypedPairBaseline 30 0 {3} (fun _ => 10) := by
  have ha (P : Finset (Fin 10 × Fin 3)) (hP : P ∈ matroidRankFlatFinsets matroidCapTwentyFourDual 1) :
      (matroidParallelClassOfFlat matroidCapTwentyFourDual P).card = 3 := by
    simp only [matroidParallelClassOfFlat, loopFinset_eq_empty matroidCapTwentyFourDual_loopless,
      Finset.sdiff_empty, matroidCapTwentyFourDual_points.2 P hP]
  have htype : matroidClassTypeCount matroidCapTwentyFourDual 3 = 10 := by
    rw [matroidClassTypeCount, weightedTypeCount, Finset.filter_true_of_mem ha, matroidCapTwentyFourDual_points.1]
  rw [matroidPairBaseline_types _ {3} (by
    simp only [Matroid.dual_dual, Finset.mem_singleton]
    exact ha), Matroid.dual_dual, Matroid.dual_ground, capTwentyFourDual_card,
    loopFinset_eq_empty matroidCapTwentyFourDual_loopless, Finset.card_empty]
  simp only [corankThreeTypedPairBaseline, weightedTypePairSum, Finset.sum_singleton, htype]

private def triangularLineCost (ones twos threes : ℕ) : ℚ :=
  24 * weightedProfileLineDelta 30 0 (ones + 2 * twos + 3 * threes) {1, 2, 3}
    (fun j => if j = 1 then ones else if j = 2 then twos else threes)

private def triangularSaving (ones twos threes : ℕ) : ℚ :=
  (ones.choose 2 : ℚ) * triangularLineCost 24 0 0 -
    ((24 : ℕ).choose 2 : ℚ) * triangularLineCost ones twos threes

private def capTwentyFourTriangularTriplePrice : ℚ :=
  let p11 := triangularSaving 22 1 0 / ((22 : ℕ).choose 2 : ℚ)
  let p13 := (triangularSaving 21 0 1 - ((21 : ℕ).choose 2 : ℚ) * p11) / 21
  triangularSaving 18 0 2 - ((18 : ℕ).choose 2 : ℚ) * p11 - 36 * p13

/-- The triangular price lower bound for ten weight-three points,
in normalized units. -/
def corankThreeCapTwentyFourTriangularGap : ℚ :=
  24 * (corankThreeTypedPairBaseline 30 0 {3} (fun _ => 10) - corankThreeCandidateValue 30 6) -
    capTwentyFourTriangularTriplePrice * ((10 : ℕ).choose 2 : ℚ) / ((24 : ℕ).choose 2 : ℚ)

/-- The old bound is strictly negative on the realizable cap-24 example. -/
theorem corankThreeCapTwentyFourTriangularGap_value :
    corankThreeCapTwentyFourTriangularGap = -518183498760 / 11 ∧
      corankThreeCapTwentyFourTriangularGap < 0 := by
  decide +kernel

/-- The normalized triangular price bound evaluated on the
actual cap-24 example and its uniform/free candidate. -/
theorem matroidCapTwentyFour_primal_triangularGap :
    24 * (matroidPairBaseline matroidCapTwentyFourDual✶ -
        (finiteMatroidSphereCount (matroidCorankThreeCandidate 30 6) : ℚ)) -
        (352259056569600 / 11 : ℚ) * 45 / 276 = -518183498760 / 11 := by
  have hp : capTwentyFourTriangularTriplePrice = 352259056569600 / 11 := by decide +kernel
  rw [capTwentyFour_primal_pairBaseline, corankThreeCandidate_finiteSphereValue 30 6 (by decide) (by decide),
    ← hp]
  exact corankThreeCapTwentyFourTriangularGap_value.1

end

end DaisyRips
