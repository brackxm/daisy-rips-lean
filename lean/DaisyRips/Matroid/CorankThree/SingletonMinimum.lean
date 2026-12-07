/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.SmallCaps
import DaisyRips.Certificates.Shared.SingletonLineDensity

open Finset
open scoped Classical Matroid
namespace DaisyRips
noncomputable section
private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) := finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) := (finiteSumEnumerationOrder α β).toDecidableEq

/-- Actual singleton classes count the nonloop ground elements. -/
theorem matroidRankOneFlatCount_singletons {α : Type*} [Fintype α]
    (N : Matroid α) (hone : ∀ P∈matroidRankFlatFinsets N 1,(matroidParallelClassOfFlat N P).card=1) :
    (matroidRankFlatFinsets N 1).card=N.E.toFinset.card-N.loops.toFinset.card := by
  have h:=matroidParallelClassSizeParts_sum N
  change (∑ P∈matroidRankFlatFinsets N 1,(matroidParallelClassOfFlat N P).card)=_ at h
  rw [Finset.sum_congr rfl hone] at h
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using h

theorem matroidPairBaseline_singletons {α : Type*} [Fintype α]
    (M : Matroid α) (hone : ∀ P∈matroidRankFlatFinsets M✶ 1,(matroidParallelClassOfFlat M✶ P).card=1) :
    matroidPairBaseline M=corankThreePairProfileValue M.E.toFinset.card M✶.loops.toFinset.card
      (M.E.toFinset.card-M✶.loops.toFinset.card) 0 0 := by
  have hpos P (hP : P∈matroidRankFlatFinsets M✶ 1) :
      1≤(matroidParallelClassOfFlat M✶ P).card ∧ (matroidParallelClassOfFlat M✶ P).card≤3 := by rw [hone P hP];norm_num
  have htype (j : ℕ) : matroidClassTypeCount M✶ j=
      if j=1 then (matroidRankFlatFinsets M✶ 1).card else 0 := by
    unfold matroidClassTypeCount weightedTypeCount
    by_cases hj : j=1
    · rw [hj,ite_eq_left rfl,Finset.filter_eq_self.mpr hone]
    · rw [ite_eq_right hj]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro P hP
      obtain ⟨hP,he⟩:=Finset.mem_filter.mp hP
      exact hj (he.symm.trans (hone P hP))
  have hcard:=matroidRankOneFlatCount_singletons M✶ hone
  have hground : M✶.E.toFinset=M.E.toFinset := Set.toFinset_congr M.dual_ground
  rw [hground] at hcard
  rw [matroidPairBaseline,finset_sum_three_types _ _ hpos,weightedPairValue_sum_three_types _ _ _ _ hpos]
  change corankThreePairProfileValue _ _ (matroidClassTypeCount M✶ 1) (matroidClassTypeCount M✶ 2)
    (matroidClassTypeCount M✶ 3)=_
  rw [htype 1,htype 2,htype 3]
  norm_num only [ite_true,ite_false]
  rw [hcard]

theorem matroidAllLinePairs_card {α : Type*} [Fintype α] (N : Matroid α) :
    (∑ H∈matroidRankFlatFinsets N 2,(matroidPointsOnLine N H).card.choose 2)=
      (matroidRankFlatFinsets N 1).card.choose 2 := by
  simpa only [matroidPointsOnLine_inter] using
    matroidSelectedLinePairs_card N (matroidRankFlatFinsets N 1) (Finset.Subset.refl _)

/-- The closed expression for the singleton pair baseline. -/
theorem matroidPairBaseline_singletons_eq_closedForm {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3)
    (hone : ∀ P ∈ matroidRankFlatFinsets M✶ 1, (matroidParallelClassOfFlat M✶ P).card = 1) :
    let n := M.E.toFinset.card
    let ell := M✶.loops.toFinset.card
    let m := n - ell
    matroidPairBaseline M =
      matroidBooleanBeta n - (m.choose 2 : ℚ) * matroidFlatContribution n (ell + 2) +
        (m : ℚ) * ((m : ℚ) - 2) * matroidFlatContribution n (ell + 1) -
        ((m - 1).choose 2 : ℚ) * matroidFlatContribution n ell +
        (2 : ℚ)^ell * (m.choose 2 : ℚ) * ((m - 3).choose 3 : ℚ) := by
  let n := M.E.toFinset.card
  let ell := M✶.loops.toFinset.card
  let m := n - ell
  have : M✶.RankPos := by
    by_contra h
    have hz := Matroid.eRank_eq_zero_iff.mpr (Matroid.not_rankPos_iff.mp h)
    rw [hr] at hz
    norm_num at hz
  obtain ⟨e, he⟩ := M✶.exists_isNonloop
  have hg : M✶.loops.toFinset ⊆ M✶.E.toFinset :=
    fun _ hx => Set.mem_toFinset.mpr (M✶.loops_subset_ground (Set.mem_toFinset.mp hx))
  have heG : e ∈ M✶.E.toFinset := Set.mem_toFinset.mpr he.mem_ground
  have heL : e ∉ M✶.loops.toFinset := fun h =>
    he.not_isLoop (Set.mem_toFinset.mp h)
  have hl : ell < n := by
    have hlt : M✶.loops.toFinset.card < M✶.E.toFinset.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hg, fun h => heL (h.symm ▸ heG)⟩)
    rw [Matroid.dual_ground] at hlt
    exact hlt
  have hm : 1 ≤ m := by dsimp only [m]; omega
  dsimp only
  rw [matroidPairBaseline_singletons M hone]
  change corankThreePairProfileValue n ell m 0 0 =
    matroidBooleanBeta n - (m.choose 2 : ℚ) * matroidFlatContribution n (ell + 2) +
      (m : ℚ) * ((m : ℚ) - 2) * matroidFlatContribution n (ell + 1) -
      ((m - 1).choose 2 : ℚ) * matroidFlatContribution n ell +
      (2 : ℚ)^ell * (m.choose 2 : ℚ) * ((m - 3).choose 3 : ℚ)
  rw [candidateChooseTwoCast m, candidateChooseTwoCast (m - 1), Nat.cast_sub hm, Nat.cast_one]
  simp only [corankThreePairProfileValue, Nat.cast_zero, zero_mul, mul_zero, add_zero,
    weightedPointPairValue, matroidPointDifference, pow_one, Nat.reduceAdd,
    show (2 : ℚ) - 1 = 1 by norm_num, mul_one, Nat.sub_sub]
  rw [show n - (ell + 1 + 1 + 1) = m - 3 by dsimp only [m]; omega]
  ring

/-- The singleton replacement cost in terms of `matroidFlatContribution`. -/
theorem singletonLineDelta_eq_closedForm (n ell k : ℕ) (hk : 2 ≤ k) :
    singletonLineDelta n ell k =
      -matroidFlatContribution n (ell + k) +
        (k.choose 2 : ℚ) * matroidFlatContribution n (ell + 2) -
        (k : ℚ) * ((k : ℚ) - 2) * matroidFlatContribution n (ell + 1) +
        ((k - 1).choose 2 : ℚ) * matroidFlatContribution n ell +
        (2 : ℚ)^ell * (((2 : ℚ)^k - (k : ℚ) - 1) * ((n - ell - k - 1).choose 3 : ℚ) -
          (k.choose 2 : ℚ) * ((n - ell - 3).choose 3 : ℚ)) := by
  rw [candidateChooseTwoCast k, candidateChooseTwoCast (k - 1),
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  simp only [singletonLineDelta, candidateChooseTwoCast k, weightedPointPairValue,
    matroidPointDifference, Nat.reduceAdd, pow_one, show (2 : ℚ) - 1 = 1 by norm_num, mul_one]
  rw [show n - ell - 1 - 1 - 1 = n - ell - 3 by omega]
  ring

/-- Apply the exact line replacement identity to singleton dual classes.
Two-point lines have zero cost. -/
theorem matroidSphereCount_corank_three_singletons_eq_lineSum {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3)
    (hone : ∀ P ∈ matroidRankFlatFinsets M✶ 1, (matroidParallelClassOfFlat M✶ P).card = 1) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      matroidPairBaseline M + ∑ H ∈ matroidRankFlatFinsets M✶ 2,
        singletonLineDelta M.E.toFinset.card M✶.loops.toFinset.card
          (matroidPointsOnLine M✶ H).card := by
  rw [matroidSphereCount_dual_rank_three_weighted_line_replacement M hr]
  congr 1
  exact Finset.sum_congr rfl fun H _ => matroidWeightedLineDelta_singletons _ _ _ _
    (fun P hP => hone P (matroidPointsOnLine_subset M✶ H hP))

/-- The minimum of zero and the long-line costs per pair up to the cap.
Including zero gives the value zero even when there are no long lines. -/
def corankThreeSingletonPairDensity (n ell A : ℕ) : ℚ :=
  (insert 0 ((Finset.Icc 3 A).image
    (fun k => singletonLineDelta n ell k / (k.choose 2 : ℚ)))).min' (by simp)

theorem corankThreeSingletonPairDensity_le_line (n ell A k : ℕ) (hk : 2 ≤ k) (hkA : k ≤ A) :
    corankThreeSingletonPairDensity n ell A ≤ singletonLineDelta n ell k / (k.choose 2 : ℚ) := by
  unfold corankThreeSingletonPairDensity
  apply Finset.min'_le
  by_cases h : k = 2
  · simp [h, singletonLineDelta_two]
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, hkA⟩))

/-- The relaxed bound from the full pair budget for singleton
dual classes. It applies at the actual cap and requires no girth bound. -/
theorem matroidSphereCount_corank_three_singletons_pairDensity_lower {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3)
    (hone : ∀ P ∈ matroidRankFlatFinsets M✶ 1, (matroidParallelClassOfFlat M✶ P).card = 1) :
    let n := M.E.toFinset.card
    let ell := M✶.loops.toFinset.card
    let A := (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
    matroidPairBaseline M + ((n - ell).choose 2 : ℚ) * corankThreeSingletonPairDensity n ell A ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) := by
  let n := M.E.toFinset.card
  let ell := M✶.loops.toFinset.card
  let A := (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
  let rho := corankThreeSingletonPairDensity n ell A
  let a := fun P => (matroidParallelClassOfFlat M✶ P).card
  have hline (H : Finset α) (hH : H ∈ matroidRankFlatFinsets M✶ 2) :
      ((matroidPointsOnLine M✶ H).card.choose 2 : ℚ) * rho ≤
        singletonLineDelta n ell (matroidPointsOnLine M✶ H).card := by
    let k := (matroidPointsOnLine M✶ H).card
    have hk : 2 ≤ k := matroidPointsOnLine_card_ge_two M✶ H hH
    have hs (P) (hP : P ∈ matroidPointsOnLine M✶ H) : a P = 1 :=
      hone P (matroidPointsOnLine_subset M✶ H hP)
    have hmass : matroidLineClassMass M✶ H = k := by
      change (∑ P ∈ matroidPointsOnLine M✶ H, a P) = k
      rw [Finset.sum_congr rfl hs]
      simp [k]
    have hkA : k ≤ A := hmass ▸ Finset.le_sup (f := matroidLineClassMass M✶) hH
    simpa only [k, mul_comm] using
      (le_div_iff₀ (singletonPairCount_pos k hk)).mp
        (corankThreeSingletonPairDensity_le_line n ell A k hk hkA)
  have hsum := Finset.sum_le_sum hline
  rw [← Finset.sum_mul, ← Nat.cast_sum, matroidAllLinePairs_card] at hsum
  rw [matroidRankOneFlatCount_singletons M✶ hone, Matroid.dual_ground] at hsum
  dsimp only
  rw [matroidSphereCount_corank_three_singletons_eq_lineSum M hr hone]
  exact add_le_add le_rfl hsum

/-- The all-cap singleton-dual strict comparison is derived from the actual
pair budget and proved density/gap certificates, with no target bound premise. -/
theorem matroidSphereCount_corank_three_singletons_reference_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 4≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hone : ∀ P∈matroidRankFlatFinsets M✶ 1,(matroidParallelClassOfFlat M✶ P).card=1)
    (hA : 3≤(matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)) :
    corankThreeCandidateValue M.E.toFinset.card g<
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
  let A:=(matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
  obtain ⟨hge,hn⟩:=matroidCorankThree_actual_cap_data M hr g hgir
  change M.E.toFinset.card=M✶.loops.toFinset.card+g+A at hn
  have hpointcard : (matroidRankFlatFinsets M✶ 1).card=g+A := by
    have h:=matroidRankOneFlatCount_singletons M✶ hone
    have hground : M✶.E.toFinset=M.E.toFinset := Set.toFinset_congr M.dual_ground
    rw [hground] at h
    omega
  have hmass H : matroidLineClassMass M✶ H=(matroidPointsOnLine M✶ H).card := by
    change (∑ P∈matroidPointsOnLine M✶ H,(matroidParallelClassOfFlat M✶ P).card)=_
    rw [Finset.sum_congr rfl (fun P hP=>hone P (matroidPointsOnLine_subset M✶ H hP))]
    simp
  let delta:=fun H=>matroidWeightedLineDelta M.E.toFinset.card M✶.loops.toFinset.card
    (matroidPointsOnLine M✶ H) (fun P=>(matroidParallelClassOfFlat M✶ P).card)
  have hcost H : delta H=singletonLineDelta M.E.toFinset.card M✶.loops.toFinset.card
      (matroidPointsOnLine M✶ H).card :=
    matroidWeightedLineDelta_singletons _ _ _ _ (fun P hP=>hone P (matroidPointsOnLine_subset M✶ H hP))
  have hlocal H (hH : H∈matroidRankFlatFinsets M✶ 2) :
      ((matroidPointsOnLine M✶ H).card.choose 2:ℚ)*singletonLineDelta M.E.toFinset.card M✶.loops.toFinset.card A ≤
        (A.choose 2:ℚ)*delta H := by
    have hk:=matroidPointsOnLine_card_ge_two M✶ H hH
    have hkA : (matroidPointsOnLine M✶ H).card≤A := by
      rw [←hmass H]
      exact Finset.le_sup hH
    have hd:=singletonLineDelta_density_mono M.E.toFinset.card M✶.loops.toFinset.card
      (matroidPointsOnLine M✶ H).card A hk hkA (by omega)
    rw [div_le_div_iff₀ (singletonPairCount_pos A (by omega)) (singletonPairCount_pos _ hk)] at hd
    rw [hcost H]
    simpa only [mul_comm] using hd
  have hsum:=Finset.sum_le_sum hlocal
  rw [←Finset.sum_mul,←Finset.mul_sum] at hsum
  have hpairs:=congrArg (fun k:ℕ=>(k:ℚ)) (matroidAllLinePairs_card M✶)
  simp only [Nat.cast_sum] at hpairs
  rw [hpointcard] at hpairs
  rw [hpairs,candidateChooseTwoCast,candidateChooseTwoCast] at hsum
  have he:=matroidSphereCount_dual_rank_three_weighted_line_replacement M hr
  change (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ)=
    matroidPairBaseline M+∑ H∈matroidRankFlatFinsets M✶ 2,delta H at he
  have hbase : matroidPairBaseline M=corankThreePairProfileValue M.E.toFinset.card M✶.loops.toFinset.card (g+A) 0 0 := by
    rw [matroidPairBaseline_singletons M hone]
    congr 1
    omega
  rw [hbase] at he
  have hgap:=singletonCandidate_scaled_gap_pos M.E.toFinset.card M✶.loops.toFinset.card g A hg hA hn
  have hscaled : (A:ℚ)*((A:ℚ)-1)*
      ((explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ)-corankThreeCandidateValue M.E.toFinset.card g)=
      (A:ℚ)*((A:ℚ)-1)*(corankThreePairProfileValue M.E.toFinset.card M✶.loops.toFinset.card (g+A) 0 0-
        corankThreeCandidateValue M.E.toFinset.card g)+
      (A:ℚ)*((A:ℚ)-1)*(∑ H∈matroidRankFlatFinsets M✶ 2,delta H) := by rw [he];ring
  have hAq : (1:ℚ)<A := by exact_mod_cast (show 1<A by omega)
  have hApos : 0<(A:ℚ)*((A:ℚ)-1) := by positivity
  have hpos : 0<(A:ℚ)*((A:ℚ)-1)*
      ((explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ)-corankThreeCandidateValue M.E.toFinset.card g) := by
    nlinarith
  by_contra hh
  have hdiff : (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ)-
      corankThreeCandidateValue M.E.toFinset.card g≤0 := by linarith
  have hnon:=mul_nonpos_of_nonneg_of_nonpos hApos.le hdiff
  linarith

/-- Candidate optimality at every cap for actual singleton dual classes,
with equality exactly at actual cap two. -/
theorem matroidSphereCount_corank_three_singletons_minimum {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 4≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hone : ∀ P∈matroidRankFlatFinsets M✶ 1,(matroidParallelClassOfFlat M✶ P).card=1) :
    corankThreeCandidateValue M.E.toFinset.card g≤(explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ)=corankThreeCandidateValue M.E.toFinset.card g ↔
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)=2) := by
  obtain ⟨hge,hn⟩:=matroidCorankThree_actual_cap_data M hr g hgir
  by_cases hc : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)=2
  · rw [hc] at hn
    have he:=matroidSphereCount_corank_three_cap_two_reference M hr g (by omega) hgir hn
    exact ⟨he.ge,by simp [he,hc]⟩
  · have he:=matroidSphereCount_corank_three_singletons_reference_strict M hr g hg hgir hone (by omega)
    exact ⟨he.le,⟨fun h=>False.elim ((ne_of_gt he) h),fun h=>False.elim (hc h)⟩⟩

/-- Unified actual candidate endpoint for arbitrary weights at cap<=4 or
singleton dual classes at arbitrary cap. No broader weighted claim. -/
theorem matroidSphereCount_corank_three_candidate_minimum {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 4≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hscope : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)≤4 ∨
      ∀ P∈matroidRankFlatFinsets M✶ 1,(matroidParallelClassOfFlat M✶ P).card=1) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)):ℚ)≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ)=
      (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)):ℚ) ↔
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)=2) := by
  obtain ⟨hge,hn⟩:=matroidCorankThree_actual_cap_data M hr g hgir
  rw [matroidCorankThreeCandidate_sphere_value _ _ (by omega) (by omega)]
  rcases hscope with hcap|hone
  · exact matroidSphereCount_corank_three_small_caps_minimum M hr g hg hgir hcap
  · exact matroidSphereCount_corank_three_singletons_minimum M hr g hg hgir hone

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_three_candidate_minimum
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 4≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hscope : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)≤4 ∨
      ∀ P∈matroidRankFlatFinsets M✶ 1,(matroidParallelClassOfFlat M✶ P).card=1) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g))))):ℚ)≤
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))):ℚ) ∧
    ((Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))):ℚ)=
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g))))):ℚ) ↔
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)=2) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M) (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _) (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_three_candidate_minimum M hr g hg hgir hscope

end
end DaisyRips
