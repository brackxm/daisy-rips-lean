/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.CapFour.Minimum

open Finset
open scoped Classical Matroid
namespace DaisyRips
noncomputable section
private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) := finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) := (finiteSumEnumerationOrder α β).toDecidableEq

/-- Actual girth and ground data derive the full weighted line cap. -/
theorem matroidDualRankThree_line_cap_of_girth {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank=3) (g A : ℕ) (hg : 1≤g)
    (hn : M.E.toFinset.card=M✶.loops.toFinset.card+g+A) (hgir : matroidGirth M=(g:ℕ∞)) :
    (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)=A ∧
      ∀ H∈matroidRankFlatFinsets M✶ 2,matroidLineClassMass M✶ H≤A := by
  have he:=matroidGirth_dual_rank_three M hr
  rw [hgir] at he
  have heNat : g=M.E.toFinset.card-M✶.loops.toFinset.card-
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) := by exact_mod_cast he
  have hs : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)=A := by omega
  refine ⟨hs,?_⟩
  intro H hH
  exact (Finset.le_sup (f:=matroidLineClassMass M✶) hH).trans hs.le

/-- Cap three permits only singletons and at most one double class. -/
theorem matroidCapThree_class_profile {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank=3)
    (hcap : ∀ H∈matroidRankFlatFinsets N 2,matroidLineClassMass N H≤3) :
    matroidClassTypeCount N 2≤1 ∧ matroidClassTypeCount N 3=0 ∧
      N.E.toFinset.card=N.loops.toFinset.card+matroidClassTypeCount N 1+2*matroidClassTypeCount N 2 := by
  have hmass P (hP : P∈matroidRankFlatFinsets N 1) : (matroidParallelClassOfFlat N P).card≤2 := by
    obtain ⟨Q,hQ,hQP⟩:=Finset.exists_mem_ne (s:=matroidRankFlatFinsets N 1)
      (by have h:=matroidRankThree_point_count_ge_two N hr;omega) P
    have hp:=matroidClass_pair_mass_le_cap N 3 hcap P Q hP hQ hQP.symm
    have hq:=matroidParallelClass_card_pos N Q hQ
    omega
  have ht : matroidClassTypeCount N 3=0 := by
    change ((matroidRankFlatFinsets N 1).filter (fun P=>(matroidParallelClassOfFlat N P).card=3)).card=0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨hP,he⟩:=Finset.mem_filter.mp hP
    have h:=hmass P hP
    omega
  have hd : matroidClassTypeCount N 2≤1 := by
    change ((matroidRankFlatFinsets N 1).filter (fun P=>(matroidParallelClassOfFlat N P).card=2)).card≤1
    apply Finset.card_le_one.mpr
    intro P hP Q hQ
    obtain ⟨hP,hp⟩:=Finset.mem_filter.mp hP
    obtain ⟨hQ,hq⟩:=Finset.mem_filter.mp hQ
    by_contra hn
    have h:=matroidClass_pair_mass_le_cap N 3 hcap P Q hP hQ hn
    omega
  have hp:=matroidCapFour_class_profile N hr (fun H hH=>(hcap H hH).trans (by decide))
  exact ⟨hd,ht,by have h:=hp.2.2;omega⟩

/-- The cap-three local inequality is proved directly from positive mass,
not an assumed line classification or desired cost comparison. -/
theorem weightedLineCapThree_local {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (U : Finset ι) (a : ι→ℕ) (hn : ell+7≤n)
    (hpos : ∀ x∈U,1≤a x) (hc : 2≤U.card) (hm : (∑ x∈U,a x)≤3) :
    weightedLineDelta111 n ell/3*((weightedSingletonCount U a).choose 2:ℚ) ≤
      matroidWeightedLineDelta n ell U a := by
  have hcs : U.card≤∑ x∈U,a x := by simpa using Finset.card_nsmul_le_sum U a 1 hpos
  have hcard : U.card=2 ∨ U.card=3 := by omega
  rcases hcard with hcard|hcard
  · rw [matroidWeightedLineDelta_pair n ell U a hcard]
    exact mul_nonpos_of_nonpos_of_nonneg (by have h:=weightedLineDelta111_cap_three_neg n ell hn;linarith)
      (Nat.cast_nonneg _)
  · have hone x (hx : x∈U) : a x=1 := by
      have hp:=hpos x hx
      have hec : (U.erase x).card=2 := by rw [Finset.card_erase_of_mem hx,hcard]
      have he : 2≤∑ y∈U.erase x,a y := by
        have h:=Finset.card_nsmul_le_sum (U.erase x) a 1 (fun y hy=>hpos y (Finset.mem_of_mem_erase hy))
        simpa [hec] using h
      have hs:=Finset.sum_erase_add U a hx
      omega
    obtain ⟨x,y,z,hxy,hxz,hyz,hu⟩:=Finset.card_eq_three.mp hcard
    have hx:=hone x (by simp [hu])
    have hy:=hone y (by simp [hu])
    have hz:=hone z (by simp [hu])
    rw [hu,matroidWeightedLineDelta_111 n ell x y z hxy hxz hyz a hx hy hz]
    norm_num [weightedSingletonCount,Finset.filter_insert,Finset.filter_singleton,hx,hy,hz,hxy,hxz,hyz,Nat.choose]

/-- Actual singleton-pair geometry gives the cap-three candidate lower bound. -/
theorem matroidSphereCount_cap_three_pair_bound {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (hn : M✶.loops.toFinset.card+7≤M.E.toFinset.card)
    (hcap : ∀ H∈matroidRankFlatFinsets M✶ 2,matroidLineClassMass M✶ H≤3) :
    corankThreeCapThreeBound M.E.toFinset.card M✶.loops.toFinset.card
      (matroidClassTypeCount M✶ 1) (matroidClassTypeCount M✶ 2) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
  have ht:=(matroidCapThree_class_profile M✶ hr hcap).2.1
  have hsum:=Finset.sum_le_sum (fun H hH=>weightedLineCapThree_local M.E.toFinset.card
    M✶.loops.toFinset.card (matroidPointsOnLine M✶ H)
    (fun P=>(matroidParallelClassOfFlat M✶ P).card) hn
    (fun P hP=>matroidParallelClass_card_pos M✶ P (matroidPointsOnLine_subset M✶ H hP))
    (matroidPointsOnLine_card_ge_two M✶ H hH) (hcap H hH))
  rw [←Finset.mul_sum] at hsum
  have hresource:=congrArg (fun k:ℕ=>(k:ℚ)) (matroidSingletonLinePairs_budget M✶)
  simp only [Nat.cast_sum] at hresource
  rw [hresource] at hsum
  rw [matroidSphereCount_dual_rank_three_weighted_line_replacement M hr,
    matroidPairBaseline_cap_four_profile M hr (fun H hH=>(hcap H hH).trans (by decide)),ht]
  unfold corankThreeCapThreeBound
  change weightedLineDelta111 M.E.toFinset.card M✶.loops.toFinset.card/3*
    ((matroidClassTypeCount M✶ 1).choose 2:ℚ) ≤ _ at hsum
  linarith

theorem matroidSphereCount_corank_three_cap_three_reference_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 4≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hn : M.E.toFinset.card=M✶.loops.toFinset.card+g+3) :
    corankThreeCandidateValue M.E.toFinset.card g <
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) := by
  have hcap:=(matroidDualRankThree_line_cap_of_girth M hr g 3 (by omega) hn hgir).2
  obtain ⟨hd,ht,hm⟩:=matroidCapThree_class_profile M✶ hr hcap
  have hground : M✶.E.toFinset=M.E.toFinset := Set.toFinset_congr M.dual_ground
  rw [hground] at hm
  have hb:=matroidSphereCount_cap_three_pair_bound M hr (by omega) hcap
  obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le hg
  have hn' : M.E.toFinset.card=M✶.loops.toFinset.card+u+7 := by omega
  have hg' : g=u+4 := by omega
  have he : matroidClassTypeCount M✶ 2=0 ∨ matroidClassTypeCount M✶ 2=1 := by omega
  rcases he with he|he
  · have hp : matroidClassTypeCount M✶ 1=u+7 := by omega
    have hc:=corankThreeCapThreeZ0_certificate M✶.loops.toFinset.card u
    have hpos : 0<(2:ℚ)^M✶.loops.toFinset.card*corankThreeCapThreeZ0 M✶.loops.toFinset.card u :=
      mul_pos (by positivity) (corankThreeCapThreeZ0_pos _ _)
    rw [hn',hp,he] at hb
    rw [hn',hg']
    linarith
  · have hp : matroidClassTypeCount M✶ 1=u+5 := by omega
    have hc:=corankThreeCapThreeZ1_certificate M✶.loops.toFinset.card u
    have hpos : 0<(2:ℚ)^M✶.loops.toFinset.card*corankThreeCapThreeZ1 M✶.loops.toFinset.card u :=
      mul_pos (by positivity) (corankThreeCapThreeZ1_pos _ _)
    rw [hn',hp,he] at hb
    rw [hn',hg']
    linarith

/-- In the minimal cap-two case all actual classes and lines are the
singleton/pair geometry, so the actual candidate value is attained. -/
theorem matroidSphereCount_corank_three_cap_two_reference {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 1≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hn : M.E.toFinset.card=M✶.loops.toFinset.card+g+2) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ)=corankThreeCandidateValue M.E.toFinset.card g := by
  have hcap:=(matroidDualRankThree_line_cap_of_girth M hr g 2 hg hn hgir).2
  have hone P (hP : P∈matroidRankFlatFinsets M✶ 1) : (matroidParallelClassOfFlat M✶ P).card=1 := by
    obtain ⟨Q,hQ,hQP⟩:=Finset.exists_mem_ne (s:=matroidRankFlatFinsets M✶ 1)
      (by have h:=matroidRankThree_point_count_ge_two M✶ hr;omega) P
    have hp:=matroidParallelClass_card_pos M✶ P hP
    have hq:=matroidParallelClass_card_pos M✶ Q hQ
    have h:=matroidClass_pair_mass_le_cap M✶ 2 hcap P Q hP hQ hQP.symm
    omega
  have htype (j : ℕ) (hj : j≠1) : matroidClassTypeCount M✶ j=0 := by
    change ((matroidRankFlatFinsets M✶ 1).filter (fun P=>(matroidParallelClassOfFlat M✶ P).card=j)).card=0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨hP,he⟩:=Finset.mem_filter.mp hP
    exact hj (he.symm.trans (hone P hP))
  have hcap4 H (hH : H∈matroidRankFlatFinsets M✶ 2) : matroidLineClassMass M✶ H≤4 := (hcap H hH).trans (by decide)
  have hm:=(matroidCapFour_class_profile M✶ hr hcap4).2.2
  have hground : M✶.E.toFinset=M.E.toFinset := Set.toFinset_congr M.dual_ground
  rw [hground,htype 2 (by decide),htype 3 (by decide)] at hm
  have hp : matroidClassTypeCount M✶ 1=g+2 := by omega
  have hline H (hH : H∈matroidRankFlatFinsets M✶ 2) : (matroidPointsOnLine M✶ H).card=2 := by
    have hmass : matroidLineClassMass M✶ H=(matroidPointsOnLine M✶ H).card := by
      change (∑ P∈matroidPointsOnLine M✶ H,(matroidParallelClassOfFlat M✶ P).card)=_
      rw [Finset.sum_congr rfl (fun P hP=>hone P (matroidPointsOnLine_subset M✶ H hP))]
      simp
    have hge:=matroidPointsOnLine_card_ge_two M✶ H hH
    have hle:=hcap H hH
    omega
  rw [matroidSphereCount_dual_rank_three_weighted_line_replacement M hr]
  have hz : (∑ H∈matroidRankFlatFinsets M✶ 2,
      matroidWeightedLineDelta M.E.toFinset.card M✶.loops.toFinset.card
        (matroidPointsOnLine M✶ H) (fun P=>(matroidParallelClassOfFlat M✶ P).card))=0 := by
    exact Finset.sum_eq_zero (fun H hH=>matroidWeightedLineDelta_pair _ _ _ _ (hline H hH))
  rw [hz,add_zero,matroidPairBaseline_cap_four_profile M hr hcap4,hp,htype 2 (by decide),htype 3 (by decide)]
  have he : M.E.toFinset.card-g-2=M✶.loops.toFinset.card := by omega
  simp only [corankThreeCandidateValue,he]

/-- The actual maximum dual line mass is at least two; its mass and girth
recover the original ground cardinality. -/
theorem matroidCorankThree_actual_cap_data {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank=3) (g : ℕ) (hgir : matroidGirth M=(g:ℕ∞)) :
    let A:=(matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
    2≤A ∧ M.E.toFinset.card=M✶.loops.toFinset.card+g+A := by
  dsimp only
  have hground : M✶.E.toFinset=M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hupper : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)≤
      M.E.toFinset.card-M✶.loops.toFinset.card := by
    apply Finset.sup_le
    intro H hH
    have hf:=((mem_matroidRankFlatFinsets M✶ 2 H).mp hH).1
    have hc:=matroidFlat_card_eq_loops_add_parallelClasses M✶ H hf
    change H.card=M✶.loops.toFinset.card+matroidLineClassMass M✶ H at hc
    have hb:=Finset.card_le_card (matroidFlatFinset_subset_ground M✶ H hf)
    rw [hground] at hb
    omega
  have hloops : M✶.loops.toFinset.card≤M.E.toFinset.card := by
    rw [←hground]
    exact Finset.card_le_card (by intro x hx;exact Set.mem_toFinset.mpr (M✶.loops_subset_ground (Set.mem_toFinset.mp hx)))
  have hne:=(matroidHyperplaneFinsets_nonempty_iff_rank_pos M✶).mpr (by rw [hr];norm_num)
  rw [matroidHyperplaneFinsets_rank_three M✶ hr] at hne
  obtain ⟨H,hH⟩:=hne
  have hc:=matroidPointsOnLine_card_ge_two M✶ H hH
  have hs : (matroidPointsOnLine M✶ H).card≤matroidLineClassMass M✶ H := by
    simpa only [nsmul_eq_mul,mul_one,Nat.cast_id,matroidLineClassMass,matroidPointsOnLine] using Finset.card_nsmul_le_sum (matroidPointsOnLine M✶ H)
      (fun P=>(matroidParallelClassOfFlat M✶ P).card) 1
      (fun P hP=>matroidParallelClass_card_pos M✶ P (matroidPointsOnLine_subset M✶ H hP))
  have hsmax:=Finset.le_sup (f:=matroidLineClassMass M✶) hH
  have hge : 2≤(matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) := by omega
  have he:=matroidGirth_dual_rank_three M hr
  rw [hgir] at he
  have hnat : g=M.E.toFinset.card-M✶.loops.toFinset.card-
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) := by exact_mod_cast he
  exact ⟨hge,by omega⟩

/-- Genuine candidate minimum for every actual corank-three matroid whose
maximum weighted dual line has mass at most four. Equality is exactly the
actual cap-two data; no arbitrary-cap or isomorphism classification is assumed. -/
theorem matroidSphereCount_corank_three_small_caps_minimum {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 4≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hcap : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)≤4) :
    corankThreeCandidateValue M.E.toFinset.card g≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ)=corankThreeCandidateValue M.E.toFinset.card g ↔
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)=2) := by
  obtain ⟨hge,hn⟩:=matroidCorankThree_actual_cap_data M hr g hgir
  have hc : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)=2 ∨
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)=3 ∨
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)=4 := by omega
  rcases hc with hc|hc|hc
  · rw [hc] at hn
    have he:=matroidSphereCount_corank_three_cap_two_reference M hr g (by omega) hgir hn
    exact ⟨he.ge,by simp [he,hc]⟩
  · rw [hc] at hn
    have he:=matroidSphereCount_corank_three_cap_three_reference_strict M hr g hg hgir hn
    exact ⟨he.le,⟨fun h=>False.elim ((ne_of_gt he) h),fun h=>by omega⟩⟩
  · rw [hc] at hn
    have he:=matroidSphereCount_corank_three_cap_four_reference_strict M hr g hg hgir hn
    exact ⟨he.le,⟨fun h=>False.elim ((ne_of_gt he) h),fun h=>by omega⟩⟩

theorem matroidSphereCount_corank_three_small_caps_candidate_minimum {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 4≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hcap : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)≤4) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)):ℚ)≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ)=
      (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)):ℚ) ↔
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)=2) := by
  obtain ⟨hge,hn⟩:=matroidCorankThree_actual_cap_data M hr g hgir
  rw [matroidCorankThreeCandidate_sphere_value _ _ (by omega) (by omega)]
  exact matroidSphereCount_corank_three_small_caps_minimum M hr g hg hgir hcap

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_three_small_caps_candidate_minimum
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3)
    (g : ℕ) (hg : 4≤g) (hgir : matroidGirth M=(g:ℕ∞))
    (hcap : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)≤4) :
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
  exact matroidSphereCount_corank_three_small_caps_candidate_minimum M hr g hg hgir hcap

end
end DaisyRips
