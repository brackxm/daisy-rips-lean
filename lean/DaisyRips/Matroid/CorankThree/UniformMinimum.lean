/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformGlobalLoss
import DaisyRips.Matroid.CorankThree.EqualityIso
import DaisyRips.Matroid.CorankThree.Minimum

open Finset
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

/-- The normalized cubic combination is the genuine fixed-girth candidate's
loss relative to the Boolean term, in the original rational scale. -/
theorem corankThreeUniform_candidate_loss_eq (ell A u : ℕ) (hA : 2≤A) :
    matroidBooleanBeta (ell+A+(u+4)) - corankThreeCandidateValue (ell+A+(u+4)) (u+4) =
      corankThreeUniformScale ell *
        corankThreeUniformCandidateLoss A (u+4) (corankThreeUniformC u)
          (corankThreeUniformQ ell A u 0) (corankThreeUniformQ ell A u 1)
          (corankThreeUniformQ ell A u 2) := by
  let n := ell+A+(u+4)
  let j := n-(u+4)-2
  let q := corankThreeUniformQ ell A u
  let C := corankThreeUniformC u
  have hej : j=ell+(A-2) := by omega
  have hjs : j+1=ell+(A-1) := by omega
  have hjt : j+2=ell+A := by omega
  have hchoose : n-j-1-1-1=n-ell-A-1 := by omega
  have hp (k : ℕ) (hk : k≤A) : (2:ℚ)^(A-k)=(2:ℚ)^A/(2:ℚ)^k := by
    simpa only [div_eq_mul_inv] using pow_sub₀ (2 : ℚ) (by norm_num) hk
  have hF (d : ℕ) (hd : d ≤ A) :
      matroidFlatContribution n (ell + (A - d)) =
        corankThreeUniformScale ell * ((2 : ℚ)^A / (2 : ℚ)^d * (q d + C)) := by
    dsimp only [n]
    rw [corankThreeUniformFlat_eq, hp d hd, Nat.cast_sub hd, sub_sub_cancel]
  have hF₀ := hF 2 hA
  have hF₁ := hF 1 (by omega)
  have hF₂ := hF 0 (Nat.zero_le A)
  rw [← hej] at hF₀
  rw [← hjs] at hF₁
  rw [Nat.sub_zero, ← hjt] at hF₂
  norm_num at hF₀ hF₁ hF₂
  have hc : (2:ℚ)^j*((n-ell-A-1).choose 3:ℚ) =
      corankThreeUniformScale ell*((2:ℚ)^A/4*C) := by
    rw [hej,pow_add,hp 2 hA]
    have hh := corankThreeUniformChoose_eq ell A u
    change (2:ℚ)^ell*((n-ell-A-1).choose 3:ℚ)=corankThreeUniformScale ell*C at hh
    norm_num
    linear_combination ((2:ℚ)^A/4)*hh
  change matroidBooleanBeta n-corankThreeCandidateValue n (u+4)=_
  unfold corankThreeCandidateValue corankThreePairProfileValue weightedPointPairValue
    matroidPointDifference
  change matroidBooleanBeta n - (matroidBooleanBeta n - matroidFlatContribution n j -
    ((((u+4)+2:ℕ):ℚ)*(matroidFlatContribution n (j+1)-matroidFlatContribution n j)+
      (0:ℚ)*_+(0:ℚ)*_) + _) = _
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.reduceAdd]
  rw [hchoose,hF₀,hF₁,hF₂]
  simp only [pow_one,show (2:ℚ)-1=1 by norm_num,mul_one,zero_div,zero_mul,add_zero]
  rw [hc]
  simp only [corankThreeUniformCandidateLoss,Nat.cast_add,Nat.cast_ofNat]
  change _ = corankThreeUniformScale ell *
    ((2:ℚ)^A * ((((u:ℚ)+4)+2)*(((u:ℚ)+4)+1)/2*(q 0+3*C/4) -
      ((u:ℚ)+4)*(((u:ℚ)+4)+2)/2*(q 1+C)+((u:ℚ)+4)*(((u:ℚ)+4)+1)/8*(q 2+C)))
  ring

private theorem corankThreeUniform_class_term_eq (ell A u z : ℕ) (hz : z<A) :
    let n := ell+A+(u+4)
    let V := corankThreeUniformVnorm ell A u
    let C := corankThreeUniformC u
    matroidPointDifference n ell z - (((A:ℚ)+(u+4:ℕ))-z) *
      (corankThreeUniformJ n ell A z/((A:ℚ)-z)) =
      corankThreeUniformScale ell *
        (C*((2:ℚ)^z-1)+(z:ℚ)/A*V A +
          ((u+4:ℕ):ℚ)*(((z:ℚ)/A*V A - V z)/((A:ℚ)-z))) := by
  dsimp only
  have hA : (A:ℚ)≠0 := by exact_mod_cast (show A≠0 by omega)
  have hden : (A:ℚ)-z≠0 := sub_ne_zero.mpr (by exact_mod_cast hz.ne')
  have hD : matroidPointDifference (ell+A+(u+4)) ell z =
      corankThreeUniformV (ell+A+(u+4)) ell A z +
        (2:ℚ)^ell*((ell+A+(u+4)-ell-A-1).choose 3:ℚ)*((2:ℚ)^z-1) := by
    unfold corankThreeUniformV
    ring
  rw [hD, corankThreeUniformChoose_eq]
  simp only [corankThreeUniformJ, corankThreeUniformV_eq]
  field_simp
  ring

private theorem corankThreeUniform_class_sum_eq {ι : Type*} (ell A u : ℕ)
    (S : Finset ι) (a : ι → ℕ) (ha : ∀ i∈S, a i<A)
    (hm : ∑ i∈S,a i=A+(u+4)) (hA : 0<A) :
    let n := ell+A+(u+4)
    let V := corankThreeUniformVnorm ell A u
    matroidFlatContribution n ell +
      ∑ i∈S, (matroidPointDifference n ell (a i) -
        (((A:ℚ)+(u+4:ℕ))-a i)*(corankThreeUniformJ n ell A (a i)/((A:ℚ)-a i))) =
      corankThreeUniformScale ell *
        corankThreeUniformClassLoss A (u+4)
          (corankThreeUniformQ ell A u A + corankThreeUniformC u)
          (corankThreeUniformC u) V S a := by
  let g := u+4
  let n := ell+A+g
  let V := corankThreeUniformVnorm ell A u
  let C := corankThreeUniformC u
  let k := corankThreeUniformScale ell
  change matroidFlatContribution n ell +
      ∑ i∈S, (matroidPointDifference n ell (a i) -
        (((A:ℚ)+(g:ℕ))-a i)*(corankThreeUniformJ n ell A (a i)/((A:ℚ)-a i))) =
    k * corankThreeUniformClassLoss A g (corankThreeUniformQ ell A u A+C) C V S a
  have hsum : (∑ i∈S, (a i:ℚ))=(A:ℚ)+g := by exact_mod_cast hm
  have hF := corankThreeUniformFlat_eq ell A u 0
  simp only [Nat.add_zero, pow_zero, one_mul, Nat.cast_zero, sub_zero] at hF
  rw [show matroidFlatContribution n ell=k*(corankThreeUniformQ ell A u A+C) from hF]
  have hterms (i : ι) (hi : i∈S) :
      matroidPointDifference n ell (a i) -
        (((A:ℚ)+(g:ℕ))-a i)*(corankThreeUniformJ n ell A (a i)/((A:ℚ)-a i)) =
      k*(C*((2:ℚ)^(a i)-1)+(a i:ℚ)/A*V A+
        (g:ℚ)*(((a i:ℚ)/A*V A-V (a i))/((A:ℚ)-a i))) :=
    corankThreeUniform_class_term_eq ell A u (a i) (ha i hi)
  rw [Finset.sum_congr rfl hterms]
  have hsumV : (∑ i∈S, (a i:ℚ)/A*V A)=((A:ℚ)+g)/A*V A := by
    rw [←Finset.sum_mul,←Finset.sum_div,hsum]
  simp only [corankThreeUniformClassLoss,Finset.sum_add_distrib,←Finset.mul_sum,
    hsumV]
  have hAr : (A:ℚ)≠0 := by exact_mod_cast hA.ne'
  field_simp
  ring

/-- The parallel classes in the dual have total mass equal to the cap plus the girth. -/
theorem matroidCorankThree_classMass_sum {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hG : matroidGirth M = (g : ℕ∞)) :
    (∑ P ∈ matroidRankFlatFinsets M✶ 1, (matroidParallelClassOfFlat M✶ P).card) =
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) + g := by
  have hn := (matroidCorankThree_actual_cap_data M hr g hG).2
  have hmass := matroidParallelClassSizeParts_sum M✶
  rw [Matroid.dual_ground] at hmass
  change (matroidParallelClassSizeParts M✶).sum = _
  omega

/-- The normalized loss and the actual line defects sum to the class
expression used in the global fixed-girth comparison. -/
theorem matroidSphereCount_corankThree_uniform_loss_add_defects_eq_classLoss {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ)
    (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    let A := (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
    let n := M.E.toFinset.card
    let ell := M✶.loops.toFinset.card
    let u := g - 4
    let S := matroidRankFlatFinsets M✶ 1
    let a := fun P => (matroidParallelClassOfFlat M✶ P).card
    let C := corankThreeUniformC u
    corankThreePriceScale ell *
        (matroidBooleanBeta n - (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ)) +
      (∑ H ∈ matroidRankFlatFinsets M✶ 2, corankThreeUniformPriceDefect n ell A
        (matroidPointsOnLine M✶ H) a) =
      corankThreeUniformClassLoss A g (corankThreeUniformQ ell A u A + C)
        C (corankThreeUniformVnorm ell A u) S a := by
  let A := (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
  let ell := M✶.loops.toFinset.card
  let n := M.E.toFinset.card
  let u := g - 4
  let S := matroidRankFlatFinsets M✶ 1
  let a := fun P => (matroidParallelClassOfFlat M✶ P).card
  let C := corankThreeUniformC u
  let k := corankThreeUniformScale ell
  let L := corankThreeUniformClassLoss A g (corankThreeUniformQ ell A u A + C)
    C (corankThreeUniformVnorm ell A u) S a
  have hgu : g = u + 4 := by omega
  have hshape : 2 ≤ A ∧ n = ell + g + A := matroidCorankThree_actual_cap_data M hr g hG
  have hn : n = ell + A + (u + 4) := by omega
  have hcap H (hH : H ∈ matroidRankFlatFinsets M✶ 2) :
      matroidLineClassMass M✶ H ≤ A := Finset.le_sup (f := matroidLineClassMass M✶) hH
  have ham P (hP : P ∈ S) : a P < A := matroidRankThree_class_mass_lt_cap M✶ hr A hcap P hP
  have hm : ∑ P ∈ S, a P = A + g := matroidCorankThree_classMass_sum M hr g hG
  have hcast : ∑ P ∈ S, (a P : ℚ) = (A : ℚ) + g := by exact_mod_cast hm
  have hpot : corankThreeUniformLinePotential n ell A S a = ∑ P ∈ S,
      (((A : ℚ) + g) - a P) * (corankThreeUniformJ n ell A (a P) / ((A : ℚ) - a P)) := by
    unfold corankThreeUniformLinePotential
    rw [hcast]
  have hraw := matroidSphereCount_corankThree_uniform_loss_add_defects M hr A
  dsimp only at hraw ⊢
  rw [hpot] at hraw
  have hsum := corankThreeUniform_class_sum_eq ell A u S a ham
    (by rw [← hgu]; exact hm) (by omega)
  dsimp only at hsum
  rw [← hn, ← hgu, Finset.sum_sub_distrib] at hsum
  change matroidFlatContribution n ell + ((∑ P ∈ S, matroidPointDifference n ell (a P)) -
    (∑ P ∈ S, (((A : ℚ) + g) - a P) *
      (corankThreeUniformJ n ell A (a P) / ((A : ℚ) - a P)))) = k * L at hsum
  rw [add_sub_assoc, hsum, ← mul_assoc, corankThreeUniform_priceScale_mul_scale, one_mul] at hraw
  exact hraw

/-- Nonnegative line defects transfer a gap in normalized class loss to the sphere count. -/
theorem matroidSphereCount_corankThree_ge_scaled_gap_of_classLoss {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ)
    (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) {gap : ℚ} :
    let A := (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
    let n := M.E.toFinset.card
    let ell := M✶.loops.toFinset.card
    let u := g - 4
    let a := fun P => (matroidParallelClassOfFlat M✶ P).card
    let C := corankThreeUniformC u
    let q := corankThreeUniformQ ell A u
    (∀ H ∈ matroidRankFlatFinsets M✶ 2,
      0 ≤ corankThreeUniformPriceDefect n ell A (matroidPointsOnLine M✶ H) a) →
    gap ≤ corankThreeUniformCandidateLoss A g C (q 0) (q 1) (q 2) -
      corankThreeUniformClassLoss A g (q A + C) C (corankThreeUniformVnorm ell A u)
        (matroidRankFlatFinsets M✶ 1) a →
    corankThreeUniformScale ell * gap ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) -
        explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate n g)) := by
  intro A n ell u a C q hdefect hgap
  let k := corankThreeUniformScale ell
  let b : ℚ := explicitGlobalSphereCount (matroidIndependenceFamily M)
  let L := corankThreeUniformClassLoss A g (q A + C) C (corankThreeUniformVnorm ell A u)
    (matroidRankFlatFinsets M✶ 1) a
  let Lstar := corankThreeUniformCandidateLoss A g C (q 0) (q 1) (q 2)
  have hshape : 2 ≤ A ∧ n = ell + g + A := matroidCorankThree_actual_cap_data M hr g hG
  have hgu : g = u + 4 := by omega
  have hn : n = ell + A + (u + 4) := by omega
  have hnorm := matroidSphereCount_corankThree_uniform_loss_add_defects_eq_classLoss M hr g hg hG
  change corankThreePriceScale ell * (matroidBooleanBeta n - b) +
    (∑ H ∈ matroidRankFlatFinsets M✶ 2, corankThreeUniformPriceDefect n ell A
      (matroidPointsOnLine M✶ H) a) = L at hnorm
  have hactual : matroidBooleanBeta n - b ≤ k * L := by
    have hsum := Finset.sum_nonneg hdefect
    have h : corankThreePriceScale ell * (matroidBooleanBeta n - b) ≤ L := by
      linarith only [hnorm, hsum]
    have hscaled := mul_le_mul_of_nonneg_left h (corankThreeUniformScale_pos ell).le
    rw [← mul_assoc, mul_comm k, corankThreeUniform_priceScale_mul_scale, one_mul] at hscaled
    exact hscaled
  have hstar : matroidBooleanBeta n - corankThreeCandidateValue n g = k * Lstar := by
    change matroidBooleanBeta n - corankThreeCandidateValue n g =
      k * corankThreeUniformCandidateLoss A g C (q 0) (q 1) (q 2)
    rw [hn, hgu]
    exact corankThreeUniform_candidate_loss_eq ell A u hshape.1
  change gap ≤ Lstar - L at hgap
  have hscaled := mul_le_mul_of_nonneg_left hgap (corankThreeUniformScale_pos ell).le
  rw [mul_sub] at hscaled
  change k * gap ≤ b -
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate n g)) : ℚ)
  rw [matroidCorankThreeCandidate_sphere_value n g (by omega) (by omega)]
  linarith only [hscaled, hactual, hstar]

/-- An explicit sphere-count gap in corank three for every
weighted dual line cap at least forty. -/
theorem matroidSphereCount_corank_three_ge_uniform_gap {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3) (g : ℕ)
    (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hA : 40≤(matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)) :
    let A := (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
    let ell := M✶.loops.toFinset.card
    let u := g - 4
    corankThreeUniformScale ell *
        corankThreeUniformGap A g (corankThreeUniformC u) ((2 : ℚ)^A * corankThreeUniformQ ell A u 0) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) -
        explicitGlobalSphereCount (matroidIndependenceFamily
          (matroidCorankThreeCandidate M.E.toFinset.card g)) := by
  let A := (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
  let ell := M✶.loops.toFinset.card
  let n := M.E.toFinset.card
  let u := g-4
  let S := matroidRankFlatFinsets M✶ 1
  let a := fun P => (matroidParallelClassOfFlat M✶ P).card
  let C := corankThreeUniformC u
  let V := corankThreeUniformVnorm ell A u
  let q := corankThreeUniformQ ell A u
  let U := (2:ℚ)^A*q 0
  change 40≤A at hA
  have hgu : g=u+4 := by omega
  have hn₀ : 2≤A ∧ n=ell+g+A := matroidCorankThree_actual_cap_data M hr g hG
  have hn : n=ell+A+(u+4) := by omega
  have hcap H (hH : H∈matroidRankFlatFinsets M✶ 2) :
      matroidLineClassMass M✶ H≤A := Finset.le_sup (f:=matroidLineClassMass M✶) hH
  have hm : ∑ P ∈ S, a P = A + g := matroidCorankThree_classMass_sum M hr g hG
  have ham P (hP : P∈S) : 0<a P ∧ a P<A :=
    ⟨matroidParallelClass_card_pos M✶ P hP, matroidRankThree_class_mass_lt_cap M✶ hr A hcap P hP⟩
  have hpair P (hP : P∈S) Q (hQ : Q∈S) (hne : P≠Q) : a P+a Q≤A :=
    matroidClass_pair_mass_le_cap M✶ A hcap P Q hP hQ hne
  have hC : 0≤C := by dsimp [C,corankThreeUniformC]; positivity
  have hq₀ : 0<q 0 := corankThreeUniformQ_pos ell A u hA (by norm_num)
  have hU : 0<U := by dsimp only [U]; positivity
  let L := corankThreeUniformClassLoss A g (q A+C) C V S a
  have hL : L≤corankThreeUniformLossUpper A g C U := by
    exact corankThreeUniformClassLoss_le A g (q A+C) C U V S a hA hC hU
      (corankThreeUniformVnorm_A_le ell A u hA)
      (by have h := corankThreeUniformQ_small_A ell A u hA; change q A≤U/8 at h; linarith)
      (fun z hz hzA => (corankThreeUniformVnorm_pos ell A u z hA hz hzA.le).le)
      (corankThreeUniformVnorm_top ell A u hA) hm ham hpair
  have hcandLower := corankThreeUniformCandidateLower_le A g C (q 0) (q 1) (q 2)
    (corankThreeUniformQ_one_le ell A u hA)
    (corankThreeUniformQ_mono ell A u hA (by norm_num) (by norm_num))
  have hmargin : corankThreeUniformGap A g C U ≤
      corankThreeUniformCandidateLoss A g C (q 0) (q 1) (q 2) - L :=
    (corankThreeUniformGap_le_candidateLower_sub_lossUpper A g C U hA hC hU.le).trans
      (sub_le_sub hcandLower hL)
  have hdefect (H : Finset α) (hH : H ∈ matroidRankFlatFinsets M✶ 2) :
      0 ≤ corankThreeUniformPriceDefect n ell A (matroidPointsOnLine M✶ H) a :=
    matroidCorankThree_uniform_line_defect_nonneg M A u hA (by omega) H hH (hcap H hH)
  exact matroidSphereCount_corankThree_ge_scaled_gap_of_classLoss M hr g hg hG hdefect hmargin

/-- The actual sphere count has a strict gap for every corank-three matroid
of girth at least four whose weighted dual line cap is at least forty. -/
theorem matroidSphereCount_corank_three_uniform_candidate_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3) (g : ℕ)
    (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hA : 40≤(matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)) :
    explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)) <
      explicitGlobalSphereCount (matroidIndependenceFamily M) := by
  let A := (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
  let ell := M✶.loops.toFinset.card
  let u := g - 4
  have hQ : 0 < corankThreeUniformQ ell A u 0 :=
    corankThreeUniformQ_pos ell A u hA (by norm_num)
  have hC : 0 ≤ corankThreeUniformC u := by unfold corankThreeUniformC; positivity
  have hgap := matroidSphereCount_corank_three_ge_uniform_gap M hr g hg hG hA
  have hpos : 0 < corankThreeUniformScale ell *
      corankThreeUniformGap A g (corankThreeUniformC u) ((2 : ℚ)^A * corankThreeUniformQ ell A u 0) :=
    mul_pos (corankThreeUniformScale_pos ell)
      (corankThreeUniformGap_pos A g _ _ hg hC (by positivity))
  exact_mod_cast (sub_pos.mp (hpos.trans_le hgap))

/-- The same uniform gap holds for the third integral Betti rank. -/
theorem matroidScaleTwoRipsIntegralH3_finrank_corank_three_ge_uniform_gap {α : Type}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ)
    (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞))
    (hA : 40 ≤ (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)) :
    let A := (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
    let ell := M✶.loops.toFinset.card
    let u := g - 4
    let Mstar := matroidCorankThreeCandidate M.E.toFinset.card g
    corankThreeUniformScale ell *
        corankThreeUniformGap A g (corankThreeUniformC u) ((2 : ℚ)^A * corankThreeUniformQ ell A u 0) ≤
      (Module.finrank ℤ (integralSingularHomology 3
        (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) -
      Module.finrank ℤ (integralSingularHomology 3
        (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily Mstar)))) := by
  dsimp only
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_three_ge_uniform_gap M hr g hg hG hA

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_three_uniform_candidate_strict {α : Type}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3) (g : ℕ)
    (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hA : 40≤(matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily
        (matroidCorankThreeCandidate M.E.toFinset.card g))))) <
      Module.finrank ℤ (integralSingularHomology 3
        (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_three_uniform_candidate_strict M hr g hg hG hA

set_option linter.unusedVariables false in
/-- The all-cap minimum specialized to the earlier scope. -/
theorem matroidSphereCount_corank_three_candidate_iso_minimum_uniform_scope {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞))
    (hscope : 40 ≤ (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) ∨
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) ≤ 7 ∨
      ∀ P ∈ matroidRankFlatFinsets M✶ 1, (matroidParallelClassOfFlat M✶ P).card = 1) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)) : ℚ) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)) : ℚ) ↔
      Nonempty (MatroidGroundIso M (matroidCorankThreeCandidate M.E.toFinset.card g))) := by
  exact matroidSphereCount_corank_three_candidate_iso_minimum_all_caps M hr g hg hG

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_three_candidate_iso_minimum_uniform_scope
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞))
    (hscope : 40 ≤ (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) ∨
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) ≤ 7 ∨
      ∀ P ∈ matroidRankFlatFinsets M✶ 1, (matroidParallelClassOfFlat M✶ P).card = 1) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g))))) : ℚ) ≤
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) ∧
    ((Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g))))) : ℚ) ↔
      Nonempty (MatroidGroundIso M (matroidCorankThreeCandidate M.E.toFinset.card g))) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_three_candidate_iso_minimum_uniform_scope M hr g hg hG hscope

end
end DaisyRips
