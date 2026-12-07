/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.Shared.SingletonLineCosts

open Finset
open scoped Classical
namespace DaisyRips
noncomputable section

/-- An actual finite singleton line has the pure k-line cost. -/
theorem matroidWeightedLineDelta_singletons {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (U : Finset ι) (a : ι→ℕ) (hone : ∀ x∈U,a x=1) :
    matroidWeightedLineDelta n ell U a=singletonLineDelta n ell U.card := by
  have hm : (∑ x∈U,a x)=U.card := by
    rw [Finset.sum_congr rfl hone]
    simp
  have hd : (∑ x∈U,matroidPointDifference n ell (a x))=
      (U.card:ℚ)*matroidPointDifference n ell 1 := by
    simp only [Finset.sum_congr rfl (fun x hx=>congrArg (matroidPointDifference n ell) (hone x hx)),
      Finset.sum_const,nsmul_eq_mul]
  have hp : (∑ x∈U,((2:ℚ)^a x-1))=(U.card:ℚ) := by
    have he x (hx : x∈U) : ((2:ℚ)^a x-1)=1 := by rw [hone x hx];norm_num
    rw [Finset.sum_congr rfl he]
    simp
  have hpair T (hT : T∈U.powersetCard 2) :
      matroidWeightedLineValue n ell T a=weightedPointPairValue n ell 1 1 := by
    obtain ⟨hsub,hcard⟩:=Finset.mem_powersetCard.mp hT
    obtain ⟨x,y,hxy,rfl⟩:=Finset.card_eq_two.mp hcard
    rw [matroidWeightedLineValue_pair n ell x y hxy a,
      hone x (hsub (by simp)),hone y (hsub (by simp))]
  rw [matroidWeightedLineDelta,Finset.sum_congr rfl hpair]
  simp only [matroidWeightedLineValue,hm,hd,hp,Finset.sum_const,nsmul_eq_mul,
    Finset.card_powersetCard,singletonLineDelta]
  ring

theorem singletonLineDelta_two (n ell : ℕ) : singletonLineDelta n ell 2=0 := by
  norm_num [singletonLineDelta,weightedPointPairValue,Nat.sub_sub,Nat.add_assoc]
  ring

theorem singletonPairCount_pos (k : ℕ) (hk : 2≤k) : 0<(k.choose 2:ℚ) := by
  have hp : (1:ℚ)<k := by exact_mod_cast hk
  rw [candidateChooseTwoCast]
  positivity

/-- Adjacent cost ratios are strict from the four literal R certificates.
The large case instantiates its formal variable with the actual power 2^k. -/
theorem singletonLineDelta_adjacent_ratio (n ell k : ℕ) (hk : 2≤k) (hn : ell+k+5≤n) :
    0<((k:ℚ)+1)*singletonLineDelta n ell k-
      ((k:ℚ)-1)*singletonLineDelta n ell (k+1) := by
  obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le hn
  have hc : k=2 ∨ k=3 ∨ k=4 ∨ 5≤k := by omega
  rcases hc with he|he|he|he
  · have hn' : n=ell+u+7 := by omega
    rw [hn',he]
    norm_num
    have h:=singletonRatio2_certificate ell u
    have hp : 0<(2:ℚ)^ell*singletonRatio2 ell u := mul_pos (by positivity) (singletonRatio2_pos ell u)
    linarith
  · have hn' : n=ell+u+8 := by omega
    rw [hn',he]
    norm_num
    have h:=singletonRatio3_certificate ell u
    have hp : 0<(2:ℚ)^ell*singletonRatio3 ell u := mul_pos (by positivity) (singletonRatio3_pos ell u)
    linarith
  · have hn' : n=ell+u+9 := by omega
    rw [hn',he]
    norm_num
    have h:=singletonRatio4_certificate ell u
    have hp : 0<(2:ℚ)^ell*singletonRatio4 ell u := mul_pos (by positivity) (singletonRatio4_pos ell u)
    linarith
  · obtain ⟨x,hx⟩:=Nat.exists_eq_add_of_le he
    have hk' : k=x+5 := by omega
    have hn' : n=ell+x+u+10 := by omega
    rw [hn',hk']
    have hsucc : x+5+1=x+6 := by omega
    rw [hsucc]
    push_cast
    have h:=singletonRatioLarge_certificate ell x u
    have hp : 0<(2:ℚ)^ell*singletonRatioLarge ell x u (2^(x+5)) :=
      mul_pos (by positivity) (singletonRatioLarge_pos ell x u (2^(x+5)))
    linarith

theorem singletonLineDelta_adjacent_density (n ell k : ℕ) (hk : 2≤k) (hn : ell+k+5≤n) :
    singletonLineDelta n ell (k+1)/((k+1).choose 2:ℚ)<
      singletonLineDelta n ell k/(k.choose 2:ℚ) := by
  apply (div_lt_div_iff₀ (singletonPairCount_pos (k+1) (by omega)) (singletonPairCount_pos k hk)).mpr
  have h:=singletonLineDelta_adjacent_ratio n ell k hk hn
  have hkpos : 0<(k:ℚ) := by exact_mod_cast (show 0<k by omega)
  have hm:=mul_pos hkpos h
  rw [candidateChooseTwoCast,candidateChooseTwoCast]
  push_cast
  nlinarith

/-- Every supported line density is bounded below by that at the actual cap.
The range n-ell>=A+4 follows from girth>=4 in the actual endpoint. -/
theorem singletonLineDelta_density_mono (n ell k A : ℕ) (hk : 2≤k)
    (hkA : k≤A) (hn : ell+A+4≤n) :
    singletonLineDelta n ell A/(A.choose 2:ℚ)≤singletonLineDelta n ell k/(k.choose 2:ℚ) := by
  induction A with
  | zero => omega
  | succ A ih =>
    by_cases he : k=A+1
    · subst k
      exact le_rfl
    · have hpre:=ih (by omega) (by omega)
      exact (singletonLineDelta_adjacent_density n ell A (by omega) (by omega)).le.trans hpre

/-- All-cap positivity of the candidate gap from the three G certificates. -/
theorem singletonCandidate_scaled_gap_pos (n ell g A : ℕ) (hg : 4≤g) (hA : 3≤A)
    (hn : n=ell+g+A) :
    0<(A:ℚ)*((A:ℚ)-1)*(corankThreePairProfileValue n ell (g+A) 0 0-corankThreeCandidateValue n g)+
      ((g+A:ℕ):ℚ)*(((g+A:ℕ):ℚ)-1)*singletonLineDelta n ell A := by
  obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le hg
  have hg' : g=u+4 := by omega
  have hc : A=3 ∨ A=4 ∨ 5≤A := by omega
  rcases hc with he|he|he
  · have hn' : n=ell+u+7 := by omega
    rw [hn',hg',he]
    norm_num
    have h:=singletonGap3_certificate ell u
    have hp : 0<(2:ℚ)^ell*singletonGap3 ell u := mul_pos (by positivity) (singletonGap3_pos ell u)
    linarith
  · have hn' : n=ell+u+8 := by omega
    rw [hn',hg',he]
    norm_num
    have h:=singletonGap4_certificate ell u
    have hp : 0<(2:ℚ)^ell*singletonGap4 ell u := mul_pos (by positivity) (singletonGap4_pos ell u)
    linarith
  · obtain ⟨x,hx⟩:=Nat.exists_eq_add_of_le he
    have hA' : A=x+5 := by omega
    have hn' : n=ell+x+u+9 := by omega
    have hm : g+A=x+u+9 := by omega
    rw [hn',hm,hg',hA']
    push_cast
    have h:=singletonGapLarge_certificate ell x u
    have hp : 0<(2:ℚ)^ell*singletonGapLarge ell x u (2^(x+5)) :=
      mul_pos (by positivity) (singletonGapLarge_pos ell x u (2^(x+5)))
    nlinarith

end
end DaisyRips
