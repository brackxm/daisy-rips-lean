/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CapFourProfiles

open Finset
open scoped Classical
namespace DaisyRips
noncomputable section

/-- The fixed-girth uniform/free candidate's numerical reference, expressed
as the all-pair singleton profile with its necessary loop shift. -/
def corankThreeCandidateValue (n g : ℕ) : ℚ :=
  corankThreePairProfileValue n (n-g-2) (g+2) 0 0

def corankThreeCapFourMixedBound (n ell p d t : ℕ) : ℚ :=
  corankThreePairProfileValue n ell p d t+weightedLineDelta1111 n ell/6*(p.choose 2:ℚ)-
    (weightedLineDelta1111 n ell-6*weightedLineDelta211 n ell)/12*(p:ℚ)*d

def corankThreeCapFourSingletonBound (n ell p d : ℕ) : ℚ :=
  corankThreePairProfileValue n ell p d 0+
    weightedLineDelta211 n ell*(p.choose 2:ℚ)

theorem candidateChooseThreeCast (k : ℕ) :
    (k.choose 3:ℚ)=(k:ℚ)*((k:ℚ)-1)*((k:ℚ)-2)/6 := by
  have hd : (k.descFactorial 3:ℚ)=(k:ℚ)*((k:ℚ)-1)*((k:ℚ)-2) := by
    cases k with
    | zero => norm_num [Nat.descFactorial]
    | succ k =>
      cases k with
      | zero => norm_num [Nat.descFactorial]
      | succ k =>
        simp only [Nat.descFactorial,Nat.add_sub_cancel,Nat.sub_zero,mul_one,
          Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.reduceSubDiff]
        ring
  have h:=congrArg (fun x:ℕ => (x:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose k 3)
  norm_num only [Nat.cast_mul,Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat] at h
  rw [hd] at h
  linarith

theorem candidateChooseTwoCast (k : ℕ) : (k.choose 2:ℚ)=(k:ℚ)*((k:ℚ)-1)/2 := by
  have h:=congrArg (fun x:ℕ => (x:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose k 2)
  have hd : (k.descFactorial 2:ℚ)=(k:ℚ)*((k:ℚ)-1) := by
    cases k with
    | zero => norm_num [Nat.descFactorial]
    | succ k => simp [Nat.descFactorial]; ring
  norm_num only [Nat.cast_mul,Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat] at h
  rw [hd] at h
  linarith

private theorem choose_sub_three (n ell a : ℕ) (h : ell+a+1 ≤ n) :
    ((n-ell-a-1).choose 3:ℚ)=((n:ℚ)-ell-a-1)*((n:ℚ)-ell-a-2)*((n:ℚ)-ell-a-3)/6 := by
  have hk : ((n-ell-a-1:ℕ):ℚ)=(n:ℚ)-ell-a-1 := by
    rw [Nat.cast_sub (by omega : 1≤n-ell-a),Nat.cast_sub (by omega : a≤n-ell),
      Nat.cast_sub (by omega : ell≤n)]
    norm_num
  rw [candidateChooseThreeCast,hk]
  ring

theorem weightedPointPairValue_rational_formula (n ell a b : ℕ) (h : ell+a+b+1≤n) :
    weightedPointPairValue n ell a b =
      matroidPointDifference n ell a+matroidPointDifference n ell b-
      matroidPointDifference n ell (a+b)+
      (2:ℚ)^ell*((2:ℚ)^a-1)*((2:ℚ)^b-1)*
        ((n:ℚ)-ell-a-b-1)*((n:ℚ)-ell-a-b-2)*((n:ℚ)-ell-a-b-3)/6 := by
  have he : n-ell-a-b-1=n-ell-(a+b)-1 := by omega
  rw [weightedPointPairValue,he,choose_sub_three n ell (a+b) (by omega)]
  push_cast
  ring

def corankThreeGapSingleton (ell u : ℕ) : ℚ :=
  13*(ell:ℚ)^3*(u:ℚ)^2 +
    135*(ell:ℚ)^3*(u:ℚ) +
    332*(ell:ℚ)^3 +
    78*(ell:ℚ)^2*(u:ℚ)^3 +
    1092*(ell:ℚ)^2*(u:ℚ)^2 +
    4926*(ell:ℚ)^2*(u:ℚ) +
    7224*(ell:ℚ)^2 +
    156*(ell:ℚ)*(u:ℚ)^4 +
    2670*(ell:ℚ)*(u:ℚ)^3 +
    16691*(ell:ℚ)*(u:ℚ)^2 +
    45471*(ell:ℚ)*(u:ℚ) +
    45772*(ell:ℚ) +
    52*(u:ℚ)^5 +
    1344*(u:ℚ)^4 +
    12484*(u:ℚ)^3 +
    53112*(u:ℚ)^2 +
    106480*(u:ℚ) +
    82272

theorem corankThreeGapSingleton_pos (ell u : ℕ) : 0 < corankThreeGapSingleton ell u := by
  unfold corankThreeGapSingleton
  positivity

def corankThreeGapH (ell u : ℕ) : ℚ :=
  13*(ell:ℚ)^3*(u:ℚ)^2 +
    117*(ell:ℚ)^3*(u:ℚ) +
    260*(ell:ℚ)^3 +
    78*(ell:ℚ)^2*(u:ℚ)^3 +
    984*(ell:ℚ)^2*(u:ℚ)^2 +
    4098*(ell:ℚ)^2*(u:ℚ) +
    5640*(ell:ℚ)^2 +
    156*(ell:ℚ)*(u:ℚ)^4 +
    2454*(ell:ℚ)*(u:ℚ)^3 +
    14351*(ell:ℚ)*(u:ℚ)^2 +
    37029*(ell:ℚ)*(u:ℚ) +
    35620*(ell:ℚ) +
    52*(u:ℚ)^5 +
    1272*(u:ℚ)^4 +
    11068*(u:ℚ)^3 +
    44616*(u:ℚ)^2 +
    85648*(u:ℚ) +
    63840

theorem corankThreeGapH_pos (ell u : ℕ) : 0 < corankThreeGapH ell u := by
  unfold corankThreeGapH
  positivity

def corankThreeGap1 (ell u : ℕ) : ℚ :=
  13*(ell:ℚ)^3*(u:ℚ)^2 +
    130*(ell:ℚ)^3*(u:ℚ) +
    312*(ell:ℚ)^3 +
    78*(ell:ℚ)^2*(u:ℚ)^3 +
    1062*(ell:ℚ)^2*(u:ℚ)^2 +
    4692*(ell:ℚ)^2*(u:ℚ) +
    6768*(ell:ℚ)^2 +
    156*(ell:ℚ)*(u:ℚ)^4 +
    2610*(ell:ℚ)*(u:ℚ)^3 +
    16025*(ell:ℚ)*(u:ℚ)^2 +
    43010*(ell:ℚ)*(u:ℚ) +
    42744*(ell:ℚ) +
    52*(u:ℚ)^5 +
    1324*(u:ℚ)^4 +
    12080*(u:ℚ)^3 +
    50624*(u:ℚ)^2 +
    100224*(u:ℚ) +
    76608

theorem corankThreeGap1_pos (ell u : ℕ) : 0 < corankThreeGap1 ell u := by
  unfold corankThreeGap1
  positivity

def corankThreeGap2 (ell u : ℕ) : ℚ :=
  13*(ell:ℚ)^3*(u:ℚ)^2 +
    125*(ell:ℚ)^3*(u:ℚ) +
    292*(ell:ℚ)^3 +
    78*(ell:ℚ)^2*(u:ℚ)^3 +
    1032*(ell:ℚ)^2*(u:ℚ)^2 +
    4458*(ell:ℚ)^2*(u:ℚ) +
    6312*(ell:ℚ)^2 +
    156*(ell:ℚ)*(u:ℚ)^4 +
    2550*(ell:ℚ)*(u:ℚ)^3 +
    15359*(ell:ℚ)*(u:ℚ)^2 +
    40549*(ell:ℚ)*(u:ℚ) +
    39716*(ell:ℚ) +
    52*(u:ℚ)^5 +
    1304*(u:ℚ)^4 +
    11676*(u:ℚ)^3 +
    48136*(u:ℚ)^2 +
    93968*(u:ℚ) +
    70944

theorem corankThreeGap2_pos (ell u : ℕ) : 0 < corankThreeGap2 ell u := by
  unfold corankThreeGap2
  positivity

def corankThreeGap3 (ell u : ℕ) : ℚ :=
  120*(ell:ℚ)^3*(u:ℚ) +
    324*(ell:ℚ)^3 +
    720*(ell:ℚ)^2*(u:ℚ)^2 +
    4536*(ell:ℚ)^2*(u:ℚ) +
    6984*(ell:ℚ)^2 +
    1440*(ell:ℚ)*(u:ℚ)^3 +
    13536*(ell:ℚ)*(u:ℚ)^2 +
    42288*(ell:ℚ)*(u:ℚ) +
    43812*(ell:ℚ) +
    192*(u:ℚ)^4 +
    6816*(u:ℚ)^3 +
    44448*(u:ℚ)^2 +
    106368*(u:ℚ) +
    87552

theorem corankThreeGap3_pos (ell u : ℕ) : 0 < corankThreeGap3 ell u := by
  unfold corankThreeGap3
  positivity

def corankThreeGapL (ell p v : ℕ) : ℚ :=
  60*(ell:ℚ)^3*(p:ℚ)*(v:ℚ) +
    180*(ell:ℚ)^3*(p:ℚ) +
    42*(ell:ℚ)^3*(v:ℚ)^2 +
    210*(ell:ℚ)^3*(v:ℚ) +
    252*(ell:ℚ)^3 +
    360*(ell:ℚ)^2*(p:ℚ)^2*(v:ℚ) +
    1080*(ell:ℚ)^2*(p:ℚ)^2 +
    972*(ell:ℚ)^2*(p:ℚ)*(v:ℚ)^2 +
    4716*(ell:ℚ)^2*(p:ℚ)*(v:ℚ) +
    5400*(ell:ℚ)^2*(p:ℚ) +
    504*(ell:ℚ)^2*(v:ℚ)^3 +
    3420*(ell:ℚ)^2*(v:ℚ)^2 +
    7524*(ell:ℚ)^2*(v:ℚ) +
    5400*(ell:ℚ)^2 +
    720*(ell:ℚ)*(p:ℚ)^3*(v:ℚ) +
    2160*(ell:ℚ)*(p:ℚ)^3 +
    3384*(ell:ℚ)*(p:ℚ)^2*(v:ℚ)^2 +
    15984*(ell:ℚ)*(p:ℚ)^2*(v:ℚ) +
    17496*(ell:ℚ)*(p:ℚ)^2 +
    4896*(ell:ℚ)*(p:ℚ)*(v:ℚ)^3 +
    31716*(ell:ℚ)*(p:ℚ)*(v:ℚ)^2 +
    65928*(ell:ℚ)*(p:ℚ)*(v:ℚ) +
    44532*(ell:ℚ)*(p:ℚ) +
    2016*(ell:ℚ)*(v:ℚ)^4 +
    16776*(ell:ℚ)*(v:ℚ)^3 +
    51186*(ell:ℚ)*(v:ℚ)^2 +
    68226*(ell:ℚ)*(v:ℚ) +
    33660*(ell:ℚ) +
    240*(p:ℚ)^4*(v:ℚ) +
    432*(p:ℚ)^4 +
    1608*(p:ℚ)^3*(v:ℚ)^2 +
    7992*(p:ℚ)^3*(v:ℚ) +
    11664*(p:ℚ)^3 +
    3888*(p:ℚ)^2*(v:ℚ)^3 +
    31032*(p:ℚ)^2*(v:ℚ)^2 +
    79896*(p:ℚ)^2*(v:ℚ) +
    60912*(p:ℚ)^2 +
    3936*(p:ℚ)*(v:ℚ)^4 +
    42048*(p:ℚ)*(v:ℚ)^3 +
    151632*(p:ℚ)*(v:ℚ)^2 +
    218592*(p:ℚ)*(v:ℚ) +
    109296*(p:ℚ) +
    1344*(v:ℚ)^5 +
    16992*(v:ℚ)^4 +
    76992*(v:ℚ)^3 +
    160128*(v:ℚ)^2 +
    157248*(v:ℚ) +
    59616

theorem corankThreeGapL_pos (ell p v : ℕ) : 0 < corankThreeGapL ell p v := by
  unfold corankThreeGapL
  positivity

theorem corankThreeGapSingleton_certificate (ell u : ℕ) :
    288*(corankThreeCapFourMixedBound (ell+u+8) ell (u+8) 0 0-corankThreeCandidateValue (ell+u+8) (u+4)) =
      (2:ℚ)^ell*corankThreeGapSingleton ell u := by
  have hl : (ell+u+8)-(u+4)-2=ell+2 := by omega
  simp only [corankThreeCapFourMixedBound,
    corankThreeCandidateValue, corankThreePairProfileValue]
  rw [hl]
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero]
  simp only [weightedPointPairValue,matroidPointDifference,weightedLineDelta1111,
    matroidFlatContribution,matroidBooleanBeta,corankThreeGapSingleton]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

theorem corankThreeGapH_certificate (ell u : ℕ) :
    288*(corankThreeCapFourMixedBound (ell+u+8) ell (u+5) 0 1-corankThreeCandidateValue (ell+u+8) (u+4)) =
      (2:ℚ)^ell*corankThreeGapH ell u := by
  have hl : (ell+u+8)-(u+4)-2=ell+2 := by omega
  simp only [corankThreeCapFourMixedBound,
    corankThreeCandidateValue, corankThreePairProfileValue]
  rw [hl]
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero]
  simp only [weightedPointPairValue,matroidPointDifference,weightedLineDelta1111,
    matroidFlatContribution,matroidBooleanBeta,corankThreeGapH]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

theorem corankThreeGap1_certificate (ell u : ℕ) :
    288*(corankThreeCapFourMixedBound (ell+u+8) ell (u+6) 1 0-corankThreeCandidateValue (ell+u+8) (u+4)) =
      (2:ℚ)^ell*corankThreeGap1 ell u := by
  have hl : (ell+u+8)-(u+4)-2=ell+2 := by omega
  simp only [corankThreeCapFourMixedBound,
    corankThreeCandidateValue, corankThreePairProfileValue]
  rw [hl]
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero]
  simp only [weightedPointPairValue,matroidPointDifference,weightedLineDelta1111,weightedLineDelta211,
    matroidFlatContribution,matroidBooleanBeta,corankThreeGap1]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

theorem corankThreeGap2_certificate (ell u : ℕ) :
    288*(corankThreeCapFourMixedBound (ell+u+8) ell (u+4) 2 0-corankThreeCandidateValue (ell+u+8) (u+4)) =
      (2:ℚ)^ell*corankThreeGap2 ell u := by
  have hl : (ell+u+8)-(u+4)-2=ell+2 := by omega
  simp only [corankThreeCapFourMixedBound,
    corankThreeCandidateValue, corankThreePairProfileValue]
  rw [hl]
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero]
  simp only [weightedPointPairValue,matroidPointDifference,weightedLineDelta1111,weightedLineDelta211,
    matroidFlatContribution,matroidBooleanBeta,corankThreeGap2]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

theorem corankThreeGap3_certificate (ell u : ℕ) :
    288*(corankThreeCapFourSingletonBound (ell+u+8) ell (u+2) 3-corankThreeCandidateValue (ell+u+8) (u+4)) =
      (2:ℚ)^ell*corankThreeGap3 ell u := by
  have hl : (ell+u+8)-(u+4)-2=ell+2 := by omega
  simp only [ corankThreeCapFourSingletonBound,
    corankThreeCandidateValue, corankThreePairProfileValue]
  rw [hl]
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero]
  simp only [weightedPointPairValue,matroidPointDifference,weightedLineDelta211,
    matroidFlatContribution,matroidBooleanBeta,corankThreeGap3]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

theorem corankThreeGapL_certificate (ell p v : ℕ) :
    288*(corankThreeCapFourSingletonBound (ell+p+2*v+8) ell p (v+4)-corankThreeCandidateValue (ell+p+2*v+8) (p+2*v+4)) =
      (2:ℚ)^ell*corankThreeGapL ell p v := by
  have hl : (ell+p+2*v+8)-(p+2*v+4)-2=ell+2 := by omega
  simp only [ corankThreeCapFourSingletonBound,
    corankThreeCandidateValue, corankThreePairProfileValue]
  rw [hl]
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero]
  simp only [weightedPointPairValue,matroidPointDifference,weightedLineDelta211,
    matroidFlatContribution,matroidBooleanBeta,corankThreeGapL]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

/-- The six literal positive certificates cover every actual cap-four
class profile, including the all-singleton branch and unbounded doubles. -/
theorem corankThreeCapFour_profile_reference_strict (n ell g p d t : ℕ)
    (hg : 4≤g) (hn : n=ell+g+4) (hm : p+2*d+3*t=g+4)
    (ht : t≤1) (htd : t=1 → d=0) :
    corankThreeCandidateValue n g < corankThreeCapFourMixedBound n ell p d t ∨
      (t=0 ∧ corankThreeCandidateValue n g < corankThreeCapFourSingletonBound n ell p d) := by
  obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le hg
  have hn' : n=ell+u+8 := by omega
  have hg' : g=u+4 := by omega
  by_cases ht1 : t=1
  · have hd:=htd ht1
    have hp : p=u+5 := by omega
    left
    rw [hn',hg',hp,hd,ht1]
    have he:=corankThreeGapH_certificate ell u
    have hp : 0<(2:ℚ)^ell*corankThreeGapH ell u := mul_pos (by positivity) (corankThreeGapH_pos ell u)
    linarith
  · have ht0 : t=0 := by omega
    by_cases hdsmall : d≤2
    · left
      have hc : d=0 ∨ d=1 ∨ d=2 := by omega
      rcases hc with hd|hd|hd
      · have hp : p=u+8 := by omega
        rw [hn',hg',hp,hd,ht0]
        have he:=corankThreeGapSingleton_certificate ell u
        have hp : 0<(2:ℚ)^ell*corankThreeGapSingleton ell u :=
          mul_pos (by positivity) (corankThreeGapSingleton_pos ell u)
        linarith
      · have hp : p=u+6 := by omega
        rw [hn',hg',hp,hd,ht0]
        have he:=corankThreeGap1_certificate ell u
        have hp : 0<(2:ℚ)^ell*corankThreeGap1 ell u := mul_pos (by positivity) (corankThreeGap1_pos ell u)
        linarith
      · have hp : p=u+4 := by omega
        rw [hn',hg',hp,hd,ht0]
        have he:=corankThreeGap2_certificate ell u
        have hp : 0<(2:ℚ)^ell*corankThreeGap2 ell u := mul_pos (by positivity) (corankThreeGap2_pos ell u)
        linarith
    · right
      refine ⟨ht0,?_⟩
      by_cases hd3 : d=3
      · have hp : p=u+2 := by omega
        rw [hn',hg',hp,hd3]
        have he:=corankThreeGap3_certificate ell u
        have hp : 0<(2:ℚ)^ell*corankThreeGap3 ell u := mul_pos (by positivity) (corankThreeGap3_pos ell u)
        linarith
      · obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le (by omega : 4≤d)
        have hd : d=v+4 := by omega
        have hg'' : g=p+2*v+4 := by omega
        have hn'' : n=ell+p+2*v+8 := by omega
        rw [hn'',hg'',hd]
        have he:=corankThreeGapL_certificate ell p v
        have hp : 0<(2:ℚ)^ell*corankThreeGapL ell p v := mul_pos (by positivity) (corankThreeGapL_pos ell p v)
        linarith

def corankThreeCapThreeBound (n ell p d : ℕ) : ℚ :=
  corankThreePairProfileValue n ell p d 0+weightedLineDelta111 n ell/3*(p.choose 2:ℚ)

def corankThreeCapThreeD (ell u : ℕ) : ℚ :=
  1*(ell:ℚ)^3 +
    6*(ell:ℚ)^2*(u:ℚ) +
    18*(ell:ℚ)^2 +
    12*(ell:ℚ)*(u:ℚ)^2 +
    66*(ell:ℚ)*(u:ℚ) +
    89*(ell:ℚ) +
    4*(u:ℚ)^3 +
    72*(u:ℚ)^2 +
    284*(u:ℚ) +
    312

theorem corankThreeCapThreeD_pos (ell u : ℕ) : 0<corankThreeCapThreeD ell u := by
  unfold corankThreeCapThreeD
  positivity

def corankThreeCapThreeZ0 (ell u : ℕ) : ℚ :=
  1*(ell:ℚ)^3*(u:ℚ)^2 +
    10*(ell:ℚ)^3*(u:ℚ) +
    24*(ell:ℚ)^3 +
    6*(ell:ℚ)^2*(u:ℚ)^3 +
    78*(ell:ℚ)^2*(u:ℚ)^2 +
    324*(ell:ℚ)^2*(u:ℚ) +
    432*(ell:ℚ)^2 +
    12*(ell:ℚ)*(u:ℚ)^4 +
    186*(ell:ℚ)*(u:ℚ)^3 +
    1037*(ell:ℚ)*(u:ℚ)^2 +
    2474*(ell:ℚ)*(u:ℚ) +
    2136*(ell:ℚ) +
    4*(u:ℚ)^5 +
    88*(u:ℚ)^4 +
    704*(u:ℚ)^3 +
    2564*(u:ℚ)^2 +
    4320*(u:ℚ) +
    2736

theorem corankThreeCapThreeZ0_pos (ell u : ℕ) : 0<corankThreeCapThreeZ0 ell u := by
  unfold corankThreeCapThreeZ0
  positivity

def corankThreeCapThreeZ1 (ell u : ℕ) : ℚ :=
  1*(ell:ℚ)^3*(u:ℚ)^2 +
    9*(ell:ℚ)^3*(u:ℚ) +
    20*(ell:ℚ)^3 +
    6*(ell:ℚ)^2*(u:ℚ)^3 +
    72*(ell:ℚ)^2*(u:ℚ)^2 +
    282*(ell:ℚ)^2*(u:ℚ) +
    360*(ell:ℚ)^2 +
    12*(ell:ℚ)*(u:ℚ)^4 +
    174*(ell:ℚ)*(u:ℚ)^3 +
    923*(ell:ℚ)*(u:ℚ)^2 +
    2121*(ell:ℚ)*(u:ℚ) +
    1780*(ell:ℚ) +
    4*(u:ℚ)^5 +
    84*(u:ℚ)^4 +
    640*(u:ℚ)^3 +
    2244*(u:ℚ)^2 +
    3676*(u:ℚ) +
    2280

theorem corankThreeCapThreeZ1_pos (ell u : ℕ) : 0<corankThreeCapThreeZ1 ell u := by
  unfold corankThreeCapThreeZ1
  positivity

theorem weightedLineDelta111_cap_three_certificate (ell u : ℕ) :
    -24*weightedLineDelta111 (ell+u+7) ell=(2:ℚ)^ell*corankThreeCapThreeD ell u := by
  simp only [weightedLineDelta111,matroidFlatContribution,corankThreeCapThreeD]
  simp (disch := omega) only [candidateChooseThreeCast,Nat.cast_sub,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_one,pow_succ]
  norm_num
  ring

theorem weightedLineDelta111_cap_three_neg (n ell : ℕ) (hm : ell+7≤n) :
    weightedLineDelta111 n ell<0 := by
  obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le hm
  have hn : n=ell+u+7 := by omega
  rw [hn]
  have he:=weightedLineDelta111_cap_three_certificate ell u
  have hp : 0<(2:ℚ)^ell*corankThreeCapThreeD ell u :=
    mul_pos (by positivity) (corankThreeCapThreeD_pos ell u)
  linarith

theorem corankThreeCapThreeZ0_certificate (ell u : ℕ) :
    72*(corankThreeCapThreeBound (ell+u+7) ell (u+7) 0-
      corankThreeCandidateValue (ell+u+7) (u+4))=(2:ℚ)^ell*corankThreeCapThreeZ0 ell u := by
  have hl : ell+u+7-(u+4)-2=ell+1 := by omega
  simp only [corankThreeCapThreeBound,corankThreeCandidateValue,corankThreePairProfileValue]
  rw [hl]
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero]
  simp only [weightedPointPairValue,matroidPointDifference,weightedLineDelta111,
    matroidFlatContribution,matroidBooleanBeta,corankThreeCapThreeZ0]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

theorem corankThreeCapThreeZ1_certificate (ell u : ℕ) :
    72*(corankThreeCapThreeBound (ell+u+7) ell (u+5) 1-
      corankThreeCandidateValue (ell+u+7) (u+4))=(2:ℚ)^ell*corankThreeCapThreeZ1 ell u := by
  have hl : ell+u+7-(u+4)-2=ell+1 := by omega
  simp only [corankThreeCapThreeBound,corankThreeCandidateValue,corankThreePairProfileValue]
  rw [hl]
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero]
  simp only [weightedPointPairValue,matroidPointDifference,weightedLineDelta111,
    matroidFlatContribution,matroidBooleanBeta,corankThreeCapThreeZ1]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

end
end DaisyRips
