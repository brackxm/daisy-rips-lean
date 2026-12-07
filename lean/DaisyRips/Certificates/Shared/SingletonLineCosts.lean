/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.CandidateGaps

open Finset
open scoped Classical
namespace DaisyRips
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Cost of a pure line with k singleton class-points. -/
def singletonLineDelta (n ell k : ℕ) : ℚ :=
  (k:ℚ)*matroidPointDifference n ell 1-matroidPointDifference n ell k+
  (2:ℚ)^ell*((2:ℚ)^k-(k:ℚ)-1)*((n-ell-k-1).choose 3:ℚ)-
  (k.choose 2:ℚ)*weightedPointPairValue n ell 1 1

def singletonRatio2 (ell u : ℕ) : ℚ :=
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

theorem singletonRatio2_pos (ell u : ℕ) : 0<singletonRatio2 ell u := by
  unfold singletonRatio2
  positivity

def singletonRatio3 (ell u : ℕ) : ℚ :=
  6*(ell:ℚ)^3 +
    36*(ell:ℚ)^2*(u:ℚ) +
    132*(ell:ℚ)^2 +
    72*(ell:ℚ)*(u:ℚ)^2 +
    492*(ell:ℚ)*(u:ℚ) +
    846*(ell:ℚ) +
    24*(u:ℚ)^3 +
    504*(u:ℚ)^2 +
    2160*(u:ℚ) +
    2592

theorem singletonRatio3_pos (ell u : ℕ) : 0<singletonRatio3 ell u := by
  unfold singletonRatio3
  positivity

def singletonRatio4 (ell u : ℕ) : ℚ :=
  23*(ell:ℚ)^3 +
    138*(ell:ℚ)^2*(u:ℚ) +
    594*(ell:ℚ)^2 +
    276*(ell:ℚ)*(u:ℚ)^2 +
    2238*(ell:ℚ)*(u:ℚ) +
    4627*(ell:ℚ) +
    92*(u:ℚ)^3 +
    2208*(u:ℚ)^2 +
    10492*(u:ℚ) +
    14328

theorem singletonRatio4_pos (ell u : ℕ) : 0<singletonRatio4 ell u := by
  unfold singletonRatio4
  positivity

def singletonRatioLarge (ell x u U : ℕ) : ℚ :=
  1*(ell:ℚ)^3*(x:ℚ)*(U:ℚ) +
    1*(ell:ℚ)^3*(x:ℚ) +
    2*(ell:ℚ)^3*(U:ℚ) +
    8*(ell:ℚ)^3 +
    3*(ell:ℚ)^2*(x:ℚ)^2*(U:ℚ) +
    6*(ell:ℚ)^2*(x:ℚ)^2 +
    6*(ell:ℚ)^2*(x:ℚ)*(u:ℚ)*(U:ℚ) +
    6*(ell:ℚ)^2*(x:ℚ)*(u:ℚ) +
    39*(ell:ℚ)^2*(x:ℚ)*(U:ℚ) +
    96*(ell:ℚ)^2*(x:ℚ) +
    12*(ell:ℚ)^2*(u:ℚ)*(U:ℚ) +
    48*(ell:ℚ)^2*(u:ℚ) +
    54*(ell:ℚ)^2*(U:ℚ) +
    396*(ell:ℚ)^2 +
    3*(ell:ℚ)*(x:ℚ)^3*(U:ℚ) +
    12*(ell:ℚ)*(x:ℚ)^3 +
    12*(ell:ℚ)*(x:ℚ)^2*(u:ℚ)*(U:ℚ) +
    24*(ell:ℚ)*(x:ℚ)^2*(u:ℚ) +
    72*(ell:ℚ)*(x:ℚ)^2*(U:ℚ) +
    282*(ell:ℚ)*(x:ℚ)^2 +
    12*(ell:ℚ)*(x:ℚ)*(u:ℚ)^2*(U:ℚ) +
    12*(ell:ℚ)*(x:ℚ)*(u:ℚ)^2 +
    150*(ell:ℚ)*(x:ℚ)*(u:ℚ)*(U:ℚ) +
    378*(ell:ℚ)*(x:ℚ)*(u:ℚ) +
    452*(ell:ℚ)*(x:ℚ)*(U:ℚ) +
    2255*(ell:ℚ)*(x:ℚ) +
    24*(ell:ℚ)*(u:ℚ)^2*(U:ℚ) +
    96*(ell:ℚ)*(u:ℚ)^2 +
    204*(ell:ℚ)*(u:ℚ)*(U:ℚ) +
    1536*(ell:ℚ)*(u:ℚ) +
    412*(ell:ℚ)*(U:ℚ) +
    6148*(ell:ℚ) +
    1*(x:ℚ)^4*(U:ℚ) +
    8*(x:ℚ)^4 +
    6*(x:ℚ)^3*(u:ℚ)*(U:ℚ) +
    24*(x:ℚ)^3*(u:ℚ) +
    35*(x:ℚ)^3*(U:ℚ) +
    244*(x:ℚ)^3 +
    12*(x:ℚ)^2*(u:ℚ)^2*(U:ℚ) +
    12*(x:ℚ)^2*(u:ℚ)^2 +
    138*(x:ℚ)^2*(u:ℚ)*(U:ℚ) +
    492*(x:ℚ)^2*(u:ℚ) +
    398*(x:ℚ)^2*(U:ℚ) +
    2764*(x:ℚ)^2 +
    4*(x:ℚ)*(u:ℚ)^3*(U:ℚ) +
    4*(x:ℚ)*(u:ℚ)^3 +
    132*(x:ℚ)*(u:ℚ)^2*(U:ℚ) +
    204*(x:ℚ)*(u:ℚ)^2 +
    848*(x:ℚ)*(u:ℚ)*(U:ℚ) +
    3560*(x:ℚ)*(u:ℚ) +
    1600*(x:ℚ)*(U:ℚ) +
    14024*(x:ℚ) +
    8*(u:ℚ)^3*(U:ℚ) +
    32*(u:ℚ)^3 +
    216*(u:ℚ)^2*(U:ℚ) +
    864*(u:ℚ)^2 +
    1000*(u:ℚ)*(U:ℚ) +
    9040*(u:ℚ) +
    1152*(U:ℚ) +
    27168

theorem singletonRatioLarge_pos (ell x u U : ℕ) : 0<singletonRatioLarge ell x u U := by
  unfold singletonRatioLarge
  positivity

def singletonGap3 (ell u : ℕ) : ℚ :=
  2*(ell:ℚ)^3*(u:ℚ)^2 +
    20*(ell:ℚ)^3*(u:ℚ) +
    48*(ell:ℚ)^3 +
    12*(ell:ℚ)^2*(u:ℚ)^3 +
    156*(ell:ℚ)^2*(u:ℚ)^2 +
    648*(ell:ℚ)^2*(u:ℚ) +
    864*(ell:ℚ)^2 +
    24*(ell:ℚ)*(u:ℚ)^4 +
    372*(ell:ℚ)*(u:ℚ)^3 +
    2074*(ell:ℚ)*(u:ℚ)^2 +
    4948*(ell:ℚ)*(u:ℚ) +
    4272*(ell:ℚ) +
    8*(u:ℚ)^5 +
    176*(u:ℚ)^4 +
    1408*(u:ℚ)^3 +
    5128*(u:ℚ)^2 +
    8640*(u:ℚ) +
    5472

theorem singletonGap3_pos (ell u : ℕ) : 0<singletonGap3 ell u := by
  unfold singletonGap3
  positivity

def singletonGap4 (ell u : ℕ) : ℚ :=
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

theorem singletonGap4_pos (ell u : ℕ) : 0<singletonGap4 ell u := by
  unfold singletonGap4
  positivity

def singletonGapLarge (ell x u U : ℕ) : ℚ :=
  1*(ell:ℚ)^3*(x:ℚ)^2*(u:ℚ)^2*(U:ℚ) +
    13*(ell:ℚ)^3*(x:ℚ)^2*(u:ℚ)*(U:ℚ) +
    8*(ell:ℚ)^3*(x:ℚ)^2*(u:ℚ) +
    36*(ell:ℚ)^3*(x:ℚ)^2*(U:ℚ) +
    32*(ell:ℚ)^3*(x:ℚ)^2 +
    9*(ell:ℚ)^3*(x:ℚ)*(u:ℚ)^2*(U:ℚ) +
    8*(ell:ℚ)^3*(x:ℚ)*(u:ℚ)^2 +
    101*(ell:ℚ)^3*(x:ℚ)*(u:ℚ)*(U:ℚ) +
    160*(ell:ℚ)^3*(x:ℚ)*(u:ℚ) +
    260*(ell:ℚ)^3*(x:ℚ)*(U:ℚ) +
    512*(ell:ℚ)^3*(x:ℚ) +
    12*(ell:ℚ)^3*(u:ℚ)^2*(U:ℚ) +
    48*(ell:ℚ)^3*(u:ℚ)^2 +
    124*(ell:ℚ)^3*(u:ℚ)*(U:ℚ) +
    656*(ell:ℚ)^3*(u:ℚ) +
    304*(ell:ℚ)^3*(U:ℚ) +
    1856*(ell:ℚ)^3 +
    3*(ell:ℚ)^2*(x:ℚ)^3*(u:ℚ)^2*(U:ℚ) +
    39*(ell:ℚ)^2*(x:ℚ)^3*(u:ℚ)*(U:ℚ) +
    48*(ell:ℚ)^2*(x:ℚ)^3*(u:ℚ) +
    108*(ell:ℚ)^2*(x:ℚ)^3*(U:ℚ) +
    192*(ell:ℚ)^2*(x:ℚ)^3 +
    6*(ell:ℚ)^2*(x:ℚ)^2*(u:ℚ)^3*(U:ℚ) +
    132*(ell:ℚ)^2*(x:ℚ)^2*(u:ℚ)^2*(U:ℚ) +
    96*(ell:ℚ)^2*(x:ℚ)^2*(u:ℚ)^2 +
    882*(ell:ℚ)^2*(x:ℚ)^2*(u:ℚ)*(U:ℚ) +
    1488*(ell:ℚ)^2*(x:ℚ)^2*(u:ℚ) +
    1800*(ell:ℚ)^2*(x:ℚ)^2*(U:ℚ) +
    4416*(ell:ℚ)^2*(x:ℚ)^2 +
    54*(ell:ℚ)^2*(x:ℚ)*(u:ℚ)^3*(U:ℚ) +
    48*(ell:ℚ)^2*(x:ℚ)*(u:ℚ)^3 +
    885*(ell:ℚ)^2*(x:ℚ)*(u:ℚ)^2*(U:ℚ) +
    1584*(ell:ℚ)^2*(x:ℚ)*(u:ℚ)^2 +
    4671*(ell:ℚ)^2*(x:ℚ)*(u:ℚ)*(U:ℚ) +
    13824*(ell:ℚ)^2*(x:ℚ)*(u:ℚ) +
    7980*(ell:ℚ)^2*(x:ℚ)*(U:ℚ) +
    33024*(ell:ℚ)^2*(x:ℚ) +
    72*(ell:ℚ)^2*(u:ℚ)^3*(U:ℚ) +
    288*(ell:ℚ)^2*(u:ℚ)^3 +
    1020*(ell:ℚ)^2*(u:ℚ)^2*(U:ℚ) +
    6000*(ell:ℚ)^2*(u:ℚ)^2 +
    4596*(ell:ℚ)^2*(u:ℚ)*(U:ℚ) +
    39504*(ell:ℚ)^2*(u:ℚ) +
    6672*(ell:ℚ)^2*(U:ℚ) +
    80448*(ell:ℚ)^2 +
    3*(ell:ℚ)*(x:ℚ)^4*(u:ℚ)^2*(U:ℚ) +
    39*(ell:ℚ)*(x:ℚ)^4*(u:ℚ)*(U:ℚ) +
    96*(ell:ℚ)*(x:ℚ)^4*(u:ℚ) +
    108*(ell:ℚ)*(x:ℚ)^4*(U:ℚ) +
    384*(ell:ℚ)*(x:ℚ)^4 +
    12*(ell:ℚ)*(x:ℚ)^3*(u:ℚ)^3*(U:ℚ) +
    237*(ell:ℚ)*(x:ℚ)^3*(u:ℚ)^2*(U:ℚ) +
    288*(ell:ℚ)*(x:ℚ)^3*(u:ℚ)^2 +
    1461*(ell:ℚ)*(x:ℚ)^3*(u:ℚ)*(U:ℚ) +
    3984*(ell:ℚ)*(x:ℚ)^3*(u:ℚ) +
    2820*(ell:ℚ)*(x:ℚ)^3*(U:ℚ) +
    11328*(ell:ℚ)*(x:ℚ)^3 +
    12*(ell:ℚ)*(x:ℚ)^2*(u:ℚ)^4*(U:ℚ) +
    366*(ell:ℚ)*(x:ℚ)^2*(u:ℚ)^3*(U:ℚ) +
    288*(ell:ℚ)*(x:ℚ)^2*(u:ℚ)^3 +
    3764*(ell:ℚ)*(x:ℚ)^2*(u:ℚ)^2*(U:ℚ) +
    7392*(ell:ℚ)*(x:ℚ)^2*(u:ℚ)^2 +
    15974*(ell:ℚ)*(x:ℚ)^2*(u:ℚ)*(U:ℚ) +
    56008*(ell:ℚ)*(x:ℚ)^2*(u:ℚ) +
    24024*(ell:ℚ)*(x:ℚ)^2*(U:ℚ) +
    124192*(ell:ℚ)*(x:ℚ)^2 +
    108*(ell:ℚ)*(x:ℚ)*(u:ℚ)^4*(U:ℚ) +
    96*(ell:ℚ)*(x:ℚ)*(u:ℚ)^4 +
    2274*(ell:ℚ)*(x:ℚ)*(u:ℚ)^3*(U:ℚ) +
    4368*(ell:ℚ)*(x:ℚ)*(u:ℚ)^3 +
    17526*(ell:ℚ)*(x:ℚ)*(u:ℚ)^2*(U:ℚ) +
    60520*(ell:ℚ)*(x:ℚ)*(u:ℚ)^2 +
    58660*(ell:ℚ)*(x:ℚ)*(u:ℚ)*(U:ℚ) +
    328544*(ell:ℚ)*(x:ℚ)*(u:ℚ) +
    72112*(ell:ℚ)*(x:ℚ)*(U:ℚ) +
    600832*(ell:ℚ)*(x:ℚ) +
    144*(ell:ℚ)*(u:ℚ)^4*(U:ℚ) +
    576*(ell:ℚ)*(u:ℚ)^4 +
    2520*(ell:ℚ)*(u:ℚ)^3*(U:ℚ) +
    15840*(ell:ℚ)*(u:ℚ)^3 +
    15720*(ell:ℚ)*(u:ℚ)^2*(U:ℚ) +
    159360*(ell:ℚ)*(u:ℚ)^2 +
    40880*(ell:ℚ)*(u:ℚ)*(U:ℚ) +
    691840*(ell:ℚ)*(u:ℚ) +
    36416*(ell:ℚ)*(U:ℚ) +
    1083904*(ell:ℚ) +
    1*(x:ℚ)^5*(u:ℚ)^2*(U:ℚ) +
    13*(x:ℚ)^5*(u:ℚ)*(U:ℚ) +
    64*(x:ℚ)^5*(u:ℚ) +
    36*(x:ℚ)^5*(U:ℚ) +
    256*(x:ℚ)^5 +
    6*(x:ℚ)^4*(u:ℚ)^3*(U:ℚ) +
    114*(x:ℚ)^4*(u:ℚ)^2*(U:ℚ) +
    256*(x:ℚ)^4*(u:ℚ)^2 +
    680*(x:ℚ)^4*(u:ℚ)*(U:ℚ) +
    3296*(x:ℚ)^4*(u:ℚ) +
    1280*(x:ℚ)^4*(U:ℚ) +
    9088*(x:ℚ)^4 +
    12*(x:ℚ)^3*(u:ℚ)^4*(U:ℚ) +
    312*(x:ℚ)^3*(u:ℚ)^3*(U:ℚ) +
    352*(x:ℚ)^3*(u:ℚ)^3 +
    2891*(x:ℚ)^3*(u:ℚ)^2*(U:ℚ) +
    8544*(x:ℚ)^3*(u:ℚ)^2 +
    11427*(x:ℚ)^3*(u:ℚ)*(U:ℚ) +
    60608*(x:ℚ)^3*(u:ℚ) +
    16348*(x:ℚ)^3*(U:ℚ) +
    128448*(x:ℚ)^3 +
    4*(x:ℚ)^2*(u:ℚ)^5*(U:ℚ) +
    240*(x:ℚ)^2*(u:ℚ)^4*(U:ℚ) +
    192*(x:ℚ)^2*(u:ℚ)^4 +
    3790*(x:ℚ)^2*(u:ℚ)^3*(U:ℚ) +
    7872*(x:ℚ)^2*(u:ℚ)^3 +
    25326*(x:ℚ)^2*(u:ℚ)^2*(U:ℚ) +
    102464*(x:ℚ)^2*(u:ℚ)^2 +
    77456*(x:ℚ)^2*(u:ℚ)*(U:ℚ) +
    521632*(x:ℚ)^2*(u:ℚ) +
    89680*(x:ℚ)^2*(U:ℚ) +
    904640*(x:ℚ)^2 +
    36*(x:ℚ)*(u:ℚ)^5*(U:ℚ) +
    32*(x:ℚ)*(u:ℚ)^5 +
    1268*(x:ℚ)*(u:ℚ)^4*(U:ℚ) +
    2560*(x:ℚ)*(u:ℚ)^4 +
    15020*(x:ℚ)*(u:ℚ)^3*(U:ℚ) +
    57152*(x:ℚ)*(u:ℚ)^3 +
    79612*(x:ℚ)*(u:ℚ)^2*(U:ℚ) +
    529376*(x:ℚ)*(u:ℚ)^2 +
    196176*(x:ℚ)*(u:ℚ)*(U:ℚ) +
    2149696*(x:ℚ)*(u:ℚ) +
    183152*(x:ℚ)*(U:ℚ) +
    3178112*(x:ℚ) +
    48*(u:ℚ)^5*(U:ℚ) +
    192*(u:ℚ)^5 +
    1328*(u:ℚ)^4*(U:ℚ) +
    8512*(u:ℚ)^4 +
    12368*(u:ℚ)^3*(U:ℚ) +
    136192*(u:ℚ)^3 +
    48112*(u:ℚ)^2*(U:ℚ) +
    1003328*(u:ℚ)^2 +
    73120*(u:ℚ)*(U:ℚ) +
    3439040*(u:ℚ) +
    20544*(U:ℚ) +
    4459776

theorem singletonGapLarge_pos (ell x u U : ℕ) : 0<singletonGapLarge ell x u U := by
  unfold singletonGapLarge
  positivity

theorem singletonRatio2_certificate (ell u : ℕ) :
    24*(3*singletonLineDelta (ell+u+7) ell 2-1*singletonLineDelta (ell+u+7) ell 3)=
      (2:ℚ)^ell*singletonRatio2 ell u := by
  simp only [singletonLineDelta,weightedPointPairValue,matroidPointDifference,matroidFlatContribution,singletonRatio2]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_succ]
  norm_num
  ring

theorem singletonRatio3_certificate (ell u : ℕ) :
    24*(4*singletonLineDelta (ell+u+8) ell 3-2*singletonLineDelta (ell+u+8) ell 4)=
      (2:ℚ)^ell*singletonRatio3 ell u := by
  simp only [singletonLineDelta,weightedPointPairValue,matroidPointDifference,matroidFlatContribution,singletonRatio3]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_succ]
  norm_num
  ring

theorem singletonRatio4_certificate (ell u : ℕ) :
    24*(5*singletonLineDelta (ell+u+9) ell 4-3*singletonLineDelta (ell+u+9) ell 5)=
      (2:ℚ)^ell*singletonRatio4 ell u := by
  simp only [singletonLineDelta,weightedPointPairValue,matroidPointDifference,matroidFlatContribution,singletonRatio4]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_succ]
  norm_num
  ring

theorem singletonRatioLarge_certificate (ell x u : ℕ) :
    24*(((x:ℚ)+6)*singletonLineDelta (ell+x+u+10) ell (x+5)-
      ((x:ℚ)+4)*singletonLineDelta (ell+x+u+10) ell (x+6))=
      (2:ℚ)^ell*singletonRatioLarge ell x u (2^(x+5)) := by
  simp only [singletonLineDelta,weightedPointPairValue,matroidPointDifference,matroidFlatContribution,singletonRatioLarge]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

theorem singletonGap3_certificate (ell u : ℕ) :
    24*(6*(corankThreePairProfileValue (ell+u+7) ell (u+7) 0 0-
      corankThreeCandidateValue (ell+u+7) (u+4))+
      ((u:ℚ)+7)*((u:ℚ)+6)*singletonLineDelta (ell+u+7) ell 3)=
      (2:ℚ)^ell*singletonGap3 ell u := by
  have hl : (ell+u+7)-(u+4)-2=ell+1 := by omega
  simp only [corankThreeCandidateValue,corankThreePairProfileValue]
  rw [hl]
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero]
  simp only [singletonLineDelta,weightedPointPairValue,matroidPointDifference,matroidFlatContribution,matroidBooleanBeta,singletonGap3]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

theorem singletonGap4_certificate (ell u : ℕ) :
    24*(12*(corankThreePairProfileValue (ell+u+8) ell (u+8) 0 0-
      corankThreeCandidateValue (ell+u+8) (u+4))+
      ((u:ℚ)+8)*((u:ℚ)+7)*singletonLineDelta (ell+u+8) ell 4)=
      (2:ℚ)^ell*singletonGap4 ell u := by
  have hl : (ell+u+8)-(u+4)-2=ell+2 := by omega
  simp only [corankThreeCandidateValue,corankThreePairProfileValue]
  rw [hl]
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero]
  simp only [singletonLineDelta,weightedPointPairValue,matroidPointDifference,matroidFlatContribution,matroidBooleanBeta,singletonGap4]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

theorem singletonGapLarge_certificate (ell x u : ℕ) :
    192*((((x:ℚ)+5)*((x:ℚ)+4))*(corankThreePairProfileValue (ell+x+u+9) ell (x+u+9) 0 0-
      corankThreeCandidateValue (ell+x+u+9) (u+4))+
      ((x:ℚ)+u+9)*((x:ℚ)+u+8)*singletonLineDelta (ell+x+u+9) ell (x+5))=
      (2:ℚ)^ell*singletonGapLarge ell x u (2^(x+5)) := by
  have hl : ell+x+u+9-(u+4)-2=ell+x+3 := by omega
  simp only [corankThreeCandidateValue,corankThreePairProfileValue]
  rw [hl]
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero]
  simp only [singletonLineDelta,weightedPointPairValue,matroidPointDifference,matroidFlatContribution,matroidBooleanBeta,singletonGapLarge]
  simp (disch := omega) only [candidateChooseThreeCast,candidateChooseTwoCast,Nat.cast_sub,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_add,pow_succ]
  norm_num
  ring

end
end DaisyRips
