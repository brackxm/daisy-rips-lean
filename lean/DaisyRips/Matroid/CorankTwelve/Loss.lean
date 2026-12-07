/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankTwelve.Incidence
import DaisyRips.Matroid.CorankEleven.Loss

open Finset Set
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

theorem matroidRankElevenValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℚ) (a b : ℚ) (F : Finset α) :
    matroidRankElevenValue N (fun t => a*v t+b*w t) F =
      a*matroidRankElevenValue N v F+b*matroidRankElevenValue N w F := by
  simp only [matroidRankElevenValue,matroidRankOneValue,matroidRankTwoValue_linear,
    matroidRankThreeValue_linear,matroidRankFourValue_linear,matroidRankFiveValue_linear,
    matroidRankSixValue_linear,matroidRankSevenValue_linear,matroidRankEightValue_linear,matroidRankNineValue_linear,matroidRankTenValue_linear,
    Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem matroidThroughRankElevenValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℚ) (a b : ℚ) :
    matroidThroughRankElevenValue N (fun t => a*v t+b*w t) =
      a*matroidThroughRankElevenValue N v+b*matroidThroughRankElevenValue N w := by
  simp only [matroidThroughRankElevenValue,matroidThroughRankTenValue_linear,
    matroidRankElevenValue_linear,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

private theorem rankTwelve_point_chord_sum {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F:Set α))
    (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ P ∈ matroidRankFlatFinsets N 1,
      v (matroidNonloopMass N P) =
        (matroidNonloopMass N P:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N P)*k (matroidNonloopMass N P)) :
    (∑ P ∈ matroidFlatsBelow N 1 F, matroidRankOneValue N v P) =
      (matroidNonloopMass N F:ℚ)/A*B -
      ∑ P ∈ matroidFlatsBelow N 1 F, ((A:ℚ)-matroidNonloopMass N P)*matroidRankOneValue N k P := by
  have hmass : (matroidNonloopMass N F:ℚ) =
      ∑ P ∈ matroidFlatsBelow N 1 F, (matroidNonloopMass N P:ℚ) := by
    exact_mod_cast matroidNonloopMass_eq_sum_points N F hF
  unfold matroidRankOneValue
  unfold matroidFlatsBelow at *
  rw [Finset.sum_congr rfl (fun P hP => hv P (Finset.mem_filter.mp hP).1),
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← hmass]

/-- The local rank-eleven incidence cancellation on actual flats. -/
theorem matroidRankElevenValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 11)
    (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 11 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    matroidRankElevenValue N v F =
      (∑ P ∈ matroidFlatsBelow N 10 F,
        ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N P)*matroidRankTenValue N k P) -
      ((A:ℚ)-matroidNonloopMass N F)*matroidRankElevenValue N k F := by
  have hf := ((mem_matroidRankFlatFinsets N 11 F).mp hF).1
  have h1 := rankTwelve_point_chord_sum N F hf A B v k
    (fun P hP => hv P 1 (by decide) (by decide) hP)
  have h2 (L : Finset α) (hL : L ∈ matroidFlatsBelow N 2 F) :=
    matroidRankTwoValue_chord N L (Finset.mem_filter.mp hL).1 A B v k (by
      intro G hg
      exact hg.elim (hv G 1 (by decide) (by decide)) (hv G 2 (by decide) (by decide)))
  have h3 (P : Finset α) (hP : P ∈ matroidFlatsBelow N 3 F) :=
    matroidRankThreeValue_chord N P (Finset.mem_filter.mp hP).1 A B v k
      (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG)
  have h4 (P : Finset α) (hP : P ∈ matroidFlatsBelow N 4 F) :=
    matroidRankFourValue_chord N P (Finset.mem_filter.mp hP).1 A B v k
      (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG)
  have h5 (P : Finset α) (hP : P ∈ matroidFlatsBelow N 5 F) :=
    matroidRankFiveValue_chord N P (Finset.mem_filter.mp hP).1 A B v k
      (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG)
  have h6 (P : Finset α) (hP : P ∈ matroidFlatsBelow N 6 F) :=
    matroidRankSixValue_chord N P (Finset.mem_filter.mp hP).1 A B v k
      (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG)
  have h7 (P : Finset α) (hP : P ∈ matroidFlatsBelow N 7 F) :=
    matroidRankSevenValue_chord N P (Finset.mem_filter.mp hP).1 A B v k
      (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG)
  have h8 (P : Finset α) (hP : P ∈ matroidFlatsBelow N 8 F) :=
    matroidRankEightValue_chord N P (Finset.mem_filter.mp hP).1 A B v k
      (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG)
  have h9 (P : Finset α) (hP : P ∈ matroidFlatsBelow N 9 F) :=
    matroidRankNineValue_chord N P (Finset.mem_filter.mp hP).1 A B v k
      (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG)
  have h10 (P : Finset α) (hP : P ∈ matroidFlatsBelow N 10 F) :=
    matroidRankTenValue_chord N P (Finset.mem_filter.mp hP).1 A B v k
      (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG)
  unfold matroidRankElevenValue
  rw [h1,hv F 11 (by decide) (by decide) hF,
    Finset.sum_congr rfl h2,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 1,
    Finset.sum_congr rfl h3,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 2,
    Finset.sum_congr rfl h4,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 3,
    Finset.sum_congr rfl h5,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 4,
    Finset.sum_congr rfl h6,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 5,
    Finset.sum_congr rfl h7,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 6,
    Finset.sum_congr rfl h8,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 7,
    Finset.sum_congr rfl h9,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 8,
    Finset.sum_congr rfl h10,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 9]
  have split (r : ℕ) (q : Finset α → ℚ) :
      (∑ G ∈ matroidFlatsBelow N r F, ((A:ℚ)-matroidNonloopMass N G)*q G) =
      ((A:ℚ)-matroidNonloopMass N F)*(∑ G ∈ matroidFlatsBelow N r F,q G) +
        ∑ G ∈ matroidFlatsBelow N r F,
          ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N G)*q G := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro G _
    ring
  rw [split 1,split 2,split 3,split 4,split 5,split 6,split 7,split 8,split 9,split 10]
  simp only [matroidRankOneValue]
  ring

/-- The rank-eleven incidence cancellation in the corank-twelve loss proof. -/
theorem matroidThroughRankElevenValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 11 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    let m := (matroidNonloopMass N N.E.toFinset:ℚ)
    matroidThroughRankElevenValue N v = m/A*B + (m-A)*matroidThroughRankTenValue N k -
      ∑ F ∈ matroidRankFlatFinsets N 11,
        ((A:ℚ)-matroidNonloopMass N F)*matroidRankElevenValue N k F := by
  dsimp only
  unfold matroidThroughRankElevenValue
  rw [matroidThroughRankTenValue_chord N A B v k
    (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG),
    Finset.sum_congr rfl (fun F hF => matroidRankElevenValue_chord N F hF A B v k hv),
    Finset.sum_sub_distrib,matroidRankCover_global_incidence N 10]
  unfold matroidThroughRankTenValue
  simp_rw [mul_add,Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
  ring

def matroidCorankTwelveTail {α : Type*} [Fintype α] (M : Matroid α) : ℚ :=
  (2:ℚ)^M✶.loops.toFinset.card *
    ((M.E.toFinset.card-M✶.loops.toFinset.card-matroidCorankTwelveCap M-1).choose 3:ℚ)

def matroidCorankTwelvePotential {α : Type*} [Fintype α] (M : Matroid α) (t : ℕ) : ℚ :=
  matroidFlatContribution M.E.toFinset.card (M✶.loops.toFinset.card+t) -
    matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card -
    matroidCorankTwelveTail M * matroidNonemptyChoice t

/-- The circuit coefficient for each actual hyperplane dominates the
common coefficient at the largest hyperplane mass. -/
theorem matroidSphereLoss_dual_rank_twelve_split {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=12) :
    matroidBooleanBeta M.E.toFinset.card -
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card +
      matroidThroughRankElevenValue M✶ (matroidCorankTwelvePotential M) +
      matroidCorankTwelveTail M * matroidThroughRankTenValue M✶ matroidNonemptyChoice := by
  let n := M.E.toFinset.card
  let l := M✶.loops.toFinset.card
  let v := fun t => matroidFlatContribution n (l+t)-matroidFlatContribution n l
  let c := matroidCorankTwelveTail M
  have hlin :
      matroidThroughRankElevenValue M✶ v = matroidThroughRankElevenValue M✶ (matroidCorankTwelvePotential M)
        + c*matroidThroughRankElevenValue M✶ matroidNonemptyChoice := by
    have h := matroidThroughRankElevenValue_linear M✶ (matroidCorankTwelvePotential M) matroidNonemptyChoice 1 c
    have he : (fun t => 1*matroidCorankTwelvePotential M t+c*matroidNonemptyChoice t) = v := by
      funext t
      unfold matroidCorankTwelvePotential
      dsimp only [c,v,l,n]
      ring
    rw [he] at h
    simpa only [one_mul] using h
  have hdom :
      c*(∑ F ∈ matroidRankFlatFinsets M✶ 11, matroidRankElevenSigma M✶ F) ≤
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ 11,
        ((n-F.card-1).choose 3:ℚ)* matroidRankElevenSigma M✶ F) := by
    dsimp only [c,matroidCorankTwelveTail,l,n]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro F hF
    apply mul_le_mul_of_nonneg_right _ (matroidRankElevenSigma_nonneg M✶ F hF)
    apply Nat.cast_le.mpr
    apply Nat.choose_le_choose
    have hcap := Finset.le_sup (f:=matroidNonloopMass M✶) hF
    change matroidNonloopMass M✶ F ≤ matroidCorankTwelveCap M at hcap
    rw [matroidFlat_card_eq_loopMass M✶ F ((mem_matroidRankFlatFinsets M✶ 11 F).mp hF).1]
    omega
  have hw : matroidThroughRankElevenValue M✶ matroidNonemptyChoice =
      matroidThroughRankTenValue M✶ matroidNonemptyChoice +
      ∑ F ∈ matroidRankFlatFinsets M✶ 11, matroidRankElevenSigma M✶ F := rfl
  rw [hw] at hlin
  have hb := matroidSphereCount_dual_rank_twelve_incidence M hr
  change (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) =
    matroidBooleanBeta n - matroidFlatContribution n l - matroidThroughRankElevenValue M✶ v +
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ 11,
        ((n-F.card-1).choose 3:ℚ)*matroidRankElevenSigma M✶ F) at hb
  rw [hlin,mul_add] at hb
  change matroidBooleanBeta n - (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution n l + matroidThroughRankElevenValue M✶ (matroidCorankTwelvePotential M) +
        c*matroidThroughRankTenValue M✶ matroidNonemptyChoice
  linarith only [hb,hdom]


theorem matroidRankElevenValue_eq_supportTransform {α : Type*} [Fintype α]
    (N : Matroid α) (v : ℕ→ℚ) (hv0 : v 0=0) (F : Finset α)
    (hF : F∈matroidRankFlatFinsets N 11) :
    matroidRankElevenValue N v F=matroidRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩:=(mem_matroidRankFlatFinsets N 11 F).mp hF
  have h:=congrArg (matroidRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hr] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    matroidFlatsBelow,matroidRankFlatFinsets_below_zero N F hf,
    matroidRankFlatFinsets_below_self N F hf 11 hr,Finset.sum_singleton,
    matroidSupportTransform_loops,map_add,map_sum,matroidRemainderLinear_X_pow] at h
  have h1 : matroidRemainderLinear v 1=0 := by
    simpa only [pow_zero,hv0] using matroidRemainderLinear_X_pow v 0
  have he1 : (∑ G∈matroidFlatsBelow N 1 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 1 F,matroidRankOneValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankOneValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he2 : (∑ G∈matroidFlatsBelow N 2 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 2 F,matroidRankTwoValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankTwoValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he3 : (∑ G∈matroidFlatsBelow N 3 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 3 F,matroidRankThreeValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankThreeValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he4 : (∑ G∈matroidFlatsBelow N 4 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 4 F,matroidRankFourValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankFourValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he5 : (∑ G∈matroidFlatsBelow N 5 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 5 F,matroidRankFiveValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankFiveValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he6 : (∑ G∈matroidFlatsBelow N 6 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 6 F,matroidRankSixValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankSixValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he7 : (∑ G∈matroidFlatsBelow N 7 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 7 F,matroidRankSevenValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankSevenValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he8 : (∑ G∈matroidFlatsBelow N 8 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 8 F,matroidRankEightValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankEightValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he9 : (∑ G∈matroidFlatsBelow N 9 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 9 F,matroidRankNineValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankNineValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he10 : (∑ G∈matroidFlatsBelow N 10 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 10 F,matroidRankTenValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankTenValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  change v (matroidNonloopMass N F)=matroidRemainderLinear v 1+
    (∑ G∈matroidFlatsBelow N 1 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 2 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 3 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 4 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 5 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 6 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 7 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 8 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 9 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 10 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    matroidRemainderLinear v (matroidSupportTransform N F) at h
  rw [h1,he1,he2,he3,he4,he5,he6,he7,he8,he9,he10,zero_add] at h
  unfold matroidRankElevenValue
  linarith only [h]

/-- Finite-grid eleventh differences control the rank-eleven closure remainder
on the actual nonloop support of the flat. -/
theorem matroidRankElevenValue_nonneg_of_delta_eleven {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F∈matroidRankFlatFinsets N 11)
    (v : ℕ→ℚ) (hv0 : v 0=0)
    (hΔ : ∀ z, z+11≤matroidNonloopMass N F → 0≤matroidGridDelta v 11 z) :
    0≤matroidRankElevenValue N v F := by
  rw [matroidRankElevenValue_eq_supportTransform N v hv0 F hF]
  obtain ⟨hf,hr⟩ := (mem_matroidRankFlatFinsets N 11 F).mp hF
  apply matroidSupportTransform_value_nonneg N F hf
  simpa only [hr] using hΔ

/-- On the hyperplane grid, nonnegative eleventh differences give a
rank-ten upper bound for the truncated incidence sum. -/
theorem matroidThroughRankElevenValue_chord_le {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 11 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G : ℚ) / A * B -
          ((A : ℚ) - matroidNonloopMass N G) * k (matroidNonloopMass N G))
    (hcap : ∀ F ∈ matroidRankFlatFinsets N 11, matroidNonloopMass N F ≤ A)
    (hk : k 0 = 0) (hΔ : ∀ z, z + 11 ≤ A → 0 ≤ matroidGridDelta k 11 z) :
    let m := (matroidNonloopMass N N.E.toFinset : ℚ)
    matroidThroughRankElevenValue N v ≤
      m / A * B + (m - A) * matroidThroughRankTenValue N k := by
  dsimp only
  rw [matroidThroughRankElevenValue_chord N A B v k hv]
  apply sub_le_self
  apply Finset.sum_nonneg
  intro F hF
  refine mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hcap F hF))) ?_
  exact matroidRankElevenValue_nonneg_of_delta_eleven N F hF k hk
    (fun z hz => hΔ z (hz.trans (hcap F hF)))

end
end DaisyRips
