/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankNine.Incidence
import DaisyRips.Matroid.CorankEight.Loss

open Finset Set
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

theorem matroidRankEightValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℚ) (a b : ℚ) (F : Finset α) :
    matroidRankEightValue N (fun t => a*v t+b*w t) F =
      a*matroidRankEightValue N v F+b*matroidRankEightValue N w F := by
  simp only [matroidRankEightValue,matroidRankOneValue,matroidRankTwoValue_linear,
    matroidRankThreeValue_linear,matroidRankFourValue_linear,matroidRankFiveValue_linear,
    matroidRankSixValue_linear,matroidRankSevenValue_linear,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem matroidThroughRankEightValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℚ) (a b : ℚ) :
    matroidThroughRankEightValue N (fun t => a*v t+b*w t) =
      a*matroidThroughRankEightValue N v+b*matroidThroughRankEightValue N w := by
  simp only [matroidThroughRankEightValue,matroidThroughRankSevenValue_linear,
    matroidRankEightValue_linear,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

private theorem rankNine_point_chord_sum {α : Type*} [Fintype α]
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

/-- The local rank-eight incidence cancellation on actual flats. -/
theorem matroidRankEightValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 8)
    (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 8 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    matroidRankEightValue N v F =
      (∑ P ∈ matroidFlatsBelow N 7 F,
        ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N P)*matroidRankSevenValue N k P) -
      ((A:ℚ)-matroidNonloopMass N F)*matroidRankEightValue N k F := by
  have hf := ((mem_matroidRankFlatFinsets N 8 F).mp hF).1
  have h1 := rankNine_point_chord_sum N F hf A B v k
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
  unfold matroidRankEightValue
  rw [h1,hv F 8 (by decide) (by decide) hF,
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
    matroidRankCover_weighted_incidence N F hf 6]
  have split (r : ℕ) (q : Finset α → ℚ) :
      (∑ G ∈ matroidFlatsBelow N r F, ((A:ℚ)-matroidNonloopMass N G)*q G) =
      ((A:ℚ)-matroidNonloopMass N F)*(∑ G ∈ matroidFlatsBelow N r F,q G) +
        ∑ G ∈ matroidFlatsBelow N r F,
          ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N G)*q G := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro G _
    ring
  rw [split 1,split 2,split 3,split 4,split 5,split 6,split 7]
  simp only [matroidRankOneValue]
  ring

/-- The seventh incidence cancellation in the corank-nine loss proof. -/
theorem matroidThroughRankEightValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 8 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    let m := (matroidNonloopMass N N.E.toFinset:ℚ)
    matroidThroughRankEightValue N v = m/A*B + (m-A)*matroidThroughRankSevenValue N k -
      ∑ F ∈ matroidRankFlatFinsets N 8,
        ((A:ℚ)-matroidNonloopMass N F)*matroidRankEightValue N k F := by
  dsimp only
  unfold matroidThroughRankEightValue
  rw [matroidThroughRankSevenValue_chord N A B v k
    (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG),
    Finset.sum_congr rfl (fun F hF => matroidRankEightValue_chord N F hF A B v k hv),
    Finset.sum_sub_distrib,matroidRankCover_global_incidence N 7]
  unfold matroidThroughRankSevenValue
  simp_rw [mul_add,Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
  ring

def matroidCorankNineTail {α : Type*} [Fintype α] (M : Matroid α) : ℚ :=
  (2:ℚ)^M✶.loops.toFinset.card *
    ((M.E.toFinset.card-M✶.loops.toFinset.card-matroidCorankNineCap M-1).choose 3:ℚ)

def matroidCorankNinePotential {α : Type*} [Fintype α] (M : Matroid α) (t : ℕ) : ℚ :=
  matroidFlatContribution M.E.toFinset.card (M✶.loops.toFinset.card+t) -
    matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card -
    matroidCorankNineTail M * matroidNonemptyChoice t

/-- The circuit coefficient for each actual hyperplane dominates the
common coefficient at the largest hyperplane mass. -/
theorem matroidSphereLoss_dual_rank_nine_split {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=9) :
    matroidBooleanBeta M.E.toFinset.card -
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card +
      matroidThroughRankEightValue M✶ (matroidCorankNinePotential M) +
      matroidCorankNineTail M * matroidThroughRankSevenValue M✶ matroidNonemptyChoice := by
  let n := M.E.toFinset.card
  let l := M✶.loops.toFinset.card
  let v := fun t => matroidFlatContribution n (l+t)-matroidFlatContribution n l
  let c := matroidCorankNineTail M
  have hlin :
      matroidThroughRankEightValue M✶ v = matroidThroughRankEightValue M✶ (matroidCorankNinePotential M)
        + c*matroidThroughRankEightValue M✶ matroidNonemptyChoice := by
    have h := matroidThroughRankEightValue_linear M✶ (matroidCorankNinePotential M) matroidNonemptyChoice 1 c
    have he : (fun t => 1*matroidCorankNinePotential M t+c*matroidNonemptyChoice t) = v := by
      funext t
      unfold matroidCorankNinePotential
      dsimp only [c,v,l,n]
      ring
    rw [he] at h
    simpa only [one_mul] using h
  have hdom :
      c*(∑ F ∈ matroidRankFlatFinsets M✶ 8, matroidRankEightSigma M✶ F) ≤
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ 8,
        ((n-F.card-1).choose 3:ℚ)* matroidRankEightSigma M✶ F) := by
    dsimp only [c,matroidCorankNineTail,l,n]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro F hF
    apply mul_le_mul_of_nonneg_right _ (matroidRankEightSigma_nonneg M✶ F hF)
    apply Nat.cast_le.mpr
    apply Nat.choose_le_choose
    have hcap := Finset.le_sup (f:=matroidNonloopMass M✶) hF
    change matroidNonloopMass M✶ F ≤ matroidCorankNineCap M at hcap
    rw [matroidFlat_card_eq_loopMass M✶ F ((mem_matroidRankFlatFinsets M✶ 8 F).mp hF).1]
    omega
  have hw : matroidThroughRankEightValue M✶ matroidNonemptyChoice =
      matroidThroughRankSevenValue M✶ matroidNonemptyChoice +
      ∑ F ∈ matroidRankFlatFinsets M✶ 8, matroidRankEightSigma M✶ F := rfl
  rw [hw] at hlin
  have hb := matroidSphereCount_dual_rank_nine_incidence M hr
  change (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) =
    matroidBooleanBeta n - matroidFlatContribution n l - matroidThroughRankEightValue M✶ v +
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ 8,
        ((n-F.card-1).choose 3:ℚ)*matroidRankEightSigma M✶ F) at hb
  rw [hlin,mul_add] at hb
  change matroidBooleanBeta n - (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution n l + matroidThroughRankEightValue M✶ (matroidCorankNinePotential M) +
        c*matroidThroughRankSevenValue M✶ matroidNonemptyChoice
  linarith only [hb,hdom]


theorem matroidRankEightValue_eq_supportTransform {α : Type*} [Fintype α]
    (N : Matroid α) (v : ℕ→ℚ) (hv0 : v 0=0) (F : Finset α)
    (hF : F∈matroidRankFlatFinsets N 8) :
    matroidRankEightValue N v F=matroidRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩:=(mem_matroidRankFlatFinsets N 8 F).mp hF
  have h:=congrArg (matroidRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hr] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    matroidFlatsBelow,matroidRankFlatFinsets_below_zero N F hf,
    matroidRankFlatFinsets_below_self N F hf 8 hr,Finset.sum_singleton,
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
  change v (matroidNonloopMass N F)=matroidRemainderLinear v 1+
    (∑ G∈matroidFlatsBelow N 1 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 2 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 3 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 4 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 5 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 6 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 7 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    matroidRemainderLinear v (matroidSupportTransform N F) at h
  rw [h1,he1,he2,he3,he4,he5,he6,he7,zero_add] at h
  unfold matroidRankEightValue
  linarith only [h]

/-- Finite-grid eighth differences control the rank-eight closure remainder
on the actual nonloop support of the flat. -/
theorem matroidRankEightValue_nonneg_of_delta_eight {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F∈matroidRankFlatFinsets N 8)
    (v : ℕ→ℚ) (hv0 : v 0=0)
    (hΔ : ∀ z, z+8≤matroidNonloopMass N F → 0≤matroidGridDelta v 8 z) :
    0≤matroidRankEightValue N v F := by
  rw [matroidRankEightValue_eq_supportTransform N v hv0 F hF]
  obtain ⟨hf,hr⟩ := (mem_matroidRankFlatFinsets N 8 F).mp hF
  apply matroidSupportTransform_value_nonneg N F hf
  simpa only [hr] using hΔ

/-- On the hyperplane grid, nonnegative eighth differences give a
rank-seven upper bound for the truncated incidence sum. -/
theorem matroidThroughRankEightValue_chord_le {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 8 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G : ℚ) / A * B -
          ((A : ℚ) - matroidNonloopMass N G) * k (matroidNonloopMass N G))
    (hcap : ∀ F ∈ matroidRankFlatFinsets N 8, matroidNonloopMass N F ≤ A)
    (hk : k 0 = 0) (hΔ : ∀ z, z + 8 ≤ A → 0 ≤ matroidGridDelta k 8 z) :
    let m := (matroidNonloopMass N N.E.toFinset : ℚ)
    matroidThroughRankEightValue N v ≤
      m / A * B + (m - A) * matroidThroughRankSevenValue N k := by
  dsimp only
  rw [matroidThroughRankEightValue_chord N A B v k hv]
  apply sub_le_self
  apply Finset.sum_nonneg
  intro F hF
  refine mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hcap F hF))) ?_
  exact matroidRankEightValue_nonneg_of_delta_eight N F hF k hk
    (fun z hz => hΔ z (hz.trans (hcap F hF)))

end
end DaisyRips
