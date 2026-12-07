/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankSix.Incidence
import DaisyRips.Matroid.CorankFive.Loss

open Finset Set
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

theorem matroidRankFiveValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℚ) (a b : ℚ) (F : Finset α) :
    matroidRankFiveValue N (fun t => a*v t+b*w t) F =
      a*matroidRankFiveValue N v F+b*matroidRankFiveValue N w F := by
  simp only [matroidRankFiveValue,matroidRankOneValue,matroidRankTwoValue_linear,
    matroidRankThreeValue_linear,matroidRankFourValue_linear,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem matroidThroughRankFiveValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℚ) (a b : ℚ) :
    matroidThroughRankFiveValue N (fun t => a*v t+b*w t) =
      a*matroidThroughRankFiveValue N v+b*matroidThroughRankFiveValue N w := by
  simp only [matroidThroughRankFiveValue,matroidThroughRankFourValue_linear,
    matroidRankFiveValue_linear,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

private theorem rankSix_point_chord_sum {α : Type*} [Fintype α]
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

/-- The local rank-five incidence cancellation on actual flats. -/
theorem matroidRankFiveValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 5)
    (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 5 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    matroidRankFiveValue N v F =
      (∑ P ∈ matroidFlatsBelow N 4 F,
        ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N P)*matroidRankFourValue N k P) -
      ((A:ℚ)-matroidNonloopMass N F)*matroidRankFiveValue N k F := by
  have hf := ((mem_matroidRankFlatFinsets N 5 F).mp hF).1
  have h1 := rankSix_point_chord_sum N F hf A B v k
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
  unfold matroidRankFiveValue
  rw [h1,hv F 5 (by decide) (by decide) hF,
    Finset.sum_congr rfl h2,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 1,
    Finset.sum_congr rfl h3,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 2,
    Finset.sum_congr rfl h4,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 3]
  have split (r : ℕ) (q : Finset α → ℚ) :
      (∑ G ∈ matroidFlatsBelow N r F, ((A:ℚ)-matroidNonloopMass N G)*q G) =
      ((A:ℚ)-matroidNonloopMass N F)*(∑ G ∈ matroidFlatsBelow N r F,q G) +
        ∑ G ∈ matroidFlatsBelow N r F,
          ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N G)*q G := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro G _
    ring
  rw [split 1,split 2,split 3,split 4]
  simp only [matroidRankOneValue]
  ring

/-- The fourth incidence cancellation in the corank-six loss proof. -/
theorem matroidThroughRankFiveValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 5 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    let m := (matroidNonloopMass N N.E.toFinset:ℚ)
    matroidThroughRankFiveValue N v = m/A*B + (m-A)*matroidThroughRankFourValue N k -
      ∑ F ∈ matroidRankFlatFinsets N 5,
        ((A:ℚ)-matroidNonloopMass N F)*matroidRankFiveValue N k F := by
  dsimp only
  unfold matroidThroughRankFiveValue
  rw [matroidThroughRankFourValue_chord N A B v k
    (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG),
    Finset.sum_congr rfl (fun F hF => matroidRankFiveValue_chord N F hF A B v k hv),
    Finset.sum_sub_distrib,matroidRankCover_global_incidence N 4]
  unfold matroidThroughRankFourValue
  simp_rw [mul_add,Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
  ring

def matroidCorankSixTail {α : Type*} [Fintype α] (M : Matroid α) : ℚ :=
  (2:ℚ)^M✶.loops.toFinset.card *
    ((M.E.toFinset.card-M✶.loops.toFinset.card-matroidCorankSixCap M-1).choose 3:ℚ)

def matroidCorankSixPotential {α : Type*} [Fintype α] (M : Matroid α) (t : ℕ) : ℚ :=
  matroidFlatContribution M.E.toFinset.card (M✶.loops.toFinset.card+t) -
    matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card -
    matroidCorankSixTail M * matroidNonemptyChoice t

/-- The circuit coefficient for each actual hyperplane dominates the
common coefficient at the largest hyperplane mass. -/
theorem matroidSphereLoss_dual_rank_six_split {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=6) :
    matroidBooleanBeta M.E.toFinset.card -
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card +
      matroidThroughRankFiveValue M✶ (matroidCorankSixPotential M) +
      matroidCorankSixTail M * matroidThroughRankFourValue M✶ matroidNonemptyChoice := by
  let n := M.E.toFinset.card
  let l := M✶.loops.toFinset.card
  let v := fun t => matroidFlatContribution n (l+t)-matroidFlatContribution n l
  let c := matroidCorankSixTail M
  have hlin :
      matroidThroughRankFiveValue M✶ v = matroidThroughRankFiveValue M✶ (matroidCorankSixPotential M)
        + c*matroidThroughRankFiveValue M✶ matroidNonemptyChoice := by
    have h := matroidThroughRankFiveValue_linear M✶ (matroidCorankSixPotential M) matroidNonemptyChoice 1 c
    have he : (fun t => 1*matroidCorankSixPotential M t+c*matroidNonemptyChoice t) = v := by
      funext t
      unfold matroidCorankSixPotential
      dsimp only [c,v,l,n]
      ring
    rw [he] at h
    simpa only [one_mul] using h
  have hdom :
      c*(∑ F ∈ matroidRankFlatFinsets M✶ 5, matroidRankFiveSigma M✶ F) ≤
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ 5,
        ((n-F.card-1).choose 3:ℚ)* matroidRankFiveSigma M✶ F) := by
    dsimp only [c,matroidCorankSixTail,l,n]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro F hF
    apply mul_le_mul_of_nonneg_right _ (matroidRankFiveSigma_nonneg M✶ F hF)
    apply Nat.cast_le.mpr
    apply Nat.choose_le_choose
    have hcap := Finset.le_sup (f:=matroidNonloopMass M✶) hF
    change matroidNonloopMass M✶ F ≤ matroidCorankSixCap M at hcap
    rw [matroidFlat_card_eq_loopMass M✶ F ((mem_matroidRankFlatFinsets M✶ 5 F).mp hF).1]
    omega
  have hw : matroidThroughRankFiveValue M✶ matroidNonemptyChoice =
      matroidThroughRankFourValue M✶ matroidNonemptyChoice +
      ∑ F ∈ matroidRankFlatFinsets M✶ 5, matroidRankFiveSigma M✶ F := rfl
  rw [hw] at hlin
  have hb := matroidSphereCount_dual_rank_six_incidence M hr
  change (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) =
    matroidBooleanBeta n - matroidFlatContribution n l - matroidThroughRankFiveValue M✶ v +
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ 5,
        ((n-F.card-1).choose 3:ℚ)*matroidRankFiveSigma M✶ F) at hb
  rw [hlin,mul_add] at hb
  change matroidBooleanBeta n - (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution n l + matroidThroughRankFiveValue M✶ (matroidCorankSixPotential M) +
        c*matroidThroughRankFourValue M✶ matroidNonemptyChoice
  linarith only [hb,hdom]


end
end DaisyRips
