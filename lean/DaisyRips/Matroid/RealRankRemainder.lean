/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankFive.RealLoss
import DaisyRips.Matroid.RankRemainder

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

def matroidRealRemainderLinear (v : ℕ→ℝ) : Polynomial ℚ →ₗ[ℚ] ℝ :=
  Polynomial.lsum (fun j => LinearMap.toSpanSingleton ℚ ℝ (v j))

@[simp] theorem matroidRealRemainderLinear_X_pow (v : ℕ→ℝ) (j : ℕ) :
    matroidRealRemainderLinear v (Polynomial.X^j)=v j := by
  simp [matroidRealRemainderLinear,Polynomial.lsum,Polynomial.sum,
    Polynomial.X_pow_eq_monomial]

/-- Iterated unit differences, keeping the finite grid explicit. -/
def matroidRealGridDelta (v : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0,t => v t
  | r+1,t => matroidRealGridDelta v r (t+1)-matroidRealGridDelta v r t

theorem matroidRealRemainderLinear_delta (v : ℕ→ℝ) (r t : ℕ) :
    matroidRealRemainderLinear v (Polynomial.X^t*(Polynomial.X-1)^r)=matroidRealGridDelta v r t := by
  induction r generalizing t with
  | zero => simp [matroidRealGridDelta]
  | succ r ih =>
    have he : (Polynomial.X:Polynomial ℚ)^t*(Polynomial.X-1)^(r+1) =
        Polynomial.X^(t+1)*(Polynomial.X-1)^r-Polynomial.X^t*(Polynomial.X-1)^r := by
      rw [pow_succ,pow_succ]
      ring
    rw [he,map_sub,ih,ih,matroidRealGridDelta]

private theorem matroidRealSpanningTransform_degree {α : Type*} [Fintype α] (N : Matroid α) :
    (matroidSpanningTransform N).natDegree≤N.E.toFinset.card := by
  unfold matroidSpanningTransform
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro S hS
  have hh : S.card≤N.E.toFinset.card :=
    Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  exact (calc
    ((Polynomial.X-1:Polynomial ℚ)^S.card).natDegree≤S.card*1 := by
      exact (Polynomial.natDegree_pow_le).trans
        (Nat.mul_le_mul_left _ (by simpa using (Polynomial.natDegree_X_sub_C_le (1:ℚ))))
    _ ≤ _ := by simpa using hh)

theorem matroidSpanningTransform_real_value_nonneg {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ→ℝ)
    (hΔ : ∀ z, z+N.eRank.toNat≤N.E.toFinset.card →
      0≤matroidRealGridDelta v N.eRank.toNat z) :
    0≤matroidRealRemainderLinear v (matroidSpanningTransform N) := by
  let P := matroidTutteSpanningPoly N
  let r := N.eRank.toNat
  have hD := matroidRealSpanningTransform_degree N
  by_cases hP : P=0
  · rw [matroidSpanningTransform_eq]
    change 0≤matroidRealRemainderLinear v ((Polynomial.X-1)^r*P)
    rw [hP,mul_zero,map_zero]
  have hdegree : r+P.natDegree≤N.E.toFinset.card := by
    rw [matroidSpanningTransform_eq] at hD
    have hpmonic : (Polynomial.X-1:Polynomial ℚ).Monic := by simpa using Polynomial.monic_X_sub_C (1:ℚ)
    rw [(hpmonic.pow r).natDegree_mul' hP,hpmonic.natDegree_pow] at hD
    simpa only [←Polynomial.C_1,Polynomial.natDegree_X_sub_C,Nat.mul_one] using hD
  have hPcoeff j : 0≤P.coeff j := matroidTutteSpanningPoly_coeff_nonneg N j
  rw [matroidSpanningTransform_eq]
  change 0≤matroidRealRemainderLinear v ((Polynomial.X-1)^r*P)
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_nonneg
  intro j hj
  have hjs : j≤P.natDegree := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
  have hδ := hΔ j (by omega)
  have he : (Polynomial.X-1:Polynomial ℚ)^r*(Polynomial.C (P.coeff j)*Polynomial.X^j) =
      P.coeff j • (Polynomial.X^j*(Polynomial.X-1)^r) := by
    rw [Polynomial.smul_eq_C_mul]
    ring
  rw [he,map_smul,matroidRealRemainderLinear_delta]
  exact smul_nonneg (hPcoeff j) hδ

private theorem matroidRealNonloopClosure_rank {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) : matroidFinsetRank N (F\N.loops.toFinset)=matroidFinsetRank N F := by
  have hc : matroidClosureFinset N (F\N.loops.toFinset)=matroidClosureFinset N F := by
    apply Set.toFinset_congr
    have hset : (((F\N.loops.toFinset : Finset α):Set α))=(F:Set α)\N.loops := by ext x; simp
    rw [hset,N.closure_sdiff_loops_eq]
  have h:=congrArg (matroidFinsetRank N) hc
  simpa only [matroidClosureFinset_rank] using h

private theorem matroidRealSupportTransform_eq_spanning {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) (hF : N.IsFlat (F:Set α)) :
    matroidSupportTransform N F=matroidSpanningTransform (N ↾ ((F\N.loops.toFinset : Finset α):Set α)) := by
  let R := ((F\N.loops.toFinset : Finset α):Set α)
  have hR : (N ↾ R).E.toFinset=F\N.loops.toFinset := by
    apply Finset.coe_injective
    calc
      ((N ↾ R).E.toFinset:Set α)=(N ↾ R).E := Set.coe_toFinset _
      _ = R := Matroid.restrict_ground_eq
      _ = ((F\N.loops.toFinset:Finset α):Set α) := rfl
  have hRank : (N ↾ R).eRank.toNat=matroidFinsetRank N F := by
    rw [Matroid.eRank_restrict]
    exact matroidRealNonloopClosure_rank N F
  have hsubrank S (hS : S⊆F\N.loops.toFinset) :
      matroidFinsetRank (N ↾ R) S=matroidFinsetRank N S := by
    unfold matroidFinsetRank
    rw [N.restrict_eRk_eq (show (S:Set α)⊆R from hS)]
  unfold matroidSupportTransform matroidSpanningTransform
  rw [hR]
  congr 1
  ext S
  simp only [Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨hS,hcl⟩
    refine ⟨hS,?_⟩
    rw [hsubrank S hS,hRank,←hcl,matroidClosureFinset_rank]
  · rintro ⟨hS,hr⟩
    refine ⟨hS,?_⟩
    rw [hsubrank S hS,hRank] at hr
    exact matroidClosureFinset_eq_flat_of_rank_eq N S F hF
      (Finset.Subset.trans hS Finset.sdiff_subset) hr

theorem matroidSupportTransform_real_value_nonneg {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) (hF : N.IsFlat (F:Set α)) (v : ℕ→ℝ)
    (hΔ : ∀ z, z+matroidFinsetRank N F≤matroidNonloopMass N F →
      0≤matroidRealGridDelta v (matroidFinsetRank N F) z) :
    0≤matroidRealRemainderLinear v (matroidSupportTransform N F) := by
  rw [matroidRealSupportTransform_eq_spanning N F hF]
  apply matroidSpanningTransform_real_value_nonneg
  intro z hz
  have hr : (N ↾ ((F\N.loops.toFinset : Finset α):Set α)).eRank.toNat=matroidFinsetRank N F := by
    rw [Matroid.eRank_restrict]
    exact matroidRealNonloopClosure_rank N F
  have he : (N ↾ ((F\N.loops.toFinset : Finset α):Set α)).E.toFinset.card=matroidNonloopMass N F := by
    rw [Matroid.restrict_ground_eq,Finset.toFinset_coe]
    rfl
  rw [hr,he] at hz
  simpa only [hr] using hΔ z hz

theorem matroidRankOneRealValue_eq_supportTransform {α : Type*} [Fintype α]
    (N : Matroid α) (v : ℕ→ℝ) (hv0 : v 0=0) (F : Finset α)
    (hF : F∈matroidRankFlatFinsets N 1) :
    matroidRankOneRealValue N v F=matroidRealRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩:=(mem_matroidRankFlatFinsets N 1 F).mp hF
  have h:=congrArg (matroidRealRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hr] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    matroidFlatsBelow,matroidRankFlatFinsets_below_zero N F hf,
    matroidRankFlatFinsets_below_self N F hf 1 hr,Finset.sum_singleton,
    matroidSupportTransform_loops,map_add,matroidRealRemainderLinear_X_pow] at h
  have h1 : matroidRealRemainderLinear v 1=0 := by
    simpa only [pow_zero,hv0] using matroidRealRemainderLinear_X_pow v 0
  rw [h1,zero_add] at h
  exact h

theorem matroidRankTwoRealValue_eq_supportTransform {α : Type*} [Fintype α]
    (N : Matroid α) (v : ℕ→ℝ) (hv0 : v 0=0) (F : Finset α)
    (hF : F∈matroidRankFlatFinsets N 2) :
    matroidRankTwoRealValue N v F=matroidRealRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩:=(mem_matroidRankFlatFinsets N 2 F).mp hF
  have h:=congrArg (matroidRealRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hr] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    matroidFlatsBelow,matroidRankFlatFinsets_below_zero N F hf,
    matroidRankFlatFinsets_below_self N F hf 2 hr,Finset.sum_singleton,
    matroidSupportTransform_loops,map_add,map_sum,matroidRealRemainderLinear_X_pow] at h
  have h1 : matroidRealRemainderLinear v 1=0 := by
    simpa only [pow_zero,hv0] using matroidRealRemainderLinear_X_pow v 0
  have he : (∑ G∈matroidFlatsBelow N 1 F,matroidRealRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 1 F,matroidRankOneRealValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankOneRealValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  change v (matroidNonloopMass N F)=matroidRealRemainderLinear v 1+
    (∑ G∈matroidFlatsBelow N 1 F,matroidRealRemainderLinear v (matroidSupportTransform N G))+
    matroidRealRemainderLinear v (matroidSupportTransform N F) at h
  rw [h1,he,zero_add] at h
  unfold matroidRankTwoRealValue
  linarith only [h]

theorem matroidRankThreeRealValue_eq_supportTransform {α : Type*} [Fintype α]
    (N : Matroid α) (v : ℕ→ℝ) (hv0 : v 0=0) (F : Finset α)
    (hF : F∈matroidRankFlatFinsets N 3) :
    matroidRankThreeRealValue N v F=matroidRealRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩:=(mem_matroidRankFlatFinsets N 3 F).mp hF
  have h:=congrArg (matroidRealRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hr] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    matroidFlatsBelow,matroidRankFlatFinsets_below_zero N F hf,
    matroidRankFlatFinsets_below_self N F hf 3 hr,Finset.sum_singleton,
    matroidSupportTransform_loops,map_add,map_sum,matroidRealRemainderLinear_X_pow] at h
  have h1 : matroidRealRemainderLinear v 1=0 := by
    simpa only [pow_zero,hv0] using matroidRealRemainderLinear_X_pow v 0
  have he1 : (∑ G∈matroidFlatsBelow N 1 F,matroidRealRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 1 F,matroidRankOneRealValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankOneRealValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he2 : (∑ G∈matroidFlatsBelow N 2 F,matroidRealRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 2 F,matroidRankTwoRealValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankTwoRealValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  change v (matroidNonloopMass N F)=matroidRealRemainderLinear v 1+
    (∑ G∈matroidFlatsBelow N 1 F,matroidRealRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 2 F,matroidRealRemainderLinear v (matroidSupportTransform N G))+
    matroidRealRemainderLinear v (matroidSupportTransform N F) at h
  rw [h1,he1,he2,zero_add] at h
  unfold matroidRankThreeRealValue
  linarith only [h]

theorem matroidRankFourRealValue_eq_supportTransform {α : Type*} [Fintype α]
    (N : Matroid α) (v : ℕ→ℝ) (hv0 : v 0=0) (F : Finset α)
    (hF : F∈matroidRankFlatFinsets N 4) :
    matroidRankFourRealValue N v F=matroidRealRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩:=(mem_matroidRankFlatFinsets N 4 F).mp hF
  have h:=congrArg (matroidRealRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hr] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    matroidFlatsBelow,matroidRankFlatFinsets_below_zero N F hf,
    matroidRankFlatFinsets_below_self N F hf 4 hr,Finset.sum_singleton,
    matroidSupportTransform_loops,map_add,map_sum,matroidRealRemainderLinear_X_pow] at h
  have h1 : matroidRealRemainderLinear v 1=0 := by
    simpa only [pow_zero,hv0] using matroidRealRemainderLinear_X_pow v 0
  have he1 : (∑ G∈matroidFlatsBelow N 1 F,matroidRealRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 1 F,matroidRankOneRealValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankOneRealValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he2 : (∑ G∈matroidFlatsBelow N 2 F,matroidRealRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 2 F,matroidRankTwoRealValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankTwoRealValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he3 : (∑ G∈matroidFlatsBelow N 3 F,matroidRealRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 3 F,matroidRankThreeRealValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankThreeRealValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  change v (matroidNonloopMass N F)=matroidRealRemainderLinear v 1+
    (∑ G∈matroidFlatsBelow N 1 F,matroidRealRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 2 F,matroidRealRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 3 F,matroidRealRemainderLinear v (matroidSupportTransform N G))+
    matroidRealRemainderLinear v (matroidSupportTransform N F) at h
  rw [h1,he1,he2,he3,zero_add] at h
  unfold matroidRankFourRealValue
  linarith only [h]

theorem matroidRankTwoRealValue_nonneg_of_delta_two {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F∈matroidRankFlatFinsets N 2)
    (v : ℕ→ℝ) (hv0 : v 0=0)
    (hΔ : ∀ z, z+2≤matroidNonloopMass N F → 0≤v (z+2)-2*v (z+1)+v z) :
    0≤matroidRankTwoRealValue N v F := by
  rw [matroidRankTwoRealValue_eq_supportTransform N v hv0 F hF]
  apply matroidSupportTransform_real_value_nonneg N F ((mem_matroidRankFlatFinsets N 2 F).mp hF).1
  intro z hz
  have hr := ((mem_matroidRankFlatFinsets N 2 F).mp hF).2
  rw [hr] at hz ⊢
  have h := hΔ z hz
  simp only [matroidRealGridDelta,Nat.add_assoc,Nat.reduceAdd]
  linarith only [h]

theorem matroidRankThreeRealValue_nonneg_of_delta_three {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F∈matroidRankFlatFinsets N 3)
    (v : ℕ→ℝ) (hv0 : v 0=0)
    (hΔ : ∀ z, z+3≤matroidNonloopMass N F → 0≤v (z+3)-3*v (z+2)+3*v (z+1)-v z) :
    0≤matroidRankThreeRealValue N v F := by
  rw [matroidRankThreeRealValue_eq_supportTransform N v hv0 F hF]
  apply matroidSupportTransform_real_value_nonneg N F ((mem_matroidRankFlatFinsets N 3 F).mp hF).1
  intro z hz
  have hr := ((mem_matroidRankFlatFinsets N 3 F).mp hF).2
  rw [hr] at hz ⊢
  have h := hΔ z hz
  simp only [matroidRealGridDelta,Nat.add_assoc,Nat.reduceAdd]
  linarith only [h]

theorem matroidRankFourRealValue_nonneg_of_delta_four {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F∈matroidRankFlatFinsets N 4)
    (v : ℕ→ℝ) (hv0 : v 0=0)
    (hΔ : ∀ z, z+4≤matroidNonloopMass N F → 0≤v (z+4)-4*v (z+3)+6*v (z+2)-4*v (z+1)+v z) :
    0≤matroidRankFourRealValue N v F := by
  rw [matroidRankFourRealValue_eq_supportTransform N v hv0 F hF]
  apply matroidSupportTransform_real_value_nonneg N F ((mem_matroidRankFlatFinsets N 4 F).mp hF).1
  intro z hz
  have hr := ((mem_matroidRankFlatFinsets N 4 F).mp hF).2
  rw [hr] at hz ⊢
  have h := hΔ z hz
  simp only [matroidRealGridDelta,Nat.add_assoc,Nat.reduceAdd]
  linarith only [h]

end
end DaisyRips
