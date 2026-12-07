/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankFive.Incidence
import DaisyRips.Matroid.TuttePositivity

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- The actual spanning-set transform, with actual ground subsets only. -/
def matroidSpanningTransform {α : Type*} [Fintype α] (N : Matroid α) : Polynomial ℚ :=
  ∑ S∈N.E.toFinset.powerset.filter
      (fun S => matroidFinsetRank N S=N.eRank.toNat),
    (Polynomial.X-1)^(S.card)

/-- The ordinary Tutte specialization at x=1 and y=X. -/
def matroidTutteSpanningPoly {α : Type*} [Fintype α] (N : Matroid α) : Polynomial ℚ :=
  MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℚ))
    (fun b : Bool => cond b Polynomial.X 1) (matroidTuttePolynomial N)

/-- The spanning transform factors as the rank-th difference times a
polynomial with nonnegative coefficients. -/
theorem matroidSpanningTransform_eq {α : Type*} [Fintype α] (N : Matroid α) :
    matroidSpanningTransform N =
      (Polynomial.X-1)^N.eRank.toNat * matroidTutteSpanningPoly N := by
  unfold matroidTutteSpanningPoly matroidTuttePolynomial matroidSpanningTransform
  simp only [MvPolynomial.eval₂_sum,MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow,MvPolynomial.eval₂_sub,MvPolynomial.eval₂_X,
    Bool.cond_false,Bool.cond_true,MvPolynomial.eval₂_one]
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  have hR := matroidFinsetRank_le_rank N S
  have hC := matroidFinsetRank_le_card N S
  by_cases h : matroidFinsetRank N S=N.eRank.toNat
  · rw [ite_eq_left h,h]
    simp only [Nat.sub_self,pow_zero,one_mul]
    rw [←pow_add,Nat.add_sub_of_le (h ▸ hC)]
  · have hne : N.eRank.toNat-matroidFinsetRank N S≠0 := by omega
    simp [h,zero_pow hne]

theorem matroidTutteSpanningPoly_coeff_nonneg {α : Type*} [Fintype α] (N : Matroid α)
    (j : ℕ) : 0≤(matroidTutteSpanningPoly N).coeff j := by
  unfold matroidTutteSpanningPoly
  rw [MvPolynomial.eval₂_eq']
  simp only [Fintype.prod_bool, Bool.cond_false,Bool.cond_true,one_pow,mul_one]
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_nonneg
  intro d hd
  have h := matroidTuttePolynomial_coeff_nonneg N d
  have h' : (0:ℚ)≤((matroidTuttePolynomial N).coeff d:ℤ) := by exact_mod_cast h
  change 0≤(((matroidTuttePolynomial N).coeff d:ℤ)*(Polynomial.X:Polynomial ℚ)^(d true)).coeff j
  rw [Polynomial.coeff_intCast_mul,Polynomial.coeff_X_pow]
  split_ifs <;> simp_all

/-- A linear functional that evaluates X^j at the arbitrary mass value v(j). -/
def matroidRemainderLinear (v : ℕ→ℚ) : Polynomial ℚ →ₗ[ℚ] ℚ :=
  Polynomial.lsum (fun j => LinearMap.toSpanSingleton ℚ ℚ (v j))

@[simp] theorem matroidRemainderLinear_X_pow (v : ℕ→ℚ) (j : ℕ) :
    matroidRemainderLinear v (Polynomial.X^j)=v j := by
  simp [matroidRemainderLinear,Polynomial.lsum,Polynomial.sum,
    Polynomial.X_pow_eq_monomial]

/-- Iterated unit differences, keeping the finite grid explicit. -/
def matroidGridDelta (v : ℕ→ℚ) : ℕ→ℕ→ℚ
  | 0,t => v t
  | r+1,t => matroidGridDelta v r (t+1)-matroidGridDelta v r t

theorem matroidRemainderLinear_delta (v : ℕ→ℚ) (r t : ℕ) :
    matroidRemainderLinear v (Polynomial.X^t*(Polynomial.X-1)^r)=matroidGridDelta v r t := by
  induction r generalizing t with
  | zero => simp [matroidGridDelta]
  | succ r ih =>
    have he : (Polynomial.X:Polynomial ℚ)^t*(Polynomial.X-1)^(r+1) =
        Polynomial.X^(t+1)*(Polynomial.X-1)^r-Polynomial.X^t*(Polynomial.X-1)^r := by
      rw [pow_succ,pow_succ]
      ring
    rw [he,map_sub,ih,ih,matroidGridDelta]

private theorem matroidSpanningTransform_degree {α : Type*} [Fintype α] (N : Matroid α) :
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

theorem matroidSpanningTransform_value_nonneg {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ→ℚ)
    (hΔ : ∀ z, z+N.eRank.toNat≤N.E.toFinset.card →
      0≤matroidGridDelta v N.eRank.toNat z) :
    0≤matroidRemainderLinear v (matroidSpanningTransform N) := by
  let P := matroidTutteSpanningPoly N
  let r := N.eRank.toNat
  have hD := matroidSpanningTransform_degree N
  by_cases hP : P=0
  · rw [matroidSpanningTransform_eq]
    change 0≤matroidRemainderLinear v ((Polynomial.X-1)^r*P)
    rw [hP,mul_zero,map_zero]
  have hdegree : r+P.natDegree≤N.E.toFinset.card := by
    rw [matroidSpanningTransform_eq] at hD
    have hpmonic : (Polynomial.X-1:Polynomial ℚ).Monic := by simpa using Polynomial.monic_X_sub_C (1:ℚ)
    rw [(hpmonic.pow r).natDegree_mul' hP,hpmonic.natDegree_pow] at hD
    simpa only [←Polynomial.C_1,Polynomial.natDegree_X_sub_C,Nat.mul_one] using hD
  have hPcoeff j : 0≤P.coeff j := matroidTutteSpanningPoly_coeff_nonneg N j
  rw [matroidSpanningTransform_eq]
  change 0≤matroidRemainderLinear v ((Polynomial.X-1)^r*P)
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
  rw [he,map_smul,matroidRemainderLinear_delta,smul_eq_mul]
  exact mul_nonneg (hPcoeff j) hδ

/-- The support transform groups actual nonloop subsets by their closure.
Masses are cardinalities after removing the actual loops, not ambient
cardinalities. -/
def matroidSupportTransform {α : Type*} [Fintype α] (N : Matroid α) (F : Finset α) :
    Polynomial ℚ :=
  ∑ S∈(F\N.loops.toFinset).powerset.filter (fun S => matroidClosureFinset N S=F),
    (Polynomial.X-1)^S.card

private theorem matroidNonloopClosure_rank {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) : matroidFinsetRank N (F\N.loops.toFinset)=matroidFinsetRank N F := by
  have hc : matroidClosureFinset N (F\N.loops.toFinset)=matroidClosureFinset N F := by
    apply Set.toFinset_congr
    have hset : (((F\N.loops.toFinset : Finset α):Set α))=(F:Set α)\N.loops := by ext x; simp
    rw [hset,N.closure_sdiff_loops_eq]
  have h:=congrArg (matroidFinsetRank N) hc
  simpa only [matroidClosureFinset_rank] using h

private theorem matroidSupportTransform_eq_spanning {α : Type*} [Fintype α] (N : Matroid α)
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
    exact matroidNonloopClosure_rank N F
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

theorem matroidSupportTransform_value_nonneg {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) (hF : N.IsFlat (F:Set α)) (v : ℕ→ℚ)
    (hΔ : ∀ z, z+matroidFinsetRank N F≤matroidNonloopMass N F →
      0≤matroidGridDelta v (matroidFinsetRank N F) z) :
    0≤matroidRemainderLinear v (matroidSupportTransform N F) := by
  rw [matroidSupportTransform_eq_spanning N F hF]
  apply matroidSpanningTransform_value_nonneg
  intro z hz
  have hr : (N ↾ ((F\N.loops.toFinset : Finset α):Set α)).eRank.toNat=matroidFinsetRank N F := by
    rw [Matroid.eRank_restrict]
    exact matroidNonloopClosure_rank N F
  have he : (N ↾ ((F\N.loops.toFinset : Finset α):Set α)).E.toFinset.card=matroidNonloopMass N F := by
    rw [Matroid.restrict_ground_eq,Finset.toFinset_coe]
    rfl
  rw [hr,he] at hz
  simpa only [hr] using hΔ z hz

/-- Group the nonloop subsets of a flat of a fixed rank by their closure. -/
theorem matroidSupportTransform_rankStratum {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F:Set α)) (j : ℕ) :
    (∑ S∈(F\N.loops.toFinset).powerset.filter (fun S => matroidFinsetRank N S=j),
      (Polynomial.X-1)^S.card) =
    ∑ G∈matroidFlatsBelow N j F,matroidSupportTransform N G := by
  have hFE : F⊆N.E.toFinset := matroidFlatFinset_subset_ground N F hF
  have hmap : ∀ S∈(F\N.loops.toFinset).powerset.filter (fun S => matroidFinsetRank N S=j),
      matroidClosureFinset N S∈matroidFlatsBelow N j F := by
    intro S hS
    obtain ⟨hS,hr⟩:=Finset.mem_filter.mp hS
    have hSF := Finset.Subset.trans (Finset.mem_powerset.mp hS) Finset.sdiff_subset
    exact Finset.mem_filter.mpr ⟨(mem_matroidRankFlatFinsets N j _).mpr
      ⟨matroidClosureFinset_isFlat N S,by rwa [matroidClosureFinset_rank]⟩,
      matroidClosureFinset_subset_flat N S F hF hSF⟩
  rw [←Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro G hG
  obtain ⟨hGr,hGF⟩:=Finset.mem_filter.mp hG
  obtain ⟨hGf,hGr⟩:=(mem_matroidRankFlatFinsets N j G).mp hGr
  unfold matroidSupportTransform
  congr 1
  ext S
  simp only [Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hSF,hr⟩,hcl⟩
    refine ⟨?_,hcl⟩
    intro x hx
    have hSC : S⊆matroidClosureFinset N S := matroidSubset_closureFinset N S
      (Finset.Subset.trans (Finset.Subset.trans hSF Finset.sdiff_subset) hFE)
    exact Finset.mem_sdiff.mpr ⟨hcl ▸ hSC hx,(Finset.mem_sdiff.mp (hSF hx)).2⟩
  · rintro ⟨hSG,hcl⟩
    refine ⟨⟨Finset.Subset.trans hSG (Finset.sdiff_subset_sdiff_left _ hGF),?_⟩,hcl⟩
    rw [←hGr,←hcl,matroidClosureFinset_rank]

theorem matroidSupportTransform_sum {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) (hF : N.IsFlat (F:Set α)) :
    (Polynomial.X:Polynomial ℚ)^matroidNonloopMass N F =
      ∑ j∈Finset.range (matroidFinsetRank N F+1),
        ∑ G∈matroidFlatsBelow N j F,matroidSupportTransform N G := by
  have hsum :
      (∑ S∈(F\N.loops.toFinset).powerset, (Polynomial.X-1:Polynomial ℚ)^S.card) =
      (Polynomial.X:Polynomial ℚ)^matroidNonloopMass N F := by
    have h := Finset.sum_pow_mul_eq_add_pow (Polynomial.X-1:Polynomial ℚ) 1 (F\N.loops.toFinset)
    have he : (Polynomial.X-1:Polynomial ℚ)+1=Polynomial.X := by ring
    rw [he] at h
    simpa only [one_pow,mul_one,matroidNonloopMass] using h
  rw [←hsum]
  have hmap : ∀ S∈(F\N.loops.toFinset).powerset,
      matroidFinsetRank N S∈Finset.range (matroidFinsetRank N F+1) := by
    intro S hS
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (matroidFinsetRank_mono N S F
      (Finset.Subset.trans (Finset.mem_powerset.mp hS) Finset.sdiff_subset)))
  rw [←Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro j _
  exact matroidSupportTransform_rankStratum N F hF j

@[simp] theorem matroidSupportTransform_loops {α : Type*} [Fintype α] (N : Matroid α) :
    matroidSupportTransform N N.loops.toFinset=1 := by
  have h : matroidClosureFinset N ∅=N.loops.toFinset := by
    simp [matroidClosureFinset,Matroid.closure_empty]
  unfold matroidSupportTransform
  rw [Finset.sdiff_self,Finset.powerset_empty,Finset.filter_singleton]
  simp [h]

theorem matroidRankOneValue_eq_supportTransform {α : Type*} [Fintype α]
    (N : Matroid α) (v : ℕ→ℚ) (hv0 : v 0=0) (F : Finset α)
    (hF : F∈matroidRankFlatFinsets N 1) :
    matroidRankOneValue N v F=matroidRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩:=(mem_matroidRankFlatFinsets N 1 F).mp hF
  have h:=congrArg (matroidRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hr] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    matroidFlatsBelow,matroidRankFlatFinsets_below_zero N F hf,
    matroidRankFlatFinsets_below_self N F hf 1 hr,Finset.sum_singleton,
    matroidSupportTransform_loops,map_add,matroidRemainderLinear_X_pow] at h
  have h1 : matroidRemainderLinear v 1=0 := by
    simpa only [pow_zero,hv0] using matroidRemainderLinear_X_pow v 0
  rw [h1,zero_add] at h
  exact h

theorem matroidRankTwoValue_eq_supportTransform {α : Type*} [Fintype α]
    (N : Matroid α) (v : ℕ→ℚ) (hv0 : v 0=0) (F : Finset α)
    (hF : F∈matroidRankFlatFinsets N 2) :
    matroidRankTwoValue N v F=matroidRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩:=(mem_matroidRankFlatFinsets N 2 F).mp hF
  have h:=congrArg (matroidRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hr] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    matroidFlatsBelow,matroidRankFlatFinsets_below_zero N F hf,
    matroidRankFlatFinsets_below_self N F hf 2 hr,Finset.sum_singleton,
    matroidSupportTransform_loops,map_add,map_sum,matroidRemainderLinear_X_pow] at h
  have h1 : matroidRemainderLinear v 1=0 := by
    simpa only [pow_zero,hv0] using matroidRemainderLinear_X_pow v 0
  have he : (∑ G∈matroidFlatsBelow N 1 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 1 F,matroidRankOneValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankOneValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  change v (matroidNonloopMass N F)=matroidRemainderLinear v 1+
    (∑ G∈matroidFlatsBelow N 1 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    matroidRemainderLinear v (matroidSupportTransform N F) at h
  rw [h1,he,zero_add] at h
  unfold matroidRankTwoValue
  linarith only [h]

theorem matroidRankThreeValue_eq_supportTransform {α : Type*} [Fintype α]
    (N : Matroid α) (v : ℕ→ℚ) (hv0 : v 0=0) (F : Finset α)
    (hF : F∈matroidRankFlatFinsets N 3) :
    matroidRankThreeValue N v F=matroidRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩:=(mem_matroidRankFlatFinsets N 3 F).mp hF
  have h:=congrArg (matroidRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hr] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    matroidFlatsBelow,matroidRankFlatFinsets_below_zero N F hf,
    matroidRankFlatFinsets_below_self N F hf 3 hr,Finset.sum_singleton,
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
  change v (matroidNonloopMass N F)=matroidRemainderLinear v 1+
    (∑ G∈matroidFlatsBelow N 1 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 2 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    matroidRemainderLinear v (matroidSupportTransform N F) at h
  rw [h1,he1,he2,zero_add] at h
  unfold matroidRankThreeValue
  linarith only [h]

theorem matroidRankFourValue_eq_supportTransform {α : Type*} [Fintype α]
    (N : Matroid α) (v : ℕ→ℚ) (hv0 : v 0=0) (F : Finset α)
    (hF : F∈matroidRankFlatFinsets N 4) :
    matroidRankFourValue N v F=matroidRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩:=(mem_matroidRankFlatFinsets N 4 F).mp hF
  have h:=congrArg (matroidRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hr] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    matroidFlatsBelow,matroidRankFlatFinsets_below_zero N F hf,
    matroidRankFlatFinsets_below_self N F hf 4 hr,Finset.sum_singleton,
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
  change v (matroidNonloopMass N F)=matroidRemainderLinear v 1+
    (∑ G∈matroidFlatsBelow N 1 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 2 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 3 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    matroidRemainderLinear v (matroidSupportTransform N F) at h
  rw [h1,he1,he2,he3,zero_add] at h
  unfold matroidRankFourValue
  linarith only [h]

/-- Rank-four closure remainders are nonnegative when the fourth unit
differences are nonnegative through the actual nonloop mass of the flat. -/
theorem matroidRankFourValue_nonneg_of_delta_four {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F∈matroidRankFlatFinsets N 4)
    (v : ℕ→ℚ) (hv0 : v 0=0)
    (hΔ : ∀ z, z+4≤matroidNonloopMass N F →
      0≤v (z+4)-4*v (z+3)+6*v (z+2)-4*v (z+1)+v z) :
    0≤matroidRankFourValue N v F := by
  rw [matroidRankFourValue_eq_supportTransform N v hv0 F hF]
  apply matroidSupportTransform_value_nonneg N F ((mem_matroidRankFlatFinsets N 4 F).mp hF).1
  intro z hz
  have hr := ((mem_matroidRankFlatFinsets N 4 F).mp hF).2
  rw [hr] at hz ⊢
  have h := hΔ z hz
  simp only [matroidGridDelta,Nat.add_assoc,Nat.reduceAdd]
  linarith only [h]

end
end DaisyRips
