/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.RankRemainder

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- Complementing within the actual ground writes the spanning transform
in terms of the independent layers of the dual. -/
theorem matroidSpanningTransform_eq_dual_independent_layers {α : Type*} [Fintype α]
    (N : Matroid α) :
    matroidSpanningTransform N =
      ∑ k∈Finset.range (N✶.eRank.toNat+1),
        (matroidIndependentLayerCount N✶ k:ℚ) •
          (Polynomial.X-1 : Polynomial ℚ)^(N.E.toFinset.card-k) := by
  let S := (matroidIndependenceFamily N✶).toFinset
  let p : Polynomial ℚ := Polynomial.X-1
  have hNE : N✶.E.toFinset=N.E.toFinset := Set.toFinset_congr N.dual_ground
  have hi (I : Finset α) (hI : I∈S) : N✶.Indep (I:Set α) :=
    (mem_matroidIndependenceFamily N✶ I).mp (Set.mem_toFinset.mp hI)
  have hsub (I : Finset α) (hI : I∈S) : I⊆N.E.toFinset := by
    rw [←hNE]
    exact fun x hx => Set.mem_toFinset.mpr ((hi I hI).subset_ground hx)
  have hcompl (I : Finset α) (hi : I⊆N.E.toFinset) :
      N✶.Indep (I:Set α) ↔ matroidFinsetRank N (N.E.toFinset\I)=N.eRank.toNat := by
    simpa only [hNE,Matroid.dual_dual] using
      matroidIndep_iff_dual_complement_rank N✶ I (by rwa [hNE])
  have hs : matroidSpanningTransform N=∑ I∈S,p^(N.E.toFinset.card-I.card) := by
    unfold matroidSpanningTransform
    refine Finset.sum_nbij' (fun I => N.E.toFinset\I) (fun I => N.E.toFinset\I) ?_ ?_ ?_ ?_ ?_
    · intro I hi
      obtain ⟨hI,hr⟩ := Finset.mem_filter.mp hi
      have hIE := Finset.mem_powerset.mp hI
      apply Set.mem_toFinset.mpr
      apply (hcompl _ Finset.sdiff_subset).mpr
      rwa [Finset.sdiff_sdiff_eq_self hIE]
    · intro I hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
        (hcompl I (hsub I hi)).mp (by
          change I∈S at hi
          exact (mem_matroidIndependenceFamily N✶ I).mp (Set.mem_toFinset.mp hi))⟩
    · intro I hi
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hi).1)
    · intro I hi
      exact Finset.sdiff_sdiff_eq_self (hsub I hi)
    · intro I hi
      obtain ⟨hI,_⟩ := Finset.mem_filter.mp hi
      have h := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hI)
      change p^I.card=p^(N.E.toFinset.card-(N.E.toFinset\I).card)
      congr 1
      omega
  rw [hs,←Finset.sum_fiberwise_of_maps_to (g:=Finset.card) (s:=S) (fun I hI =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (matroidIndep_card_le_rank N✶ I (hi I hI))))]
  apply Finset.sum_congr rfl
  intro k hk
  change (∑ I∈matroidIndependentLayerFinsets N✶ k,p^(N.E.toFinset.card-I.card))=_
  rw [Finset.sum_congr rfl (fun I hi => by rw [(mem_matroidIndependentLayerFinsets N✶ k I).mp hi |>.2])]
  simp only [Finset.sum_const,matroidIndependentLayerCount,Nat.cast_smul_eq_nsmul,p]

/-- A coloop-free matroid of positive rank has more nonloops than its rank. -/
theorem matroidRank_lt_independentLayerCount_one_of_no_coloops {α : Type*} [Fintype α]
    (N : Matroid α) (hr : 0<N.eRank.toNat) (hc : ∀ x, ¬N.IsColoop x) :
    N.eRank.toNat<matroidIndependentLayerCount N 1 := by
  rw [matroidIndependentLayerCount_one]
  let U := Finset.univ.filter (fun x : α => N.IsNonloop x)
  obtain ⟨B,hB⟩ := N.exists_isBase
  have hb : B.toFinset.card=N.eRank.toNat := by
    simpa only [Set.encard_eq_coe_toFinset_card,ENat.toNat_natCast] using
      congrArg ENat.toNat hB.encard_eq_eRank
  have hBU : B.toFinset⊆U := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB.indep.isNonloop_of_mem (Set.mem_toFinset.mp hx)⟩
  by_contra! h
  have he : B.toFinset=U := Finset.eq_of_subset_of_card_le hBU (by rwa [hb])
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (hb.symm ▸ hr)
  refine hc x (Matroid.isColoop_iff_forall_mem_isBase.mpr ?_)
  intro B' hB'
  have hb' : B'.toFinset.card=N.eRank.toNat := by
    simpa only [Set.encard_eq_coe_toFinset_card,ENat.toNat_natCast] using
      congrArg ENat.toNat hB'.encard_eq_eRank
  have hB'U : B'.toFinset⊆U := fun y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB'.indep.isNonloop_of_mem (Set.mem_toFinset.mp hy)⟩
  have he' : B'.toFinset=U := Finset.eq_of_subset_of_card_le hB'U (by rwa [hb'])
  exact Set.mem_toFinset.mp (he'.symm ▸ he ▸ hx)

/-- A loopless restriction with at most two excess elements has a
spanning transform controlled by three explicit delta combinations. -/
theorem matroidSpanningTransform_value_nonneg_of_nullity_le_two
    {α : Type*} [Fintype α] (N : Matroid α) (hN : ∀ x, ¬N.IsLoop x)
    (r : ℕ) (hr : N.eRank.toNat=r) (hm : N.E.toFinset.card ≤ r + 2)
    (v : ℕ→ℚ)
    (h₀ : 0≤matroidGridDelta v r 0)
    (h₁ : ∀ b : ℕ, 2≤b → b≤ r + 1 →
      0≤((b:ℚ)-1)*matroidGridDelta v r 0+matroidGridDelta v r 1)
    (h₂ : ∀ a b : ℕ, 3≤b → b≤ r + 2 → b-1≤a →
      0≤((a:ℚ)-b+1)*matroidGridDelta v r 0+((b:ℚ)-2)*matroidGridDelta v r 1+
        matroidGridDelta v r 2) :
    0≤matroidRemainderLinear v (matroidSpanningTransform N) := by
  let d := N✶.eRank.toNat
  let b := matroidIndependentLayerCount N✶ 1
  let a := matroidIndependentLayerCount N✶ 2
  let p : Polynomial ℚ := Polynomial.X-1
  have hrd : N.E.toFinset.card=r+d := by
    have h := N.eRank_add_eRank_dual
    rw [←matroidRank_natCast N,←matroidRank_natCast N✶,hr,←Nat.cast_add,
      Set.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h.symm
  have hd : d≤2 := by omega
  have hbc : b≤ r+d := by
    dsimp only [b]
    rw [matroidIndependentLayerCount_one,←hrd]
    apply Finset.card_le_card
    intro x hx
    simpa only [Matroid.dual_ground,Set.mem_toFinset] using (Finset.mem_filter.mp hx).2.mem_ground
  have hbd (h : 0<d) : d<b := by
    apply matroidRank_lt_independentLayerCount_one_of_no_coloops N✶ h
    intro x hx
    exact hN x (by simpa only [Matroid.dual_dual] using hx.dual_isLoop)
  have htrans := matroidSpanningTransform_eq_dual_independent_layers N
  rw [hrd] at htrans
  change matroidSpanningTransform N=∑ k∈Finset.range (d+1),
    (matroidIndependentLayerCount N✶ k:ℚ) • p^(r+d-k) at htrans
  rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with h | h | h
  · rw [h] at htrans
    have he : matroidSpanningTransform N=p^r := by
      simpa only [Nat.add_zero,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero,
        matroidIndependentLayerCount_zero,Nat.cast_one,one_smul] using htrans
    rw [he]
    rw [←matroidRemainderLinear_delta] at h₀
    simpa only [pow_zero,one_mul,p] using h₀
  · have he : matroidSpanningTransform N =
        ((b:ℚ)-1) • (Polynomial.X^0*p^r) + Polynomial.X^1*p^r := by
      rw [h] at htrans
      rw [htrans]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
        matroidIndependentLayerCount_zero,Nat.cast_one,one_smul,Nat.add_sub_cancel]
      simp only [p,b,Polynomial.smul_eq_C_mul,Polynomial.C_sub,map_one,pow_succ]
      ring
    rw [he,map_add,map_smul,smul_eq_mul]
    simp only [p,matroidRemainderLinear_delta]
    exact h₁ b (by have := hbd (by omega); omega) (by omega)
  · have he : matroidSpanningTransform N = p^r*
        (Polynomial.C ((a:ℚ)-b+1)+Polynomial.C ((b:ℚ)-2)*Polynomial.X+Polynomial.X^2) := by
      rw [h] at htrans
      rw [htrans]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
        matroidIndependentLayerCount_zero,Nat.cast_one,one_smul,Nat.add_sub_cancel,
        show r + 2-1=r+1 by omega]
      simp only [p,a,b,Polynomial.smul_eq_C_mul,Polynomial.C_sub,Polynomial.C_add,
        map_one,Polynomial.C_ofNat,pow_succ]
      ring
    have hP : matroidTutteSpanningPoly N =
        Polynomial.C ((a:ℚ)-b+1)+Polynomial.C ((b:ℚ)-2)*Polynomial.X+
          (Polynomial.X:Polynomial ℚ)^2 := by
      have hfac := matroidSpanningTransform_eq N
      rw [hr,he] at hfac
      exact mul_left_cancel₀ (pow_ne_zero _ (by
        dsimp [p]
        simpa only [map_one] using Polynomial.X_sub_C_ne_zero (1:ℚ))) hfac.symm
    have hab := matroidTutteSpanningPoly_coeff_nonneg N 0
    rw [hP] at hab
    simp only [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,
      mul_zero,zero_pow (by decide : 2≠0),add_zero] at hab
    have hba : b-1≤a := by
      apply Nat.sub_le_iff_le_add.mpr
      exact_mod_cast (show (b:ℚ)≤(a:ℚ)+1 by linarith only [hab])
    have hform : matroidSpanningTransform N =
        ((a:ℚ)-b+1) • (Polynomial.X^0*p^r) +
        ((b:ℚ)-2) • (Polynomial.X^1*p^r)+Polynomial.X^2*p^r := by
      rw [he]
      simp only [Polynomial.smul_eq_C_mul]
      ring
    rw [hform,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    simp only [p,matroidRemainderLinear_delta]
    exact h₂ a b (by have := hbd (by omega); omega) (by omega) hba

/-- Apply the low-nullity test to actual flats after removing the loops
from the restriction ground. -/
theorem matroidSupportTransform_value_nonneg_of_nullity_le_two
    {α : Type*} [Fintype α] (N : Matroid α) (F : Finset α) (r : ℕ)
    (hF : F∈matroidRankFlatFinsets N r) (hm : matroidNonloopMass N F≤ r + 2)
    (v : ℕ→ℚ)
    (h₀ : 0≤matroidGridDelta v r 0)
    (h₁ : ∀ b : ℕ, 2≤b → b≤ r + 1 →
      0≤((b:ℚ)-1)*matroidGridDelta v r 0+matroidGridDelta v r 1)
    (h₂ : ∀ a b : ℕ, 3≤b → b≤ r + 2 → b-1≤a →
      0≤((a:ℚ)-b+1)*matroidGridDelta v r 0+((b:ℚ)-2)*matroidGridDelta v r 1+
        matroidGridDelta v r 2) :
    0≤matroidRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩ := (mem_matroidRankFlatFinsets N r F).mp hF
  let S := F\N.loops.toFinset
  let P := N ↾ (S:Set α)
  have hE : P.E.toFinset=S := by
    apply Finset.coe_injective
    rw [Set.coe_toFinset]
    exact Matroid.restrict_ground_eq
  have hR : P.eRank.toNat=r := by
    have hcl : matroidClosureFinset N S=matroidClosureFinset N F := by
      apply Set.toFinset_congr
      simp [S]
    have ht := congrArg (matroidFinsetRank N) hcl
    simp only [matroidClosureFinset_rank,hr] at ht
    rw [show P.eRank=N.eRk (S:Set α) by simp [P,Matroid.eRank_restrict]]
    exact ht
  have hP (x : α) : ¬P.IsLoop x := by
    intro hx
    obtain ⟨hx,he⟩ := Matroid.restrict_isLoop_iff.mp hx
    obtain ⟨hXF,hXL⟩ := Finset.mem_sdiff.mp (show x∈S from hx)
    apply he.elim
    · intro h
      exact hXL (Set.mem_toFinset.mpr h)
    · intro hn
      exact hn (Set.mem_toFinset.mp (matroidFlatFinset_subset_ground N F hf hXF))
  have heq : matroidSupportTransform N F=matroidSpanningTransform P := by
    unfold matroidSupportTransform matroidSpanningTransform
    rw [hE,hR]
    congr 1
    ext T
    simp only [Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨ht,hcl⟩
      refine ⟨ht,?_⟩
      have h := congrArg (matroidFinsetRank N) hcl
      rw [matroidClosureFinset_rank,hr] at h
      simpa only [P,matroidFinsetRank,N.restrict_eRk_eq (show (T:Set α)⊆(S:Set α) from ht)] using h
    · rintro ⟨ht,h⟩
      have ht' : matroidFinsetRank N T=r := by
        simpa only [P,matroidFinsetRank,N.restrict_eRk_eq (show (T:Set α)⊆(S:Set α) from ht)] using h
      exact ⟨ht,matroidClosureFinset_eq_flat_of_rank_eq N T F hf
        (ht.trans Finset.sdiff_subset) (ht'.trans hr.symm)⟩
  rw [heq]
  exact matroidSpanningTransform_value_nonneg_of_nullity_le_two P hP r hR
    (by rwa [hE]) v h₀ h₁ h₂

end
end DaisyRips
