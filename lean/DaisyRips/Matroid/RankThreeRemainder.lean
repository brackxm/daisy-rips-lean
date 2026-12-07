/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.SmallNullityRemainder

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

theorem matroidIndependentLayerCount_le_choose_ground {α : Type*} [Fintype α]
    (N : Matroid α) (k : ℕ) :
    matroidIndependentLayerCount N k ≤ N.E.toFinset.card.choose k := by
  rw [←Finset.card_powersetCard]
  apply Finset.card_le_card
  intro I hI
  obtain ⟨hi,hc⟩ := (mem_matroidIndependentLayerFinsets N k I).mp hI
  exact Finset.mem_powersetCard.mpr
    ⟨fun e he => Set.mem_toFinset.mpr (hi.subset_ground he),hc⟩

/-- In a coloop-free rank-three matroid an independent pair has at
least two distinct extending elements. Count pair-extension incidences
by marking one of the three elements of an independent triple. -/
theorem matroidIndependentLayerCount_rank_three_double_extension {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank.toNat=3) (hc : ∀ e, ¬N.IsColoop e) :
    2*matroidIndependentLayerCount N 2 ≤ 3*matroidIndependentLayerCount N 3 := by
  let P := matroidIndependentLayerFinsets N 2
  let B := matroidIndependentLayerFinsets N 3
  let ext := fun I : Finset α => (N.E.toFinset \ I).filter (fun e => N.Indep ((insert e I : Finset α) : Set α))
  have hext (I : Finset α) (hI : I∈P) : 2≤(ext I).card := by
    obtain ⟨hi,hi₂⟩ := (mem_matroidIndependentLayerFinsets N 2 I).mp hI
    have haug (J : Set α) (hj : N.IsBase J) : ∃ e∈ext I, e∈J := by
      have hlt : (I : Set α).encard < J.encard := by
        rw [hj.encard_eq_eRank,←matroidRank_natCast N,hr,
          Set.encard_eq_coe_toFinset_card,Finset.toFinset_coe,hi₂]
        norm_num
      obtain ⟨e,⟨heJ,heI⟩,he⟩ := hi.augment hj.indep hlt
      exact ⟨e,Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr (hj.subset_ground heJ),heI⟩,
          by rwa [Finset.coe_insert]⟩,heJ⟩
    by_contra! hsmall
    obtain ⟨J,hJ⟩ := N.exists_isBase
    obtain ⟨e,he,_⟩ := haug J hJ
    apply hc e
    apply Matroid.isColoop_iff_forall_mem_isBase.mpr
    intro J hJ
    obtain ⟨f,hf,hfJ⟩ := haug J hJ
    have hef := Finset.card_le_one_iff.mp (show (ext I).card≤1 by omega) he hf
    exact hef ▸ hfJ
  let embed := fun x : Σ _ : Finset α, α => (⟨insert x.2 x.1,x.2⟩ : Σ _ : Finset α, α)
  have hcard : (P.sigma ext).card≤(B.sigma id).card := by
    apply Finset.card_le_card_of_injOn embed
    · intro x hx
      obtain ⟨I,e⟩ := x
      obtain ⟨hi,he⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hes,hei⟩ := Finset.mem_filter.mp he
      have hne := (Finset.mem_sdiff.mp hes).2
      have hI₂ := ((mem_matroidIndependentLayerFinsets N 2 I).mp hi).2
      exact Finset.mem_sigma.mpr ⟨(mem_matroidIndependentLayerFinsets N 3 _).mpr
        ⟨hei,by rw [Finset.card_insert_of_notMem hne,hI₂]⟩,Finset.mem_insert_self _ _⟩
    · intro x hx y hy hxy
      obtain ⟨I,e⟩ := x
      obtain ⟨J,f⟩ := y
      have he := congrArg (fun z : Σ _ : Finset α, α => z.2) hxy
      change e=f at he
      subst f
      have hI := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1).2
      have hJ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).1).2
      have heq : insert e I=insert e J := congrArg Sigma.fst hxy
      have h := congrArg (fun S : Finset α => S.erase e) heq
      rw [Finset.erase_insert hI,Finset.erase_insert hJ] at h
      exact congrArg (fun S : Finset α => (⟨S,e⟩ : Σ _ : Finset α, α)) h
  have hb (J : Finset α) (hJ : J∈B) : J.card=3 :=
    ((mem_matroidIndependentLayerFinsets N 3 J).mp hJ).2
  calc
    2*matroidIndependentLayerCount N 2 = ∑ _I∈P,(2:ℕ) := by simp [P,matroidIndependentLayerCount,Nat.mul_comm]
    _ ≤ ∑ I∈P,(ext I).card := Finset.sum_le_sum hext
    _ = (P.sigma ext).card := (Finset.card_sigma _ _).symm
    _ ≤ (B.sigma id).card := hcard
    _ = 3*matroidIndependentLayerCount N 3 := by
      rw [Finset.card_sigma]
      change (∑ J∈B,J.card)=_
      rw [Finset.sum_congr rfl hb]
      simp [B,matroidIndependentLayerCount,Nat.mul_comm]

/-- With nullity three, bound the third independent layer of the dual
by the double-extension budget. The lower nullities use the same sign
tests as before. -/
theorem matroidSpanningTransform_value_nonneg_of_nullity_le_three
    {α : Type*} [Fintype α] (N : Matroid α) (hN : ∀ x, ¬N.IsLoop x)
    (r : ℕ) (hr : N.eRank.toNat=r) (hm : N.E.toFinset.card ≤ r + 3)
    (v : ℕ→ℚ)
    (h₀ : 0≤matroidGridDelta v r 0)
    (h₁ : ∀ b : ℕ, 2≤b → b≤ r+1 → 0≤((b:ℚ)-1)*matroidGridDelta v r 0+matroidGridDelta v r 1)
    (h₂ : ∀ a b : ℕ, 3≤b → b≤ r+2 → b-1≤a →
      0≤((a:ℚ)-b+1)*matroidGridDelta v r 0+((b:ℚ)-2)*matroidGridDelta v r 1+
        matroidGridDelta v r 2)
    (h₃ : ∀ a b : ℕ, 4≤b → b≤ r+3 → b-1≤a → a≤(r+3).choose 2 →
      0≤(2*(a:ℚ)/3)*matroidGridDelta v r 0+(a:ℚ)*matroidGridDelta v (r+1) 0+
        (b:ℚ)*matroidGridDelta v (r+2) 0+matroidGridDelta v (r+3) 0) :
    0≤matroidRemainderLinear v (matroidSpanningTransform N) := by
  by_cases hle : N.E.toFinset.card≤ r+2
  · exact matroidSpanningTransform_value_nonneg_of_nullity_le_two N hN r hr hle v h₀ h₁ h₂
  have hcard : N.E.toFinset.card=r+3 := by omega
  have hd : N✶.eRank.toNat=3 := by
    have h := N.eRank_add_eRank_dual
    rw [←matroidRank_natCast N,←matroidRank_natCast N✶,hr,←Nat.cast_add,
      Set.encard_eq_coe_toFinset_card,hcard] at h
    have hp : r+N✶.eRank.toNat=r+3 := by exact_mod_cast h
    omega
  let b := matroidIndependentLayerCount N✶ 1
  let a := matroidIndependentLayerCount N✶ 2
  let c := matroidIndependentLayerCount N✶ 3
  let p : Polynomial ℚ := Polynomial.X-1
  have hc (x : α) : ¬(N✶).IsColoop x := fun h => hN x (by simpa only [Matroid.dual_dual] using h.dual_isLoop)
  have hbl : 4≤b := by
    have h := matroidRank_lt_independentLayerCount_one_of_no_coloops N✶ (by simp [hd]) hc
    rw [hd] at h
    exact h
  have hbh : b≤ r+3 := by
    dsimp only [b]
    have h := matroidIndependentLayerCount_le_choose_ground N✶ 1
    rw [Set.toFinset_congr N.dual_ground,hcard,Nat.choose_one_right] at h
    exact h
  have hah : a≤(r+3).choose 2 := by
    have h := matroidIndependentLayerCount_le_choose_ground N✶ 2
    rw [Set.toFinset_congr N.dual_ground,hcard] at h
    exact h
  have hcl : (2*(a:ℚ)/3)≤(c:ℚ) := by
    have h := matroidIndependentLayerCount_rank_three_double_extension N✶ hd hc
    have hh : 2*(a:ℚ)≤3*(c:ℚ) := by exact_mod_cast h
    linarith only [hh]
  have hsum : matroidSpanningTransform N = (c:ℚ) • p^r + (a:ℚ) • p^(r+1) +
      (b:ℚ) • p^(r+2) + p^(r+3) := by
    rw [matroidSpanningTransform_eq_dual_independent_layers,hd,hcard]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,matroidIndependentLayerCount_zero,
      Nat.cast_one,one_smul,Nat.reduceAdd,Nat.sub_zero,show r+3-1=r+2 by omega,
      show r+3-2=r+1 by omega,Nat.add_sub_cancel]
    change p^(r+3)+(b:ℚ) • p^(r+2)+(a:ℚ) • p^(r+1)+(c:ℚ) • p^r=_
    ac_rfl
  have hT : matroidTutteSpanningPoly N =
      Polynomial.C ((c:ℚ)-a+b-1) + Polynomial.C ((a:ℚ)-2*b+3)*Polynomial.X +
        Polynomial.C ((b:ℚ)-3)*Polynomial.X^2+Polynomial.X^3 := by
    have h := matroidSpanningTransform_eq N
    rw [hr,hsum] at h
    apply mul_left_cancel₀ (a:=p^r) (pow_ne_zero _ (by
      dsimp [p]
      simpa only [map_one] using Polynomial.X_sub_C_ne_zero (1:ℚ)))
    rw [←h]
    simp only [p,Polynomial.smul_eq_C_mul,Polynomial.C_sub,Polynomial.C_add,Polynomial.C_mul,
      map_one,Polynomial.C_ofNat,pow_succ]
    ring
  have hal : b-1≤a := by
    have h := matroidTutteSpanningPoly_coeff_nonneg N 1
    have he : (matroidTutteSpanningPoly N).coeff 1=(a:ℚ)-2*b+3 := by
      rw [hT]
      simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C,
        Polynomial.coeff_X,Polynomial.coeff_X_pow]
      norm_num
    rw [he] at h
    have hl : (b:ℚ)≤(a:ℚ)+1 := by
      have hh : (4:ℚ)≤b := by exact_mod_cast hbl
      linarith only [h,hh]
    have hbn : b≤a+1 := by exact_mod_cast hl
    omega
  have hδ (k : ℕ) : matroidRemainderLinear v (p^k) = matroidGridDelta v k 0 := by
    simpa only [p,pow_zero,one_mul] using matroidRemainderLinear_delta v k 0
  rw [hsum]
  simp only [map_add,map_smul,smul_eq_mul,hδ]
  have hh := h₃ a b hbl hbh hal hah
  linarith only [hh,mul_le_mul_of_nonneg_right hcl h₀]

/-- Apply the low-nullity test to actual flats after removing the loops
from the restriction ground. -/
theorem matroidSupportTransform_value_nonneg_of_nullity_le_three
    {α : Type*} [Fintype α] (N : Matroid α) (F : Finset α) (r : ℕ)
    (hF : F∈matroidRankFlatFinsets N r) (hm : matroidNonloopMass N F≤ r + 3)
    (v : ℕ→ℚ)
    (h₀ : 0≤matroidGridDelta v r 0)
    (h₁ : ∀ b : ℕ, 2≤b → b≤ r + 1 →
      0≤((b:ℚ)-1)*matroidGridDelta v r 0+matroidGridDelta v r 1)
    (h₂ : ∀ a b : ℕ, 3≤b → b≤ r + 2 → b-1≤a →
      0≤((a:ℚ)-b+1)*matroidGridDelta v r 0+((b:ℚ)-2)*matroidGridDelta v r 1+
        matroidGridDelta v r 2)
    (h₃ : ∀ a b : ℕ, 4≤b → b≤ r+3 → b-1≤a → a≤(r+3).choose 2 →
      0≤(2*(a:ℚ)/3)*matroidGridDelta v r 0+(a:ℚ)*matroidGridDelta v (r+1) 0+
        (b:ℚ)*matroidGridDelta v (r+2) 0+matroidGridDelta v (r+3) 0) :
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
  exact matroidSpanningTransform_value_nonneg_of_nullity_le_three P hP r hR
    (by rwa [hE]) v h₀ h₁ h₂ h₃

end
end DaisyRips
