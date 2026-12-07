/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.CapBridge.Quantitative
import DaisyRips.Matroid.CorankThree.UniformMinimum

open Finset
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

open CorankThreeBridgePoly (w)

/-- A bound on the value per unit of weight sums to a bound on total
charge. The charge is allowed to be signed. -/
theorem corankThreeBridge_sum_charge {ι : Type*} (S : Finset ι) (a : ι → ℕ)
    (p : ℕ → ℚ) (b : ℕ)
    (h : ∀ i ∈ S, 0<a i ∧ p (a i)/(a i:ℚ) ≤ p b/b) :
    (∑ i∈S, p (a i)) ≤ (p b/b) * (∑ i∈S, (a i:ℚ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hi₀, hi₁⟩ := h i hi
  exact (div_le_iff₀ (by exact_mod_cast hi₀ : 0<(a i:ℚ))).mp hi₁

private theorem corankThreeBridgeW_ratio_step (z : ℕ) (hz : 0<z) :
    w z/z ≤ w (z+1)/(z+1:ℕ) := by
  have hz' : (1:ℚ)≤z := by exact_mod_cast hz
  apply (div_le_div_iff₀ (by exact_mod_cast hz) (by positivity)).2
  have h₁ := mul_nonneg (sub_nonneg.mpr hz') (show 0≤(2:ℚ)^z by positivity)
  dsimp only [w]
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  nlinarith only [h₁]

theorem corankThreeBridgeW_ratio (z b : ℕ) (hz : 0<z) (hzb : z≤b) :
    w z/z ≤ w b/b := by
  have hmono : MonotoneOn (fun i : ℕ => w i / i) (Set.Ici 1) :=
    monotoneOn_nat_Ici_of_le_succ fun i hi => corankThreeBridgeW_ratio_step i hi
  exact hmono hz (hz.trans_le hzb) hzb

private theorem corankThreeBridge_erase_charge {ι : Type*} (S : Finset ι)
    (a : ι → ℕ) (p : ℕ → ℚ) {i : ι} (hi : i∈S) (b : ℕ) (m : ℕ)
    (hm : ∑ j∈S, a j = m)
    (h : ∀ j∈S.erase i, 0<a j ∧ p (a j)/(a j:ℚ) ≤ p b/b) :
    (∑ j∈S, p (a j)) ≤ p (a i) + ((m:ℚ)-a i)/b*p b := by
  have hcast : (∑ j∈S, (a j:ℚ)) = m := by exact_mod_cast hm
  have hh := corankThreeBridge_sum_charge (S.erase i) a p b h
  rw [Finset.sum_erase_eq_sub hi, Finset.sum_erase_eq_sub hi, hcast] at hh
  linarith only [hh,show p b/b*((m:ℚ)-a i)=((m:ℚ)-a i)/b*p b by ring]

/-- The largest class bounds both class sums for the quantitative comparison. -/
theorem corankThreeBridge_classLoss_le_largest_class {ι : Type*} (ell A u : ℕ)
    (S : Finset ι) (a : ι → ℕ) (h₁ : 8 ≤ A) (h₂ : A ≤ 40)
    (hm : ∑ i∈S,a i=A+(u+4)) (ha : ∀ i∈S, 0<a i ∧ a i<A)
    (hpair : ∀ i∈S, ∀ j∈S, i≠j → a i+a j≤A) :
    ∃ z, 0 < z ∧ z < A ∧
      corankThreeUniformClassLoss A (u+4)
        (corankThreeUniformQ ell A u A + corankThreeUniformC u)
        (corankThreeUniformC u) (corankThreeUniformVnorm ell A u) S a ≤
      corankThreeBridgeLoss ell A u z := by
  have hn : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hm
    omega
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S a hn
  let c := min (a i) (A-a i)
  have hac (j : ι) (hj : j∈S.erase i) : 0<a j ∧ a j≤c := by
    obtain ⟨hne,hjm⟩ := Finset.mem_erase.mp hj
    refine ⟨(ha j hjm).1, le_min (hmax j hjm) ?_⟩
    have hh := hpair i hi j hjm hne.symm
    omega
  have hcA : c<A := (min_le_left _ _).trans_lt (ha i hi).2
  let K := corankThreeBridgeK ell A u
  have hK := corankThreeBridge_erase_charge S a K hi c (A+(u+4)) hm
    (fun j hj => ⟨(hac j hj).1,corankThreeBridgeK_ratio_through_forty ell A u _ _ h₁ h₂
      (hac j hj).1 (hac j hj).2 hcA⟩)
  have hW := corankThreeBridge_erase_charge S a w hi c (A+(u+4)) hm
    (fun j hj => ⟨(hac j hj).1,corankThreeBridgeW_ratio _ _ (hac j hj).1 (hac j hj).2⟩)
  have hC : 0≤corankThreeUniformC u := by unfold corankThreeUniformC; positivity
  have hbound :
      corankThreeUniformClassLoss A (u+4)
        (corankThreeUniformQ ell A u A+corankThreeUniformC u)
        (corankThreeUniformC u) (corankThreeUniformVnorm ell A u) S a ≤
        corankThreeBridgeLoss ell A u (a i) := by
    have hA : (A:ℚ) ≠ 0 := by exact_mod_cast (show A≠0 by omega)
    have hmass : ((A:ℚ)+((u:ℚ)+4))/A = 1+((u:ℚ)+4)/A := by
      field_simp
    unfold corankThreeUniformClassLoss corankThreeBridgeLoss
    simp only [Nat.cast_add,Nat.cast_ofNat,hmass]
    change _ + corankThreeUniformC u*(∑ j∈S, w (a j)) + _ +
      ((u:ℚ)+4)*(∑ j∈S, K (a j)) ≤ _
    simp only [Nat.cast_add,Nat.cast_ofNat] at hK hW
    exact add_le_add
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hW hC)) le_rfl)
      (mul_le_mul_of_nonneg_left hK (by positivity))
  exact ⟨a i, (ha i hi).1, (ha i hi).2, hbound⟩

/-- For a genuine weight profile, the largest class controls the weighted
surplus and spanning-set budgets simultaneously. -/
theorem corankThreeBridge_classLoss_lt_candidate {ι : Type*} (ell A u : ℕ)
    (S : Finset ι) (a : ι → ℕ) (h₁ : 8≤A) (h₂ : A<40)
    (hm : ∑ i∈S,a i=A+(u+4)) (ha : ∀ i∈S, 0<a i ∧ a i<A)
    (hpair : ∀ i∈S, ∀ j∈S, i≠j → a i+a j≤A) :
    corankThreeUniformClassLoss A (u+4)
      (corankThreeUniformQ ell A u A + corankThreeUniformC u)
      (corankThreeUniformC u) (corankThreeUniformVnorm ell A u) S a <
    corankThreeUniformCandidateLoss A (u+4) (corankThreeUniformC u)
      (corankThreeUniformQ ell A u 0) (corankThreeUniformQ ell A u 1)
      (corankThreeUniformQ ell A u 2) := by
  obtain ⟨z, hz, hzA, hbound⟩ :=
    corankThreeBridge_classLoss_le_largest_class ell A u S a h₁ h₂.le hm ha hpair
  exact hbound.trans_lt (corankThreeBridgeLoss_lt_candidate ell A u z h₁ h₂ hz hzA)

private theorem corankThreeBridgeSigma_nonneg {ι : Type*} (S : Finset ι) (a : ι → ℕ) :
    0≤(2:ℚ)^(∑ i∈S,a i)-1-∑ i∈S, ((2:ℚ)^(a i)-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, pow_add]
    have hp (x : ℕ) : (1:ℚ)≤(2:ℚ)^x := one_le_pow₀ (by norm_num)
    nlinarith only [ih,mul_nonneg (sub_nonneg.mpr (hp (a i)))
      (sub_nonneg.mpr (hp (∑ j∈S,a j)))]

private theorem corankThreeBridge_local_core {ι : Type*} (ell A u s : ℕ)
    (S : Finset ι) (a : ι → ℕ) (h₁ : 8≤A) (h₂ : A<40)
    (hsA : s<A) (hs : ∑ i∈S,a i=s) (ha : ∀ i∈S, 0<a i) :
    let V := corankThreeUniformVnorm ell A u
    (V A/A)*(∑ i∈S, (a i:ℚ)*((s:ℚ)-a i)/((A:ℚ)-a i)) -
      V s + ((A:ℚ)-s)*(∑ i∈S, V (a i)/((A:ℚ)-a i)) ≥ 0 := by
  let V := corankThreeUniformVnorm ell A u
  let K := corankThreeBridgeK ell A u
  have hsle (i : ι) (hi : i∈S) : a i ≤ s := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) hi
  have hcast : (∑ i∈S, (a i:ℚ)) = s := by exact_mod_cast hs
  have hA : (A:ℚ) ≠ 0 := by exact_mod_cast (show A≠0 by omega)
  have hden : (A:ℚ)-s≠0 := sub_ne_zero.mpr (by exact_mod_cast hsA.ne')
  change 0≤(V A/A)*(∑ i∈S, (a i:ℚ)*((s:ℚ)-a i)/((A:ℚ)-a i)) -
    V s + ((A:ℚ)-s)*(∑ i∈S, V (a i)/((A:ℚ)-a i))
  have hD :
      (V A/A)*(∑ i∈S, (a i:ℚ)*((s:ℚ)-a i)/((A:ℚ)-a i)) +
        ((A:ℚ)-s)*(∑ i∈S, V (a i)/((A:ℚ)-a i)) =
        (s:ℚ)/A*V A - ((A:ℚ)-s)*(∑ i∈S,K (a i)) := by
    have hm : (s:ℚ)/A*V A = ∑ i∈S, (a i:ℚ)/A*V A := by
      rw [←Finset.sum_mul,←Finset.sum_div,hcast]
    rw [hm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hia : a i<A := (hsle i hi).trans_lt hsA
    have hdi : (A:ℚ)-a i≠0 := sub_ne_zero.mpr (by exact_mod_cast hia.ne')
    dsimp only [K,corankThreeBridgeK]
    field_simp
    ring
  have he : (s:ℚ)/A*V A - V s = ((A:ℚ)-s)*K s := by
    dsimp only [K,corankThreeBridgeK,V]
    field_simp
  have hsum : (∑ i∈S,K (a i)) ≤ K s := by
    by_cases hz : 0<s
    · have h := corankThreeBridge_sum_charge S a K s (fun i hi =>
        ⟨ha i hi,corankThreeBridgeK_ratio ell A u _ _ h₁ h₂
          (ha i hi) (hsle i hi) hsA⟩)
      rw [hcast,div_mul_cancel₀ _ (by exact_mod_cast hz.ne')] at h
      exact h
    · have he : S=∅ := by
        by_contra hh
        obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hh
        have h₃ := ha i hi
        have h₄ := hsle i hi
        omega
      subst S
      simp only [Finset.sum_empty] at hs
      subst s
      simp [K,corankThreeBridgeK,corankThreeUniformVnorm]
  have hh := mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hsA.le : (s:ℚ)≤A)) (sub_nonneg.mpr hsum)
  linarith only [hD,he,hh,show ((A:ℚ)-s)*(K s-∑ i∈S,K (a i))=
    ((A:ℚ)-s)*K s - ((A:ℚ)-s)*(∑ i∈S,K (a i)) by ring]

/-- The reference potential holds on every line, including full-mass
lines and two-point lines, for the middle caps. -/
theorem corankThreeBridge_linePotential_le {ι : Type*} (ell A u : ℕ)
    (S : Finset ι) (a : ι → ℕ) (h₁ : 8≤A) (h₂ : A<40) (hS : 2≤S.card)
    (hs : (∑ i∈S,a i)≤A) (ha : ∀ i∈S, 0<a i) :
    corankThreeUniformLinePotential (ell+A+(u+4)) ell A S a ≤
      matroidWeightedLineValue (ell+A+(u+4)) ell S a := by
  let s := ∑ i∈S,a i
  let n := ell+A+(u+4)
  have hw (i : ι) (hi : i∈S) : a i<A := by
    have hn : (S.erase i).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨j,hj⟩ := hn
    have hh : a j≤∑ k∈S.erase i, a k :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (a k)) hj
    have hadd := Finset.sum_erase_add S a hi
    have hpos := ha j (Finset.mem_of_mem_erase hj)
    omega
  rcases hs.eq_or_lt with h | h
  · exact (corankThreeUniform_full_mass n ell A S a h (by omega) hw).ge
  · have hd := corankThreeUniform_line_defect n ell A s S a rfl (by omega) hw
    have hx := corankThreeBridge_local_core ell A u s S a h₁ h₂ h rfl ha
    dsimp only [n] at hd
    simp_rw [corankThreeUniformV_eq, mul_div_assoc, ←Finset.mul_sum] at hd
    apply sub_nonneg.mp
    rw [hd]
    have hn : ((n-ell-A-1).choose 3:ℚ)≤((n-ell-s-1).choose 3:ℚ) := by
      exact_mod_cast Nat.choose_le_choose 3 (show n-ell-A-1≤n-ell-s-1 by omega)
    have hsig : 0≤(2:ℚ)^s-1-∑ i∈S, ((2:ℚ)^(a i)-1) := corankThreeBridgeSigma_nonneg S a
    have hc := mul_nonneg (mul_nonneg (show 0≤(2:ℚ)^ell by positivity) (sub_nonneg.mpr hn)) hsig
    have hh := mul_nonneg (corankThreeUniformScale_pos ell).le hx
    dsimp only [n] at hc
    simp only [mul_div_assoc] at hh
    nlinarith only [hc,hh]

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

set_option linter.unusedVariables false in
/-- Strict comparison with the actual uniform/free candidate at every cap
from eight through thirty-nine, as a specialization of the general minimum. -/
theorem matroidSphereCount_corank_three_middle_candidate_strict {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3) (g : ℕ)
    (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (h₁ : 8≤(matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶))
    (h₂ : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)<40) :
    explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)) <
      explicitGlobalSphereCount (matroidIndependenceFamily M) := by
  have h := matroidSphereCount_corank_three_candidate_iso_minimum_all_caps M hr g hg hG
  have hne : ¬ Nonempty (MatroidGroundIso M (matroidCorankThreeCandidate M.E.toFinset.card g)) := by
    intro hiso
    have hcap := (matroidCorankThree_cap_two_iff_candidate_groundIso M hr g (by omega) hG).mpr hiso
    omega
  have hlt := lt_of_le_of_ne h.1 (fun he => hne (h.2.mp he.symm))
  exact_mod_cast hlt

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_three_middle_candidate_strict {α : Type}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank=3) (g : ℕ)
    (hg : 4≤g) (hG : matroidGirth M=(g:ℕ∞))
    (h₁ : 8≤(matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶))
    (h₂ : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)<40) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily
        (matroidCorankThreeCandidate M.E.toFinset.card g))))) <
      Module.finrank ℤ (integralSingularHomology 3
        (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_three_middle_candidate_strict M hr g hg hG h₁ h₂

end
end DaisyRips
