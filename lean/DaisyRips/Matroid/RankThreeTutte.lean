/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GirthLayers
import DaisyRips.Matroid.NullityOne

open Finset MvPolynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The coefficient of a^i b^j in the ordinary Tutte polynomial at (1+a, 1+b). -/
def matroidTutteShiftedCoeff {α : Type*} [Fintype α] (M : Matroid α) (i j : ℕ) : ℤ :=
  (eval₂Hom C (fun x => X x + 1) (matroidTuttePolynomial M)).coeff
    (Finsupp.single false i + Finsupp.single true j)

theorem matroidTutteShiftedCoeff_eq_card {α : Type*} [Fintype α]
    (M : Matroid α) (i j : ℕ) :
    matroidTutteShiftedCoeff M i j =
      ((M.E.toFinset.powerset.filter fun S =>
        M.eRank.toNat - matroidFinsetRank M S = i ∧ S.card - matroidFinsetRank M S = j).card : ℤ) := by
  have he (p q : ℕ) :
      Finsupp.single false p + Finsupp.single true q =
        Finsupp.single false i + Finsupp.single true j ↔ p = i ∧ q = j := by
    constructor
    · intro h
      exact ⟨by simpa using congrArg (fun f : Bool →₀ ℕ => f false) h,
        by simpa using congrArg (fun f : Bool →₀ ℕ => f true) h⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [matroidTutteShiftedCoeff, matroidTuttePolynomial, map_sum, map_mul, map_pow, map_sub,
    map_one, eval₂Hom_X', add_sub_cancel_right, coeff_sum, X_pow_eq_monomial,
    monomial_mul_monomial, mul_one, coeff_monomial, he]
  rw [← Finset.sum_filter]
  simp

/-- The actual ground subsets of size n and rank r. -/
def matroidSizeRankFinsets {α : Type*} [Fintype α] (M : Matroid α) (n r : ℕ) :
    Finset (Finset α) :=
  (M.E.toFinset.powersetCard n).filter (fun S => matroidFinsetRank M S = r)

private theorem rankThree_shiftedCoeff {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M.eRank.toNat = 3) (r j : ℕ) (hle : r ≤ 3) :
    matroidTutteShiftedCoeff M (3-r) j = ((matroidSizeRankFinsets M (r+j) r).card : ℤ) := by
  rw [matroidTutteShiftedCoeff_eq_card]
  congr 2
  ext S
  have hrS := matroidFinsetRank_le_rank M S
  have hcS := matroidFinsetRank_le_card M S
  rw [hr] at hrS
  simp only [matroidSizeRankFinsets, mem_filter, mem_powerset, mem_powersetCard, hr]
  constructor <;> rintro ⟨hE, h⟩
  · exact ⟨⟨hE, by omega⟩, by omega⟩
  · exact ⟨hE.1, by omega, by omega⟩

private theorem circuit_rank_add_one {α : Type*} {M : Matroid α} {S : Finset α}
    (h : M.IsCircuit (S : Set α)) : matroidFinsetRank M S + 1 = S.card := by
  have he := congrArg ENat.toNat h.eRk_add_one_eq
  rw [ENat.toNat_add (M.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne (by simp)] at he
  simpa [matroidFinsetRank] using he

private theorem rank_ge_two {α : Type*} [Fintype α] (M : Matroid α)
    (hsimple : matroidSmallSetsIndependent M 2) {S : Finset α}
    (hS : S ⊆ M.E.toFinset) (hc : 2 ≤ S.card) : 2 ≤ matroidFinsetRank M S := by
  obtain ⟨P, hPS, hP⟩ := Finset.exists_subset_card_eq hc
  have hp := (matroidFinsetRank_eq_card_iff M P).mpr
    (hsimple P (hPS.trans hS) hP.le)
  have hm := ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr hPS))
    (M.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne
  exact (hP.symm.trans hp.symm).le.trans hm

private theorem triple_circuit_iff_rank_two {α : Type*} [Fintype α] (M : Matroid α)
    (hsimple : matroidSmallSetsIndependent M 2) {S : Finset α}
    (hS : S ⊆ M.E.toFinset) (hc : S.card = 3) :
    M.IsCircuit (S : Set α) ↔ matroidFinsetRank M S = 2 := by
  refine ⟨fun h => by have := circuit_rank_add_one h; omega, fun h => ?_⟩
  refine Matroid.isCircuit_iff_forall_ssubset.mpr ⟨(Matroid.not_indep_iff (by simpa using hS)).mp ?_, ?_⟩
  · intro hi
    have := (matroidFinsetRank_eq_card_iff M S).mpr hi
    omega
  · intro I hI
    have hlt : I.toFinset ⊂ S := Finset.coe_ssubset.mp (by simpa using hI)
    have hle := Finset.card_lt_card hlt
    have hi := hsimple I.toFinset (hlt.le.trans hS) (by omega)
    simpa using hi

private theorem four_circuit_incidence {α : Type*} [Fintype α] (M : Matroid α)
    (hr : M.eRank.toNat = 3) (hsimple : matroidSmallSetsIndependent M 2)
    {B : Finset α} (hB : B ⊆ M.E.toFinset) (hc : B.card = 4) :
    ((B.powersetCard 3).filter (fun A => matroidFinsetRank M A = 2)).card +
      (if M.IsCircuit (B : Set α) then 1 else 0) =
        1 + 3 * (if matroidFinsetRank M B = 2 then 1 else 0) := by
  by_cases hline : matroidFinsetRank M B = 2
  · have hall : (B.powersetCard 3).filter (fun A => matroidFinsetRank M A = 2) =
        B.powersetCard 3 := by
      refine Finset.filter_true_of_mem fun A hA => ?_
      obtain ⟨hAB, hAc⟩ := mem_powersetCard.mp hA
      have hlo := rank_ge_two M hsimple (hAB.trans hB) (by omega)
      have hhi := ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr hAB))
        (M.isRkFinite_of_finite B.finite_toSet).eRk_lt_top.ne
      change matroidFinsetRank M A ≤ matroidFinsetRank M B at hhi
      omega
    have hn : ¬ M.IsCircuit (B : Set α) := fun h => by
      have := circuit_rank_add_one h
      omega
    simp [hall, hc, hn, hline]
  · have hupper := matroidFinsetRank_le_rank M B
    have hlower := rank_ge_two M hsimple hB (by omega)
    have hrB : matroidFinsetRank M B = 3 := by omega
    have hnull : B ∈ matroidNullityOneFinsets M :=
      (mem_matroidNullityOneFinsets M B).mpr ⟨hB, by omega⟩
    obtain ⟨C, ⟨hCB, hC⟩, huniq⟩ := matroidNullityOne_existsUnique_circuit M hnull
    have hC_le : C.card ≤ 4 := by simpa [hc] using Finset.card_le_card hCB
    have hC_ge : 3 ≤ C.card := by
      by_contra! h
      exact hC.not_indep (hsimple C (hCB.trans hB) (by omega))
    have hfilter (A : Finset α) : A ∈
        (B.powersetCard 3).filter (fun A => matroidFinsetRank M A = 2) ↔ A = C ∧ C.card = 3 := by
      simp only [mem_filter, mem_powersetCard]
      refine ⟨fun ⟨⟨hAB, hA⟩, hAr⟩ => ?_, ?_⟩
      · have he := huniq A ⟨hAB, (triple_circuit_iff_rank_two M hsimple (hAB.trans hB) hA).mpr hAr⟩
        exact ⟨he, he ▸ hA⟩
      · rintro ⟨rfl, hCc⟩
        exact ⟨⟨hCB, hCc⟩, (triple_circuit_iff_rank_two M hsimple (hCB.trans hB) hCc).mp hC⟩
    by_cases hCc : C.card = 3
    · have hf : (B.powersetCard 3).filter (fun A => matroidFinsetRank M A = 2) = {C} := by
        ext A
        simp [hfilter, hCc]
      have hn : ¬ M.IsCircuit (B : Set α) := fun h =>
        by have := congrArg Finset.card (huniq B ⟨Subset.rfl, h⟩); omega
      simp [hf, hn, hline]
    · have hf : (B.powersetCard 3).filter (fun A => matroidFinsetRank M A = 2) = ∅ := by
        ext A
        simp [hfilter, hCc]
      have he : C = B := Finset.eq_of_subset_of_card_le hCB (by omega)
      simp [hf, he ▸ hC, hline]

/-- Double-count dependent triples inside four-element sets. A rank-two
four-set contains four such triples and contributes three extra incidences. -/
theorem matroidFourCircuitCount_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M.eRank.toNat = 3) (hsimple : matroidSmallSetsIndependent M 2) :
    ((M.E.toFinset.powersetCard 4).filter (fun C : Finset α => M.IsCircuit (C : Set α))).card +
      (M.E.toFinset.card - 3) * (matroidSizeRankFinsets M 3 2).card =
        M.E.toFinset.card.choose 4 + 3 * (matroidSizeRankFinsets M 4 2).card := by
  let triples := matroidSizeRankFinsets M 3 2
  let fours := M.E.toFinset.powersetCard 4
  have hi : (∑ B ∈ fours, ((B.powersetCard 3).filter
      (fun A => matroidFinsetRank M A = 2)).card) = (M.E.toFinset.card - 3) * triples.card := by
    calc
      _ = ∑ B ∈ fours, ∑ A ∈ triples, if A ⊆ B then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro B hB
        rw [← Finset.card_filter]
        congr 1
        ext A
        have hBE := (mem_powersetCard.mp hB).1
        simp only [triples, matroidSizeRankFinsets, mem_filter, mem_powersetCard]
        exact ⟨fun ⟨⟨hAB,hAc⟩,hAr⟩ => ⟨⟨⟨hAB.trans hBE,hAc⟩,hAr⟩,hAB⟩,
          fun ⟨⟨⟨_,hAc⟩,hAr⟩,hAB⟩ => ⟨⟨hAB,hAc⟩,hAr⟩⟩
      _ = ∑ A ∈ triples, ∑ B ∈ fours, if A ⊆ B then 1 else 0 := Finset.sum_comm
      _ = ∑ A ∈ triples, (M.E.toFinset.card - 3) := by
        apply Finset.sum_congr rfl
        intro A hA
        obtain ⟨hAE,hAc⟩ := mem_powersetCard.mp (mem_filter.mp hA).1
        rw [← Finset.card_filter]
        simp [fours, Finset.card_filter_powersetCard_subset A M.E.toFinset 4 hAE (by omega), hAc]
      _ = _ := by simp [mul_comm]
  have ht := Finset.sum_congr (s₁ := fours) rfl
    (fun B hB => four_circuit_incidence M hr hsimple (mem_powersetCard.mp hB).1
      (mem_powersetCard.mp hB).2)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hi, ← Finset.card_filter,
    ← Finset.mul_sum, ← Finset.card_filter] at ht
  simpa [fours, triples, matroidSizeRankFinsets, add_comm] using ht

/-- In rank three, the face term counts bases and the correction counts
four-element circuits, which are exactly the contributing nullity-one sets. -/
theorem matroidSphereCount_rank_three_eq_bases_add_fourCircuits {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M.eRank.toNat = 3) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      matroidIndependentLayerCount M 3 +
        ((M.E.toFinset.powersetCard 4).filter (fun C : Finset α => M.IsCircuit (C : Set α))).card := by
  rw [matroidSphereCount_eq_nullityOneSum]
  congr 1
  · rw [faceSizeSphereCount, matroidIndependentLayerCount, matroidIndependentLayerFinsets,
      Finset.card_filter]
    apply Finset.sum_congr rfl
    intro S hS
    have hi := (mem_matroidIndependenceFamily M S).mp (Set.mem_toFinset.mp hS)
    have hle := matroidIndep_card_le_rank M S hi
    by_cases h : S.card = 3
    · simp [h]
    · have hlt : S.card < 3 := by omega
      simp [h, Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt
        (show S.card - 1 < 3 by omega)]
  · calc
      _ = ∑ B ∈ matroidNullityOneFinsets M,
          if M.IsCircuit (B : Set α) ∧ B.card = 4 then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro B hB
        let C := matroidNullityOneCircuit M B
        obtain ⟨hCB, hC⟩ : C ⊆ B ∧ M.IsCircuit (C : Set α) :=
          matroidNullityOneCircuit_spec M hB
        have hCr := matroidFinsetRank_le_rank M C
        have hCc := circuit_rank_add_one hC
        have hBC := Finset.card_le_card hCB
        have hBr := matroidFinsetRank_le_rank M B
        have hBn := (mem_matroidNullityOneFinsets M B).mp hB |>.2
        change (C.card-1).choose 3 = _
        by_cases h : M.IsCircuit (B : Set α) ∧ B.card = 4
        · have hEq := matroidNullityOneCircuit_eq M hB Subset.rfl h.1
          simp [C, hEq, h]
        · have hlt : C.card - 1 < 3 := by
            by_contra! hn
            have hc4 : C.card = 4 := by omega
            have hb4 : B.card = 4 := by omega
            have he : C = B := Finset.eq_of_subset_of_card_le hCB (by omega)
            exact h ⟨he ▸ hC,hb4⟩
          simp [h, Nat.choose_eq_zero_of_lt hlt]
      _ = _ := by
        rw [← Finset.card_filter]
        congr 1
        ext B
        simp only [mem_filter, mem_matroidNullityOneFinsets, mem_powersetCard]
        constructor
        · rintro ⟨⟨hE,_⟩,hC,hc⟩
          exact ⟨⟨hE,hc⟩,hC⟩
        · rintro ⟨⟨hE,hc⟩,hC⟩
          have := circuit_rank_add_one hC
          exact ⟨⟨hE,by omega⟩,hC,hc⟩

/-- At rank three, T(1,1) counts the independent triples, which are bases. -/
theorem matroidTutte_eval_one_one_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M.eRank.toNat = 3) :
    eval (fun _ => (1 : ℤ)) (matroidTuttePolynomial M) =
      (matroidIndependentLayerCount M 3 : ℤ) := by
  have heval := matroidTuttePolynomial_eval M 1 1
  simp only [Bool.cond_eq_ite, ite_self] at heval
  rw [heval, matroidIndependentLayerCount]
  have hterm (S : Finset α) :
      ((1 : ℤ)-1) ^ (M.eRank.toNat - matroidFinsetRank M S) *
        ((1 : ℤ)-1) ^ (S.card - matroidFinsetRank M S) =
        if M.Indep (S : Set α) ∧ S.card = 3 then 1 else 0 := by
    have hlo := matroidFinsetRank_le_card M S
    have hhi := matroidFinsetRank_le_rank M S
    have hz : M.eRank.toNat - matroidFinsetRank M S = 0 ∧
        S.card - matroidFinsetRank M S = 0 ↔ M.Indep (S : Set α) ∧ S.card = 3 := by
      rw [← matroidFinsetRank_eq_card_iff]
      omega
    simp only [sub_self, zero_pow_eq, ite_mul, one_mul, zero_mul, ← hz, ite_and]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have he : M.E.toFinset.powerset.filter (fun S : Finset α => M.Indep (S : Set α) ∧ S.card = 3) =
      matroidIndependentLayerFinsets M 3 := by
    ext S
    simp only [mem_filter, mem_powerset, mem_matroidIndependentLayerFinsets]
    exact ⟨And.right, fun h => ⟨by simpa using h.1.subset_ground, h⟩⟩
  rw [he]
  simp

/-- The corrected rank-three formula. The coefficient of ab² counts
four-point subsets on a line, and cancels their three extra incidences. -/
theorem matroidSphereCount_rank_three_tutte {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M.eRank.toNat = 3) (hsimple : matroidSmallSetsIndependent M 2) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℤ) =
      eval (fun _ => (1 : ℤ)) (matroidTuttePolynomial M) + (M.E.toFinset.card.choose 4 : ℤ) -
        (M.E.toFinset.card - 3 : ℕ) * matroidTutteShiftedCoeff M 1 1 +
        3 * matroidTutteShiftedCoeff M 1 2 := by
  rw [matroidTutte_eval_one_one_rank_three M hr,
    show matroidTutteShiftedCoeff M 1 1 = _ from rankThree_shiftedCoeff M hr 2 1 (by decide),
    show matroidTutteShiftedCoeff M 1 2 = _ from rankThree_shiftedCoeff M hr 2 2 (by decide),
    matroidSphereCount_rank_three_eq_bases_add_fourCircuits M hr]
  have h := congrArg (fun n : ℕ => (n : ℤ)) (matroidFourCircuitCount_rank_three M hr hsimple)
  push_cast at h ⊢
  linarith

/-- The ordinary Tutte polynomial determines the sphere count for simple
rank-three matroids, including those on different finite ambient types. -/
theorem matroidSphereCount_rank_three_eq_of_tutte_eq
    {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (M : Matroid α) (N : Matroid β) (hrM : M.eRank.toNat = 3) (hrN : N.eRank.toNat = 3)
    (hsM : matroidSmallSetsIndependent M 2) (hsN : matroidSmallSetsIndependent N 2)
    (h : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      explicitGlobalSphereCount (matroidIndependenceFamily N) := by
  have hn := congrArg (eval (fun _ => (2 : ℤ))) h
  rw [matroidTuttePolynomial_eval_two_two, matroidTuttePolynomial_eval_two_two] at hn
  have hcard := (pow_right_injective₀ (show (0 : ℤ) < 2 by decide) (by decide)) hn
  apply Int.ofNat_inj.mp
  rw [matroidSphereCount_rank_three_tutte M hrM hsM,
    matroidSphereCount_rank_three_tutte N hrN hsN, hcard]
  simp [matroidTutteShiftedCoeff, h]

end

end DaisyRips
