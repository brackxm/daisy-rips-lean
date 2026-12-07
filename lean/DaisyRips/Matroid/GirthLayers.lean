/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GirthComparison
import DaisyRips.Matroid.TutteDeletionContraction
import DaisyRips.Matroid.FiniteUniform
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Sum

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Deletion and contraction count the two parts of an independent layer. -/
theorem matroidIndependentLayerCount_delete_contract_succ {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : M.IsNonloop e) (k : ℕ) :
    matroidIndependentLayerCount M (k+1) =
      matroidIndependentLayerCount (M ＼ {e}) (k+1) +
        matroidIndependentLayerCount (M ／ {e}) k := by
  let S := matroidIndependentLayerFinsets M (k+1)
  have hd : S.filter (fun I => e ∉ I) = matroidIndependentLayerFinsets (M ＼ {e}) (k+1) := by
    ext I
    simp only [S, Finset.mem_filter, mem_matroidIndependentLayerFinsets,
      Matroid.delete_indep_iff, Set.disjoint_singleton_right, Finset.mem_coe]
    tauto
  have hc : (S.filter (fun I => e ∈ I)).card = matroidIndependentLayerCount (M ／ {e}) k := by
    unfold matroidIndependentLayerCount
    refine Finset.card_bij' (fun I _ => I.erase e) (fun I _ => insert e I) ?_ ?_ ?_ ?_
    · intro I hI
      obtain ⟨hi, hei⟩ := Finset.mem_filter.mp hI
      obtain ⟨hind, hk⟩ := (mem_matroidIndependentLayerFinsets M _ _).mp hi
      have hr := Finset.card_erase_add_one hei
      apply (mem_matroidIndependentLayerFinsets _ _ _).mpr
      refine ⟨he.contractElem_indep_iff.mpr ⟨by simp, ?_⟩, by omega⟩
      rw [← Finset.coe_insert, Finset.insert_erase hei]
      exact hind
    · intro I hI
      obtain ⟨hi, hk⟩ := (mem_matroidIndependentLayerFinsets _ _ _).mp hI
      obtain ⟨hei, hind⟩ := he.contractElem_indep_iff.mp hi
      apply Finset.mem_filter.mpr
      refine ⟨(mem_matroidIndependentLayerFinsets _ _ _).mpr ⟨?_, ?_⟩, by simp⟩
      · simpa only [Finset.coe_insert] using hind
      · rw [Finset.card_insert_of_notMem hei, hk]
    · intro I hI
      exact Finset.insert_erase (Finset.mem_filter.mp hI).2
    · intro I hI
      have hei := (he.contractElem_indep_iff.mp ((mem_matroidIndependentLayerFinsets _ _ _).mp hI).1).1
      exact Finset.erase_insert hei
  rw [← hc]
  change S.card = (matroidIndependentLayerFinsets (M ＼ {e}) (k+1)).card + _
  rw [← hd, add_comm, Finset.card_filter_add_card_filter_not]

private theorem isBase_card {α : Type*} [Fintype α] {M : Matroid α} {B : Set α}
    (hB : M.IsBase B) : B.toFinset.card = M.eRank.toNat := by
  have he := congrArg ENat.toNat hB.encard_eq_eRank
  rw [← Set.ncard_eq_toFinset_card']
  exact he

/-- All subsets of a basis contribute to the corresponding independent layer. -/
theorem matroidIndependentLayerCount_ge_choose_rank {α : Type*} [Fintype α]
    (M : Matroid α) (k : ℕ) : M.eRank.toNat.choose k ≤ matroidIndependentLayerCount M k := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hsub : B.toFinset.powersetCard k ⊆ matroidIndependentLayerFinsets M k := by
    intro I hI
    obtain ⟨hIB, hk⟩ := Finset.mem_powersetCard.mp hI
    exact (mem_matroidIndependentLayerFinsets M k I).mpr
      ⟨hB.indep.subset (by simpa using hIB), hk⟩
  have h := Finset.card_le_card hsub
  rwa [Finset.card_powersetCard, isBase_card hB] at h

private def truncatedBinomial (m p : ℕ) : Polynomial ℕ :=
  ∑ j ∈ Finset.range (p+1), Polynomial.monomial j (m.choose j)

private theorem coeff_truncatedBinomial (m p k : ℕ) :
    (truncatedBinomial m p).coeff k = if k ≤ p then m.choose k else 0 := by
  simp only [truncatedBinomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

private theorem truncatedBinomial_pascal (m p : ℕ) :
    truncatedBinomial (m+1) (p+1) =
      truncatedBinomial m (p+1) + Polynomial.X * truncatedBinomial m p := by
  ext k
  cases k with
  | zero => simp [coeff_truncatedBinomial]
  | succ k =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_truncatedBinomial,
      Nat.succ_le_succ_iff]
    split_ifs with hk
    · rw [Nat.choose_succ_succ, add_comm]
    · simp

/-- Candidate layer polynomial with corank c, uniform rank p, and d free elements. -/
def matroidGirthLayerPolynomial (c p d : ℕ) : Polynomial ℕ :=
  (1 + Polynomial.X)^d * truncatedBinomial (c+p) p

theorem matroidGirthLayerPolynomial_zero_corank (p d : ℕ) :
    matroidGirthLayerPolynomial 0 p d = (1 + Polynomial.X)^(p+d) := by
  have h : truncatedBinomial p p = (1 + Polynomial.X)^p := by
    ext k
    rw [coeff_truncatedBinomial, Polynomial.coeff_one_add_X_pow]
    split_ifs with hk
    · rfl
    · symm
      exact Nat.choose_eq_zero_of_lt (by omega)
  rw [matroidGirthLayerPolynomial, Nat.zero_add, h, mul_comm, ← pow_add]

theorem matroidGirthLayerPolynomial_zero_uniformRank (c d : ℕ) :
    matroidGirthLayerPolynomial c 0 d = (1 + Polynomial.X)^d := by
  simp [matroidGirthLayerPolynomial, truncatedBinomial]

theorem matroidGirthLayerPolynomial_pascal (c p d : ℕ) :
    matroidGirthLayerPolynomial (c+1) (p+1) d =
      matroidGirthLayerPolynomial c (p+1) d +
        Polynomial.X * matroidGirthLayerPolynomial (c+1) p d := by
  have he : c+1+(p+1) = c+(p+1)+1 := by omega
  unfold matroidGirthLayerPolynomial
  rw [he, truncatedBinomial_pascal, mul_add, mul_left_comm _ Polynomial.X]
  rw [show c+(p+1) = c+1+p by omega]

/-- Every ground subset of size at most p is independent. -/
def matroidSmallSetsIndependent {α : Type*} [Fintype α] (M : Matroid α) (p : ℕ) : Prop :=
  ∀ I : Finset α, I ⊆ M.E.toFinset → I.card ≤ p → M.Indep (I : Set α)

theorem matroidExists_noncoloop_of_rank_lt_ground {α : Type*} [Fintype α]
    (M : Matroid α) (h : M.eRank.toNat < M.E.toFinset.card) :
    ∃ e ∈ M.E, ¬ M.IsColoop e := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hc := isBase_card hB
  have hsub : B.toFinset ⊆ M.E.toFinset := by simpa using hB.subset_ground
  have hc' := Finset.card_sdiff_of_subset hsub
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (M.E.toFinset \ B.toFinset).card by omega)
  obtain ⟨heE, heB⟩ := Finset.mem_sdiff.mp he
  exact ⟨e, Set.mem_toFinset.mp heE, fun hce => heB (Set.mem_toFinset.mpr (hce.mem_of_isBase hB))⟩

theorem matroidSmallSetsIndependent_delete {α : Type*} [Fintype α]
    (M : Matroid α) {p : ℕ} (h : matroidSmallSetsIndependent M p) (e : α) :
    matroidSmallSetsIndependent (M ＼ {e}) p := by
  intro I hI hcard
  rw [matroidDeleteElem_groundFinset] at hI
  apply Matroid.delete_indep_iff.mpr
  refine ⟨h I (hI.trans Finset.sdiff_subset) hcard, Set.disjoint_singleton_right.mpr ?_⟩
  intro he
  exact (Finset.mem_sdiff.mp (hI he)).2 (by simp)

theorem matroidSmallSetsIndependent_contract {α : Type*} [Fintype α]
    (M : Matroid α) {p : ℕ} (h : matroidSmallSetsIndependent M (p+1)) (e : α)
    (he : M.IsNonloop e) : matroidSmallSetsIndependent (M ／ {e}) p := by
  intro I hI hcard
  rw [matroidContractElem_groundFinset] at hI
  have hei : e ∉ I := fun hx => (Finset.mem_sdiff.mp (hI hx)).2 (by simp)
  have hsub : insert e I ⊆ M.E.toFinset :=
    Finset.insert_subset_iff.mpr ⟨Set.mem_toFinset.mpr he.mem_ground, hI.trans Finset.sdiff_subset⟩
  have hind := h (insert e I) hsub (by rw [Finset.card_insert_of_notMem hei]; omega)
  exact he.contractElem_indep_iff.mpr ⟨hei, by simpa only [Finset.coe_insert] using hind⟩

theorem matroidRank_contractElem_of_nonloop {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : M.IsNonloop e) :
    (M ／ {e}).eRank.toNat + 1 = M.eRank.toNat := by
  have h := matroidRank_contractElem_add_singleton M e he.mem_ground
  have hi : M.Indep ({e} : Finset α) := by simpa only [Finset.coe_singleton] using he.indep
  rw [(matroidFinsetRank_eq_card_iff M {e}).mpr hi, Finset.card_singleton] at h
  exact h

private theorem girth_minors {α : Type*} [Fintype α] (M : Matroid α)
    (c p d : ℕ) (hn : M.E.toFinset.card = (c+1)+(p+1)+d)
    (hr : M.eRank.toNat = (p+1)+d) (hsmall : matroidSmallSetsIndependent M (p+1)) :
    ∃ e, M.IsNonloop e ∧
      (M ＼ {e}).E.toFinset.card = c+(p+1)+d ∧
      (M ／ {e}).E.toFinset.card = (c+1)+p+d ∧
      (M ＼ {e}).eRank.toNat = (p+1)+d ∧
      (M ／ {e}).eRank.toNat = p+d ∧
      matroidSmallSetsIndependent (M ＼ {e}) (p+1) ∧
      matroidSmallSetsIndependent (M ／ {e}) p := by
  obtain ⟨e, he, hnc⟩ := matroidExists_noncoloop_of_rank_lt_ground M (by omega)
  have hene : M.IsNonloop e :=
    Matroid.indep_singleton.mp (by
      simpa only [Finset.coe_singleton] using
        hsmall {e} (by simpa using Set.mem_toFinset.mpr he) (by simp))
  have hed : e ∈ M.E.toFinset := Set.mem_toFinset.mpr he
  have hsd := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hed)
  have hdel : (M ＼ {e}).E.toFinset.card = c+(p+1)+d := by
    rw [matroidDeleteElem_groundFinset, hsd, Finset.card_singleton]
    omega
  have hcon : (M ／ {e}).E.toFinset.card = (c+1)+p+d := by
    rw [matroidContractElem_groundFinset, hsd, Finset.card_singleton]
    omega
  have hdelr : (M ＼ {e}).eRank.toNat = (p+1)+d :=
    (matroidRank_deleteElem_of_not_isColoop M e hnc).trans hr
  have hconr : (M ／ {e}).eRank.toNat = p+d := by
    have h := matroidRank_contractElem_of_nonloop M e hene
    omega
  have hds := matroidSmallSetsIndependent_delete M hsmall e
  have hcs := matroidSmallSetsIndependent_contract M hsmall e hene
  exact ⟨e, hene, hdel, hcon, hdelr, hconr, hds, hcs⟩

/-- The independence layer bound is a deletion-contraction induction on
corank plus the size of a smallest permitted dependence minus one. -/
theorem matroidGirthLayerPolynomial_coeff_le {α : Type*} [Fintype α] (M : Matroid α)
    (c p d : ℕ) (hn : M.E.toFinset.card = c+p+d) (hr : M.eRank.toNat = p+d)
    (hsmall : matroidSmallSetsIndependent M p) (k : ℕ) :
    (matroidGirthLayerPolynomial c p d).coeff k ≤ matroidIndependentLayerCount M k := by
  induction hcp : c+p using Nat.strong_induction_on generalizing M c p k with
  | ind m ih =>
    cases c with
    | zero =>
      rw [matroidGirthLayerPolynomial_zero_corank, Polynomial.coeff_one_add_X_pow, ← hr]
      exact matroidIndependentLayerCount_ge_choose_rank M k
    | succ c =>
      cases p with
      | zero =>
        rw [matroidGirthLayerPolynomial_zero_uniformRank, Polynomial.coeff_one_add_X_pow]
        have hd : M.eRank.toNat = d := by simpa using hr
        rw [← hd]
        exact matroidIndependentLayerCount_ge_choose_rank M k
      | succ p =>
        obtain ⟨e, hene, hdel, hcon, hdelr, hconr, hds, hcs⟩ :=
          girth_minors M c p d hn hr hsmall
        rw [matroidGirthLayerPolynomial_pascal, Polynomial.coeff_add]
        cases k with
        | zero =>
          rw [Polynomial.coeff_X_mul_zero, add_zero, matroidIndependentLayerCount_zero]
          exact (ih (c+(p+1)) (by omega) (M ＼ {e}) c (p+1) hdel hdelr hds 0 rfl).trans_eq
            (matroidIndependentLayerCount_zero _)
        | succ k =>
          rw [Polynomial.coeff_X_mul, matroidIndependentLayerCount_delete_contract_succ M e hene]
          exact add_le_add
            (ih (c+(p+1)) (by omega) (M ＼ {e}) c (p+1) hdel hdelr hds (k+1) rfl)
            (ih ((c+1)+p) (by omega) (M ／ {e}) (c+1) p hcon hconr hcs k rfl)

theorem matroidGirthLayerPolynomial_coeff_rank (c p d : ℕ) :
    (matroidGirthLayerPolynomial c p d).coeff (p+d) = (c+p).choose p := by
  induction hcp : c+p using Nat.strong_induction_on generalizing c p with
  | ind m ih =>
    cases c with
    | zero => simp [← hcp, matroidGirthLayerPolynomial_zero_corank, Polynomial.coeff_one_add_X_pow]
    | succ c =>
      cases p with
      | zero => simp [matroidGirthLayerPolynomial_zero_uniformRank, Polynomial.coeff_one_add_X_pow]
      | succ p =>
        rw [matroidGirthLayerPolynomial_pascal, Polynomial.coeff_add]
        have hd : p+1+d = p+d+1 := by omega
        rw [hd, Polynomial.coeff_X_mul, ← hd]
        rw [ih (c+(p+1)) (by omega) c (p+1) rfl,
          ih ((c+1)+p) (by omega) (c+1) p rfl]
        rw [← hcp, show c+1+(p+1) = (c+1+p)+1 by omega, Nat.choose_succ_succ]
        rw [show c+(p+1)=c+1+p by omega, add_comm]

private theorem rank_le_coloops_of_one_base {α : Type*} [Fintype α] (M : Matroid α)
    (h : matroidIndependentLayerCount M M.eRank.toNat = 1) :
    M.eRank.toNat ≤ M.coloops.toFinset.card := by
  obtain ⟨S, hS⟩ := Finset.card_eq_one.mp h
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hf (J : Set α) (hJ : M.IsBase J) : J.toFinset = S := by
    have hm := (mem_matroidIndependentLayerFinsets M _ J.toFinset).mpr
      ⟨by simpa using hJ.indep, isBase_card hJ⟩
    rw [hS] at hm
    exact Finset.mem_singleton.mp hm
  rw [← isBase_card hB]
  apply Finset.card_le_card
  intro x hx
  apply Set.mem_toFinset.mpr
  apply Matroid.isColoop_iff_forall_mem_isBase.mpr
  intro J hJ
  exact Set.mem_toFinset.mp (show x ∈ J.toFinset by rwa [hf J hJ, ← hf B hB])

/-- Equality at the basis layer already forces the full free summand.
Contraction at a noncoloop preserves the number of free elements required
by the layer bound, and cannot create a coloop. -/
theorem matroidGirthMinimumBasis_coloops {α : Type*} [Fintype α] (M : Matroid α)
    (c p d : ℕ) (hn : M.E.toFinset.card = c+p+d) (hr : M.eRank.toNat = p+d)
    (hsmall : matroidSmallSetsIndependent M p)
    (hb : matroidIndependentLayerCount M (p+d) = (c+p).choose p) :
    d ≤ M.coloops.toFinset.card := by
  induction p generalizing M with
  | zero =>
    apply le_trans (show d ≤ M.eRank.toNat by omega)
    apply rank_le_coloops_of_one_base
    rw [hr, hb]
    simp
  | succ p ih =>
    cases c with
    | zero =>
      apply le_trans (show d ≤ M.eRank.toNat by omega)
      apply rank_le_coloops_of_one_base
      rw [hr, hb]
      simp
    | succ c =>
      obtain ⟨e, hene, hdel, hcon, hdelr, hconr, hds, hcs⟩ :=
        girth_minors M c p d hn hr hsmall
      have hD := matroidGirthLayerPolynomial_coeff_le (M ＼ {e}) c (p+1) d hdel hdelr hds ((p+1)+d)
      have hC := matroidGirthLayerPolynomial_coeff_le (M ／ {e}) (c+1) p d hcon hconr hcs (p+d)
      rw [matroidGirthLayerPolynomial_coeff_rank] at hD hC
      have hrec := matroidIndependentLayerCount_delete_contract_succ M e hene (p+d)
      rw [show p+d+1 = (p+1)+d by omega, hb,
        show c+1+(p+1)=(c+1+p)+1 by omega, Nat.choose_succ_succ] at hrec
      simp only [Nat.succ_eq_add_one] at hrec
      have heq : matroidIndependentLayerCount (M ／ {e}) (p+d) = (c+1+p).choose p := by
        rw [show c+(p+1)=c+1+p by omega] at hD
        omega
      apply (ih (M ／ {e}) hcon hconr hcs heq).trans
      rw [Matroid.contract_coloops_eq]
      exact Finset.card_le_card (by simp)

/-- The literal uniform/free matroid with corank c, uniform rank p, and
a free summand on d elements. -/
def matroidFixedGirthCandidate (c p d : ℕ) : Matroid (Fin (c+p) ⊕ Fin d) :=
  (finiteUniformMatroid p (Set.univ : Set (Fin (c+p)))).sum (Matroid.freeOn Set.univ)

@[simp] theorem matroidFixedGirthCandidate_ground (c p d : ℕ) :
    (matroidFixedGirthCandidate c p d).E = Set.univ := by
  ext x
  cases x <;> simp [matroidFixedGirthCandidate, Matroid.sum_ground]

theorem matroidFixedGirthCandidate_indep_iff (c p d : ℕ) (S : Finset (Fin (c+p) ⊕ Fin d)) :
    (matroidFixedGirthCandidate c p d).Indep (S : Set (Fin (c+p) ⊕ Fin d)) ↔ S.toLeft.card ≤ p := by
  have he : (Sum.inl ⁻¹' (S : Set (Fin (c+p) ⊕ Fin d))).toFinset = S.toLeft := by
    ext x
    simp
  simp [matroidFixedGirthCandidate, Matroid.sum_indep_iff, finiteUniformMatroid_indep_iff,
    Matroid.freeOn_indep_iff, Set.ncard_eq_toFinset_card', he]

theorem matroidFixedGirthCandidate_circuit_card (c p d : ℕ)
    (C : Finset (Fin (c+p) ⊕ Fin d)) (hC : C ∈ matroidCircuitFinsets (matroidFixedGirthCandidate c p d)) :
    C.card = p+1 := by
  have hc := (mem_matroidCircuitFinsets _ _).mp hC
  have hl : p < C.toLeft.card := by
    by_contra! h
    exact hc.not_indep ((matroidFixedGirthCandidate_indep_iff c p d C).mpr h)
  obtain ⟨J, hJ, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hl)
  let K : Finset (Fin (c+p) ⊕ Fin d) := J.disjSum ∅
  have hsub : K ⊆ C := Finset.disjSum_subset.mpr ⟨hJ, Finset.empty_subset _⟩
  have hdep : ¬ (matroidFixedGirthCandidate c p d).Indep (K : Set (Fin (c+p) ⊕ Fin d)) := by
    rw [matroidFixedGirthCandidate_indep_iff]
    change ¬ (J.disjSum (∅ : Finset (Fin d))).toLeft.card ≤ p
    rw [Finset.toLeft_disjSum, hcard]
    omega
  have hEq := hc.eq_of_not_indep_subset hdep (by simpa using hsub)
  calc
    C.card = K.card := congrArg Finset.card (Finset.coe_injective hEq).symm
    _ = p+1 := by
      simp only [K, Finset.card_disjSum, hcard, Finset.card_empty, add_zero, Nat.succ_eq_add_one]

private theorem coeff_card_sum {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (k : ℕ) :
    (∑ I ∈ F, (Polynomial.X : Polynomial ℕ)^I.card).coeff k =
      (F.filter (fun I => I.card = k)).card := by
  rw [Polynomial.finsetSum_coeff, Finset.card_eq_sum_ones (F.filter _), Finset.sum_filter]
  simp only [Polynomial.coeff_X_pow, eq_comm]

private theorem uniform_power_sum (m p : ℕ) :
    (∑ I ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun I => I.card ≤ p),
      (Polynomial.X : Polynomial ℕ)^I.card) = truncatedBinomial m p := by
  ext k
  rw [coeff_card_sum, coeff_truncatedBinomial]
  by_cases hk : k ≤ p
  · have he : ((Finset.univ : Finset (Finset (Fin m))).filter (fun I => I.card ≤ p)).filter
        (fun I => I.card = k) = (Finset.univ : Finset (Fin m)).powersetCard k := by
      ext I
      simp [Finset.mem_powersetCard]
      exact fun h => h ▸ hk
    rw [he, ite_eq_left hk, Finset.card_powersetCard]
    simp
  · rw [ite_eq_right hk, Finset.card_eq_zero]
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun h => hk (h.2 ▸ h.1)

private theorem free_power_sum (m : ℕ) :
    (∑ I ∈ (Finset.univ : Finset (Finset (Fin m))),
      (Polynomial.X : Polynomial ℕ)^I.card) = (1 + Polynomial.X)^m := by
  have he : (Finset.univ : Finset (Finset (Fin m))).filter (fun I => I.card ≤ m) = Finset.univ := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    simpa using Finset.card_le_univ I
  rw [← he, uniform_power_sum]
  simpa only [matroidGirthLayerPolynomial, pow_zero, one_mul, Nat.zero_add, Nat.add_zero]
    using matroidGirthLayerPolynomial_zero_corank m 0

theorem matroidFixedGirthCandidate_layerCount (c p d k : ℕ) :
    matroidIndependentLayerCount (matroidFixedGirthCandidate c p d) k =
      (matroidGirthLayerPolynomial c p d).coeff k := by
  let F := (matroidIndependenceFamily (matroidFixedGirthCandidate c p d)).toFinset
  let FL := (Finset.univ : Finset (Finset (Fin (c+p)))).filter (fun I => I.card ≤ p)
  let FR := (Finset.univ : Finset (Finset (Fin d)))
  have hprod :
      (∑ S ∈ F, (Polynomial.X : Polynomial ℕ)^S.card) =
        ∑ z ∈ FL ×ˢ FR, (Polynomial.X : Polynomial ℕ)^(z.1.card + z.2.card) := by
    refine Finset.sum_nbij' (fun S => (S.toLeft, S.toRight)) (fun z => z.1.disjSum z.2)
      ?_ ?_ ?_ ?_ ?_
    · intro S hS
      have hi : S ∈ matroidIndependenceFamily (matroidFixedGirthCandidate c p d) :=
        Set.mem_toFinset.mp hS
      change (matroidFixedGirthCandidate c p d).Indep (S : Set (Fin (c+p) ⊕ Fin d)) at hi
      simpa [FL, FR] using (matroidFixedGirthCandidate_indep_iff c p d S).mp hi
    · intro z hz
      apply Set.mem_toFinset.mpr
      change (matroidFixedGirthCandidate c p d).Indep (↑(z.1.disjSum z.2) : Set (Fin (c+p) ⊕ Fin d))
      rw [matroidFixedGirthCandidate_indep_iff, Finset.toLeft_disjSum]
      simpa [FL] using (Finset.mem_product.mp hz).1
    · intro S _
      exact Finset.toLeft_disjSum_toRight
    · intro z _
      simp
    · intro S _
      rw [Finset.card_toLeft_add_card_toRight]
  rw [Finset.sum_product] at hprod
  simp_rw [pow_add, ← Finset.mul_sum] at hprod
  rw [← Finset.sum_mul] at hprod
  change (∑ S ∈ F, (Polynomial.X : Polynomial ℕ)^S.card) =
    (∑ I ∈ (Finset.univ : Finset (Finset (Fin (c+p)))).filter (fun I => I.card ≤ p),
      (Polynomial.X : Polynomial ℕ)^I.card) *
    ∑ J ∈ (Finset.univ : Finset (Finset (Fin d))), (Polynomial.X : Polynomial ℕ)^J.card at hprod
  rw [uniform_power_sum, free_power_sum, mul_comm, ← matroidGirthLayerPolynomial] at hprod
  have h := congrArg (fun f : Polynomial ℕ => f.coeff k) hprod
  change (∑ S ∈ F, (Polynomial.X : Polynomial ℕ)^S.card).coeff k = _ at h
  rw [coeff_card_sum] at h
  exact h

end

end DaisyRips
